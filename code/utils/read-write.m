
// ---- Reading the genera tables ----
// The current tables (written by WriteHeaderAndSubgroupsDataToFile) have a
// header row of column names, a row of types, a blank line, then one '?'-
// separated row per subgroup. Older tables had 9 columns and no header.

GENERA_ROW_RF := recformat< label, Glabel, order_label, mu_label, coarse_label,
  psl2label, scalar_label, galEnd, discB, discO, deg_mu, level, genus,
  base_genus, index, fuchsian_index, nu2, nu3, nu4, nu6, torsion,
  autmuO_norms, is_split, generators, ram_data_elts, raw >;

function parseIntArray(str)
  // "{1,6}" -> [1, 6]; "{}" -> []
  inner := str[2..#str-1];
  if #inner eq 0 then return [Integers() | ]; end if;
  return [Integers() | StringToInteger(x) : x in Split(inner, ",")];
end function;

intrinsic GeneraRowToRecord(header::SeqEnum[MonStgElt], line::MonStgElt) -> Rec
{A row of a current genera table, with column names header, as a record.
 Integer, boolean and integer[] columns are parsed; \N is left unassigned.
 generators is a list of pairs <w, x>, w in Aut(O,mu) and x in (O/N)^x, both
 written in the basis of O. ram_data_elts is decoded into Sym(fuchsian_index):
 [alpha_1, beta_1, ..., alpha_h, beta_h, sigma_1, ..., sigma_r] with
 h = base_genus and prod [alpha_i,beta_i] prod sigma_j = 1. raw holds every
 column as its string, by name.}
  vals := Split(line, "?" : IncludeEmpty := true);
  require #vals eq #header :
    Sprintf("the row has %o fields and the header %o", #vals, #header);
  raw := AssociativeArray();
  for i->name in header do raw[name] := vals[i]; end for;
  s := rec< GENERA_ROW_RF | raw := raw >;
  has := func< name | IsDefined(raw, name) and raw[name] ne "\\N" >;
  for name in ["label", "Glabel", "order_label", "mu_label", "coarse_label",
               "psl2label", "scalar_label", "galEnd"] do
    if has(name) then s``name := raw[name]; end if;
  end for;
  for name in ["discB", "discO", "deg_mu", "level", "genus", "base_genus",
               "index", "fuchsian_index", "nu2", "nu3", "nu4", "nu6"] do
    if has(name) then s``name := StringToInteger(raw[name]); end if;
  end for;
  for name in ["torsion", "autmuO_norms"] do
    if has(name) then s``name := parseIntArray(raw[name]); end if;
  end for;
  if has("is_split") then s`is_split := raw["is_split"] eq "T"; end if;
  if has("generators") then
    // each generator is {w_1,..,w_4,x_1,..,x_4}; Split takes a set of characters
    c := [Integers() | StringToInteger(x) : x in Split(raw["generators"], "{},")];
    require #c mod 8 eq 0 : "a generator does not have 8 coordinates";
    s`generators := [<c[8*t+1..8*t+4], c[8*t+5..8*t+8]> : t in [0..#c div 8 - 1]];
  end if;
  if has("ram_data_elts") and has("fuchsian_index") then
    s`ram_data_elts := [Sym(s`fuchsian_index) |
      DecodePerm(x, s`fuchsian_index) : x in parseIntArray(raw["ram_data_elts"])];
  end if;
  return s;
end intrinsic;

intrinsic LineToRecord(line::MonStgElt) -> Rec
{A row of a legacy 9-column genera table (Genus ? Index ? #H ? Torsion ?
 Gal(L|Q) ? AutmuO norms ? Split ? Generators ? Ramification Data) as a
 record. The current tables are read by GeneraRowToRecord.}

  split:=Split(line,"?");

  genus:=Integers()!eval(split[1]);
  fuchsindex:=eval(split[2]);
  torsioninvariants:=eval(split[4]);
  endogroup:=split[5];
  AutmuOnorms:=eval(split[6]);
  Hsplit:=eval(split[7]);
  generators:=split[8];
  ramification_data:=eval(split[9]);

  RF := recformat< n : Integers(),
  genus,
  fuchsindex,
  torsioninvariants,
  endogroup,
  AutmuOnorms,
  Hsplit,
  generators,
  ramification_data
  >;

  s := rec< RF | >;
  s`genus:=genus;
  s`fuchsindex:=fuchsindex;
  s`torsioninvariants:=torsioninvariants;
  s`endogroup:=endogroup;
  s`AutmuOnorms:=AutmuOnorms;
  s`Hsplit:=Hsplit;
  s`generators:=generators;
  s`ramification_data := ramification_data;
  
  return s;
end intrinsic;

intrinsic GeneraFileToRecords(filename::MonStgElt : genus:=-1, fuchsindex:=-1, endogroup:="any", torsioninvariants:=[-1], AutmuOnorms:={0}, sort:=true) -> SeqEnum
{The rows of the genera table in filename as records (GeneraRowToRecord, or
 LineToRecord for a legacy 9-column table), keeping those that match the
 filters: genus, fuchsindex (fuchsian_index), endogroup (galEnd, a group
 label such as "4.2"), torsioninvariants (torsion) and AutmuOnorms (the set
 of autmuO_norms). With sort, ordered by Fuchsian index.}
  r := Open(filename, "r");
  first := Gets(r);
  require not IsEof(first) : "empty genera table";
  current := "label" in Split(first, "?");
  records := [];
  if current then
    header := Split(first, "?" : IncludeEmpty := true);
    _ := Gets(r); // types
    while true do
      line := Gets(r);
      if IsEof(line) then break; end if;
      if #line eq 0 then continue; end if;
      s := GeneraRowToRecord(header, line);
      if (genus eq -1 or s`genus eq genus)
        and (fuchsindex eq -1 or s`fuchsian_index eq fuchsindex)
        and (torsioninvariants eq [-1] or s`torsion eq torsioninvariants)
        and (endogroup eq "any" or s`galEnd eq endogroup)
        and (AutmuOnorms eq {0} or Set(s`autmuO_norms) eq AutmuOnorms) then
        Append(~records, s);
      end if;
    end while;
  else
    line := first;
    while not IsEof(line) do
      if "<" in line and "QuaternionAlgebra" notin line then
        s:=LineToRecord(line);
        if (s`genus eq genus or genus eq -1)
          and (s`fuchsindex eq fuchsindex or fuchsindex eq -1)
           and (torsioninvariants eq [-1] or torsioninvariants eq s`torsioninvariants)
            and (endogroup eq "any" or s`endogroup eq endogroup)
              and (s`AutmuOnorms eq AutmuOnorms or AutmuOnorms eq {0}) then
          Append(~records,s);
        end if;
      end if;
      line := Gets(r);
    end while;
  end if;

  if sort eq true then
    keys := [current select s`fuchsian_index else s`fuchsindex : s in records];
    ParallelSort(~keys, ~records);
  end if;
  return records;
end intrinsic;

intrinsic GeneraTableToRecords(D::RngIntElt,del::RngIntElt,N::RngIntElt : k:=1, genus:=-1, fuchsindex:=-1, endogroup:="any", torsioninvariants:=[-1], AutmuOnorms:={0}, sort:=true) -> SeqEnum
{The rows of data/genera-tables/genera-D<D>-deg<del>-k<k>-N<N>.m, for the
 maximal order of discriminant D and its k-th class of polarizations of
 degree del, as records: see GeneraFileToRecords for the filters.
 Run from the root of the repository.}
  return GeneraTableToRecords(IntegerToString(D), del, N : k:=k, genus:=genus, fuchsindex:=fuchsindex, endogroup:=endogroup, torsioninvariants:=torsioninvariants, AutmuOnorms:=AutmuOnorms, sort:=sort);
end intrinsic;

intrinsic GeneraTableToRecords(label::MonStgElt,del::RngIntElt,N::RngIntElt : k:=1, genus:=-1, fuchsindex:=-1, endogroup:="any", torsioninvariants:=[-1], AutmuOnorms:={0}, sort:=true) -> SeqEnum
{The rows of data/genera-tables/genera-D<label>-deg<del>-k<k>-N<N>.m, label
 the order label (6, or 6.30 for an Eichler order) and k the class of the
 polarized order in PolarizedOrderClasses (the last component of mu_label),
 as records: see GeneraFileToRecords for the filters. Every class k is
 tabulated. Run from the root of the repository.}
  filename:=Sprintf("data/genera-tables/genera-D%o-deg%o-k%o-N%o.m",label,del,k,N);
  return GeneraFileToRecords(filename : genus:=genus, fuchsindex:=fuchsindex, endogroup:=endogroup, torsioninvariants:=torsioninvariants, AutmuOnorms:=AutmuOnorms, sort:=sort);
end intrinsic;


intrinsic AbelianInvariantsToLatex(T::SeqEnum) -> MonStgElt 
 {}
  list:=[  [2],[2,2],[3],[2,3],[4], [2,4], [2,2,2], [3,3], [2,2,3],[3,4],[4,4], [2,2,4], [2,3,3] ];
  list_latex:=[  "(\\Z/2\\Z)", "(\\Z/2\\Z)^2", "(\\Z/3\\Z)", "(\\Z/2\\Z) \\times (\\Z/3\\Z)" ,  "(\\Z/4\\Z)", 
  	"(\\Z/2\\Z) \\times (\\Z/4\\Z)", "(\\Z/2\\Z)^3", "(\\Z/3\\Z)^2", "(\\Z/2\\Z)^2 \\times (\\Z/3\\Z)", 
  	"(\\Z/3\\Z) \\times (\\Z/4\\Z)", "(\\Z/4\\Z)^2", "(\\Z/2\\Z)^2 \\times (\\Z/4\\Z)", "(\\Z/2\\Z) \\times (\\Z/3\\Z)^2"];
  
  index:=Index(list,T);
  return list_latex[index];
 end intrinsic;


intrinsic GroupToLatex(G::MonStgElt) -> MonStgElt
  {}

  possible_endogroup:=  [ " C2 ", " C2^2 ", " D2 ", " D3 ", " S3 ", " D4 ", " D6 "];
  endogroup_latex:=     [  "C_2",  "D_2",   "D_2", "D_3",  "D_3", "D_4", "D_6" ];

  index:=Index(possible_endogroup,G);
  return endogroup_latex[index];
end intrinsic;



