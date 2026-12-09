
/*
label, text, label of the order D.d-?
i_square, integer, i^2
j_square, integer, j^2
discO, integer, (reduced) discriminant (O)
discB, integer, discriminant(B)
gens_numerators, integer[], a list L of lists such that L[j] are the coefficients of 1,i,j,k of the numerator of an element of B.
gens_denominators, integer[], a list of denominators, so that gensOnumerators[j] / gensOdenominators[j] is a generator of O for all j.
*/

intrinsic LMFDBLabel(O::AlgQuatOrd) -> MonStgElt
  {Given a quaternion order O, generate its LMFDB label}
  B := QuaternionAlgebra(O);
  D := Discriminant(B);
  if IsMaximal(O) then
    return Sprintf("%o", D);
  else
    return Sprintf("%o.%o", D, Discriminant(O));
  end if;
end intrinsic;

intrinsic DedekindPsi(N::RngIntElt) -> RngIntElt
  {Dedekind psi function: N * prod_(p | N) (1 + 1/p)}
  result := 1;
  for fac in Factorization(N) do
    p := fac[1]; e := fac[2];
    result *:= p^(e-1) * (p+1);
  end for;
  return result;
end intrinsic;


intrinsic Area(O::AlgQuatOrd) -> FldRatElt
  {Compute the Area of X_O}
  //assert IsMaximal(O);
  discO := Discriminant(O);

  D:=Discriminant(QuaternionAlgebra(O));
  M := Integers()!(discO/D);
  //area:=EulerPhi(D)/6;
  area := (EulerPhi(D)*DedekindPsi(M))/12; // stores area/4pi
  return area;
end intrinsic;


intrinsic LMFDBRowEntry(O::AlgQuatOrd) -> MonStgElt
  {return the row of data associated to O which will become part of the LMFDB schema.
  The schema is (for O maximal):
  LMFDBLabel(O) ? a ? b ? disc(O) ? disc(B) ? coefficients of Basis(O) in terms of i,j,k scaled to be integral ? 1/b where b multiplied by the corresponding element in the previous column is the basis element}

  //if not(IsMaximal(O)) then 
  //  return "Only works for O maximal at the moment";
  //end if;

  B:=QuaternionAlgebra(O);
  D:=Discriminant(B);
  d:= Discriminant(O);
  gensO:=Generators(O);
  gensOijk:=[ Eltseq(elt) : elt in gensO ];

  denominatorsLCM:=[ LCM([Denominator(a) : a in seq]) : seq in gensOijk ];
  denominatorsLCM_str:=Sprint(denominatorsLCM);
  denominatorsLCM_str := ReplaceString(denominatorsLCM_str,"[","{");
  denominatorsLCM_str := ReplaceString(denominatorsLCM_str,"]","}");

  gensOijk_integral:=[ [ (denominatorsLCM[i])*gensOijk[i][j] : j in [1..4] ] : i in [1..4] ];
  gensOijk_integral_str := [ Sprintf("%o",lst) : lst in gensOijk_integral ];
  gensOijk_integral_str := Sprint(gensOijk_integral_str);
  gensOijk_integral_str := ReplaceString(gensOijk_integral_str,"[","{");
  gensOijk_integral_str := ReplaceString(gensOijk_integral_str,"]","}");

  areaO := Area(O);
  area_numerator:=Numerator(areaO);
  area_denominator := Denominator(areaO);
  
  label:=LMFDBLabel(O);
  a,b:=StandardForm(B);

  return Sprintf("%o?%o?%o?%o?%o?%o?%o?%o?%o",label,a,b,D,d,gensOijk_integral_str,denominatorsLCM_str,area_numerator,area_denominator);
end intrinsic;

intrinsic LMFDBRowEntryTxt(O::AlgQuatOrd) -> MonStgElt
  {return the row of data associated to O which will become part of the LMFDB schema.
  The schema is (for O maximal):
  LMFDBLabel(O) ? a ? b ? disc(O) ? disc(B) ? coefficients of Basis(O) in terms of i,j,k scaled to be integral ? 1/b where b multiplied by the corresponding element in the previous column is the basis element}

  //if not(IsMaximal(O)) then
  //  return "Only works for O maximal at the moment";
  //end if;

  B:=QuaternionAlgebra(O);
  D:=Discriminant(B);
  d:= Discriminant(O);
  gensO:=Generators(O);
  gensOijk:=[ Eltseq(elt) : elt in gensO ];

  denominatorsLCM:=[ LCM([Denominator(a) : a in seq]) : seq in gensOijk ];
  denominatorsLCM_str:=Sprint(denominatorsLCM);
  denominatorsLCM_str := ReplaceString(denominatorsLCM_str,"[","{");
  denominatorsLCM_str := ReplaceString(denominatorsLCM_str,"]","}");

  gensOijk_integral:=[ [ (denominatorsLCM[i])*gensOijk[i][j] : j in [1..4] ] : i in [1..4] ];
  gensOijk_integral_str := [ Sprintf("%o",lst) : lst in gensOijk_integral ];
  gensOijk_integral_str := Sprint(gensOijk_integral_str);
  gensOijk_integral_str := ReplaceString(gensOijk_integral_str,"[","{");
  gensOijk_integral_str := ReplaceString(gensOijk_integral_str,"]","}");

  areaO := Area(O);
  area_numerator:=Numerator(areaO);
  area_denominator := Denominator(areaO);
  
  label:=LMFDBLabel(O);
  a,b:=StandardForm(B);

  return Sprintf("%o|%o|%o|%o|%o|%o|%o|%o|%o",label,a,b,D,d,gensOijk_integral_str,denominatorsLCM_str,area_numerator,area_denominator);
end intrinsic;



intrinsic EnumerateO(bound::RngIntElt : verbose:=true,write:=false) -> Any
  {loop over Eichler orders of reduced discriminant up to bound and output their lmfdb row entry}
  
  if write eq true then 
    filename:=Sprintf("ShimCurve/data/quaternion-orders/quaternion-orders.m");
    fprintf filename, "label ? i_square ? j_square ? discO ? discB ? gens_numerators ? gens_denominators\n";
    fprintf filename, "text ? integer ? integer ? integer ? integer ? integer[] ? integer[]\n";
    fprintf filename, "\n";
  end if;

  for D in [6..bound] do 
    for M in [1..Floor(bound/D)] do 
      if (Gcd(D, M) eq 1) and (D*M lt bound) and IsSquarefree(D) and IsEven(#PrimeDivisors(D)) then 
        B:=QuaternionAlgebra(D);
        O:= Order(MaximalOrder(B), M);
        row:=LMFDBRowEntry(O);
        if verbose eq true then 
          row;
        end if;
        if write eq true then 
          filename:=Sprintf("ShimCurve/data/quaternion-orders/quaternion-orders.m");
          fprintf filename, "%o\n",row;   
        end if;
      end if;
    end for;
  end for;
  return "";
end intrinsic;

intrinsic EnumerateOTxt(bound::RngIntElt : verbose:=true,write:=false) -> Any
  {loop over Eichler orders of reduced discriminant up to bound and output their lmfdb row entry}

  if write eq true then
    filename:=Sprintf("./data/quaternion-orders/quaternion-orders.txt");
    fprintf filename, "label | i_square | j_square | discO | discB | gens_numerators | gens_denominators | area_numerator | area_denominator \n";
    fprintf filename, "text | integer | integer | integer | integer | integer[] | integer[] | integer | integer\n";
    fprintf filename, "\n";
  end if;

  for D in [6..bound] do
    for M in [1..Floor(bound/D)] do
      if (Gcd(D, M) eq 1) and (D*M lt bound) and IsSquarefree(D) and IsEven(#PrimeDivisors(D)) then
        B:=QuaternionAlgebra(D);
        O:= Order(MaximalOrder(B), M);
        row:=LMFDBRowEntryTxt(O);
        if verbose eq true then
          row;
        end if;
        if write eq true then
          filename:=Sprintf("./data/quaternion-orders/quaternion-orders.txt");
          fprintf filename, "%o\n",row;
        end if;
      end if;
    end for;
  end for;
  return "";
end intrinsic;

intrinsic EnumerateOTxt(bound::RngIntElt : verbose:=true,write:=false) -> Any
  {loop over maximal orders of discriminant up to bound and output their lmfdb row entry}
  
  if write eq true then 
    filename:=Sprintf("./data/quaternion-orders/quaternion-orders.txt");
    fprintf filename, "label | i_square | j_square | discO | discB | gens_numerators | gens_denominators | area_numerator | area_denominator \n";
    fprintf filename, "text | integer | integer | integer | integer | integer[] | integer[] | integer | integer\n";
    fprintf filename, "\n";
  end if;

  for D in [6..bound] do 
    if IsSquarefree(D) and IsEven(#PrimeDivisors(D)) then 
      B:=QuaternionAlgebra(D);
      O:=MaximalOrder(B);
      row:=LMFDBRowEntryTxt(O);
      if verbose eq true then 
        row;
      end if;
      if write eq true then 
        filename:=Sprintf("./data/quaternion-orders/quaternion-orders.txt");
        fprintf filename, "%o\n",row;   
      end if;
    end if;
  end for;
  return "";
end intrinsic;




intrinsic LMFDBLabel(O::AlgQuatOrd, mu::AlgQuatElt) -> MonStgElt
  {The LMFDB label discB.discO.deg.k of the polarized order (O, +-mu), where k
  is the index of its class in PolarizedOrderClasses(O, deg). A maximal order
  has discO = discB (6.6.2.1); an Eichler order of level N has discO = discB*N
  (6.30.1.1). Defined for maximal orders and Eichler orders of squarefree level
  only, as PolarizedOrderClasses is.}
  c := PolarizedOrderClass(O, mu);
  return Sprintf("%o.%o.%o.%o", Discriminant(QuaternionAlgebra(O)), Discriminant(O), c`deg, c`k);
end intrinsic;

// Columns of quaternion_orders_polarized and their types. New columns are
// appended, so readers indexing the first ten fields are unaffected.
POLARIZED_COLUMNS := [
  <"label", "text">, <"order_label", "text">, <"mu", "integer[]">,
  <"deg_mu", "integer">, <"nrd_mu", "integer">, <"AutmuO_size", "integer">,
  <"AutmuO_label", "text">, <"AutmuO_is_cyclic", "boolean">,
  <"AutmuO_generators", "integer[]">, <"Gerby_gen", "integer[]">,
  <"class_index", "smallint">, <"disc_S", "integer">,
  <"anticommutant_form", "integer[]">, <"twobit", "integer[]">,
  <"is_twisting", "boolean">, <"num_pollack", "integer">];

// Header and type row of a polarized table with separator sep; files put a
// blank line after them.
function polarized_header(sep)
  return [Join([c[1] : c in POLARIZED_COLUMNS], sep), Join([c[2] : c in POLARIZED_COLUMNS], sep)];
end function;

procedure write_polarized_header(fname, sep)
  try
    f := Open(fname, "w");
  catch e
    error "Cannot write " cat fname cat "; does its directory exist?";
  end try;
  for l in polarized_header(sep) cat [""] do Puts(f, l); end for;
  delete f;
end procedure;

// A sequence (of sequences) of integers in postgres array syntax.
function pg_array(x)
  if #x eq 0 then return "{}"; end if;
  if Type(x[1]) eq SeqEnum then
    return "{ " cat Join([pg_array(y) : y in x], ", ") cat " }";
  end if;
  return "{ " cat Join([Sprint(y) : y in x], ", ") cat " }";
end function;

// The primitive integral vector in Q^x * x, in the basis of B.
function PrimitiveCoordinates(x)
  c := Eltseq(x);
  c := [Integers() | LCM([Denominator(r) : r in c]) * r : r in c];
  return [r div GCD(c) : r in c];
end function;

intrinsic LMFDBRowEntry(O::AlgQuatOrd, mu::AlgQuatElt : OrderBasis := [], Separator := "|") -> MonStgElt
  {The row of quaternion_orders_polarized for the class of the polarized order
  (O, +-mu), fields separated by Separator. The row describes the class by its
  representative (PolarizedOrderClasses), which need not be mu: its mu and Aut
  columns are those of the representative. mu is written in coordinates of
  OrderBasis, a Z-basis of O (the stored basis of the row of O in
  quaternion-orders.txt), Basis(O) by default. Defined for maximal orders and
  Eichler orders of squarefree level only.}
  B := QuaternionAlgebra(O);
  D := Discriminant(B);
  c := PolarizedOrderClass(O, mu);
  mu := c`mu;
  label := Sprintf("%o.%o.%o.%o", D, Discriminant(O), c`deg, c`k);
  labelO := LMFDBLabel(O);

  bas := #OrderBasis eq 0 select [B!b : b in Basis(O)] else [B!b : b in OrderBasis];
  // bas is a Z-basis of O iff it lies in O with a unimodular coordinate matrix.
  require #bas eq 4 and forall{b : b in bas | b in O}
          and Abs(Determinant(Matrix(Integers(), [Eltseq(O!b) : b in bas]))) eq 1:
    "OrderBasis must be a Z-basis of O";
  M := Matrix(Rationals(), [Eltseq(b) : b in bas]);
  muO := Eltseq(Solution(M, Vector(Rationals(), Eltseq(mu))));
  assert forall{x : x in muO | IsIntegral(x)};
  muO := [Integers() | x : x in muO];

  deg_mu := c`deg;
  // nrd(mu) = deg^2*m with m = disc(O)/deg squarefree, so this is m = nrd(mu/deg).
  nrd_mu := SquarefreeFactorization(Norm(mu));

  AutmuO := Aut(O, mu);
  AutmuO_label := GroupName(Domain(AutmuO));
  assert #Domain(AutmuO) eq c`aut_size;

  // Gerby_gen: a unit of O generating ker(f: Aut_(+-mu)(O) -> Aut(X)), as a
  // primitive integral vector in the basis of B, like AutmuO_generators.
  _, kgen := AutGerbiness(O, mu);

  is_cyclic := IsCyclic(Domain(AutmuO));
  ngens := is_cyclic select 1 else 2;
  AutmuO_generators := [PrimitiveCoordinates(B!(AutmuO(Domain(AutmuO).i)`element)) : i in [1..ngens]];

  fields := [label, labelO, pg_array(muO), Sprint(deg_mu), Sprint(nrd_mu),
             Sprint(#Domain(AutmuO)), AutmuO_label, is_cyclic select "t" else "f",
             pg_array(AutmuO_generators), pg_array(PrimitiveCoordinates(B!kgen)),
             Sprint(c`k), Sprint(c`disc_S), pg_array(c`Q), pg_array(c`g),
             c`is_twisting select "t" else "f", Sprint(c`num_pollack)];
  assert #fields eq #POLARIZED_COLUMNS;
  return Join(fields, Separator);
end intrinsic;

// The orders of quaternion-orders.txt in Directory with reduced discriminant
// below bound that are maximal or Eichler of squarefree level, as tuples
// <label, O, stored Z-basis of O>, sorted by discB and then discO.
function stored_polarizable_orders(Directory, bound)
  f := Open(Directory cat "quaternion-orders.txt", "r");
  _ := Gets(f); _ := Gets(f); _ := Gets(f);   // header, types, blank
  res := [* *];
  keys := [];
  line := Gets(f);
  while not IsEof(line) do
    fields := Split(line, "|");
    if #fields ge 7 then
      B := QuaternionAlgebra(Rationals(), StringToInteger(fields[2]), StringToInteger(fields[3]));
      nums := eval ReplaceString(ReplaceString(fields[6], "{", "["), "}", "]");
      dens := eval ReplaceString(ReplaceString(fields[7], "{", "["), "}", "]");
      bas := [&+[nums[k][c]*Basis(B)[c] : c in [1..4]]/dens[k] : k in [1..4]];
      O := QuaternionOrder(bas);
      if Discriminant(O) lt bound and IsSquarefree(Discriminant(O)) then
        assert LMFDBLabel(O) eq fields[1];
        Append(~res, <fields[1], O, bas>);
        Append(~keys, [Discriminant(B), Discriminant(O), #res]);
      end if;
    end if;
    line := Gets(f);
  end while;
  delete f;
  Sort(~keys, func<a, b | a[1] ne b[1] select a[1] - b[1] else a[2] - b[2]>);
  return [* res[k[3]] : k in keys *];
end function;

// Rows of every class of every degree of the order o = <label, O, basis>.
function polarized_rows(o, sep, verbose)
  _, O, bas := Explode(o);
  rows := [];
  for deg in Divisors(Discriminant(O)) do
    for c in PolarizedOrderClasses(O, deg) do
      row := LMFDBRowEntry(O, c`mu : OrderBasis := bas, Separator := sep);
      if verbose then printf "%o\n", row; end if;
      Append(~rows, row);
    end for;
  end for;
  return rows;
end function;

intrinsic EnumerateOmu(boundO::RngIntElt : verbose := true, write := false,
                       Directory := "./data/quaternion-orders/") -> Any
  {Loop over the maximal orders and Eichler orders of squarefree level of
  reduced discriminant below boundO, built from their stored bases in
  quaternion-orders.txt, and over every class of polarized orders (O, +-mu) of
  every degree, and output their rows of quaternion_orders_polarized. With
  write, overwrite quaternion-orders-polarized.m ('?'-separated, the file
  make-table.m loads) with all of them.}
  filename := Directory cat "quaternion-orders-polarized.m";
  if write then write_polarized_header(filename, "?"); end if;
  for o in stored_polarizable_orders(Directory, boundO) do
    rows := polarized_rows(o, "?", verbose);
    if write then
      for row in rows do fprintf filename, "%o\n", row; end for;
    end if;
  end for;
  return "";
end intrinsic;

intrinsic EnumerateOmuTxt(boundO::RngIntElt : verbose := true, write := false,
                          Directory := "./data/quaternion-orders/") -> Any
  {As EnumerateOmu, writing '|'-separated rows to
  quaternion-maximal-orders-polarized.txt (maximal orders) and
  quaternion-Eichler-orders-polarized.txt (Eichler orders). An existing file
  with the same header is resumed: its last order, the only one an
  interruption can leave incomplete, is dropped and recomputed, and the
  orders before it are skipped.}
  files := [Directory cat "quaternion-maximal-orders-polarized.txt",
            Directory cat "quaternion-Eichler-orders-polarized.txt"];
  done_orders := {};
  if write then
    for fname in files do
      try
        f := Open(fname, "r");
        have_file := true;
      catch e
        have_file := false;
      end try;
      if have_file then
        // error, not require: a failed require names the last intrinsic
        // called (Open), not EnumerateOmuTxt.
        bad_header := "EnumerateOmuTxt: existing " cat fname cat " has a different header; move it aside";
        line := Gets(f);
        if IsEof(line) or line ne polarized_header("|")[1] then error bad_header; end if;
        lines := [];
        line := Gets(f);
        while not IsEof(line) do Append(~lines, line); line := Gets(f); end while;
        delete f;
        if #lines lt 2 or lines[1] ne polarized_header("|")[2] or lines[2] ne "" then
          error bad_header;
        end if;
        // Rows are written order by order, so only the order of the last
        // complete row (and a last line cut short) can be incomplete.
        rows := [Split(l, "|") : l in lines[3..#lines]];
        keep := [i : i in [1..#rows] | #rows[i] eq #POLARIZED_COLUMNS];
        if #keep gt 0 then
          last := rows[keep[#keep]][2];
          keep := [i : i in keep | rows[i][2] ne last];
        end if;
        if #keep lt #rows then
          if verbose then printf "Dropping %o incomplete rows of %o\n", #rows - #keep, fname; end if;
          write_polarized_header(fname, "|");
          if #keep gt 0 then
            fprintf fname, "%o\n", Join([lines[2 + i] : i in keep], "\n");
          end if;
        end if;
        done_orders join:= {rows[i][2] : i in keep};
      else
        write_polarized_header(fname, "|");
      end if;
    end for;
  end if;
  for o in stored_polarizable_orders(Directory, boundO) do
    if o[1] in done_orders then
      if verbose then printf "Skipping %o (already computed)\n", o[1]; end if;
      continue;
    end if;
    rows := polarized_rows(o, "|", verbose);
    if write and #rows gt 0 then
      // One write per order.
      target := IsMaximal(o[2]) select files[1] else files[2];
      fprintf target, "%o\n", Join(rows, "\n");
    end if;
  end for;
  return "";
end intrinsic;
