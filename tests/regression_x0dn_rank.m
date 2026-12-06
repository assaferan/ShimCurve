load "tests/test_helpers.m";

print "== regression_x0dn_rank ==";

// X0DNdata on N = 1, the rank and base_genus columns, against tests/cmfdata_fixture.txt:
// the LMFDB lines (make_cmfdata.py) of every level dividing a D <= 85, 30 or 165.
XRHere := GetCurrentDirectory();
XRFixture := XRHere cat "/tests/cmfdata_fixture.txt";

function XRError(f)
  try
    _ := f();
  catch e
    return &cat Split(e`Object, " \n\\");
  end try;
  return "";
end function;

// genus from FuchsianGroup against Ogg's formula for maximal orders; JL asserts
// sum mults * dims = genus.
function Ogg(D)
  P := PrimeDivisors(D);
  return 1 + &*[p - 1 : p in P]/12 - &*[1 - KroneckerSymbol(-4, p) : p in P]/4
           - &*[1 - KroneckerSymbol(-3, p) : p in P]/3;
end function;

// X0DNBaseGenus against OggData (tests/test_helpers.m) on every subgroup W
// of the Atkin-Lehner group, DN <= 400.
function XRALSubgroups(D, N)
  ps := PrimeDivisors(D*N);
  G := AbelianGroup([2 : p in ps]);
  return [Sort([&*[Integers() | ps[i] : i in [1..#ps] | Eltseq(G!v)[i] ne 0] : v in S`subgroup])
          : S in Subgroups(G)];
end function;
XRCmp := [];   // <D, N, W, X0DNBaseGenus, OggData's genus>
for D in [D : D in [6..400] | MoebiusMu(D) eq 1] do
  for N in [N : N in [1..400 div D] | GCD(D, N) eq 1 and IsSquarefree(N)] do
    g := SignatureX0DN(D, N)[1];
    for W in XRALSubgroups(D, N) do
      _, gO := OggData(D, N, W);
      Append(~XRCmp, <D, N, W, X0DNBaseGenus(D, N, g, W), gO>);
    end for;
  end for;
end for;
TestAssertEq([c : c in XRCmp | c[4] ne c[5]], [],
             Sprintf("X0DNBaseGenus equals OggData's genus on all %o pairs (X_0(D;N), W), DN <= 400", #XRCmp));
// Proper subgroups 1 < W < AL with N > 1 and h > 0, e.g. on 33.66 and 35.70.
XRProper := {<c[1], c[2]> : c in XRCmp | c[2] gt 1 and c[4] gt 0
             and 1 lt #c[3] and #c[3] lt 2^#PrimeDivisors(c[1]*c[2])};
TestAssert({<33, 2>, <35, 2>} subset XRProper,
           Sprintf("the comparison covers proper W with N > 1 and h > 0 (%o curves)", #XRProper));
// W must be a subgroup, listed in full; g must be the genus of X_0(D;N). Each
// case fails exactly one condition: not closed, no 1, a repeat, m <= 0, m not
// dividing DN, m not a Hall divisor (5 on X_0(6;25)), not closed on X_0(6;1).
for c in [<35, 2, 7, [1, 2, 5, 7]>, <35, 2, 7, [Integers() | ]>, <35, 2, 7, [1, 10, 10]>,
          <35, 2, 7, [1, -1]>, <35, 2, 7, [1, 4]>, <6, 25, 5, [1, 5]>, <6, 1, 0, [1, 2, 3]>] do
  err := XRError(func< | X0DNBaseGenus(c[1], c[2], c[3], c[4])>);
  TestAssert("isnotasubgroupoftheAtkin-Lehnergroup" in err,
             Sprintf("X0DNBaseGenus(%o, %o, %o, %o) is refused: not a subgroup", c[1], c[2], c[3], c[4]));
end for;
g57 := SignatureX0DN(57, 1)[1];
// With a wrong g too, a W that is not a subgroup is refused as such.
for c in [<[1, 3, 19], "isnotasubgroupoftheAtkin-Lehnergroup">, <[1, 3, 19, 57], "isnotthegenus">] do
  err := XRError(func< | X0DNBaseGenus(57, 1, g57 + 1, c[1])>);
  TestAssert(c[2] in err, Sprintf("X0DNBaseGenus(57, 1, g + 1, %o) is refused: %o", c[1], c[2]));
end for;
// D must be a quaternion discriminant D > 1 and N >= 1 coprime to it: D = 1
// gave 1 for X_0(6)/w_2 (genus 0).
// D = 1 passes SignatureX0DN's g; SignatureX0DN(30, 1) errors, so g = 0.
for c in [<1, 6, SignatureX0DN(1, 6)[1], [1, 2]>, <30, 1, 0, [1, 2]>,
          <6, 0, 0, [1, 2]>, <6, 3, 0, [1, 2]>] do
  err := XRError(func< | X0DNBaseGenus(c[1], c[2], c[3], c[4])>);
  TestAssert("isnotaquaterniondiscriminant" in err,
             Sprintf("X0DNBaseGenus(%o, %o, %o, %o) is refused: not a discriminant and level", c[1], c[2], c[3], c[4]));
end for;
TestAssertEq(X0DNBaseGenus(57, 1, g57, [1, 3, 19, 57]), 0, "X0DNBaseGenus(57, 1, g, AL group) is 0");

// Every step after mktemp is in the try: on an error, change back to XRHere,
// remove XRTmp and re-raise, so a failing assertion leaves no temp directory.
XRTmp := Pipe("mktemp -d", "");
XRTmp := XRTmp[1..#XRTmp - 1] cat "/";   // drop mktemp's newline
try
  // rank is sum mult * analytic_rank * dim. 85.2.a.b and 165.2.a.a have dim 2
  // and analytic rank 1; a per-form rank gave 1 for both (the old tables).
  X := CMFLoad(85, 1 : cmfdatafile := XRFixture, levelbound := 85);
  forms, mults, dims, _, rank := JLDecomposition(85, 1, X : g := 5);
  TestAssertEq(<forms, mults, dims, rank>,
               <["85.2.a.a", "85.2.a.b", "85.2.a.c"], [1, 1, 1], [1, 2, 2], 2>,
               "JL decomposition of X_0(85, 1): rank 2 from 85.2.a.b");
  X := CMFLoad(15, 11 : cmfdatafile := XRFixture, levelbound := 165);
  forms, mults, dims, _, rank := JLDecomposition(15, 11, X : g := 9);
  TestAssertEq(<forms, mults, dims, rank>,
               <["15.2.a.a", "165.2.a.a", "165.2.a.b", "165.2.a.c"], [2, 1, 1, 1], [1, 2, 2, 3], 2>,
               "JL decomposition of X_0(15, 11): rank 2 from 165.2.a.a");

  // A cmfdata.txt with the per-form rank is refused.
  perform := XRTmp cat "perform.txt";
  // Written by sed: Magma's Write wraps long lines.
  System(Sprintf("sed 's/^85.2.a.b:85:1:2:2:/85.2.a.b:85:1:2:1:/' %o > %o", XRFixture, perform));
  TestAssert("85.2.a.b:85:1:2:1:" in Read(perform), "per-form copy of the fixture written");
  err := XRError(func< | CMFLoad(85, 1 : cmfdatafile := perform, levelbound := 85)>);
  TestAssert("notamultipleofdim" in err, "CMFLoad refuses a rank that is not a multiple of dim");
  // Also at a level whose own records are fine: the check reads every record.
  TestAssertEq({<r`label, r`dim> : r in CMFLoad(15, 1 : cmfdatafile := XRFixture, levelbound := 15)},
               {<"15.2.a.a", 1>}, "level 15 of the fixture is one form of dim 1");
  err := XRError(func< | CMFLoad(15, 1 : cmfdatafile := perform, levelbound := 15)>);
  TestAssert("notamultipleofdim" in err, "CMFLoad(15, 1) refuses the per-form file too");

  // X0DNdata(85, 1) writes the N = 1 rows, one per degree 1 class of a
  // maximal order, in the temporary directory holding the fixture as
  // cmfdata.txt.
  for sub in ["data/genera-tables", "data/quaternion-orders", "code/jacobian_decomp"] do
    System("mkdir -p " cat XRTmp cat sub);
  end for;
  System(Sprintf("cp data/quaternion-orders/*.txt %odata/quaternion-orders/", XRTmp));
  System(Sprintf("cp %o %ocode/jacobian_decomp/cmfdata.txt", XRFixture, XRTmp));
  pol := Split(Read("data/quaternion-orders/quaternion-maximal-orders-polarized.txt"), "\n");
  pol := [Split(l, "|") : l in pol[3..#pol]];   // after the header and types lines
  expected := {r[1] : r in pol | r[4] eq "1" and StringToInteger(r[2]) le 85};
  // base_genus of a degree 1 class in the genera tables, read before leaving
  // XRHere: mu_label -> the base_genus of its genera-D<order>-deg1-k<k>-N1.m.
  genera := AssociativeArray();
  for fn in Split(Pipe("ls data/genera-tables", ""), "\n") do
    if #fn lt 7 or fn[1..7] ne "genera-" or "-deg1-k" notin fn or "-N1.m" notin fn then continue; end if;
    G := [Split(l, "?") : l in Split(Read("data/genera-tables/" cat fn), "\n")];
    for r in G[3..#G] do
      genera[r[Index(G[1], "mu_label")]] := r[Index(G[1], "base_genus")];
    end for;
  end for;
  TestAssertEq(genera["6.6.1.1"], "0", "genera-D6-deg1-k1-N1.m has base_genus 0");
  ChangeDirectory(XRTmp);
  err := XRError(func< | X0DNdata(85, 0 : verbose := false)>);
  TestAssert("NBoundmustbeatleast1" in err, "X0DNdata(85, 0) is refused");

  _ := X0DNdata(85, 1 : verbose := false);
  L := Split(Read("data/genera-tables/SignatureTableX0DN_85_1.txt"), "\n");
  hdr := Split(L[1], "|");
  TestAssertEq(Index(hdr, "base_genus"), Index(hdr, "bad_primes") + 1, "X0DN: base_genus follows bad_primes");
  TestAssertEq(Index(hdr, "base_gerbiness"), Index(hdr, "base_genus") + 1, "X0DN: base_gerbiness follows base_genus");
  TestAssertEq(Split(L[2], "|")[Index(hdr, "base_genus")], "integer", "X0DN: base_genus is an integer column");
  col := func<r, name | r[Index(hdr, name)]>;
  rows := [Split(l, "|") : l in L[3..#L]];
  TestAssert(#rows eq #expected and {col(r, "mu_label") : r in rows} eq expected,
             Sprintf("X0DNdata(85, 1) writes one row per degree 1 class of D <= 85 (%o)", #expected));
  TestAssert(forall{r : r in rows | col(r, "level") eq "1" and col(r, "level_radical") eq "1"
                     and StringToInteger(col(r, "genus")) eq Ogg(StringToInteger(col(r, "discB")))},
             "N = 1 rows: level 1, level_radical 1, genus equal to Ogg's formula");
  TestAssertEq({col(r, "rank") : r in rows | col(r, "discB") eq "85"}, {"2"},
               "rank column of 85.85.1.k is 2");
  TestAssertEq({<col(r, "gerbiness"), col(r, "aut_gerbiness"), col(r, "base_gerbiness")> : r in rows},
               {<"1", "1", "2">}, "N = 1 rows have gerbiness 1 and base_gerbiness 2");
  TestAssert(forall{r : r in rows | StringToInteger(col(r, "base_genus")) le StringToInteger(col(r, "genus"))},
             "N = 1 rows: base_genus <= genus");
  both := [r : r in rows | IsDefined(genera, col(r, "mu_label"))];
  TestAssert(#both ge 10 and forall{r : r in both | col(r, "base_genus") eq genera[col(r, "mu_label")]},
             Sprintf("N = 1 rows: base_genus equals the genera tables' (%o classes)", #both));
  // 57.57.1.1 and 65.65.1.1 have base_genus 1, the other classes of 65 have 0.
  TestAssertEq([col(r, "base_genus") : r in rows | col(r, "order_label") in {"57", "65"}],
               ["1", "1", "0", "0"], "base_genus of 57.57.1.1 and 65.65.1.k");

  // N = 1 is in every table: 6, 10, 14, 15 and 6.30, 10.30, 15.30, the N = 1 rows
  // as in X0DNdata(85, 1).
  _ := X0DNdata(15, 5 : verbose := false, DNBound := 30);
  M := Split(Read("data/genera-tables/SignatureTableX0DN_15_5.txt"), "\n");
  TestAssertEq(M[1], L[1], "X0DNdata(15, 5) has the header of X0DNdata(85, 1)");
  TestAssertEq({col(Split(l, "|"), "order_label") : l in M[3..#M]}, {"6", "10", "14", "15", "6.30", "10.30", "15.30"},
               "X0DNdata(15, 5 : DNBound := 30) writes N = 1..5");
  TestAssertEq([l : l in M[3..#M] | col(Split(l, "|"), "level") eq "1"],
               [l : l in L[3..#L] | StringToInteger(col(Split(l, "|"), "discB")) le 15],
               "the N = 1 rows of X0DNdata(15, 5) are those of X0DNdata(85, 1)");
  e30 := [Split(l, "|") : l in M[3..#M] | col(Split(l, "|"), "level") ne "1"];
  TestAssert(#e30 gt 0 and forall{r : r in e30 | IsDefined(genera, col(r, "mu_label"))
                 and col(r, "base_genus") eq genera[col(r, "mu_label")]
                 and StringToInteger(col(r, "base_genus")) le StringToInteger(col(r, "genus"))},
             "N > 1 rows of X0DNdata(15, 5): base_genus equals the genera tables'");
catch e
  ChangeDirectory(XRHere);
  System("rm -rf " cat XRTmp);
  error e;
end try;
ChangeDirectory(XRHere);
System("rm -rf " cat XRTmp);
