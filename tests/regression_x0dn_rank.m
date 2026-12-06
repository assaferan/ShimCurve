load "tests/test_helpers.m";

print "== regression_x0dn_rank ==";

// X0DNdata on N = 1 and the rank column, against tests/cmfdata_fixture.txt:
// the LMFDB lines (make_cmfdata.py) of every level dividing a D <= 85, 30 or 165.
XRHere := GetCurrentDirectory();
XRFixture := XRHere cat "/tests/cmfdata_fixture.txt";
XRTmp := Pipe("mktemp -d", "");
XRTmp := XRTmp[1..#XRTmp - 1] cat "/";   // drop mktemp's newline

function XRError(f)
  try
    _ := f();
  catch e
    return &cat Split(e`Object, " \n\\");
  end try;
  return "";
end function;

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

// X0DNdata(85, 1) writes the N = 1 rows, one per degree 1 class of a maximal
// order, in a temporary directory holding the fixture as cmfdata.txt.
for sub in ["data/genera-tables", "data/quaternion-orders", "code/jacobian_decomp"] do
  System("mkdir -p " cat XRTmp cat sub);
end for;
System(Sprintf("cp data/quaternion-orders/*.txt %odata/quaternion-orders/", XRTmp));
System(Sprintf("cp %o %ocode/jacobian_decomp/cmfdata.txt", XRFixture, XRTmp));
pol := Split(Read("data/quaternion-orders/quaternion-maximal-orders-polarized.txt"), "\n");
pol := [Split(l, "|") : l in pol[3..#pol]];   // after the header and types lines
expected := {r[1] : r in pol | r[4] eq "1" and StringToInteger(r[2]) le 85};
ChangeDirectory(XRTmp);
_ := X0DNdata(85, 1 : verbose := false);
L := Split(Read("data/genera-tables/SignatureTableX0DN_85_1.txt"), "\n");
hdr := Split(L[1], "|");
col := func<r, name | r[Index(hdr, name)]>;
rows := [Split(l, "|") : l in L[3..#L]];
TestAssert(#rows eq #expected and {col(r, "mu_label") : r in rows} eq expected,
           Sprintf("X0DNdata(85, 1) writes one row per degree 1 class of D <= 85 (%o)", #expected));
// genus from FuchsianGroup against Ogg's formula for maximal orders; JL asserts
// sum mults * dims = genus.
function Ogg(D)
  P := PrimeDivisors(D);
  return 1 + &*[p - 1 : p in P]/12 - &*[1 - KroneckerSymbol(-4, p) : p in P]/4
           - &*[1 - KroneckerSymbol(-3, p) : p in P]/3;
end function;
TestAssert(forall{r : r in rows | col(r, "level") eq "1" and col(r, "level_radical") eq "1"
                   and StringToInteger(col(r, "genus")) eq Ogg(StringToInteger(col(r, "discB")))},
           "N = 1 rows: level 1, level_radical 1, genus equal to Ogg's formula");
TestAssertEq({col(r, "rank") : r in rows | col(r, "discB") eq "85"}, {"2"},
             "rank column of 85.85.1.k is 2");
TestAssertEq({<col(r, "gerbiness"), col(r, "aut_gerbiness"), col(r, "base_gerbiness")> : r in rows},
             {<"1", "1", "2">}, "N = 1 rows have gerbiness 1 and base_gerbiness 2");

// With NBound > 1 the maximal orders are left out: 6.30, 10.30, 15.30 only.
_ := X0DNdata(15, 5 : verbose := false, DNBound := 30);
L := Split(Read("data/genera-tables/SignatureTableX0DN_15_5.txt"), "\n");
TestAssertEq({col(Split(l, "|"), "order_label") : l in L[3..#L]}, {"6.30", "10.30", "15.30"},
             "X0DNdata(15, 5 : DNBound := 30) writes N = 2..5 only");
ChangeDirectory(XRHere);

System("rm -rf " cat XRTmp);
