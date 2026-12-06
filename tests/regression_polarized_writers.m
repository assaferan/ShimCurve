load "tests/test_helpers.m";

print "== regression_polarized_writers ==";

// The polarized writers: resume after an interruption, and refuse what they
// cannot label. Every file is written under a fresh temporary directory.
PWHere := GetCurrentDirectory();
PWTmp := Pipe("mktemp -d", "");
PWTmp := PWTmp[1..#PWTmp - 1] cat "/";   // drop mktemp's newline

// The error raised by f(), or "" if there is none, without spaces, newlines
// and backslashes: Magma wraps a long message mid-phrase.
function PWError(f)
  try
    _ := f();
  catch e
    return &cat Split(e`Object, " \n\\");
  end try;
  return "";
end function;

// EnumerateOmuTxt in dir (holding a copy of quaternion-orders.txt) up to a
// small bound; returns the contents of the two files it writes.
PWFiles := ["quaternion-maximal-orders-polarized.txt", "quaternion-Eichler-orders-polarized.txt"];
function PWEnumerate(dir)
  _ := EnumerateOmuTxt(40 : write := true, verbose := false, Directory := dir);
  return [Read(dir cat f) : f in PWFiles];
end function;

for sub in ["fresh/", "resumed/", "badheader/", "x0dn/data/genera-tables/"] do
  System("mkdir -p " cat PWTmp cat sub);
end for;
for sub in ["fresh/", "resumed/", "badheader/"] do
  System(Sprintf("cp data/quaternion-orders/quaternion-orders.txt %o%o", PWTmp, sub));
end for;

// Resume: cut the last line of the maximal file short, and drop the last
// row of the Eichler file (a half-written last order). The resumed run
// rebuilds both, byte for byte.
fresh := PWEnumerate(PWTmp cat "fresh/");
lines := [Split(c, "\n") : c in fresh];
TestAssert(#lines[1] gt 4 and #lines[2] gt 4
           and Split(lines[2][#lines[2]], "|")[2] eq Split(lines[2][#lines[2] - 1], "|")[2],
           "EnumerateOmuTxt(40): rows in both files, the last Eichler order has two");
cut1 := Substring(fresh[1], 1, #fresh[1] - 7);
cut2 := Substring(fresh[2], 1, #fresh[2] - #lines[2][#lines[2]] - 1);
for i in [1, 2] do
  f := Open(PWTmp cat "resumed/" cat PWFiles[i], "w");
  Put(f, [cut1, cut2][i]);
  delete f;
end for;
TestAssert(Read(PWTmp cat "resumed/" cat PWFiles[1]) eq cut1, "The cut maximal file is as written");
resumed := PWEnumerate(PWTmp cat "resumed/");
TestAssert(resumed eq fresh, "EnumerateOmuTxt resumes a cut last line and a half-written last order to the fresh files");

// A file with another header is refused with a clear error, before any write.
f := Open(PWTmp cat "badheader/" cat PWFiles[2], "w");
Puts(f, "label|order_label");
delete f;
err := PWError(func< | EnumerateOmuTxt(40 : write := true, verbose := false,
                                       Directory := PWTmp cat "badheader/")>);
TestAssert("EnumerateOmuTxt:existing" in err and "differentheader" in err
           and Read(PWTmp cat "badheader/" cat PWFiles[2]) eq "label|order_label\n",
           "EnumerateOmuTxt refuses a file with another header, naming itself");

// OrderBasis must be a Z-basis of O: a basis of a conjugate order (same
// covolume) and a basis of index 2 are refused; a unimodular change is not.
B := QuaternionAlgebra(Rationals(), 3, -1);
bas := [&+[r[1][k]*Basis(B)[k] : k in [1..4]]/r[2] : r in
        [<[1,0,0,0],1>, <[3,-1,-1,3],2>, <[2,-2,-1,1],1>, <[5,-5,-5,5],2>]];
O := QuaternionOrder(bas);
mu := PolarizedOrderClasses(O, 1)[1]`mu;
x := 1 + B.1;
conj := [x*b*x^-1 : b in bas];
TestAssert(QuaternionOrder(conj) ne O, "6.30: the conjugate order differs from O");
for c in [<conj, "a conjugate order">, <[2*bas[1]] cat bas[2..4], "an index 2 sublattice">] do
  err := PWError(func< | LMFDBRowEntry(O, mu : OrderBasis := c[1])>);
  TestAssert("Z-basis" in err, Sprintf("LMFDBRowEntry refuses the basis of %o", c[2]));
end for;
U := [bas[1], bas[2] + 3*bas[1], bas[3] - bas[4], bas[4]];
row := Split(LMFDBRowEntry(O, mu : OrderBasis := U), "|");
muU := eval ReplaceString(ReplaceString(row[3], "{", "["), "}", "]");
TestAssert(row[1] eq "6.30.1.1" and &+[muU[k]*U[k] : k in [1..4]] eq mu,
           "LMFDBRowEntry accepts a unimodular change of basis, writing mu in it");

// X0DNdata reads ./data: run it in a temporary directory. With no D <= 5 it
// writes only the header, which needs no cmfdata.txt.
ChangeDirectory(PWTmp cat "x0dn/");
x0 := "data/genera-tables/SignatureTableX0DN_5_5.txt";
_ := X0DNdata(5, 5 : verbose := false);
header := Read(x0);
cols := #Split(Split(header, "\n")[1], "|");
// A row of the old format (mu_label 6.5.1) is refused.
oldrow := Join(["6.5.1.1.2.0.a.1"] cat ["x" : i in [2..cols]], "|");
oldrow := Join([i eq 41 select "6.5.1" else s : i -> s in Split(oldrow, "|")], "|");
TestAssertEq(Split(Split(header, "\n")[1], "|")[41], "mu_label", "X0DN: mu_label is column 41");
f := Open(x0, "a"); Puts(f, oldrow); delete f;
err := PWError(func< | X0DNdata(5, 5 : verbose := false)>);
TestAssert("oldformat" in err and "(6.5.1)" in err, "X0DNdata refuses to resume old-format mu_labels");
// A last row cut short (no newline) after its mu_label is dropped, not
// taken as done.
newrow := Join([i eq 41 select "6.30.1.1" else s : i -> s in Split(oldrow, "|")], "|");
f := Open(x0, "w"); Put(f, header cat Substring(newrow, 1, #newrow - 20)); delete f;
_ := X0DNdata(5, 5 : verbose := false);
TestAssert(Read(x0) eq header, "X0DNdata drops a last row cut short");
ChangeDirectory(PWHere);

// Out of scope for mu_label: non-squarefree level (6.150) and definite B.
O := QuaternionOrder([&+[r[1][k]*Basis(B)[k] : k in [1..4]]/r[2] : r in
       [<[1,0,0,0],1>, <[3,-1,-1,3],2>, <[11,-11,-9,9],2>, <[25,-25,-25,25],2>]]);
err := PWError(func< | GenerateDataForGerbiestSurjectiveH(O, B.1, 1)>);
TestAssert("squarefreelevel" in err, "GenerateDataForGerbiestSurjectiveH refuses 6.150");
Bd := QuaternionAlgebra(Rationals(), -1, -3);
err := PWError(func< | GenerateDataForGerbiestSurjectiveH(MaximalOrder(Bd), Bd.1, 1)>);
TestAssert("indefinitedivisionalgebra" in err, "GenerateDataForGerbiestSurjectiveH refuses a definite algebra");

System("rm -rf " cat PWTmp);
