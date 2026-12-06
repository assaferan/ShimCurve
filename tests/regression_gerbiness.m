load "tests/test_helpers.m";

print "== regression_gerbiness ==";

// Brute force for the kernel of f: Aut_(+-mu)(O) -> Aut(X): the elements of
// Aut_(+-mu)(O) that are rational multiples of units of O.
function BruteAutGerbiness(O, mu)
  _, img := Aut(O, mu);
  return #[w : w in img | ok and (w`element)/c in O
             where ok, c := IsSquare(Abs(Norm(w`element)))];
end function;

// (D, degree, expected size); degree 1 on a maximal order is always 1.
cases := [[6,1,1], [6,2,3], [6,6,2], [10,1,1], [10,2,1], [10,5,1],
          [14,1,1], [14,14,2], [22,22,2], [35,1,1]];
for c in cases do
  D, del, expected := Explode(c);
  O := MaximalOrder(QuaternionAlgebra(D));
  tr, mu := HasPolarizedElementOfDegree(O, del);
  TestAssert(tr, Sprintf("Polarized element exists for (D,del)=(%o,%o)", D, del));
  g, u := AutGerbiness(O, mu);
  TestAssertEq(g, expected, Sprintf("AutGerbiness for (D,del)=(%o,%o)", D, del));
  TestAssert(u in O and Norm(u) eq 1 and u*mu eq mu*u,
             Sprintf("Generator is a unit commuting with mu (%o,%o)", D, del));
  TestAssertEq(g, BruteAutGerbiness(O, mu),
               Sprintf("AutGerbiness agrees with Aut images (%o,%o)", D, del));
  TestAssertEq(2*g, #SemidirectToNormalizerKernel(O, mu),
               Sprintf("K has twice the size of ker(f) (%o,%o)", D, del));
end for;

// Q(mu) = Q(sqrt-3) but zeta_6 is not in O, so the gerbiness is 1: old rows
// 33.11, 51.17, 69.23, 87.29 of the maximal polarized-order file (mu in the
// classes 33.33.11.2, 51.51.17.2, 69.69.23.2, 87.87.29.2), as <a, b, gens of
// O, mu> in the basis 1, i, j, k of (a,b). No Q(i) analogue exists: there mu/c
// normalizes O and has norm 1, so it lies in O.
cases := [<33, -1, [[1,0,0,0], [1/2,1/2,0,0], [0,0,1/2,1/2], [0,0,0,1]], [0,0,66,-11]>,
          <51, 5, [[1,0,0,0], [1/2,0,1/10,2/5], [0,0,0,1], [0,1/2,0,1/2]], [0,0,102/5,-17/5]>,
          <69, -1, [[1,0,0,0], [1/2,1/2,0,0], [0,0,1/2,1/2], [0,0,0,1]], [0,0,207/2,-23/2]>,
          <87, 2, [[1,0,0,0], [1/2,0,1/4,3/4], [1/2,0,1/4,-1/4], [0,1/2,1/4,1/4]], [0,0,-261/2,-29/2]>];
for c in cases do
  a, b, gens, muc := Explode(c);
  B := QuaternionAlgebra(Rationals(), a, b);
  O := QuaternionOrder([B!g : g in gens]);
  mu := B!muc;
  name := Sprintf("%o.%o", Discriminant(O), Integers()!Norm(mu) div Discriminant(O));
  sq, r := SquarefreeFactorization(Integers()!Norm(mu));
  TestAssert(IsMaximal(O) and mu in O and sq eq 3 and not (1 + mu/r)/2 in O,
             Sprintf("Q(mu) = Q(sqrt-3) and zeta_6 is not in O for %o", name));
  TestAssertEq(AutGerbiness(O, mu), 1, Sprintf("AutGerbiness for %o", name));
  TestAssertEq(BruteAutGerbiness(O, mu), 1, Sprintf("Brute force for %o", name));
end for;

// Degree 1 over Eichler orders of small level. HasPolarizedElementOfDegree is
// randomized there and can be slow for some seeds, so fix one.
SetSeed(1);
for DM in [[6,5], [6,7], [10,3], [15,2]] do
  B := QuaternionAlgebra(DM[1]);
  O := Order(MaximalOrder(B), DM[2]);
  tr, mu := HasPolarizedElementOfDegree(O, 1);
  if tr then
    TestAssertEq(AutGerbiness(O, mu), 1,
                 Sprintf("AutGerbiness is 1 in degree 1 for (D,M)=%o", DM));
  else
    TestSkip(Sprintf("No degree 1 polarized element found for (D,M)=%o", DM));
  end if;
end for;

// D = 6 records at levels 1, 2, 3 (levels 1 and 2 are computed at 3N):
// gerbiness = #ker(f), base_gerbiness = #K counting -1 at every level, and
// aut_gerbiness = #(image of K in Aut_(+-mu)(O)), which enters Gauss-Bonnet.
O := MaximalOrder(QuaternionAlgebra(6));
for c in [[1,1,2], [2,3,6], [6,2,4]] do
  del, gerb, base := Explode(c);
  _, mu := HasPolarizedElementOfDegree(O, del);
  TestAssertEq(#SemidirectToNormalizerKernel(O, mu), base, Sprintf("#K for 6.%o", del));
  for N in [1, 2, 3] do
    S := GenerateDataForGerbiestSurjectiveH(O, mu, N);
    TestAssert(#S gt 0, Sprintf("Records exist for 6.%o at level %o", del, N));
    TestAssertEq({s`gerbiness : s in S}, {gerb},
                 Sprintf("gerbiness for 6.%o at level %o", del, N));
    TestAssertEq({s`base_gerbiness : s in S}, {base},
                 Sprintf("base_gerbiness for 6.%o at level %o", del, N));
    TestAssertEq({s`aut_gerbiness : s in S}, {gerb},
                 Sprintf("aut_gerbiness for 6.%o at level %o", del, N));
  end for;
end for;

// The genera-table writer has base_genus, then base_gerbiness, right after
// bad_primes.
_, mu := HasPolarizedElementOfDegree(O, 2);
S := GenerateDataForGerbiestSurjectiveH(O, mu, 3);
fn := "tests/tmp_regression_gerbiness.txt";
f := Open(fn, "w");
WriteHeaderToFile(f);
WriteSubgroupsDataToFile(f, S, O);
delete f;
lines := [l : l in Split(Read(fn), "\n") | #l gt 0];
System("rm -f " cat fn);
cols := Split(lines[1], "?");
TestAssertEq(#cols, 70, "Genera-table header has 70 columns");
pos := Index(cols, "base_gerbiness");
TestAssertEq(pos, Index(cols, "bad_primes") + 2, "base_gerbiness follows bad_primes and base_genus");
TestAssertEq(Index(cols, "base_genus"), Index(cols, "bad_primes") + 1, "base_genus follows bad_primes");
TestAssertEq(Split(lines[2], "?")[pos], "integer", "base_gerbiness is an integer column");
rows := [Split(l, "?") : l in lines[3..#lines]];
TestAssertEq(#rows, #S, "One row per record");
TestAssertEq({#r : r in rows}, {70}, "Every row has 70 fields");
TestAssertEq({<r[pos], r[Index(cols, "gerbiness")], r[Index(cols, "aut_gerbiness")]> : r in rows},
             {<"6", "3", "3">}, "Rows for 6.6.2.1 at level 3 carry 6, 3, 3");

// Gerby_gen, field 10 of the 16 of a polarized-order row, is one flat primitive
// integral vector in the basis of B: a rational multiple of a unit of O
// commuting with mu, whose class in B^x/Q^x has order gerbiness.
O := MaximalOrder(QuaternionAlgebra(6));
B := QuaternionAlgebra(O);
for c in [[1,1], [2,3], [6,2]] do
  del, gerb := Explode(c);
  _, mu := HasPolarizedElementOfDegree(O, del);
  g := Split(LMFDBRowEntry(O, mu), "|")[10];
  TestAssert(Position(g, "{ {") eq 0, Sprintf("Gerby_gen %o is flat for 6.%o", g, del));
  v := eval ReplaceString(ReplaceString(g, "{", "["), "}", "]");
  TestAssertEq(GCD(v), 1, Sprintf("Gerby_gen is primitive for 6.%o", del));
  x := B!v;
  ok, r := IsSquare(Norm(x));
  TestAssert(ok and x/r in O and x*mu eq mu*x,
             Sprintf("Gerby_gen is a multiple of a unit commuting with mu (6.%o)", del));
  TestAssertEq(Min([k : k in [1..6] | IsScalar(x^k)]), gerb,
               Sprintf("Gerby_gen has order gerbiness in B^x/Q^x (6.%o)", del));
end for;
_, mu := HasPolarizedElementOfDegree(O, 1);
TestAssertEq(Split(LMFDBRowEntry(O, mu), "|")[10], "{ 1, 0, 0, 0 }", "Gerby_gen for 6.1");
