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
