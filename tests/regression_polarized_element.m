load "tests/test_helpers.m";

print "== regression_polarized_element ==";

// (D, M, degree): maximal orders in every degree, and Eichler orders.
cases := [[6,1,1], [6,1,2], [6,1,6], [10,1,5], [15,1,1], [15,1,5],
          [35,1,1], [69,1,23], [129,1,129], [6,5,1], [10,7,1], [15,2,1],
          [15,7,1], [6,25,1]];
for c in cases do
  D, M, del := Explode(c);
  B := QuaternionAlgebra(D);
  O := M eq 1 select MaximalOrder(B) else Order(MaximalOrder(B), M);
  tr, mu := HasPolarizedElementOfDegree(O, del);
  TestAssert(tr, Sprintf("Polarized element exists for %o", c));
  TestAssert(mu in O and mu^2 + del*Discriminant(O) eq 0,
             Sprintf("mu in O and mu^2 = -del*disc(O) for %o", c));
  // S = O meet Q(mu) is as large as possible: (1+nu)/2 in O whenever
  // nu = mu/f is integral with nu^2 = -m, m = 3 mod 4.
  n := del*Discriminant(O);
  for f in [f : f in Divisors(n) | n mod f^2 eq 0 and (n div f^2) mod 4 eq 3] do
    if mu/f in O then
      TestAssert((1 + mu/f)/2 in O, Sprintf("S is maximal at 2 for %o", c));
    end if;
  end for;
  // Depends only on the lattice O in this B, not on its basis: rebuild O
  // from a random unimodular change of basis (QuaternionOrder(Integers(), .)
  // keeps it).
  SetSeed(12345);
  U := RandomSLnZ(4, 6, 4);
  O2 := QuaternionOrder(Integers(), [&+[U[i][j]*Basis(O)[j] : j in [1..4]] : i in [1..4]]);
  TestAssert(O2 eq O and Basis(O2) ne Basis(O), Sprintf("Basis of O changed for %o", c));
  _, mu2 := HasPolarizedElementOfDegree(O2, del);
  TestAssertEq(mu2, mu, Sprintf("Same mu from another basis of O for %o", c));
end for;

O := MaximalOrder(QuaternionAlgebra(6));
TestAssert(not HasPolarizedElementOfDegree(O, 3), "No element of degree 3 for D = 6");
