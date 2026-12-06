load "tests/test_helpers.m";

// mu^2 is scalar, so mu O mu^-1 in O means mu normalizes O.
function PolNormalizes(O, mu)
  return forall{y : y in Basis(O) | mu*y*mu^-1 in O};
end function;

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
  TestAssert(PolNormalizes(O, mu), Sprintf("mu normalizes O for %o", c));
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

// Eichler order 6.30 (D = 6, N = 5) from its row in quaternion-orders.txt.
// For squarefree level, mu normalizes O iff mu = deg*nu with nu in O pure:
// there is none in degree 10 (mu = [0,2,-30,14] was returned before, which
// does not normalize O) nor in degree 2, and there is one in degree 5.
B := QuaternionAlgebra(Rationals(), 3, -1);
O := QuaternionOrder([&+[r[1][k]*Basis(B)[k] : k in [1..4]]/r[2] : r in
       [<[1,0,0,0],1>, <[3,-1,-1,3],2>, <[2,-2,-1,1],1>, <[5,-5,-5,5],2>]]);
TestAssert(Discriminant(O) eq 30 and IsEichler(O), "6.30 is Eichler of level 5");
TestAssert(not HasPolarizedElementOfDegree(O, 10), "No polarized element of degree 10 for 6.30");
TestAssert(not HasPolarizedElementOfDegree(O, 2), "No polarized element of degree 2 for 6.30");
tr, mu := HasPolarizedElementOfDegree(O, 5);
TestAssert(tr, "Polarized element of degree 5 exists for 6.30");
if tr then
  TestAssert(mu^2 + 5*30 eq 0 and PolNormalizes(O, mu) and mu/5 in O,
             "mu^2 = -150, mu normalizes 6.30 and mu/5 in O");
end if;

// Eichler order 6.150 (D = 6, N = 25) from its row in quaternion-orders.txt.
// The level is not squarefree. Degree 2 has a normalizing mu, which was
// missed when only the least-majorant element of each norm was tested;
// degree 5 has none, as v_5(5*150) = 3 is odd and 25 || N.
O := QuaternionOrder([&+[r[1][k]*Basis(B)[k] : k in [1..4]]/r[2] : r in
       [<[1,0,0,0],1>, <[3,-1,-1,3],2>, <[11,-11,-9,9],2>, <[25,-25,-25,25],2>]]);
TestAssert(Discriminant(O) eq 150 and IsEichler(O), "6.150 is Eichler of level 25");
tr, mu := HasPolarizedElementOfDegree(O, 2);
TestAssert(tr, "Polarized element of degree 2 exists for 6.150");
if tr then
  TestAssertEq(Eltseq(mu), [0, 2, -42, 22], "mu for 6.150 in degree 2");
  TestAssert(mu in O and mu^2 + 300 eq 0 and PolNormalizes(O, mu),
             "mu in O, mu^2 = -300 and mu normalizes 6.150");
end if;
TestAssert(not HasPolarizedElementOfDegree(O, 5), "No polarized element of degree 5 for 6.150");

// Non-squarefree level in degree 1: these were reported false although a
// normalizing mu exists ([0,-2,-20/3,-1/3] and [0,-1,-21/2,1/2] resp.).
SetSeed(1);
for c in [[10, 9, 90], [21, 4, 84]] do
  O := Order(MaximalOrder(QuaternionAlgebra(c[1])), c[2]);
  tr, mu := HasPolarizedElementOfDegree(O, 1);
  TestAssert(tr, Sprintf("Polarized element of degree 1 exists for D = %o, N = %o", c[1], c[2]));
  if tr then
    TestAssert(mu in O and mu^2 + c[3] eq 0 and PolNormalizes(O, mu),
               Sprintf("mu in O, mu^2 = -%o and mu normalizes O for D = %o, N = %o", c[3], c[1], c[2]));
  end if;
end for;

// Non-squarefree level with p | d: p = 3, e = 3 (D = 10, N = 27, d = 6) and
// p = 2, e = 3 (D = 15, N = 8, d = 2), where mu = p^((e+1)/2) nu, nu in O_p^*.
SetSeed(1);
for c in [[10, 27, 6], [15, 8, 2]] do
  D, N, del := Explode(c);
  O := Order(MaximalOrder(QuaternionAlgebra(D)), N);
  tr, mu := HasPolarizedElementOfDegree(O, del);
  TestAssert(tr, Sprintf("Polarized element exists for %o", c));
  if tr then
    TestAssert(mu in O and Trace(mu) eq 0 and mu^2 + del*D*N eq 0 and PolNormalizes(O, mu),
               Sprintf("mu in O pure, mu^2 = -del*D*N and mu normalizes O for %o", c));
  end if;
end for;
