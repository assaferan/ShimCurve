load "tests/test_helpers.m";

print "== regression_aut_mu_O ==";

// Aut(O, mu) must be {w in N_{B^x}(O)/Q^x : w mu w^-1 = +-mu}. With Q(mu) = Q(i)
// and disc(O) odd, 1+zeta_4 (norm 2) does not normalize O and must not be returned.

function AutTestNormalizes(O, x)
  B := QuaternionAlgebra(O);
  return forall{b : b in Basis(O) | (B!x)*(B!b)*(B!x)^-1 in O};
end function;

function AutTestLattice(O, f)
  // Z-basis of {x in O : f(x) = 0}
  bas := [QuaternionAlgebra(O)!b : b in Basis(O)];
  M := Matrix(Rationals(), [Eltseq(f(b)) : b in bas]);
  K := Kernel(ChangeRing(Denominator(M)*M, Integers()));
  return [&+[v[i]*bas[i] : i in [1..4]] : v in Basis(K)];
end function;

function AutTestBruteSize(O, mu)
  // Count primitive x in O, up to sign, with x mu = +-mu x, x normalizing O and
  // |nrd(x)| <= disc(O)^2 (primitive normalizers have |nrd(x)| dividing disc(O)).
  B := QuaternionAlgebra(O);
  M := Matrix(Rationals(), [Eltseq(B!b) : b in Basis(O)]);
  bound := Discriminant(O)^2;
  count := 0;
  for sgn in [1, -1] do
    gens := AutTestLattice(O, func<x | mu*x - sgn*x*mu>);
    G := Matrix(Integers(), [[sgn*Trace(a*Conjugate(b)) : b in gens] : a in gens]);
    for sv in ShortVectors(LatticeWithGram(G), 2*bound) do
      x := &+[sv[1][i]*gens[i] : i in [1..#gens]];
      c := [Integers()!a : a in Eltseq(Vector(Rationals(), Eltseq(x)) * M^-1)];
      if GCD(c) eq 1 and AutTestNormalizes(O, x) then count +:= 1; end if;
    end for;
  end for;
  return count;  // ShortVectors lists each vector up to sign already
end function;

// Rows of the polarized tables before the classes: <label of the class of
// mu (old row label in the comment), i^2, j^2, Z-basis of O, mu, #Aut(O,mu),
// group label>, in coordinates 1, i, j, k. mu is the old stored one; for
// 33.33.11.2 zeta_6 is not in O.
H := 1/2;
max6 := [[1,0,0,0], [H,H,H,H], [H,-H,H,-H], [H,-H,-H,H]];
max21 := [[1,0,0,0], [H,H,0,0], [0,0,H,H], [0,0,0,1]];
cases := [
  <"21.21.21.1", 21, -1, max21, [0,0,-21,0], 4, "C2^2">,
  <"69.69.69.1", 69, -1, max21, [0,0,69,0], 4, "C2^2">,
  <"33.33.11.2", 33, -1, max21, [0,0,66,-11], 4, "C2^2">,
  <"6.6.6.1", 3, -1, max6, [0,0,-6,0], 8, "D4">,
  <"6.6.2.1", 3, -1, max6, [0,2,6,2], 12, "D6">,
  <"15.15.5.1", 15, 2, [[1,0,0,0], [H,0,1/4,3/4], [H,0,1/4,-1/4], [0,H,1/4,1/4]],
     [0,0,-15/2,-5/2], 12, "D6">,
  <"6.6.1.1", 3, -1, max6, [0,0,-3,1], 4, "C2^2">,
  <"6.30.1.1", 3, -1, [[1,0,0,0], [H,H,H,7/2], [H,-H,H,-7/2], [H,-H,-H,3/2]],
     [0,7,-15,4], 4, "C2^2">,
  <"15.105.1.1", 15, 2, [[1,0,0,0], [H,0,1/4,19/4], [H,0,1/4,-9/4], [0,H,1/4,13/4]],
     [0,67/2,75/4,-97/4], 2, "C2"> ];

for cs in cases do
  name, a, b, gens, muc, size, lab := Explode(cs);
  B := QuaternionAlgebra<Rationals() | a, b>;
  O := QuaternionOrder([B!g : g in gens]);
  mu := B!muc;
  TestAssert(mu in O and IsScalar(mu^2), Sprintf("%o: mu is in O and mu^2 is rational", name));
  A, img := Aut(O, mu);
  TestAssert(forall{e : e in img | AutTestNormalizes(O, e`element)},
             Sprintf("%o: every element of Aut(O,mu) normalizes O", name));
  TestAssert(forall{e : e in img | e`element*mu*e`element^-1 in {mu, -mu}},
             Sprintf("%o: every element of Aut(O,mu) sends mu to +-mu", name));
  TestAssertEq(#Domain(A), AutTestBruteSize(O, mu),
               Sprintf("%o: #Aut(O,mu) equals the brute-force count", name));
  TestAssertEq(<#Domain(A), GroupName(Domain(A))>, <size, lab>,
               Sprintf("%o: Aut(O,mu) has the expected size and label", name));
end for;
