load "tests/test_helpers.m";

print "== regression_endo_rep_cyclic ==";

load "tests/chimp_available.m";

if not chimp_ok then
  TestSkip(Sprintf("regression_endo_rep_cyclic: needs CHIMP (README, \"Tests\"); missing %o", chimp_missing));
else
  Rx<x> := PolynomialRing(Rationals());

  // PQM6_2 from mod2-hom-tests.m: Gal(L/Q) is C2, the only cyclic case over Q.
  X := SimplifiedModel(HyperellipticCurve([x^5-3*x^4-2*x-1, x^3+x^2+x+1]));
  G, m, rho := EndomorphismRepresentationPQM(X);
  TestAssert(#G eq 2, "EndomorphismRepresentationPQM: Gal(L/Q) is C2 on PQM6_2");
  TestAssert(MapIsHomomorphism(rho), "EndomorphismRepresentationPQM: C2 action is a homomorphism");
  // G.1 acts by conjugation by w with End_Q(A) (x) Q = Q(w), so w^2 lies in the
  // squarefree class of disc(End_Q(A) (x) Q), here computed directly by CHIMP.
  _, EQ := HeuristicEndomorphismAlgebra(ChangeRing(X, RationalsExtra(500)));
  tr, E := IsNumberField(EQ);
  is_sc, w2 := IsScalar(rho(G.1)`element^2);
  TestAssert(tr and is_sc and SquarefreeFactorization(w2) eq SquarefreeFactorization(Discriminant(E)),
    "EndomorphismRepresentationPQM: G.1 acts by w with Q(w) = End_Q(A) (x) Q on PQM6_2");

  // PQM6_1: Gal(L/Q) is C2^2, the non-cyclic path.
  X := SimplifiedModel(HyperellipticCurve([-x^5+4*x^4-10*x^3+8*x^2-2*x, 0]));
  G, m, rho := EndomorphismRepresentationPQM(X);
  TestAssert(#G eq 4 and not IsCyclic(G), "EndomorphismRepresentationPQM: Gal(L/Q) is C2^2 on PQM6_1");
end if;
