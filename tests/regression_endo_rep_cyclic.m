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

  // PQM6_1: Gal(L/Q) is C2^2, the non-cyclic path.
  X := SimplifiedModel(HyperellipticCurve([-x^5+4*x^4-10*x^3+8*x^2-2*x, 0]));
  G, m, rho := EndomorphismRepresentationPQM(X);
  TestAssert(#G eq 4 and not IsCyclic(G), "EndomorphismRepresentationPQM: Gal(L/Q) is C2^2 on PQM6_1");
end if;
