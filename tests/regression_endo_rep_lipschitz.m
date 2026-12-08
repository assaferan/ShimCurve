load "tests/test_helpers.m";

print "== regression_endo_rep_lipschitz ==";

load "tests/chimp_available.m";

if not chimp_ok then
  TestSkip(Sprintf("regression_endo_rep_lipschitz: needs CHIMP (README, \"Tests\"); missing %o", chimp_missing));
else
  Rx<x> := PolynomialRing(Rationals());

  // Lipschitz curves from mod2-hom-tests.m: End is the non-maximal order of
  // discriminant 12 and Aut(O, mu) is D6, so the named generators w_mu, w_chi
  // do not give the action (issue #25). Gal(L/Q) is C2^2 at t = 20, S3 at 21.
  for data in [ <20, "C2^2">, <21, "S3"> ] do
    t, gname := Explode(data);
    X := HyperellipticCurve(x^5 + 8*x^4 + t*x^3 + 16*x^2 - 4*x);
    G, m, rho, O, act := EndomorphismRepresentationPQM(X);
    TestAssert(GroupName(G) eq gname,
      Sprintf("EndomorphismRepresentationPQM: Gal(L/Q) is %o at t = %o", gname, t));
    TestAssert(MapIsHomomorphism(rho),
      Sprintf("EndomorphismRepresentationPQM: the action is a homomorphism at t = %o", t));
    // rho(sigma) = w must act on O as sigma does: w^-1*b*w = sigma(b).
    OB := Basis(O);
    Obm := Matrix(Rationals(), [ Eltseq(b) : b in OB ]);
    conj := func< w | Matrix([ Solution(Obm, Vector(Rationals(), Eltseq(w^-1*b*w))) : b in OB ]) >;
    TestAssert(forall{ g : g in G | conj(rho(g)`element) eq ChangeRing(act(g), Rationals()) },
      Sprintf("EndomorphismRepresentationPQM: each image acts on O as the computed Galois action at t = %o", t));
  end for;
end if;
