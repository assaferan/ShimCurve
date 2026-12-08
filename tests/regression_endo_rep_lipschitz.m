load "tests/test_helpers.m";

print "== regression_endo_rep_lipschitz ==";

load "tests/chimp_available.m";

if not chimp_ok then
  TestSkip(Sprintf("regression_endo_rep_lipschitz: needs CHIMP (README, \"Tests\"); missing %o", chimp_missing));
else
  Rx<x> := PolynomialRing(Rationals());

  // Lipschitz curves y^2 = x^5+8x^4+t*x^3+16x^2-4x from mod2-hom-tests.m: End
  // is the non-maximal order of discriminant 12 and Aut(O, mu) is D6, so the
  // named generators w_mu, w_chi do not give the action (issue #25). PQM6_1
  // has disc 6, and its polarization is not the default mu (as at t = 20, 21).
  curves := [ <"t = 20", HyperellipticCurve(x^5 + 8*x^4 + 20*x^3 + 16*x^2 - 4*x), "C2^2">,
              <"t = 21", HyperellipticCurve(x^5 + 8*x^4 + 21*x^3 + 16*x^2 - 4*x), "S3">,
              <"PQM6_1", SimplifiedModel(HyperellipticCurve([-x^5+4*x^4-10*x^3+8*x^2-2*x, Rx!0])), "C2^2"> ];
  for data in curves do
    name, X, gname := Explode(data);
    G, m, rho, O, act, mu := EndomorphismRepresentationPQM(X);
    TestAssert(GroupName(G) eq gname,
      Sprintf("EndomorphismRepresentationPQM: Gal(L/Q) is %o on %o", gname, name));
    TestAssert(MapIsHomomorphism(rho),
      Sprintf("EndomorphismRepresentationPQM: the action is a homomorphism on %o", name));
    OB := Basis(O);
    B := Algebra(O);
    Obm := Matrix(Rationals(), [ Eltseq(b) : b in OB ]);
    conj := func< w | Matrix([ Solution(Obm, Vector(Rationals(), Eltseq(w^-1*b*w))) : b in OB ]) >;
    // The images lie in Aut(O, mu) for the default mu, compared by their
    // conjugation action on O (B^x/Q^x elements of different maps).
    _, muH := HasPolarizedElementOfDegree(O, 1);
    _, imH := Aut(O, B!muH);
    autconj := [ conj(B!(e`element)) : e in imH ];
    TestAssert(mu eq B!muH and forall{ g : g in G | conj(B!(rho(g)`element)) in autconj },
      Sprintf("EndomorphismRepresentationPQM: the images lie in Aut(O, mu) for the default mu on %o", name));
    // rho(sigma) = w must act on O as sigma does: w^-1*b*w = sigma(b).
    TestAssert(forall{ g : g in G | conj(B!(rho(g)`element)) eq ChangeRing(act(g), Rationals()) },
      Sprintf("EndomorphismRepresentationPQM: each image acts on O as the computed Galois action on %o", name));
  end for;
end if;
