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
    // Guards the transport by n: matching in Aut(O, mu_X) of the curve's own
    // polarization, untransported, passes every other check here. Compared
    // by conjugation on O, as Aut(O, mu) of different calls differ as maps.
    _, muH := HasPolarizedElementOfDegree(O, 1);
    _, imH := Aut(O, B!muH);
    autconj := [ conj(B!(e`element)) : e in imH ];
    TestAssert(mu eq B!muH and forall{ g : g in G | conj(B!(rho(g)`element)) in autconj },
      Sprintf("EndomorphismRepresentationPQM: the images lie in Aut(O, mu) for the default mu, not of the curve's own polarization, on %o", name));
    // mu given as O!mu gives the same result. The second call builds its own
    // B and Gal(L/Q), so compare coordinates and match sigma by its action on L.
    GO, mO, rhoO, _, _, muO := EndomorphismRepresentationPQM(X : mu := O!mu);
    onL := func< mm, h | Eltseq(mm(h)((mm(h)`L).1)) >;
    TestAssert(Eltseq(muO) eq Eltseq(mu) and forall{ g : g in G | exists{ h : h in GO |
        onL(mO, h) eq onL(m, g) and conj(B!Eltseq(rhoO(h)`element)) eq conj(B!(rho(g)`element)) } },
      Sprintf("EndomorphismRepresentationPQM: mu given as O!mu gives the same mu and images as mu on %o", name));
    // rho(sigma) = w must act on O as sigma does: w^-1*b*w = sigma(b).
    TestAssert(forall{ g : g in G | conj(B!(rho(g)`element)) eq ChangeRing(act(g), Rationals()) },
      Sprintf("EndomorphismRepresentationPQM: each image acts on O as the computed Galois action on %o", name));
    // The check above holds by construction. Independently: End over the
    // fixed field K of an involution sigma is the centralizer Q(w) of w =
    // rho(sigma), so w^2 has the square class of disc(End_K), from CHIMP.
    L := OptimizedRepresentation(BaseRing(HeuristicEndomorphismRepresentation(X : Geometric:=true)[1][1]));
    classes := [];
    for g in [ g : g in G | Order(g) eq 2 ] do
      _, w2 := IsScalar((B!(rho(g)`element))^2);
      img := m(g)(L.1);
      error if DefiningPolynomial(Parent(img)) ne DefiningPolynomial(L), "regression_endo_rep_lipschitz: L differs from the field of m";
      K := FixedField(L, [ hom< L -> L | L!Eltseq(img) > ]);
      _, EK := HeuristicEndomorphismAlgebra(ChangeRing(X, BaseNumberFieldExtra(DefiningPolynomial(K), 500)));
      tr, E := IsNumberField(EK);
      Append(~classes, <SquarefreeFactorization(Rationals()!w2), tr select SquarefreeFactorization(Discriminant(E)) else 0>);
    end for;
    TestAssert(forall{ c : c in classes | c[1] eq c[2] },
      Sprintf("EndomorphismRepresentationPQM: each involution acts by w with Q(w) = End over its fixed field on %o (w^2 vs disc: %o)", name, classes));
  end for;
end if;
