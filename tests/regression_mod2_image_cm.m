load "tests/test_helpers.m";

print "== regression_mod2_image_cm ==";

load "tests/chimp_available.m";

if not chimp_ok then
  TestSkip(Sprintf("regression_mod2_image_cm: needs CHIMP (README, \"Tests\"); missing %o", chimp_missing));
else
  Rx<x> := PolynomialRing(Rationals());

  // PQM10_1: End(Jac(X)_Qbar) tensor Q = M_2(Q(sqrt(-5))), geometrically split
  // CM, containing maximal orders of discriminant 10 (and 26), so D is required.
  X := SimplifiedModel(HyperellipticCurve([-x^5-5*x^3-5*x, 0]));

  refused := false;
  try
    _ := Mod2GaloisMapPQM(X);
  catch e
    refused := "pass the discriminant D" in e`Object;
  end try;
  TestAssert(refused, "Mod2GaloisMapPQM: CM case without D is refused");

  GalM, mapM, rho, Lam, act := EnhancedRepresentationMod2PQM(X : D := 10);

  // Lambda against End, in the basis Mod2GaloisMapPQM uses for End.
  CC := ComplexFieldExtra(30);
  BPM := ChangeRing(BigPeriodMatrix(RiemannSurface(HyperellipticPolynomials(X), 2 : Precision := 30)), CC);
  R := [ ChangeRing(m[2], Rationals()) : m in GeometricEndomorphismRepresentationCC(BPM) ];
  Rb := Matrix(Rationals(), [ Eltseq(r) : r in R ]);
  Lc := Matrix(Rationals(), [ Eltseq(l) : l in Lam ]);
  ok, C := IsConsistent(Rb, Lc);
  inLam := func< y | IsConsistent(Lc, Vector(Rationals(), Eltseq(y))) and
                     IsCoercible(RSpace(Integers(), #Lam), Solution(Lc, Vector(Rationals(), Eltseq(y)))) >;
  TestAssert(#R eq 8 and #Lam eq 8 and ok and IsCoercible(MatrixRing(Integers(), 8), C),
    "Lambda is a rank 8 sublattice of End");
  TestAssert(ok and Abs(Determinant(C)) eq 16, "Lambda has index 16 in End");
  TestAssert(forall{ r : r in R | inLam(2*r) }, "Lambda contains 2*End");
  TestAssert(inLam(IdentityMatrix(Integers(), 4)) and forall{ <a, b> : a, b in Lam | inLam(a*b) },
    "Lambda is a ring");
  TestAssert(forall{ g : g in GalM | Abs(Determinant(act(g))) eq 1 },
    "Lambda is Galois-stable");
  TestAssert(forall{ <g, h> : g, h in GalM | act(g*h) eq act(g)*act(h) },
    "Galois action on Lambda is a homomorphism");

  img := sub< GL(4, 2) | [ rho(g) : g in Generators(GalM) ] >;
  mod2rep := mod2Galoisimage(X);
  TestAssert(IsGLConjugate(mod2rep, img), "CM: mod-2 image is GL-conjugate to mod2Galoisimage");

  // Control: dropping the Galois action on Lambda (theta = id) must give a
  // group that is not conjugate. a_sigma's coordinates are v(1)*rho(sigma).
  bar := func< y | Vector(GF(2), [ Integers()!c : c in Eltseq(Solution(Lc, Vector(Rationals(), Eltseq(y))))[1..4] ]) >;
  lift := func< v | &+[ (Integers()!v[i])*Lam[i] : i in [1..4] ] >;
  v1 := bar(IdentityMatrix(Integers(), 4));
  img0 := sub< GL(4, 2) | [ GL(4, 2)!Matrix([ bar(Lam[i]*lift(v1*rho(g))) : i in [1..4] ]) : g in GalM ] >;
  TestAssert(not IsGLConjugate(mod2rep, img0), "CM control: theta = id gives a non-conjugate image");
end if;
