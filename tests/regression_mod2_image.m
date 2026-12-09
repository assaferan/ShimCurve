load "tests/test_helpers.m";

print "== regression_mod2_image ==";

load "tests/chimp_available.m";

if not chimp_ok then
  TestSkip(Sprintf("regression_mod2_image: needs CHIMP (README, \"Tests\"); missing %o", chimp_missing));
else
  Rx<x> := PolynomialRing(Rationals());

  // One curated curve from the existing mod2-hom test set.
  f := x^5 + 8*x^4 + 19*x^3 + 16*x^2 - 4*x;
  X := HyperellipticCurve(f);

  // timing_steps:=true prints cumulative CPU after each phase of Mod2GaloisMapPQM (locate stalls).
  GalM, mapM, rho2, O, act := EnhancedRepresentationMod2PQM(X : prec := 30, timing_steps := true);
  // Pin the direction of the Galois action on O: a reversed or transposed
  // convention (S^-1, S^T) is an anti-homomorphism and fails the first check.
  TestAssert(forall{ <g, h> : g, h in GalM | act(g*h) eq act(g)*act(h) },
    "Galois action on O is a homomorphism");
  TestAssert(exists{ <g, h> : g, h in GalM | act(g)*act(h) ne act(h)*act(g) },
    "Galois action on O is non-abelian");
  rho2_image_gens := [ rho2(a) : a in Generators(GalM) ];
  rho2_image_GL4gens := [ GL(4,2)!EnhancedElementInGL4modN(a, 2) : a in rho2_image_gens ];
  rho2_image_GL4grp := sub< GL(4,2) | rho2_image_GL4gens >;

  mod2rep := mod2Galoisimage(X);
  TestAssert(IsGLConjugate(mod2rep, rho2_image_GL4grp), "Enhanced mod-2 image is GL-conjugate to mod2Galoisimage");

  // End is a quaternion order of discriminant 12, so D = 6 must be refused.
  refused := false;
  try
    _ := Mod2GaloisMapPQM(X : D := 6);
  catch e
    // Sprintf breaks long messages across lines; rejoin the words.
    refused := "is a quaternion order of discriminant 12, not 6" in &cat [ w cat " " : w in Split(e`Object, " \n") ];
  end try;
  TestAssert(Discriminant(O) eq 12 and refused, "Mod2GaloisMapPQM: quaternion case with D = 6 is refused");
end if;
