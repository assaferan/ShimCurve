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

  // End holds no maximal order of discriminant 6 or 14 (it does of 10 and 26),
  // so the filter on the O_mu must refuse them. For D = 14 some O_mu has
  // discriminant 14 but is not maximal: only the maximality test refuses it.
  for DD in [6, 14] do
    refused := false;
    try
      _ := Mod2GaloisMapPQM(X : D := DD);
    catch e
      // Sprintf breaks long messages across lines; rejoin the words.
      refused := Sprintf("contains no maximal order of discriminant %o ", DD)
                 in &cat [ w cat " " : w in Split(e`Object, " \n") ];
    end try;
    TestAssert(refused, Sprintf("Mod2GaloisMapPQM: CM case with D = %o is refused", DD));
  end for;

  // D = 5 (K = Q(sqrt(-5)), so mu = sqrt(-5) is central), D = 2 and D = 40
  // are not discriminants of indefinite quaternion algebras; refuse them up
  // front. Without that, mu = 2*mu0 (mu0^2 = -10) makes D = 40 pass.
  for DD in [5, 2, 40] do
    refused := false;
    try
      _ := Mod2GaloisMapPQM(X : D := DD);
    catch e
      refused := Sprintf("D = %o is not the discriminant of an indefinite quaternion algebra", DD)
                 in &cat [ w cat " " : w in Split(e`Object, " \n") ];
    end try;
    TestAssert(refused, Sprintf("Mod2GaloisMapPQM: CM case with D = %o is refused as not a discriminant", DD));
  end for;

  GalM, mapM, rho, Lam, act := EnhancedRepresentationMod2PQM(X : D := 10);

  // Lambda against End, in the basis Mod2GaloisMapPQM uses for End.
  CC := ComplexFieldExtra(30);
  BPM := ChangeRing(BigPeriodMatrix(RiemannSurface(HyperellipticPolynomials(X), 2 : Precision := 30)), CC);
  endos := GeometricEndomorphismRepresentationCC(BPM);
  R := [ ChangeRing(m[2], Rationals()) : m in endos ];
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
  // The code checks only that act(g) is integral; check that it is a ring
  // automorphism of Lambda: sigma(lambda_i) = sum_k act(g)[i,k] lambda_k.
  LamQ := [ ChangeRing(l, Rationals()) : l in Lam ];
  sig := func< T, y | &+[ c[i]*&+[ T[i,k]*LamQ[k] : k in [1..8] ] : i in [1..8] ]
                      where c := Solution(Lc, Vector(Rationals(), Eltseq(y))) >;
  I4Q := IdentityMatrix(Rationals(), 4);
  TestAssert(forall{ g : g in GalM | sig(act(g), I4Q) eq I4Q and
                     forall{ <a, b> : a, b in LamQ | sig(act(g), a*b) eq sig(act(g), a)*sig(act(g), b) } },
    "Galois action on Lambda is by ring automorphisms");
  TestAssert(forall{ <g, h> : g, h in GalM | act(g*h) eq act(g)*act(h) },
    "Galois action on Lambda is a homomorphism");

  img := sub< GL(4, 2) | [ rho(g) : g in Generators(GalM) ] >;
  mod2rep := mod2Galoisimage(X);
  TestAssert(IsGLConjugate(mod2rep, img), "CM: mod-2 image is GL-conjugate to mod2Galoisimage");

  // rho(g) against the Galois action on A[2] computed directly: lambda_i Q is
  // a class sum_{a in S} ((a,0) - (x0,0)), S a set of roots of f, and g moves
  // it to sum_{a in S} ((g(a),0) - (g(x0),0)). Q is chosen as the code does.
  XR := RiemannSurface(HyperellipticPolynomials(X), 2 : Precision := 30);
  M := Domain(mapM(Id(GalM)));
  embC := InfinitePlaces(M)[1];
  base := XR![ CC!s : s in Coordinates(BasePoint(XR)) ];
  rootsM := [ r[1] : r in Roots(ChangeRing(HyperellipticPolynomials(X), M)) ];
  P1 := ColumnSubmatrix(BPM, 1, 2);
  Lat := RealLatticeOfPeriodMatrix(BPM);
  AJ := [ P1*AbelJacobi(XR![ CC!Evaluate(r, embC), 0 ], base) : r in rootsM ];
  same := func< u, v | IsCoercible(Lat, Eltseq(RealVector(u - v))) >;
  i0 := [ i : i in [1..#rootsM] | same(AJ[i], 0*AJ[i]) ];
  LamM2 := [ &+[ C[i,j]*ChangeRing(endos[j][1], CC) : j in [1..8] ] : i in [1..4] ];
  coefs := [ [w,x,y,z] : w,x,y,z in [0,1] ];
  k := 0;
  repeat
    k +:= 1;
    pts := [ &+[ c[i]*LamM2[i] : i in [1..4] ]*AJ[k] : c in coefs ];
  until k eq #rootsM or forall{ <i, j> : i, j in [1..16] | i eq j or not same(pts[i], pts[j]) };
  subsets := [ S : S in Subsets({1..#rootsM}) ];
  cls := func< S | &+([ 0*AJ[1] ] cat [ AJ[a] : a in S ]) >;
  Ss := [ [ S : S in subsets | same(LamM2[i]*AJ[k], cls(S)) ] : i in [1..4] ];
  nbad := #i0 eq 1 and forall{ T : T in Ss | #T ge 1 } select 0 else #GalM;
  for g in GalM do
    if nbad eq #GalM then break; end if;
    perm := [ Index(rootsM, mapM(g)(r)) : r in rootsM ];
    rows := [];
    for i in [1..4] do
      img_pt := cls({ perm[a] : a in Ss[i][1] }) - #Ss[i][1]*AJ[perm[i0[1]]];
      w := [ c : c in coefs | same(&+[ c[j]*LamM2[j] : j in [1..4] ]*AJ[k], img_pt) ];
      Append(~rows, #w eq 1 select w[1] else [0,0,0,0]);
    end for;
    if Matrix(GF(2), rows) ne Matrix(rho(g)) then nbad +:= 1; end if;
  end for;
  TestAssert(nbad eq 0, Sprintf("CM: rho(g) is the Galois action on A[2] computed from the roots of f (%o of %o differ)", nbad, #GalM));

  // Control: dropping the Galois action on Lambda (theta = id) must give a
  // group that is not conjugate. a_sigma's coordinates are v(1)*rho(sigma).
  bar := func< y | Vector(GF(2), [ Integers()!c : c in Eltseq(Solution(Lc, Vector(Rationals(), Eltseq(y))))[1..4] ]) >;
  lift := func< v | &+[ (Integers()!v[i])*Lam[i] : i in [1..4] ] >;
  v1 := bar(IdentityMatrix(Integers(), 4));
  img0 := sub< GL(4, 2) | [ GL(4, 2)!Matrix([ bar(Lam[i]*lift(v1*rho(g))) : i in [1..4] ]) : g in GalM ] >;
  TestAssert(not IsGLConjugate(mod2rep, img0), "CM control: theta = id gives a non-conjugate image");
end if;
