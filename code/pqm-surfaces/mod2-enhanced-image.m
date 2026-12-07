// CHIMP's Polredbest runs gp with its default 8 MB stack and returns 0 when
// polredbest overflows it, as on the degree-48 compositum below. Let the
// stack grow, and check that the answer defines the same field as f.
function polredbest_checked(f)
  cmd := Sprintf("u = polredbest(Pol(Vecrev(%o)), 1); print(Vecrev(Vec(u[1])), \";\", Vecrev(Vec(lift(u[2]))))",
                 Coefficients(f));
  // -f skips ~/.gprc, which could change the output format. gp exits 0 after
  // its own errors, so only a missing gp raises here; 2>&1 keeps gp's error
  // text for the parse check below, which skips its "  ***" lines.
  try
    out := Pipe("gp -f -q -D timer=0 -D debugmem=0 -D parisizemax=2000000000 2>&1", cmd);
  catch e
    error "polredbest could not run PARI/GP's gp (2.9 or later):", e`Object;
  end try;
  parts := Split(&cat ([""] cat [l : l in Split(out, "\n") | #l lt 5 or l[1..5] ne "  ***"]), ";");
  error if #parts ne 2, "polredbest via gp failed:", out;
  g := Parent(f)![StringToInteger(c) : c in Split(parts[1], "[], ")];
  a := [StringToRational(c) : c in Split(parts[2], "[], ")];
  error if Degree(g) ne Degree(f) or #a gt Degree(g), "polredbest via gp returned", out;
  K := NumberField(g : Check := false);
  error if Evaluate(f, K!(a cat [0 : i in [#a+1..Degree(g)]])) ne 0,
        "polredbest via gp returned a polynomial not defining the same field";
  return g;
end function;

// The Galois action on End = O, computed: algebraise the tangent matrices A_i
// of the basis of O (as CHIMP finds them from BPM) and apply each sigma of
// Gal(M) to their entries, through the embedding of their field K into M that
// agrees with embC. Returns sigma :-> S with sigma(A_i) = sum_j S[i,j] A_j.
function galois_action_on_O(BPM, homology, Gal, galmap, M, embC, prec)
  MZ4 := MatrixRing(Integers(), 4);
  gens := GeometricEndomorphismRepresentation(BPM, RationalsExtra(prec));
  error if [ ChangeRing(g[2], Rationals()) : g in gens ] ne homology,
    "galois_action_on_O: the algebraised endomorphisms are not the basis of O";
  K := BaseRing(gens[1][1]);
  if Type(K) eq FldRat or Degree(K) eq 1 then
    return map< Gal -> MZ4 | s :-> MZ4!1 >;
  end if;
  A := [ g[1] : g in gens ];
  z := EmbedExtra(K.1);
  cands := [ r[1] : r in Roots(ChangeRing(DefiningPolynomial(K), M)) ];
  dist := [ Abs(Evaluate(r, embC : Precision := prec) - z) : r in cands ];
  eps := 10^(-(prec div 3));
  error if #cands ne Degree(K) or #[ d : d in dist | d lt eps ] ne 1,
    Sprintf("galois_action_on_O: cannot place the endomorphism field in M: %o roots in M of a degree %o field (it is not normal or not a subfield of M), or no unique closest one at precision %o",
            #cands, Degree(K), prec);
  rK := cands[Index(dist, Min(dist))];
  e := hom< K -> M | rK >;
  rootsK := [ r[1] : r in Roots(DefiningPolynomial(K), K) ];
  flat := func< B | &cat[ Eltseq(c) : c in Eltseq(B) ] >;
  Abasis := Matrix(Rationals(), [ flat(B) : B in A ]);
  pairs := [];
  for s in Gal do
    t := [ r : r in rootsK | e(r) eq galmap(s)(rK) ];
    error if #t ne 1,
      "galois_action_on_O: cannot match a Galois conjugate of the endomorphism field generator";
    sig := hom< K -> K | t[1] >;
    // Row i of S: the coordinates of sig(A_i) in the basis A.
    rows := [];
    for B in A do
      sigB := Matrix(K, Nrows(B), Ncols(B), [ sig(c) : c in Eltseq(B) ]);
      ok, row := IsConsistent(Abasis, Vector(Rationals(), flat(sigB)));
      error if not ok, "galois_action_on_O: a Galois conjugate is not in the span of the endomorphism basis";
      Append(~rows, row);
    end for;
    S := Matrix(rows);
    error if not IsCoercible(MZ4, S), "galois_action_on_O: a Galois conjugate is not in O";
    Append(~pairs, <s, MZ4!S>);
  end for;
  return map< Gal -> MZ4 | pairs >;
end function;

intrinsic Mod2GaloisMapPQM(X::CrvHyp : prec:=30, timing_steps:=false, GaloisAction:=false) -> Any 
  {Given X/F such that Jac(X) is a PQM surface, the 2-torsion 
  A[2] is free of rank 1 as an O/2-module. Let Q be an O/2-basis element. 
  Then we can write Q^sigma = a_sigma * Q for any sigma \in GalF. We return the map 
            GalF --> (O/2)^x,   sigma |--> a_sigma   
  where it factors through adjoining the 2-torsion field 
  and the endomorphism field to F.
  Returns, in order:
    1. Gal, the Galois group of the compositum M of the 2-torsion field and
       the endomorphism field, as a permutation group;
    2. map, from Gal to automorphisms of M. The action is a right action:
       map(g*h) = map(h) o map(g), i.e. g acts first (asserted below);
    3. enhancedmap, the map Gal --> (O/2)^x above;
    4. O, the endomorphism ring;
    5. endoaction, the Galois action on O: sigma :-> S, an integer matrix with
       sigma(b_i) = sum_j S[i,j] b_j for the basis b_i of O. Being induced by
       the right action in 2, S(g*h) = S(g)*S(h). It is computed
       only when GaloisAction:=true (it algebraises the endomorphisms with
       CHIMP, which costs time and can raise); otherwise it is false.
   Optional timing_steps:=true prints cumulative CPU time after each major step (for locating stalls).}

  t0 := Cputime();

  CC:=ComplexFieldExtra(prec);
  RR:=RealField(prec);
  eps_xy:=RR!10^(-Max(Floor(prec / 6), 8));

  assert BaseRing(X) eq Rationals();
  assert IsSimplifiedModel(X);
  B1,B2,B3:=HeuristicEndomorphismAlgebra( X : CC:=true);
  assert IsQuaternionAlgebra(B2);
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] HeuristicEndomorphismAlgebra done\n", Cputime(t0); end if;

  f:=HyperellipticPolynomials(X);
  XR:=RiemannSurface(f,2 : Precision:=prec);
  sb:=BasePoint(XR);
  seq:=Coordinates(sb);
  assert #seq ge 2;
  RS_BasePt:=XR![CC!s : s in seq];
  c:=Coordinates(RS_BasePt);
  assert Abs(Im(c[2])) lt eps_xy and Abs(Re(c[2])) lt eps_xy;
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] RiemannSurface + BasePoint ready\n", Cputime(t0); end if;


  //We just use Polredbest since combining with Polredabs often runs out of memory.
	QA2:=SplittingField(f);
  QA2:=NumberField(polredbest_checked(DefiningPolynomial(QA2)));
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] QA2 = splitting field of f (deg %o)\n", Cputime(t0), Degree(QA2); end if;

	L:=HeuristicEndomorphismFieldOfDefinition(X);
  L:=NumberField(polredbest_checked(DefiningPolynomial(L)));
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] Endomorphism field L ready (deg %o)\n", Cputime(t0), Degree(L); end if;

	M:=Compositum(QA2,L);
  Mdef:=DefiningPolynomial(M);
  Mdefred:=polredbest_checked(Mdef);
  M:=NumberField(Mdefred);
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] Compositum M ready (deg %o)\n", Cputime(t0), Degree(M); end if;

  if Degree(M) eq Degree(QA2) then 
    print "L is a subsfield of QA2";
  else 
    print "L is not a subfield of QA2";
  end if;

	ooplaces:=InfinitePlaces(M);
  //CAREFUL: we choose an embedding here which affects the final output.
	embC:=ooplaces[1];
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] starting AutomorphismGroup(M) ...\n", Cputime(t0); end if;
  Gal,auts,map:=AutomorphismGroup(M);
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] AutomorphismGroup(M) done (|Gal|=%o)\n", Cputime(t0), #Gal; end if;

  //These are the roots a_i of the hyperelliptic polynomial
  // [(a_2,0)] - [(a_1,0)] will be an O/2O-basis element of A[2](C)
  //after apply the Abel-Jacobi map. assert a1 is rational.
  frootsM:=[ a[1] : a in Roots(ChangeRing(f,M))];
  frootsC:=[ CC!Evaluate(a,embC) : a in frootsM ];
  //Let's find which element x0 of frootsM corresponds to the basepoint (x0,0) of the Riemann surface. 
  assert exists(x0){ z : z in frootsM | Abs(Evaluate(z,embC)-Coordinates(RS_BasePt)[1]) lt RealField(20)!0.00000000000000001 };
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] roots in M matched to RS base point\n", Cputime(t0); end if;
  

  //This shows that the action of Gal on frootsM is a RIGHT action.
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] checking Galois action on roots (triple forall) ...\n", Cputime(t0); end if;
  assert forall(elt){ <g,h,r> : g,h in Gal, r in frootsM | map(h)(map(g)(r)) eq map(g*h)(r) };
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] Galois action check done\n", Cputime(t0); end if;
  //Let's make a Gset out of the roots:
  frootsMset:=Set(frootsM);
  assert #frootsMset eq #frootsM;
  Gmap := map< CartesianProduct(frootsMset,Gal) -> frootsMset | x :-> map(x[2])(x[1]) >;
  Galaction:=GSet(Gal,frootsMset,Gmap); 
  //assert forall(elt){ <g,h,r> : g,h in Gal, r in Galaction | Image(g,Galaction,r) eq map(g*h)(r) };

  //We were previously choosing a rational root as the base point of the Riemann surface,
  //Now we use the default basepoint and see which root in M corresponds to this basepoint so that we can act on it by Galois. 

  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] BigPeriodMatrix(XR) ...\n", Cputime(t0); end if;
	BPM:=ChangeRing(BigPeriodMatrix(XR),CC);
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] BigPeriodMatrix done\n", Cputime(t0); end if;

  GL4Z:=GL(4,Integers());
  //endos:=HeuristicEndomorphismRepresentation( X : CC:=true);
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] GeometricEndomorphismRepresentationCC ...\n", Cputime(t0); end if;
  endos := GeometricEndomorphismRepresentationCC(BPM);
  endosM2:=[ ChangeRing(m[1],CC) : m in endos ];
  endosM4:=[ ChangeRing(m[2],Rationals()) : m in endos ]; 
  Bmat:=MatrixAlgebra< Rationals(), 4 | endosM4 >;
  tr, B, maptoB := IsQuaternionAlgebra(Bmat);
  //assert maptoB is indeed an algebra-hom
  assert forall(b){ [Bmat.u,Bmat.v] : u,v in [1..4] | maptoB(Bmat.u*Bmat.v) eq maptoB(Bmat.u)*maptoB(Bmat.v) };

  Obasis:=[ maptoB(b) : b in endosM4 ];
  O:=QuaternionOrder(Obasis : IsBasis:=true);
  assert Basis(O) eq Obasis;
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] quaternion order O from periods (disc=%o)\n", Cputime(t0), Discriminant(O); end if;
  a,b,c,d:=Explode(endosM2);
  OtoM2C := map< O -> KMatrixSpace(CC,2,2) | a :-> &+[ Eltseq(O!a)[i]*endosM2[i] : i in [1..4] ] >;
  assert forall(e){ Basis(O)[i] : i in [1..4] | OtoM2C(Basis(O)[i]) eq endosM2[i] };
  //assert forall(e) { [b1,b2] : b1,b2 in Obasis | (OtoM2C(b1*b2) eq OtoM2C(b1)*OtoM2C(b2)) and (OtoM2C(b1+b2) eq OtoM2C(b1) + OtoM2C(b2)) };

  //AbelJacobi() uses BPM = BigPeriodMatrix whereas the endomorphisms package uses PM = PeriodMatrix
  //PM := ChangeRing(PeriodMatrix(X),CC);
  //printf "PM is a %ox%o matrix = \n%o\n\n",  NumberOfRows(PM), NumberOfColumns(PM), PM;

  //printf "BPM is a %ox%o matrix = \n%o\n\n",  NumberOfRows(BPM), NumberOfColumns(BPM), BPM;
	P1:=ColumnSubmatrix(BPM,1,2);
  P2 := ColumnSubmatrix(BPM,3,2);
  SPM:=ChangeRing(SmallPeriodMatrix(XR),CC);
  //according to the magma documentation SPM = P1^-1*P2, which we assert here. Note BPM = [ P1 P2 ]
  assert NumericalRank(SPM - P1^-1*P2 : Epsilon := RealField(prec)!10^(-Floor(prec/2))) eq 0;

  //printf "P1 is a %ox%o matrix = \n%o\n\n",  NumberOfRows(P1), NumberOfColumns(P1), P1;

  //Check that M*PM = PM*R in the notation of Costa-Mascot-Sijsling-Voight.
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] period/endomorphism commutation check ...\n", Cputime(t0); end if;
  assert forall(e){ endo : endo in endos | NumericalRank(ChangeRing(endo[1],CC)*ChangeRing(BPM,CC) - ChangeRing(BPM,CC)*ChangeRing(endo[2],CC) : Epsilon := RealField(prec)!10^(-Floor(prec/5))) eq 0 };
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] period/endomorphism commutation check done\n", Cputime(t0); end if;

	Latendo:=RealLatticeOfPeriodMatrix(BPM);
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] RealLatticeOfPeriodMatrix done\n", Cputime(t0); end if;

  //The columns of PM and 1/2*BPM are the same, but not necessarily in the same order, which we assert here.
  //Infact if 1/2BPM = [ S1 S2 ] then PM = [ S2 S1 ].
  //assert NumericalRank(2*PM - HorizontalJoin(P2,P1) : Epsilon:=RealField(prec)!10^(-Floor(prec/5))) eq 0;

  //PM_cols:=Set(Rows(Transpose(PM)));
  //BPM_halfcols:=Set(Rows(Transpose(1/2*BPM)));
  //assert forall(v){ col : col in BPM_halfcols | IsCoercible(Latendo,Eltseq(RealVector(col))) };
  //assert forall(v){ col : col in BPM_halfcols | Coordinates(Latendo!Eltseq(RealVector(col))) in Rows(IdentityMatrix(Integers(),4)) };

  //PM_cols:=Rows(Transpose(PM));
  //BPM_halfcols:=Rows(Transpose(1/2*BPM));
  //assert forall(v){ col : col in BPM_halfcols | IsCoercible(Latendo,Eltseq(RealVector(col))) };
  //assert forall(v){ col : col in BPM_halfcols | Coordinates(Latendo!Eltseq(RealVector(col))) in Rows(IdentityMatrix(Integers(),4)) };

  /*
  swap_mat := Matrix(Integers(),4,4,[Coordinates(Latendo!Eltseq(RealVector(col))) : col in BPM_halfcols])^-1;
  newendosM4 := [swap_mat*endosM4[i]*swap_mat^-1 : i in [1..#endosM4]];

  print [x in Bmat : x in newendosM4];
  newendosM2 := [&+[Eltseq(O!maptoB(Bmat!newendosM4[i]))[j]*endosM2[j] : j in [1..4]] : i in [1..4]];
  OtoM2C := map< O -> KMatrixSpace(CC,2,2) | a :-> &+[ Eltseq(O!a)[i]*newendosM2[i] : i in [1..4] ] >;
  assert forall(e){ Basis(O)[i] : i in [1..4] | OtoM2C(Basis(O)[i]) eq newendosM2[i] };
  printf "Modified OtoM2C to work with BigPeriodMatrix\n";
  */

  Omod2:=quo(O,2);
  coefs := [ [w,x,y,z] : w,x,y,z in [0,1] ];
  //Omod2_eltsCC:=[ (coef[1]*a + coef[2]*b + coef[3]*c + coef[4]*d) : coef in coefs ];
  O_elts:=[ O!(coef[1]*Obasis[1] + coef[2]*Obasis[2] + coef[3]*Obasis[3] + coef[4]*Obasis[4]) : coef in coefs ];
  

  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] cyclic-modulus search (AbelJacobi loop) ...\n", Cputime(t0); end if;
  cyclic_module:=[];
  k:=1;
  while #cyclic_module lt 16 do
    //Q is an O/2O basis element coming from the roots of X after applying Abel-Jacobi 
    //AbelJacobi returns coordinates for the normalised differentials, modulo
    //Z^g + tau Z^g; P1 takes them to the coordinates of BPM, whose lattice is
    //Latendo (as for Qsigma below).
    Q:=(P1)*AbelJacobi(XR![frootsC[k],0],RS_BasePt);
    k:=k+1;
    twotorsion_points:=[ OtoM2C(a)*Q : a in O_elts ];
    //this is O_Q: the O-cyclic module generated by Q. 
    twotorsion_points_real:= [ RealVector(v) : v in twotorsion_points ];
    cyclic_module := [ twotorsion_points[i] : i in [1..#twotorsion_points] 
    | not(exists(e){ twotorsion_points[j] : j in [1..#twotorsion_points] | j lt i and IsCoercible(Latendo,Eltseq(twotorsion_points_real[i]-twotorsion_points_real[j])) }) ];
  end while;
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] cyclic-modulus search done (loop ended with k=%o, |cyclic_module|=%o)\n", Cputime(t0), k, #cyclic_module; end if;

  //check that they are all 2-torsion points, only the identity is already 2-torsion
  //and that O_Q is all of the two torsion
  assert forall(e){ x : x in twotorsion_points_real | IsCoercible(Latendo,Eltseq(2*x)) };
  assert #{ x : x in twotorsion_points_real | IsCoercible(Latendo,Eltseq(x)) } eq 1;
  assert not(exists(t){ [T1,T2] : T1,T2 in twotorsion_points_real | IsCoercible(Latendo,Eltseq(T1-T2)) and (T1 ne T2) });
  //cyclic_module := [ twotorsion_points[i] : i in [1..#twotorsion_points] 
    //| not(exists(e){ twotorsion_points[j] : j in [1..#twotorsion_points] | j lt i and IsCoercible(Latendo,Eltseq(twotorsion_points_real[i]-twotorsion_points_real[j])) }) ];



  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] Galois loop over |Gal|=%o (AbelJacobi per sigma) ...\n", Cputime(t0), #Gal; end if;
  map_init:=[];
  for sigma in Gal do
    //Qsigma is what we get when we act on Q by the Galois element sigma. It is still a two torsion point.
    Qsigma := (P1)*(AbelJacobi(XR![Evaluate(map(sigma)(frootsM[k-1]),embC),0], RS_BasePt) - AbelJacobi(XR![Evaluate(map(sigma)(x0),embC),0], RS_BasePt));
    cyclic_coefficients:=[ a : a in O_elts | IsCoercible(Latendo,Eltseq(RealVector(OtoM2C(a)*Q - Qsigma))) ];
    assert #cyclic_coefficients eq 1;
    //index:=Index(Omod2_eltsCC,cyclic_coefficients[1]);
    a_sigma := Omod2!cyclic_coefficients[1];
    Append(~map_init,<sigma,a_sigma>);
  end for;
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] Galois loop done\n", Cputime(t0); end if;
  
  Omod2_elts := [ Omod2!elt : elt in O_elts ];
  enhancedmap:=map< Gal -> Omod2_elts | map_init >;
  assert enhancedmap(Id(Gal)) eq Omod2![1,0,0,0];
  //enhancedmap:=map< Gal -> Omod2_elts | sigma :-> 
  //Omod2_elts[[ i : i in [1..#twotorsion_points] | IsCoercible(Latendo,Eltseq(RealVector(twotorsion_points[i] - 1/2*(P1)*AbelJacobi(XR![Evaluate(map(sigma)(frootsM[2]),embC),0])))) ][1]] >;

  endoaction := false;
  if GaloisAction then
    if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] Galois action on O ...\n", Cputime(t0); end if;
    endoaction := galois_action_on_O(BPM, endosM4, Gal, map, M, embC, prec);
  end if;
  if timing_steps then printf "[Mod2GaloisMapPQM +%os cpu] finished Mod2GaloisMapPQM\n", Cputime(t0); end if;
  return Gal,map,enhancedmap,O,endoaction;
 end intrinsic;




 
 //R<x> := PolynomialRing(Rationals()); C := HyperellipticCurve(R![-1, 5, -8, 4, -1, 1], R![]);
 //X:=C;
 intrinsic EndomorphismRepresentationPQM(X::CrvHyp : prec:=30,endo_prec:=500, quaternionorder:=[]) -> Any
  {X/Q must have potential QM: its geometric End is an order O in a division
   quaternion algebra B over Q; a split B (geometric End M2(Q)) is an error.
   The Galois action on O is inferred here, not computed, and can be wrong:
   for Gal(L) of order 2 it sends Gal(L).1 to an element of w_mu, w_chi,
   w_mu*w_chi whose square has the squarefree discriminant of End over Q.
   For non-cyclic Gal(L) it matches generators of maximal cyclic subgroups to
   w_mu, w_chi by the endomorphism fields of their fixed fields. Any other
   cyclic Gal(L) contradicts the proof of Dieulefait-Rotger Prop 1.3, which
   uses that B is not M2(Q), and raises an error.
   EnhancedRepresentationMod2PQM does not use it.}

  divmsg := "EndomorphismRepresentationPQM: needs potential QM by a division quaternion algebra, but the geometric endomorphism algebra is M2(Q)";
  if Type(quaternionorder) ne AlgQuatOrd then
    CC:=ComplexField(prec);
    assert BaseRing(X) eq Rationals();
    assert IsSimplifiedModel(X);
    B1,B2,B3:=HeuristicEndomorphismAlgebra( X : CC:=true);
    tr, B2Q := IsQuaternionAlgebra(B2);
    assert tr;
    // IsQuaternionAlgebra also accepts M2(Q); the cyclic case below needs B
    // to be a division algebra (the proof of Dieulefait-Rotger Prop 1.3).
    error if IsMatrixRing(B2Q), divmsg;

    endos:=HeuristicEndomorphismRepresentation( X : CC:=true);
    endosM2:=[ ChangeRing(m[1],CC) : m in endos ];
    endosM4:=[ ChangeRing(m[2],Rationals()) : m in endos ]; 
    Bmat:=MatrixAlgebra< Rationals(), 4 | endosM4 >;
    tr, B, maptoB := IsQuaternionAlgebra(Bmat);
    Obasis:=[ maptoB(b) : b in endosM4 ];
    O:=QuaternionOrder(Obasis : IsBasis:=true);
    //assert IsMaximal(O);
    //O:=MaximalOrder(QuaternionAlgebra(Discriminant(Oquat)));
  else 
    O:=quaternionorder;
    error if IsMatrixRing(Algebra(O)), divmsg;
  end if;

  tr,mu:=HasPolarizedElementOfDegree(O,1);
  L:=HeuristicEndomorphismFieldOfDefinition(X);
  L:=OptimizedRepresentation(L);
  GalL,auts,GalLmap:=AutomorphismGroup(L);
  autsL:=[ FieldAutomorphism(L,phi) : phi in Automorphisms(L) ];
  //assert GroupName(Gal) eq "C2^2";
  //assert IsAbelian(GalL); //because there might be an issue with automorphisms being the opposite group

  AutFull:=Aut(O,mu);
  wchi:=[ a : a in Generators(Domain(AutFull)) | Sprint(a) eq "w_chi" ][1];
  wmu:=[ a : a in Generators(Domain(AutFull)) | Sprint(a) eq "w_mu" ][1];  

  if IsCyclic(GalL) then
    // Gal(L/Q) acts faithfully on B by conjugation; if cyclic of order n, by w,
    // then End_Q(A) (x) Q = Q(w) (B if n = 1), imaginary quadratic for n >= 3 as
    // w/wbar is a primitive n-th root of 1. The proof of Dieulefait-Rotger
    // Prop 1.3, which uses B not M2(Q), allows only Q or real quadratic: n = 2.
    error if #GalL ne 2,
      Sprintf("EndomorphismRepresentationPQM: Gal(L/Q) is cyclic of order %o, impossible for A/Q with potential QM by a division quaternion algebra (proof of Dieulefait-Rotger Prop 1.3)", #GalL);
    Kprec:=BaseNumberFieldExtra(DefiningPolynomial(L),endo_prec);
    Kprec:=RationalsExtra(endo_prec);
    XK:=ChangeRing(X,Kprec);
    A1,A2,A3:=HeuristicEndomorphismAlgebra(XK);
    tr,E:=IsNumberField(A2);
    assert tr;
    assert Degree(E) le 2;
    exists(elt){ elt : elt in [wmu,wchi,wmu*wchi] | SquarefreeFactorization(Discriminant(E)) eq SquarefreeFactorization(Rationals()!((AutFull(elt)^2)`element)) };

    sigma_elt := GalL.1;
    aut_elt:=autsL!FieldAutomorphism(L,GalLmap(sigma_elt));
    elts:= [ <aut_elt^l, elt^l> : l in [0,1] ];
    galmap_init:=map< autsL -> Domain(AutFull) | elts >;
    GalLmap2:=map< GalL -> autsL | mp :-> autsL!FieldAutomorphism(L,GalLmap(mp)) >;
    endomorphism_rep := GalLmap2*galmap_init*AutFull;

    assert MapIsHomomorphism(endomorphism_rep);
    return GalL, GalLmap2, endomorphism_rep, O;
  end if;

  tr,muchi:=IsTwisting(O,mu);
  chi:=muchi[2];
  assert Parent(AutFull(wchi))!chi eq AutFull(wchi);
  
  cycsubs_init := [ H`subgroup : H in Subgroups(GalL : IsCyclic:=true) | H`order in [2,#GalL/2] ]; 
  cycsubs := [ H : H  in cycsubs_init | forall(e){ G : G in Exclude(cycsubs_init,H) | H notin [ N`subgroup : N in Subgroups(G) ] } ];
  //maybe_muchi are the generators of the maximal cyclic sybgroups.
  maybe_muchi := [ H.1 : H in cycsubs ];

  endos := [];
  for sigma in maybe_muchi do 
    //for each generator of the maximal cyclic subgroups, 
    //we first find the fixed field Ksigma.
    //Then we compute the endomorphism ring of Jac(X) over 
    //Ksigma. It should be a quadratic field E = Q(sqrt(m)).
    //We append the tuple <sigma, Ksigma, m>.
    Ksigma:=FixedField(L,[GalLmap(sigma)]);
    assert Degree(Ksigma) in [2,#GalL/2];
    Kprec:=BaseNumberFieldExtra(DefiningPolynomial(Ksigma),endo_prec);

    XK:=ChangeRing(X,Kprec);
    A1,A2,A3:=HeuristicEndomorphismAlgebra(XK);
    tr,E:=IsNumberField(A2);
    assert tr;
    assert Degree(E) le 2;
    Append(~endos, <sigma, Ksigma,SquarefreeFactorization(Discriminant(E)) >);
  end for;


  //End(Jac(X)) over Ksigma is equal to Q(sqrt(m)), which means it is fixed by an 
  //element in Autmu(O) of norm m (up to squares).
  //We map sigma to this element in Autmu(O).
  tup_mu:=[ tup : tup in endos | SquarefreeFactorization(Rationals()!(mu^2)) eq tup[3] ];
  assert #tup_mu eq 1;
  sigma_mu := tup_mu[1][1];
  aut_mu:=autsL!FieldAutomorphism(L,GalLmap(sigma_mu));

  tup_chi:=[ tup : tup in endos | SquarefreeFactorization(Rationals()!(chi^2)) eq tup[3] ];
  assert #tup_chi eq 1;
  sigma_chi := tup_chi[1][1];
  aut_chi:=autsL!FieldAutomorphism(L,GalLmap(sigma_chi));

  assert GalL eq sub< GalL | sigma_mu, sigma_chi >;

  //MAGMA composes from left to right, need to think about what it means for this map!!
  elts:= [ <autsL!(aut_mu^l*aut_chi^k), wmu^l*wchi^k> : l in [0..#GalL/2-1], k in [0..1] ];
  galmap_init:=map< autsL -> Domain(AutFull) | elts >;
  GalLmap2:=map< GalL -> autsL | mp :-> autsL!FieldAutomorphism(L,GalLmap(mp)) >;
  endomorphism_rep := GalLmap2*galmap_init*AutFull;
  assert MapIsHomomorphism(endomorphism_rep);

  return GalL, GalLmap2, endomorphism_rep, O;

end intrinsic;



intrinsic EnhancedRepresentationMod2PQM(X::CrvHyp : prec:=30, endo_prec:=500, timing_steps:=false) -> Any 
  {return 1. the Galois group of the compositum of the two torsion field and the endomorphism field
          2. A map from the Galois group in S_n to automorphisms of the field
          3. the enhanced representation as a map from the permutation group in 1 to elements of the enhanced semidirect product.
          4. the endomorphism ring
          5. the Galois action on O, as the fifth value of Mod2GaloisMapPQM
   The Galois action on O is computed by Mod2GaloisMapPQM.
   endo_prec is ignored; it is kept so that callers passing it do not break.
   Pass timing_steps:=true to print cumulative CPU checkpoints inside Mod2GaloisMapPQM.}

  te := Cputime();
  Galgrp2,Galmap2,mod2map,O1,endoaction:=Mod2GaloisMapPQM(X : prec:=prec, timing_steps:=timing_steps, GaloisAction:=true);

  //Oenh multiplies <w1,x1>*<w2,x2> = <w1*w2, w2^-1*x1*w2*x2>, so sigma must go to
  //the w with w^-1*b*w = sigma(b) for b in O, i.e. b_i*w = w*sum_j S[i,j]*b_j.
  OB:=Basis(O1);
  B:=QuaternionAlgebra(O1);
  wpairs:=[];
  for sigma in Galgrp2 do
    S:=endoaction(sigma);
    sb:=[ &+[ S[i,j]*OB[j] : j in [1..4] ] : i in [1..4] ];
    eqns:=Matrix(Rationals(), [ &cat[ Eltseq(OB[i]*OB[k] - OB[k]*sb[i]) : i in [1..4] ] : k in [1..4] ]);
    ker:=KernelMatrix(eqns);
    error if Nrows(ker) ne 1, "EnhancedRepresentationMod2PQM: the Galois action on O is not conjugation by one element";
    w:=&+[ ker[1,k]*OB[k] : k in [1..4] ];
    Append(~wpairs, <sigma, B!w>);
  end for;
  wmap:=map< Galgrp2 -> B | wpairs >;

  Oenh:=EnhancedSemidirectProduct(O1 : N:=2);
  rho_enhanced:=map< Galgrp2 -> Oenh | [ <sigma, Oenh!< wmap(sigma), mod2map(sigma) >> : sigma in Galgrp2 ] >;

  assert MapIsHomomorphism(rho_enhanced : injective:=true);
  if timing_steps then printf "[EnhancedRepresentationMod2PQM +%os cpu] finished (rho_enhanced built)\n", Cputime(te); end if;
  return Galgrp2, Galmap2, rho_enhanced, O1, endoaction;
end intrinsic;
  

//Rx<x>:=PolynomialRing(Rationals()); fx:=-x^5+4*x^4-10*x^3+8*x^2-2*x; X:=HyperellipticCurve(fx);



