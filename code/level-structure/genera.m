


intrinsic EnhancedGenus(sigma::SeqEnum : BaseGenus := 0) -> RngIntElt
  {Genus g of the cover f: X -> Y of degree d with monodromy sigma = [alpha_1,
   beta_1, ..., alpha_h, beta_h, sigma_1, ..., sigma_r] at the standard generators
   of Gamma, Y = Gamma\H of genus BaseGenus = h, sigma_j at the elliptic points.
   Riemann-Hurwitz: 2g - 2 = d(2h - 2) + sum_j (d - #cycles(sigma_j)).}
  require #sigma ge 2*BaseGenus : "sigma must begin with the 2h hyperbolic generators";
  d := Degree(Universe(sigma));
  rhs := d*(2*BaseGenus - 2) + &+[Integers() | &+[ e[2]*(e[1]-1) : e in CycleStructure(sig) ] : sig in sigma[2*BaseGenus+1..#sigma] ];
  assert rhs mod 2 eq 0;
  g := Integers()!((rhs+2)/2);
  return g;
end intrinsic;

intrinsic EnhancedEllipticPoints(sigma::SeqEnum : Orders := []) -> Assoc
{The numbers of elliptic points of orders 2, 3, 4, 6 on the cover with monodromy
 sigma: its last #Orders entries are the monodromy at the elliptic points of the
 base, of orders Orders (from NormalizerPlusData), and a cycle of length c above
 one of order m is a point of order m/c. The first 2h entries are hyperbolic.}
  hyp := #sigma - #Orders;
  require hyp ge 0 and IsEven(hyp) : "Orders must give the order of each elliptic point of the base";
  sigma := sigma[hyp+1..#sigma];
  ells := AssociativeArray([2,3,4,6]);
  for n in [2,3,4,6] do
      ells[n] := 0;
  end for;
  for i->sig in sigma do
      for e in CycleStructure(sig) do
	  assert Orders[i] mod e[1] eq 0;
	  n := Orders[i] div e[1];
	  if (n gt 1) then
	      assert IsDefined(ells, n);
	      ells[n] +:= e[2];
	  end if;
      end for;
  end for;
  return ells;
end intrinsic;

intrinsic EnhancedGenus(H::GrpMat, G::GrpMat,O::AlgQuatOrd,mu::AlgQuatElt) -> Any 
  {compute the genus}

  sigma:=EnhancedRamificationData(H,G,O,mu);
  _, _, _, h := NormalizerPlusData(O, mu);
  return EnhancedGenus(sigma : BaseGenus := h);
end intrinsic;

intrinsic EnhancedGenus(H::GrpMat, G::GrpMat,O::AlgQuatOrd,mu::AlgQuatOrdElt) -> Any 
  {compute the genus}

  return EnhancedGenus(H, G, O, Algebra(O)!mu);
end intrinsic;

/*
intrinsic EnhancedCosetRepresentation(G::GrpMat,H::GrpMat,Gplus::GrpMat) -> HomGrp
  {}

  Hnew1:=sub<G | H, -H!1 >;
  Hnew2:= Hnew1 meet Gplus;
  T := CosetTable(G,Hnew2);
  piH := CosetTableToRepresentation(G,T);
  return piH;
end intrinsic;
*/

intrinsic EnhancedCosetRepresentation(H::GrpMat, G::GrpMat,O::AlgQuatOrd,mu::AlgQuatElt) -> Any 
  {Make the coset representation of H in G}
  N:=#BaseRing(H);

  NBOplusgens:=NormalizerPlusGeneratorsEnhanced(O,mu);
  NBOplusgensGL4:=[ EnhancedElementInGL4modN(g,N) : g in NBOplusgens ]; 

  assert -G!1 in G;
  Gplus:=sub< G | NBOplusgensGL4 >;
  assert #G/#Gplus eq 2;
  GO:= G meet sub< GL(4,ResidueClassRing(N)) | UnitGroup(O,N) >;

  K:=[ k : k in SemidirectToNormalizerKernel(O,mu) ];
  KG:=sub< Gplus | [ EnhancedElementInGL4modN(k,N) : k in K ] >;
 
  Gplusquo,Gmap:= quo< Gplus | KG >;

  Hplus := sub< Gplus | H meet Gplus >;
  HplusKG:= sub< Gplus | Hplus, KG >;
  HplusKGquoalt:= quo< HplusKG | KG >;

  Hplusquo:=Gmap(Hplus);

  T:=CosetTable(Gplusquo,Hplusquo);
  piH:=CosetTableToRepresentation(Gplusquo,T);

  return piH;
end intrinsic;



intrinsic EnhancedRamificationData(H::GrpMat, G::GrpMat,O::AlgQuatOrd,mu::AlgQuatElt) -> Any
  {return the image of the standard generators of Gamma_mu under the monodromy map:
  [alpha_1, beta_1, ..., alpha_h, beta_h, sigma_1, ..., sigma_r], with
  prod [alpha_i,beta_i] prod sigma_j = 1}

  N:=#BaseRing(H);
  assert -G!1 in G;
  NBOplusgens:=NormalizerPlusGeneratorsEnhanced(O,mu);
  NBOplusgensGL4:=[ EnhancedElementInGL4modN(g,N) : g in NBOplusgens ]; 
  Gplus:=sub< G | NBOplusgensGL4 >;
 
  elliptic_eltsGL4:= [ EnhancedElementInGL4modN(e,N) : e in EnhancedStandardGenerators(O,mu) ]; 
  K:=[ k : k in SemidirectToNormalizerKernel(O,mu) ];
  KG:=sub< Gplus | [ EnhancedElementInGL4modN(k,N) : k in K ] >;

  Gplusquo,Gmap:= quo< Gplus | KG >;

  piH:=EnhancedCosetRepresentation(H,G,O,mu);
  sigma := [ piH(Gmap(v)) : v in elliptic_eltsGL4 ];

  return sigma;
end intrinsic;



