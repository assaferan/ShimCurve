
function Primitive(x)
    c := Eltseq(x);
    d := LCM([Denominator(r) : r in c]);
    n := [Integers()!(d * r) : r in c];
    return x * (d / GCD(n));
end function;

function NormalizesOrder(O, x)
    // x O x^-1 has the discriminant of O, so containment is equality
    B := QuaternionAlgebra(O);
    x := B!x;
    return forall{b : b in Basis(O) | x*(B!b)*x^-1 in O};
end function;

intrinsic Aut(O::AlgQuatOrd,mu::AlgQuatElt) -> Map
  {return Autmu(O), as a map from D_n or C_n to BxmodQx (which is not a group in Magma)}

  assert IsScalar(mu^2);
  tr,eta:=IsScalar(mu^2);
  disc:=Discriminant(O);
  Rx<x>:=PolynomialRing(Rationals());
  sqeta,c:=SquarefreeFactorization(eta);
  Em<v>:=NumberField(x^2-sqeta);
  //Rm:=Order([1,v]);
  cyclo,Czeta,zeta:=IsCyclotomic(Em);
  //Zzeta:=Integers(Czeta);

  B:=QuaternionAlgebra(O);
  BxmodQx:=QuaternionAlgebraModuloScalars(B);

  if cyclo then
    //sqeta,c:=SquarefreeFactorization(eta);
    assert sqeta in {-1,-3};
    if sqeta eq -1 then
      cyc_order:=4;
      zeta_n := mu/c;
    elif sqeta eq -3 then
      cyc_order:=6;
      zeta_n := ((mu/c)+1)/2;
    end if;
    a:=B!zeta_n+1;
    // 1+zeta_n need not normalize O (1+zeta_4 has norm 2, prime to an odd disc(O)).
    // The only subgroups of <1+zeta_n> containing mu are <mu> and everything.
    if not NormalizesOrder(O, a) then
      cyclo:=false;
      cyc_order:=2;
      a:=B!mu;
    end if;
  else
    cyc_order:=2;
    a:=B!mu;
  end if;

  if IsTwisting(O,mu) then
    tr,muchi:=IsTwisting(O,mu);
    b:=B!(muchi[2]);
    if cyclo then
      Dn<w_chi,w_mu>:=DihedralGroup(GrpPC, cyc_order); // FIXME: there will be another generator for D4 and D6 since magma uses prime relative orders
    else
      Dn<w_chi,w_mu>:=Group("C2^2");
    end if;
    Dngens:=Generators(Dn);
    //assert #Dngens eq 2;
    assert Order(Dn.2) eq #Dn/2;
    assert Order(Dn.1) eq 2;
    elts:= [ <Dn.1^k*Dn.2^l, BxmodQx!(Primitive(b^k*a^l))> : l in [0..cyc_order-1], k in [0..1] ];
    grp_map:=map< Dn -> BxmodQx | elts >;
  else
    if cyclo then
      Cn<w_mu>:=CyclicGroup(GrpPC, cyc_order); // FIXME: this will be a problem for C4 and C6
    else
      Cn<w_mu>:=CyclicGroup(GrpPC, 2);
    end if;
    elts:= [ <Cn.1^k,BxmodQx!(Primitive(a^k))> : k in [0..#Cn-1] ];
    grp_map:=map< Cn -> BxmodQx | elts >;
  end if;

  // grp_map is injective by construction, as asserted below. The map that is
  // not injective in degree > 1 is f: Aut_(+-mu)(O) -> Aut(X); see AutGerbiness.
  image := [e[2] : e in elts];
  assert forall{e : e in image | NormalizesOrder(O, e`element) and
                  e`element*mu*e`element^-1 in {mu, -mu}};
  assert MapIsHomomorphism(grp_map : injective:=true);
  return grp_map, image;
end intrinsic;


intrinsic Aut(O::AlgQuatOrd,mu::AlgQuatOrdElt) -> Any
  {return Autmu(O). It will be a map from D_n to  where the codomain 
  is Autmu(O)}
  B:=QuaternionAlgebra(O);
  return Aut(O,B!mu);
end intrinsic;

intrinsic AutGerbiness(O::AlgQuatOrd, mu::AlgQuatElt) -> RngIntElt, AlgQuatElt
  {Return the gerbiness of (O, mu), O in a division algebra: the size of the
  kernel of f: Aut_(+-mu)(O) -> Aut(X), where X is the coarse Shimura curve of
  O, and a unit u of O whose class generates it. The kernel is the image in
  Aut_(+-mu)(O) of the kernel K of O^x semidirect Aut_(+-mu)(O) -> N_(B^x)(O)/Q^x;
  it is S^x/<-1> for S = O meet Q(mu), of size 1, 2 or 3, and #K is twice it.}
  B := QuaternionAlgebra(O);
  // The argument below needs a division algebra. In B = (-1,1) = M_2(Q) with
  // O maximal and mu = i, the unit j anticommutes with mu, so ker(f) > 2.
  require Discriminant(B) gt 1 : "B must be a division algebra";
  tr, eta := IsScalar(mu^2);
  require tr and eta lt 0 : "mu must satisfy mu^2 = -n with n > 0";
  // An element of Aut_(+-mu)(O) anticommuting with mu has positive square, so
  // it is never a rational multiple of a unit; only S^x contributes.
  sq, c := SquarefreeFactorization(Integers()!(-eta));
  if sq eq 1 then
    u := B!mu / c;               // u^2 = -1
    if u in O then return 2, u; end if;
  elif sq eq 3 then
    u := (1 + B!mu / c) / 2;     // primitive 6th root of unity
    if u in O then return 3, u; end if;
  end if;
  return 1, B!1;
end intrinsic;

intrinsic AutGerbiness(O::AlgQuatOrd, mu::AlgQuatOrdElt) -> RngIntElt, AlgQuatElt
  {Same as AutGerbiness(O, B!mu).}
  return AutGerbiness(O, QuaternionAlgebra(O)!mu);
end intrinsic;
