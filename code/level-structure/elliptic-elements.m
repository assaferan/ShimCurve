
intrinsic NormalizerPlusGenerators(O::AlgQuatOrd, mu::AlgQuatElt) -> SeqEnum
  {Standard generators a_1, b_1, ..., a_h, b_h, e_1, ..., e_r (in O) of Gamma_mu =
  O^1 <w_d : d in AutMuALSubgroup(O, mu)>, the positive norm part of the image of
  Aut(O,mu) O^x in B^x/Q^x, with [a_1,b_1] ... [a_h,b_h] e_1 ... e_r scalar; see
  NormalizerPlusData.}
  gens := NormalizerPlusData(O, mu);
  return gens;
end intrinsic;

intrinsic NormalizerPlusGenerators(O::AlgQuatOrd, mu::AlgQuatOrdElt) -> SeqEnum
  {Generators (in O) of Gamma_mu; see NormalizerPlusData.}
  return NormalizerPlusGenerators(O, Algebra(O)!mu);
end intrinsic;

intrinsic NormalizerPlusEllipticElements(O::AlgQuatOrd, mu::AlgQuatOrdElt) -> SeqEnum, SeqEnum
  {The elliptic standard generators e_1, ..., e_r of Gamma_mu, one per conjugacy
  class of maximal finite cyclic subgroups, and their orders; see NormalizerPlusData.}
  _, ells, ords := NormalizerPlusData(O, mu);
  return ells, ords;
end intrinsic;




intrinsic SemidirectToNormalizer(O::AlgQuatOrd,mu::AlgQuatOrdElt,h::AlgQuatEnhElt) -> AlgQuatProjElt
  {the map from the semidirect product to the normalizer.}
  w:=(h`element[1])`element;
  x:=h`element[2];
  return Parent(h`element[1])!(w*x);
end intrinsic;



intrinsic SemidirectToNormalizerKernel(O::AlgQuatOrd,mu::AlgQuatOrdElt) -> SeqEnum 
  {return the kernel of the map from the enhanced semidirect product to N_B^x(O). 
  It is necessarily cyclic and the second value is the generator of the group}
  B:=QuaternionAlgebra(O);
  Ocirc:=EnhancedSemidirectProduct(O);
  AutFull, autmuOseq := Aut(O,mu);
  Oxcyc_cand:= [ (1/Integers()!Sqrt(Norm(a`element)))*a`element : a in autmuOseq | IsSquare(Norm(a`element)) ];
  //ker:=[ Ocirc!<x,x^-1> : x in Oxcyc ];
  Oxcyc := [x : x in Oxcyc_cand | x in O];
  ker:=[ Ocirc!<x,x^-1> : x in Oxcyc];
  assert #ker in [1,2,3];
  assert Set([ Norm(e) eq 1 : e in Oxcyc ]) eq Set([true]);
  if #ker eq 1 then 
    assert ker[1] eq Ocirc!<B!1,O!1> or ker[1] eq Ocirc!<B!1,-O!1>;
    return [ Ocirc!<B!1,O!1>,Ocirc!<B!1,-O!1> ],Ocirc!<B!1,-O!1>;
  else 
    gen:=[ e : e in ker | Order(e) eq 2*#ker ];
    assert #gen eq 1;
    gen:=gen[1];
    newker:=[ gen^i : i in [1..Order(gen)] ];
    assert #Set(newker) eq Order(gen);
    //assert its cyclic in GL4
    return newker,gen;
  end if;
end intrinsic;

intrinsic SemidirectToNormalizerKernel(O::AlgQuatOrd,mu::AlgQuatElt) -> SeqEnum 
  {return the kernel of the map form the enhanced semidirect product to N_B^x(O). 
  It is necessarily cyclic and the second value is the generator of the group}
  return SemidirectToNormalizerKernel(O,O!mu);
end intrinsic;

intrinsic NormalizerToAutmuO(O::AlgQuatOrd,mu::AlgQuatOrdElt,a::AlgQuatOrdElt) -> AlgQuatEnhElt 
  {Lift an element a of the Normalizer of O to the enhanced semidirect product, which is well defined up to 
  the kernel of this map (given by SemidirectToNormalizerKernel)}
  Ocirc:=EnhancedSemidirectProduct(O);
  AutFull,autmuOseq:=Aut(O,mu);
  ker,kergen:=SemidirectToNormalizerKernel(O,mu);


  B:=QuaternionAlgebra(O);
  BxmodQx:=QuaternionAlgebraModuloScalars(B);
  proja:=BxmodQx!(B!a);
  // a generator of O^1 or an Atkin-Lehner element has infinite order
  torsion:=Trace(B!a)^2 lt 4*Norm(B!a);
  orda:=torsion select Order(proja) else 0;

  assert a^2/Norm(a) in O;
  assert Norm(a) gt 0;
  // the first lift; any two differ by the kernel ker
  for w in autmuOseq do 
    if IsSquare(Rationals()!Abs(Norm((w`element)^-1*a))) then
      tr,c:=IsSquare(Rationals()!Abs(Norm((w`element)^-1*a)));
      x:=(1/c)*((w`element)^-1)*a;
      // a square norm ratio does not put x in O when p^2 | N: try the next w
      if not x in O then continue; end if;
      assert Norm(x) in {1,-1};
      ell:=Ocirc!<w,O!x>;
      if (not torsion) or Min([ i : i in [1..orda] | ell^i in ker]) eq orda then 
        return ell;
      end if;
    end if;
  end for;
  error Sprintf("NormalizerToAutmuO: %o has no lift to Aut(O,mu) x| O^x", a);
end intrinsic;

intrinsic NormalizerToAutmuO(O::AlgQuatOrd,mu::AlgQuatElt,a::AlgQuatElt) -> AlgQuatEnhElt 
  {Lift an element a of the Normalizer of O to the enhanced semidirect product, which is well defined up to 
  the kernel of this map (given by SemidirectToNormalizerKernel)}
  return NormalizerToAutmuO(O,O!mu,O!a);
end intrinsic;


intrinsic NormalizerToAutmuO(O::AlgQuatOrd,mu::AlgQuatElt,a::AlgQuatOrdElt) -> AlgQuatEnhElt 
  {Lift an element a of the Normalizer of O to the enhanced semidirect product, which is well defined up to 
  the kernel of this map (given by SemidirectToNormalizerKernel)}
  return NormalizerToAutmuO(O,O!mu,a);
end intrinsic;

intrinsic NormalizerToAutmuO(O::AlgQuatOrd,mu::AlgQuatOrdElt,a::AlgQuatElt) -> AlgQuatEnhElt 
  {Lift an element a of the Normalizer of O to the enhanced semidirect product, which is well defined up to 
  the kernel of this map (given by SemidirectToNormalizerKernel)}
  return NormalizerToAutmuO(O,mu,O!a);
end intrinsic;




intrinsic NormalizerPlusGeneratorsEnhanced(O::AlgQuatOrd,mu::AlgQuatOrdElt) -> Tup 
  {return generators of the positive norm elements which normalize O in the enhanced semidirect product}
  ker,kergen:=SemidirectToNormalizerKernel(O,mu);
  Ocirc:=EnhancedSemidirectProduct(O);
  return [ Ocirc!NormalizerToAutmuO(O,O!mu,O!a) : a in NormalizerPlusGenerators(O,mu) ] cat [Ocirc!kergen];
end intrinsic;

intrinsic NormalizerPlusGeneratorsEnhanced(O::AlgQuatOrd,mu::AlgQuatElt) -> Tup 
  {return generators of the positive norm elements which normalize O in the enhanced semidirect product}
  return NormalizerPlusGeneratorsEnhanced(O,O!mu);
end intrinsic;

intrinsic NormalizerPlusGeneratorsEnhanced(O::AlgQuatOrd,del::RngIntElt) -> Tup 
  {return generators of the positive norm elements which normalize O in the enhanced semidirect product}
  tr,mu:=HasPolarizedElementOfDegree(O,del);
  return NormalizerPlusGeneratorsEnhanced(O,O!mu);
end intrinsic;



intrinsic NormalizerPlusGeneratorsGL4modN(O::AlgQuatOrd,mu::AlgQuatOrdElt,N::RngIntElt) -> SeqEnum 
  {return generators of the positive norm elements which normalize O in the enhanced semidirect product}
  return [ EnhancedElementInGL4modN(g,N) : g in NormalizerPlusGeneratorsEnhanced(O,mu) ];
end intrinsic;

intrinsic NormalizerPlusGeneratorsGL4modN(O::AlgQuatOrd,mu::AlgQuatElt,N::RngIntElt) -> SeqEnum 
  {return generators of the positive norm elements which normalize O in the enhanced semidirect product}
  return [ EnhancedElementInGL4modN(g,N) : g in NormalizerPlusGeneratorsEnhanced(O,O!mu) ];
end intrinsic;


intrinsic NormalizerPlusGeneratorsGL4modN(O::AlgQuatOrd,del::RngIntElt,N::RngIntElt) -> SeqEnum 
  {return generators of the positive norm elements which normalize O in the enhanced semidirect product}
  tr,mu:=HasPolarizedElementOfDegree(O,del);
  return [ EnhancedElementInGL4modN(g,N) : g in NormalizerPlusGeneratorsEnhanced(O,mu) ];
end intrinsic;





intrinsic EnhancedEllipticElements(O::AlgQuatOrd,mu::AlgQuatOrdElt) -> SeqEnum 
  {return lifts of the elliptic elements of NormalizerPlusEllipticElements, in the same order}
  Ocirc:=EnhancedSemidirectProduct(O);
  return [ Ocirc!NormalizerToAutmuO(O,mu,a) : a in NormalizerPlusEllipticElements(O,mu) ];
end intrinsic;

intrinsic EnhancedEllipticElements(O::AlgQuatOrd,mu::AlgQuatElt) -> SeqEnum
  {return the elliptic elements of the enhanced semidirect product}

  return EnhancedEllipticElements(O,O!mu);
end intrinsic;

intrinsic EnhancedStandardGenerators(O::AlgQuatOrd,mu::AlgQuatElt) -> SeqEnum
  {Lifts of the standard generators a_1, b_1, ..., a_h, b_h, e_1, ..., e_r of
  Gamma_mu (NormalizerPlusGenerators), in the same order. Their monodromy is a
  tuple with prod [alpha_i,beta_i] prod sigma_j = 1.}
  Ocirc:=EnhancedSemidirectProduct(O);
  return [ Ocirc!NormalizerToAutmuO(O,mu,a) : a in NormalizerPlusGenerators(O,mu) ];
end intrinsic;





