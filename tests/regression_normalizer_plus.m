load "tests/test_helpers.m";

print "== regression_normalizer_plus ==";

// Elliptic points and genus of X_0(D,N)/W by Ogg's formulas, for squarefree
// N. Ported from NumberOfEllipticPoints, NumFixedPoints, NuOgg and
// GenusShimuraCurveQuotient in ShimuraQuotients.m of ShimuraCurveALQuotients.

function OggEichlerSymbol(dR, p)
  dK := FundamentalDiscriminant(dR);
  f := Isqrt(dR div dK);
  return (f mod p eq 0) select 1 else KroneckerSymbol(dK, p);
end function;

function OggNu(p, dR, D, N)
  if D mod p eq 0 then return 1 - OggEichlerSymbol(dR, p); end if;
  assert Valuation(N, p) eq 1;
  return 1 + OggEichlerSymbol(dR, p);
end function;

// points of X_0(D,N) with CM by Z[i] (q = 4) or Z[zeta_3] (q = 3)
function OggCMPoints(D, N, q)
  if N mod (q eq 4 select 4 else 9) eq 0 then return 0; end if;
  return &*[Integers() | 1 - KroneckerSymbol(-q, p) : p in PrimeDivisors(D)] *
         &*[Integers() | 1 + KroneckerSymbol(-q, p) : p in PrimeDivisors(N)];
end function;

// fixed points of w_m on X_0(D,N), m > 1
function OggFixedPoints(D, N, m)
  if m eq 2 then discs := [-4, -8];
  elif m mod 4 eq 3 then discs := [-m, -4*m];
  else discs := [-4*m];
  end if;
  return &+[ClassNumber(dR) * &*[Integers() | OggNu(p, dR, D, N) :
            p in PrimeDivisors(D*N) | m mod p ne 0] : dR in discs];
end function;

// [nu_2, nu_3, nu_4, nu_6] and the genus of X_0(D,N)/W
function OggData(D, N, W)
  e2 := OggCMPoints(D, N, 4);
  e3 := OggCMPoints(D, N, 3);
  d2 := (2 in W) select 1 else 0;
  d3 := (3 in W) select 1 else 0;
  F := &+[Integers() | OggFixedPoints(D, N, w) : w in W | w ne 1];
  nums := [2*F + (1 - 3*d2)*e2 - 2*d3*e3, (1 - d3)*e3, 2*d2*e2, 2*d3*e3];
  assert forall{n : n in nums | n mod #W eq 0};
  psi := N * &*[Rationals() | 1 + 1/p : p in PrimeDivisors(N)];
  gbig := 1 + EulerPhi(D)*psi/12 - e2/4 - e3/3;
  g := 1 + (gbig - 1)/#W - F/(2*#W);
  assert IsIntegral(g);
  return [n div #W : n in nums], Integers()!g;
end function;

function EllipticCounts(ords)
  return [#[o : o in ords | o eq e] : e in [2, 3, 4, 6]];
end function;

// order of an elliptic x in B^x/Q^x, from t^2/n = 4 cos^2(pi/e)
function TraceToOrder(x)
  r := Trace(x)^2/Norm(x);
  return r in [0, 1, 2, 3] select [2, 3, 4, 6][Index([0, 1, 2, 3], r)] else 0;
end function;

// Riemann-Hurwitz and the orders of the base, on synthetic monodromy
S3 := Sym(3);
TestAssertEq(EnhancedGenus([S3!(1,2,3), S3!(1,2)] : BaseGenus := 1), 1, "EnhancedGenus: hyperbolic monodromy does not ramify over a genus 1 base");
TestAssertEq(EnhancedGenus([S3!(1,2,3), S3!(1,2,3), S3!(1,2,3)]), 1, "EnhancedGenus: three total ramifications over P^1");
nu := EnhancedEllipticPoints([S3!(1,2), S3!(1,2,3)] : Orders := [4, 3]);
TestAssertEq([nu[2], nu[3], nu[4], nu[6]], [1, 0, 1, 0], "EnhancedEllipticPoints reads the base orders");
nu := EnhancedEllipticPoints([S3!(1,2,3), S3!(1,2), S3!(1,2), S3!(1,2,3)] : Orders := [4, 3]);
TestAssertEq([nu[2], nu[3], nu[4], nu[6]], [1, 0, 1, 0], "EnhancedEllipticPoints skips the hyperbolic monodromy");

// [a_1,b_1] ... [a_h,b_h] e_1 ... e_r
function StandardRelation(gens, h)
  B := Universe(gens);
  rel := B!1;
  for t in [1..h] do
    rel *:= gens[2*t-1]*gens[2*t]*gens[2*t-1]^-1*gens[2*t]^-1;
  end for;
  for x in gens[2*h+1..#gens] do rel *:= x; end for;
  return rel;
end function;

// Gamma_mu's elliptic counts and genus against Ogg, for every W' that occurs
cases := [<D, 1> : D in [6, 10, 14, 15, 22, 26, 35, 38]] cat [<6, 5>, <10, 3>, <15, 2>, <14, 3>];
for c in cases do
  D, N := Explode(c);
  SetSeed(1);
  O := MaximalOrder(QuaternionAlgebra(D));
  if N gt 1 then O := Order(O, N); end if;
  seenW := [];
  for del in Divisors(D*N) do
    tr, mu := HasPolarizedElementOfDegree(O, del);
    if not tr then continue; end if;
    W := AutMuALSubgroup(O, mu);
    if W in seenW then continue; end if;
    Append(~seenW, W);
    gens, ells, ords, h := NormalizerPlusData(O, mu);
    nuOgg, gOgg := OggData(D, N, W);
    TestAssertEq(<EllipticCounts(ords), h>, <nuOgg, gOgg>,
      Sprintf("D=%o N=%o W'=%o: [nu2,nu3,nu4,nu6] and genus match Ogg", D, N, W));
    TestAssertEq([TraceToOrder(x) : x in ells], ords,
      Sprintf("D=%o N=%o W'=%o: each elliptic element has its stated order", D, N, W));
    TestAssert(forall{x : x in gens cat ells | x in O and Norm(x) gt 0},
      Sprintf("D=%o N=%o W'=%o: generators and elliptic elements lie in O, positive norm", D, N, W));
    TestAssert(#gens eq 2*h + #ords and gens[2*h+1..#gens] eq ells and IsScalar(StandardRelation(gens, h)),
      Sprintf("D=%o N=%o W'=%o: the generators satisfy the relation of Gamma_mu", D, N, W));
  end for;
  TestAssert(#seenW gt 0, Sprintf("D=%o N=%o has a polarized element", D, N));
end for;

// W = 1: Gamma = O^1, compared with Signature(FuchsianGroup(O)) by the guard
// inside GammaData, and here against Ogg
for c in [<6, 1>, <10, 1>, <14, 3>] do
  D, N := Explode(c);
  O := MaximalOrder(QuaternionAlgebra(D));
  if N gt 1 then O := Order(O, N); end if;
  _, _, ords, h := GammaData(O, [1]);
  sig := Signature(FuchsianGroup(O));
  TestAssertEq(<h, ords>, <sig[1], Sort(sig[2])>, Sprintf("D=%o N=%o W=1: genus and orders match Signature", D, N));
  nuOgg, gOgg := OggData(D, N, [1]);
  TestAssertEq(<EllipticCounts(ords), h>, <nuOgg, gOgg>, Sprintf("D=%o N=%o W=1: match Ogg", D, N));
end for;

// W' when p^2 | N: on 14.126 = 14 * 9 in degree 1, Aut(O,mu) holds an element
// of norm 9*14 that lies in w_14 Q^x O^x, not in w_126 Q^x O^x. Check W' against
// the definition: w * w_d^-1 in Q^x O^x for some w in Aut(O,mu).
SetSeed(1);
O := Order(MaximalOrder(QuaternionAlgebra(14)), 9);
_, mu := HasPolarizedElementOfDegree(O, 1);
W := AutMuALSubgroup(O, mu);
TestAssertEq(W, [1, 14], "14.126 degree 1: W' = [1, 14]");
_, seq := Aut(O, mu);
Wdef := {};
for w in seq do
  for d in ALNorms(O) do
    y := w`element * AtkinLehnerElement(O, d)^-1;
    ok, r := IsSquare(Abs(Norm(y)));
    if ok and y/r in O then Include(~Wdef, d); end if;
  end for;
end for;
TestAssertEq(W, Sort(SetToSequence(Wdef)), "14.126 degree 1: W' is the set of classes w_d Q^x O^x of Aut(O,mu)");

// Majorant lattice of O, to search for conjugators below.
function MajorantLattice(O)
  B := Algebra(O);
  bas := [B!b : b in ZBasis(O)];
  M := Matrix(Rationals(), 4, 4, [Norm(x+y) - Norm(x) - Norm(y) : x, y in bas]);
  Dg, T := OrthogonalizeGram(M);
  A := Transpose(T)^-1;
  Maj := A * DiagonalMatrix([Abs(Dg[i,i]) : i in [1..4]]) * Transpose(A);
  den := LCM([Denominator(c) : c in Eltseq(Maj)]);
  return LatticeWithGram(ChangeRing(den*Maj, Integers())), bas;
end function;

// D = 6: the old hard-coded elliptic elements
SetSeed(1);
O := MaximalOrder(QuaternionAlgebra(6));
B := Algebra(O);
tr, mu := HasPolarizedElementOfDegree(O, 1);
W := AutMuALSubgroup(O, mu);
_, ells, ords := NormalizerPlusData(O, mu);
TestAssertEq(ords, [2, 4, 6], "D=6: one elliptic class each of orders 2, 4, 6");
TestAssert(IsScalar(&*ells), "D=6: e2 e4 e6 is scalar");
B6<i6,j6> := QuaternionAlgebra<Rationals() | -1, 3>;
_, map := IsIsomorphic(B6, B : Isomorphism := true);
old := [B!map(a) : a in [3*i6 + i6*j6, 1 + i6, 3 + 3*i6 + j6 + i6*j6]];
// the triple of orders 2, 4, 6 with product one is rigid: ours is the old
// one up to simultaneous conjugation in Gamma_mu
TestAssert(IsScalar(&*old), "D=6: the old e2 e4 e6 is scalar");
L, bas := MajorantLattice(O);
found := false;
for v in ShortVectors(L, 20000) do
  a := &+[v[1][i]*bas[i] : i in [1..4]];
  if not (Norm(a) in W and forall{x : x in bas | a*x*a^-1 in O}) then continue; end if;
  if forall{k : k in [1..3] | IsScalar(a*ells[k]*a^-1*old[k]^-1)} then found := true; break; end if;
end for;
TestAssert(found, "D=6: (e2, e4, e6) is conjugate in Gamma_mu to the old triple");

// The caller's random state is left alone
states := [];
for s in [1, 7] do
  SetSeed(1);
  O := MaximalOrder(QuaternionAlgebra(10));
  _, mu := HasPolarizedElementOfDegree(O, 1);
  SetSeed(s);
  _ := Random(100);
  s0, c0 := GetSeed();
  _ := NormalizerPlusData(O, mu);
  s1, c1 := GetSeed();
  Append(~states, <s0, c0> eq <s1, c1>);
end for;
TestAssert(states eq [true, true], "NormalizerPlusData restores the global random state");
