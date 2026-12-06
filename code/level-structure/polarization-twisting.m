declare type QuaternionLatticeData;
declare attributes QuaternionLatticeData: D, N, Q, O, L, Ldual, Qinv, basis_L, disc_grp, to_disc;

function get_lattice_data(D, N, O)
    B := QuaternionAlgebra(D);
    O_max := MaximalOrder(B);
    basis_O := Basis(O);
    L_space := Kernel(Transpose(Matrix(Integers(),[[Trace(x) : x in basis_O]])));
    basis_L := [&+[b[i]*basis_O[i] : i in [1..4]] : b in Basis(L_space)];
    BM_L := Matrix([Eltseq(b) : b in basis_L]);
    Q := Matrix([[Norm(x+y)-Norm(x)-Norm(y) : y in basis_L] : x in basis_L]);
    BM_Ldual := Q^(-1)*BM_L;
    // L := LatticeWithGram(Q : CheckPositive := false);
    // return L;
    denom := Denominator(BM_Ldual);
    // We are modifying it to be always with respect to the basis of L.
    // Ldual := RSpaceWithBasis(ChangeRing(denom*BM_Ldual,Integers()));
    Ldual := RSpaceWithBasis(ChangeRing(denom*Q^(-1), Integers()));
    // L := RSpaceWithBasis(ChangeRing(denom*BM_L,Integers()));
    L := RSpaceWithBasis(ScalarMatrix(3,denom));
    disc_grp, to_disc := Ldual / L;
    return L, Ldual, disc_grp, to_disc, Q^(-1), Q, O, basis_L;
end function;

intrinsic ShimuraCurveLattice(D::RngIntElt, N::RngIntElt, O::AlgQuatOrd) -> QuaternionLatticeData
{Return the quaternion lattice data for the lattice of trace zero elements in the
 Eichler order of level N in the quaternion algebra of discriminant D.}
    L, Ldual, disc_grp, to_disc, Qinv, Q, O, basis_L := get_lattice_data(D,N,O);
    data := New(QuaternionLatticeData);
    data`D := D;
    data`N := N;
    data`L := L;
    data`Ldual := Ldual;
    data`Q := Q;
    data`Qinv := Qinv;
    data`O := O;
    data`basis_L := basis_L;
    data`disc_grp := disc_grp;
    data`to_disc := to_disc;
    return data;
end intrinsic;

intrinsic FindLambda(Q::AlgMatElt, d::RngIntElt, Order::AlgQuatOrd, basis_L::SeqEnum : bound := 10)-> BoolElt, ModTupRngElt
{.}
    require d gt 0: "d must be positive";

    Q := ChangeRing(Q, Integers());
    n := Nrows(Q);
    idxs := CartesianPower([-bound..bound], n);
    for idx in idxs do
        v := Vector([idx[j] : j in [1..n]]);
        v := ChangeRing(v, BaseRing(Q));
        if (v*Q,v) eq 2*d then
            // checking whether this is an optimal embedding of the order of discriminant d
            elt := &+[v[i]*basis_L[i] : i in [1..#basis_L]];
            if d mod 4 ne 3 then
                assert d mod 4 eq 0;
                if elt/2 in Order then
                    return true, v;
                end if;
            end if;
            // d mod 4 eq 3
            if (1+elt)/2 in Order then
                return true, v;
            end if;
        end if;
    end for;
    return false, _;
end intrinsic;

// Does x^2 - t*x + nn have a root modulo q?
function has_root_mod(t, nn, q)
  R := Integers(q);
  return exists{r : r in R | r^2 - t*r + nn eq 0};
end function;

// Does an element with minimal polynomial x^2 - t*x + nn lie in some Eichler
// order of the level of O, locally at each prime dividing the level?
function embeds_at_level(O, t, nn)
  M := Discriminant(O) div Discriminant(QuaternionAlgebra(O));
  return forall{pe : pe in Factorization(M) | has_root_mod(t, nn, pe[1]^pe[2])};
end function;

// Data for listing x in the lattice spanned by bas (inside B^0) by the
// majorant |a|x^2+|b|y^2+|ab|z^2 of the standard form of B.
function norm_search_data(B, bas)
  a, b, _, toS := StandardForm(B);
  wt := [Rationals() | 1, Abs(a), Abs(b), Abs(a*b)];
  co := [Eltseq(toS(x)) : x in bas];
  G := Matrix(Rationals(), 3, 3,
              [&+[wt[l]*co[r][l]*co[s][l] : l in [1..4]] : r, s in [1..3]]);
  dd := LCM([Denominator(c) : c in Eltseq(G)]);
  G := ChangeRing(dd*G, Integers());
  _, T := LLLGram(G);
  bas := [&+[T[r][c]*bas[c] : c in [1..3]] : r in [1..3]];
  G := T*G*Transpose(T);
  // In coordinates v = (v1, w): nrd(v) = A*v1^2 + (l . w)*v1 + nrd(w).
  A := Integers()!Norm(bas[1]);
  l := [Integers()!(Norm(bas[1]+bas[r]) - A - Norm(bas[r])) : r in [2,3]];
  // Projection of the majorant ellipsoid to w: the Schur complement of G[1,1].
  S := Matrix(Rationals(), 2, 2, [G[r][c] - G[r][1]*G[1][c]/G[1][1] : r, c in [2,3]]);
  sd := Denominator(S);
  W := LatticeWithGram(ChangeRing(sd*S, Integers()));
  // nrd(w1*bas[2] + w2*bas[3]) = n[1]*w1^2 + n[2]*w1*w2 + n[3]*w2^2.
  n := [Integers() | Norm(bas[2]), Trace(bas[2]*Conjugate(bas[3])), Norm(bas[3])];
  return <bas, G, dd, A, l, W, sd, toS, n>;
end function;

// All x of reduced norm m with lo < majorant <= hi, one of each pair +-x,
// signed so that the first nonzero standard coordinate is positive, sorted
// by majorant and then by standard coordinates: tuples <majorant, coords, x>.
// lo is -1 or the hi of the previous call, whose second return value
// (the solutions found beyond its hi) is passed back as pending.
function elements_of_norm(data, m, lo, hi, pending)
  bas, G, dd, A, l, W, sd, toS, n := Explode(data);
  // The projection of the majorant to w bounds it below, so only w projecting
  // into (lo, hi] are new; one of w and -w suffices (-w gives the negatives).
  E := lo lt 0 select [Integers() | 0, 0] else [Integers() | ];
  lower := Max(1, Floor(sd*dd*lo) + 1);
  upper := Floor(sd*dd*hi);
  if lower le upper then E cat:= Eltseq(ShortVectorsMatrix(W, lower, upper)); end if;
  sols := [s : s in pending | s[1] le hi];
  later := [s : s in pending | s[1] gt hi];
  // Integer arithmetic only: this loop sees every vector of W up to hi.
  for i in [1..#E by 2] do
    w1 := E[i]; w2 := E[i+1];
    bq := l[1]*w1 + l[2]*w2;
    dq := bq^2 - 4*A*(n[1]*w1^2 + n[2]*w1*w2 + n[3]*w2^2 - m);
    if dq lt 0 then continue; end if;
    ok, sq := IsSquare(dq);
    if not ok then continue; end if;
    // For w = 0 the two roots give x and -x: keep one.
    for r in (w1 eq 0 and w2 eq 0) select {sq} else {-bq + sq, -bq - sq} do
      if r mod (2*A) ne 0 then continue; end if;
      v := Vector(Integers(), [r div (2*A), w1, w2]);
      if IsZero(v) then continue; end if;
      mj := (v*G, v)/dd;
      x := v[1]*bas[1] + w1*bas[2] + w2*bas[3];
      c := Eltseq(toS(x));
      if c[Min([l : l in [1..4] | c[l] ne 0])] lt 0 then
        x := -x; c := [-z : z in c];
      end if;
      if mj le hi then Append(~sols, <mj, c, x>); else Append(~later, <mj, c, x>); end if;
    end for;
  end for;
  Sort(~sols, func<s1, s2 | s1[1] ne s2[1] select (s1[1] lt s2[1] select -1 else 1)
              else (s1[2] lt s2[2] select -1 else (s1[2] eq s2[2] select 0 else 1))>);
  return sols, later;
end function;

// The element of reduced norm m in the lattice spanned by bas (inside B^0)
// that is least for the majorant, ties broken on standard coordinates; its
// sign makes the first one positive. Returns false if none has majorant at
// most maxnorm (0 means no limit).
function least_element_of_norm(B, bas, m, maxnorm)
  data := norm_search_data(B, bas);
  // The majorant bounds |nrd| termwise, so a solution has majorant >= m.
  lo := -1;
  hi := 2*m;
  pending := [];
  while true do
    if maxnorm ne 0 then hi := Min(hi, maxnorm); end if;
    sols, pending := elements_of_norm(data, m, lo, hi, pending);
    if #sols gt 0 then return true, sols[1][3]; end if;
    if maxnorm ne 0 and hi ge maxnorm then break; end if;
    lo := hi;
    hi := 2*hi;
  end while;
  return false, _;
end function;

// Basis of {x in span(bas) : the O-coordinates of x*y are integral at p,
// for each <p, ys> in conds}, as elements of B (bas spans a lattice in O).
function sublattice_by_conditions(O, bas, conds)
  B := QuaternionAlgebra(O);
  BM := Matrix(Rationals(), [Eltseq(B!b) : b in Basis(O)])^-1;
  A := ZeroMatrix(Rationals(), #bas, 0);
  for pc in conds do
    Ap := Matrix(Rationals(), [&cat[Eltseq(Vector(Eltseq(x*y))*BM) : y in pc[2]] : x in bas]);
    den := Denominator(Ap);
    // Clearing the prime-to-p part of the denominator keeps only p-integrality.
    A := HorizontalJoin(A, (den div pc[1]^Valuation(den, pc[1]))*Ap);
  end for;
  den := Denominator(A);
  Ai := ChangeRing(den*A, Integers());
  Kr := KernelMatrix(VerticalJoin(Ai, ScalarMatrix(Integers(), Ncols(Ai), den)));
  H := HermiteForm(Submatrix(Kr, 1, 1, Nrows(Kr), #bas));
  error if Rank(H) ne 3, "sublattice_by_conditions: expected a lattice of rank 3, got", Rank(H);
  return [&+[H[r][c]*bas[c] : c in [1..#bas]] : r in [1..Rank(H)]];
end function;

// O Eichler of non-squarefree level M in indefinite B. At p^e || M,
// N(O_p) = Q_p^* <O_p^*, w> with O_p w = Diff_p the different, so a pure mu
// in O normalizes O with mu^2 = -n iff locally mu is in Diff_p (v_p(n) = e)
// or in p^k O_p^* (v_p(n) = 2k). Returns whether such mu exists, and if so
// the lattice of mu in O^0 lying in Diff_p wherever v_p(n) = e: by Eichler
// (type number 1) it has an element of norm n, and every such one normalizes O.
function nonsqf_normalizing_lattice(O, L0, n, d)
  B := QuaternionAlgebra(O);
  disc := Discriminant(O);
  // At p not dividing disc, mu is in Q_p^* O_p^*, so v_p(n) must be even.
  if exists{p : p in PrimeDivisors(d) | disc mod p ne 0} then return false, _; end if;
  bO := [B!b : b in Basis(O)];
  T := Matrix(Rationals(), 4, 4, [Trace(x*y) : x, y in bO]);
  dual := [&+[Ti[k]*bO[k] : k in [1..4]] : Ti in Rows(T^-1)];
  conds := [];
  for pe in Factorization(disc div Discriminant(B)) do
    p, e := Explode(pe);
    if d mod p ne 0 then
      // mu O^# in O at p, i.e. mu in Diff_p; it exists locally.
      // For even e the p^(e/2) O_p^* branch is omitted on purpose: Diff_p
      // already gives a mu, and S need not be largest (see the docstring).
      Append(~conds, <p, dual>);
    elif IsEven(e) or not has_root_mod(0, n div p^(e+1), p^e) then
      return false, _;
    else
      // mu = p^k nu with nu in O_p^* pure, k = (e+1)/2.
      Append(~conds, <p, [B!1/p^((e+1) div 2)]>);
    end if;
  end for;
  return true, sublattice_by_conditions(O, L0, conds);
end function;

///////////////////////////////////////////////////////////////////////////
// Isomorphism classes of polarized orders (O, +-mu) of a given degree.
// Here O is an Eichler order of squarefree level N in an indefinite division
// algebra B of discriminant D. Then mu normalizes O iff mu = deg*nu with nu
// in O pure of reduced norm m = DN/deg, and the classes are the orbits of
// N_{B^x}(O) acting on +-nu by conjugation.
///////////////////////////////////////////////////////////////////////////

POLARIZED_CLASS_RF := recformat< k : RngIntElt, deg : RngIntElt, nu, mu,
  disc_S : RngIntElt, Q : SeqEnum, g : SeqEnum, is_twisting : BoolElt,
  num_pollack : RngIntElt, aut_size : RngIntElt, aut_norms : SetEnum >;

declare attributes AlgQuatOrd: polarized_classes;

// Z-basis of {x in O : f(x) = 0} for a Q-linear f: B -> B.
function pc_kernel(O, f)
  B := QuaternionAlgebra(O);
  bas := [B!b : b in Basis(O)];
  M := Matrix(Rationals(), [Eltseq(f(b)) : b in bas]);
  d := LCM([Denominator(x) : x in Eltseq(M)]);
  K := KernelMatrix(ChangeRing(d*M, Integers()));
  return [&+[K[r][c]*bas[c] : c in [1..4]] : r in [1..Nrows(K)]];
end function;

// x O x^-1 is an order of the same discriminant, so inclusion is equality.
function pc_normalizes(O, x)
  B := QuaternionAlgebra(O);
  xi := x^-1;
  return forall{b : b in Basis(O) | x*(B!b)*xi in O};
end function;

// The x in O, up to sign, with nu1*x = eps*x*nu2 and |nrd x| <= bnd. They form
// a rank 2 lattice (nu1, eps*nu2 are conjugate in B) on which nrd is definite.
function pc_transporters(O, nu1, nu2, eps, bnd)
  K := pc_kernel(O, func<x | nu1*x - eps*x*nu2>);
  assert #K eq 2;
  a := Integers()!Norm(K[1]); c := Integers()!Norm(K[2]);
  b := Integers()!Trace(K[1]*Conjugate(K[2]));
  s := Sign(a);
  G := Matrix(Integers(), 2, 2, [2*s*a, s*b, s*b, 2*s*c]);
  return [Eltseq(sv[1])[1]*K[1] + Eltseq(sv[1])[2]*K[2]
          : sv in ShortVectors(LatticeWithGram(G), 2*bnd)];
end function;

// The primitive elements of O normalizing O have |nrd| dividing DN, so these
// are all the g in N(O) up to Q^x with g^-1 nu1 g = eps*nu2.
function pc_normalizing_transporters(O, nu1, nu2, eps, DN)
  return [x : x in pc_transporters(O, nu1, nu2, eps, DN)
          | DN mod (Integers()!Abs(Norm(x))) eq 0 and pc_normalizes(O, x)];
end function;

// Is +-nu2 conjugate to +-nu1 under N_{B^x}(O)?
function pc_normalizer_conjugate(O, nu1, nu2, DN)
  return exists{eps : eps in [1, -1]
                | #pc_normalizing_transporters(O, nu1, nu2, eps, DN) gt 0};
end function;

// Aut_{+-nu}(O) = {g in N(O)/Q^x : g nu g^-1 = +-nu}: its size, its image in
// W = N(O)/Q^x O^x as the set of |nrd g|, and whether some g anticommutes.
function pc_aut_data(O, nu, DN)
  com := pc_normalizing_transporters(O, nu, nu, 1, DN);
  anti := pc_normalizing_transporters(O, nu, nu, -1, DN);
  return #com + #anti, {Integers() | Abs(Norm(x)) : x in com cat anti}, #anti gt 0;
end function;

// The SL2-reduced form of [a,b,c] or of [a,-b,c], whichever is less: a
// GL2(Z)-reduction of the binary form.
function pc_gl2_reduced(a, b, c)
  F := BinaryQuadraticForms(b^2 - 4*a*c);
  s1 := Eltseq(ReducedForm(F![a, b, c]));
  s2 := Eltseq(ReducedForm(F![a, -b, c]));
  return s1 le s2 select s1 else s2;
end function;

// The invariant <disc S, Q, g> of +-nu, constant on N(O)-classes:
// S = O meet Q(nu); Q = -nrd on O_- = {x in O : x nu = -nu x}, GL2-reduced;
// g = 2s+t for the (s,t) with (1 + s*u + t*v)/2 in O, (u,v) a basis of O_-
// with Gram matrix Q, least over such bases, and g = 0 if there is none.
function pc_invariant(O, nu, m)
  B := QuaternionAlgebra(O);
  dS := (m mod 4 eq 3 and (1 + nu)/2 in O) select -m else -4*m;
  K := pc_kernel(O, func<x | x*nu + nu*x>);
  assert #K eq 2;
  a := -Integers()!Norm(K[1]); c := -Integers()!Norm(K[2]);
  b := -Integers()!Trace(K[1]*Conjugate(K[2]));
  red := pc_gl2_reduced(a, b, c);
  // q(w) = -nrd(w[1]*K[1] + w[2]*K[2]) and its polar form.
  q := func<w | a*w[1]^2 + b*w[1]*w[2] + c*w[2]^2>;
  bl := func<w1, w2 | 2*a*w1[1]*w2[1] + b*(w1[1]*w2[2] + w1[2]*w2[1]) + 2*c*w1[2]*w2[2]>;
  G := Matrix(Integers(), 2, 2, [2*a, b, b, 2*c]);
  svs := [Eltseq(sv[1]) : sv in ShortVectors(LatticeWithGram(G), 2*red[3])];
  svs cat:= [[-w[1], -w[2]] : w in svs];
  g := -1;
  for wu in svs, wv in svs do
    if q(wu) ne red[1] or q(wv) ne red[3] or Abs(wu[1]*wv[2] - wu[2]*wv[1]) ne 1
       or Abs(bl(wu, wv)) ne Abs(red[2]) then continue; end if;
    u := wu[1]*K[1] + wu[2]*K[2]; v := wv[1]*K[1] + wv[2]*K[2];
    bits := [2*s + t : s, t in [0, 1] | (1 + s*u + t*v)/2 in O];
    assert #bits le 1;
    gb := #bits eq 0 select 0 else bits[1];
    g := g lt 0 select gb else Min(g, gb);
  end for;
  assert g ge 0;
  return <dS, red, g>;
end function;

// The Eichler symbol (S/p) of the order S of discriminant dS: 1 when p
// divides the conductor of S, the Kronecker symbol of the field otherwise.
function pc_eichler_symbol(dS, p)
  dK := FundamentalDiscriminant(dS);
  if (dS div dK) mod p eq 0 then return 1; end if;
  return KroneckerSymbol(dK, p);
end function;

// Eichler's number of O^x-classes of optimal embeddings S -> O.
function pc_embedding_number(dS, D, N)
  h := ClassNumber(BinaryQuadraticForms(dS));
  return h * &*[Integers() | 1 - pc_eichler_symbol(dS, p) : p in PrimeDivisors(D)]
           * &*[Integers() | 1 + pc_eichler_symbol(dS, p) : p in PrimeDivisors(N)];
end function;

// Order on classes: |disc S| ascending, then Q, then g.
function pc_key_cmp(k1, k2)
  if k1[1] ne k2[1] then return Abs(k1[1]) - Abs(k2[1]); end if;
  if k1[2] ne k2[2] then return k1[2] lt k2[2] select -1 else 1; end if;
  return k1[3] - k2[3];
end function;

function pc_in_scope(O)
  B := QuaternionAlgebra(O);
  D := Discriminant(B);
  return D gt 1 and not IsDefinite(B) and IsEichler(O)
         and IsSquarefree(Discriminant(O));
end function;

// The discriminants of S = O meet Q(nu) for nu pure of reduced norm m, by
// increasing |disc S| (m is squarefree, so S is Z[nu] or the maximal order).
function pc_discs(m)
  return (m mod 4 eq 3) select [-m, -4*m] else [-4*m];
end function;

// The default SearchBound, a real limit: the largest representative majorant
// over disc(O)^3 grows with disc(O) (0.25 to 5.9 across 100-wide bands below
// 1000, 5.9 at 791.791.1.14), so it may stop a correct search well past 1000.
function pc_default_bound(DN)
  return 2^6*DN^3;
end function;

// The classes of +-nu, nu in O pure of reduced norm m = DN/deg with disc S =
// dS, as tuples <invariant, nu, aut size, aut norms, twisting, num_pollack>.
// nu is listed by majorant up to bound until the classes hold Eichler's
// count for dS (plus excess, for testing the guard) of O^x-classes of +-nu.
function pc_classes_of_disc(O, deg, dS, bound, excess)
  B := QuaternionAlgebra(O);
  D := Discriminant(B);
  DN := Discriminant(O);
  m := DN div deg;
  if not assigned O`polarized_classes then
    O`polarized_classes := AssociativeArray();
  end if;
  cache := bound eq pc_default_bound(DN) and excess eq 0;
  if cache and IsDefined(O`polarized_classes, [deg, dS]) then
    return O`polarized_classes[[deg, dS]];
  end if;
  // O^x-classes of nu, one per optimal embedding of S into O; nu and -nu are
  // never O^x-conjugate, so T counts the O^x-classes of +-nu.
  T2 := pc_embedding_number(dS, D, DN div D);
  assert IsEven(T2);
  T := T2 div 2 + excess;
  found := [];
  bO := [B!b : b in Basis(O)];
  K0 := KernelMatrix(Matrix(Integers(), 4, 1, [Integers()!Trace(y) : y in bO]));
  bas := [&+[K0[i][j]*bO[j] : j in [1..4]] : i in [1..3]];
  // For dS = -m, nu = 2w - 1 with w in O of trace 1: the elements of norm m
  // in Z*(2*w0 - 1) + 2*O^0 (in its even coset nrd is 0 mod 4).
  odd := dS eq -m;
  if odd and exists(w0){y : y in bO | IsOdd(Integers()!Trace(y))} then
    w0 := w0 - (Integers()!Trace(w0) - 1) div 2;
    H := HermiteForm(Matrix(Integers(), [Eltseq(O!(2*w0 - 1))] cat [Eltseq(O!(2*x)) : x in bas]));
    bas := [&+[H[i][j]*bO[j] : j in [1..4]] : i in [1..3]];
  elif odd then
    assert T2 eq 0;
    return [];
  end if;
  total := 0;
  if T gt 0 then
    data := norm_search_data(B, bas);
    r := #PrimeDivisors(DN);
    lo := -1;
    hi := 2*m;
    pending := [];
    while total lt T do
      // The search terminates with a correct count, but may need more than
      // bound: then it errs rather than return fewer classes.
      if lo ge bound then
        error Sprintf("PolarizedOrderClasses: the search reached majorant %o (SearchBound) having found %o of Eichler's count of %o O^x-classes of +-mu of degree %o with disc S = %o; raise SearchBound",
                      bound, total, T, deg, dS);
      end if;
      hi := Min(hi, bound);
      // A class is entered at its first element in this order, its least.
      sols, pending := elements_of_norm(data, m, lo, hi, pending);
      for s in sols do
        nu := s[3];
        if not odd and m mod 4 eq 3 and (1 + nu)/2 in O then continue; end if;
        inv := pc_invariant(O, nu, m);
        assert inv[1] eq dS;
        if exists{c : c in found | c[1] eq inv and pc_normalizer_conjugate(O, c[2], nu, DN)} then
          continue;
        end if;
        size, norms, tw := pc_aut_data(O, nu, DN);
        // Orbit-stabilizer: W permutes the O^x-classes of +-nu in this class.
        npol := 2^r div #norms;
        Append(~found, <inv, nu, size, norms, tw, npol>);
        total +:= npol;
        if total ge T then break; end if;
      end for;
      lo := hi;
      hi := 2*hi;
    end while;
  end if;
  if total ne T then
    error "PolarizedOrderClasses: polarized order classes exceed Eichler's count";
  end if;
  Sort(~found, func<c1, c2 | pc_key_cmp(c1[1], c2[1])>);
  if cache then O`polarized_classes[[deg, dS]] := found; end if;
  return found;
end function;

intrinsic PolarizedOrderClasses(O::AlgQuatOrd, deg::RngIntElt : SearchBound := 0, CountExcess := 0) -> SeqEnum[Rec]
{The isomorphism classes of polarized orders (O, +-mu) of degree deg, i.e. the
 N_(B^x)(O)-conjugacy classes of +-mu with mu in O, mu^2 = -deg*disc(O) and
 mu normalizing O. O must be a maximal order or an Eichler order of squarefree
 level in an indefinite division algebra over Q: then mu = deg*nu with nu in O
 pure of reduced norm m = disc(O)/deg, which fails at non-squarefree level.
 Each class is a record with fields k (its index), deg, nu, mu = deg*nu,
 disc_S (of S = O meet Q(nu)), Q (the GL2-reduced form -nrd on the elements
 of O anticommuting with nu), g (as in the label documentation: [] or [s,t]),
 is_twisting, num_pollack (the number of O^x-classes of +-mu it contains),
 aut_size and aut_norms (the size of Aut_(+-mu)(O) and its image in
 N(O)/Q^x O^x as the set of |nrd|). Classes are sorted by |disc_S|, then Q,
 then g; this order and the representative nu (the least element of the class
 for the majorant of StandardForm(B), then standard coordinates, with its
 first nonzero coordinate positive) do not depend on the basis of O. For each
 disc_S the search stops when the classes found contain Eichler's count of
 optimal embeddings, which certifies that none is missing; it is an error if
 two classes have the same (disc_S, Q, g), or if the count is not met up to
 majorant SearchBound (0 means 2^6*disc(O)^3, about 10 times past the
 largest representative for disc(O) < 1000; it is a real limit, which may stop
 a correct search for disc(O) well above 1000: raise it then). CountExcess,
 for testing the bound only, is added to each count.}
  require deg ge 1: "deg must be positive";
  require pc_in_scope(O):
    "O must be a maximal or Eichler order of squarefree level in an indefinite division algebra";
  require SearchBound ge 0 and CountExcess ge 0: "SearchBound and CountExcess must be nonnegative";
  DN := Discriminant(O);
  if DN mod deg ne 0 then return []; end if;
  bound := SearchBound eq 0 select pc_default_bound(DN) else SearchBound;
  found := &cat[pc_classes_of_disc(O, deg, dS, bound, CountExcess) : dS in pc_discs(DN div deg)];
  for i in [2..#found] do
    require pc_key_cmp(found[i-1][1], found[i][1]) ne 0:
      "two classes of polarized orders have the same invariant (disc_S, Q, g)";
  end for;
  res := [];
  for i in [1..#found] do
    c := found[i];
    g := c[1][3] eq 0 select [Integers() | ] else [c[1][3] div 2, c[1][3] mod 2];
    Append(~res, rec< POLARIZED_CLASS_RF | k := i, deg := deg, nu := c[2], mu := deg*c[2],
      disc_S := c[1][1], Q := c[1][2], g := g, is_twisting := c[5],
      num_pollack := c[6], aut_size := c[3], aut_norms := c[4] >);
  end for;
  return res;
end intrinsic;

intrinsic PolarizedOrderClass(O::AlgQuatOrd, mu::AlgQuatElt) -> Rec
{The class (a record as returned by PolarizedOrderClasses) of the polarized
 order (O, +-mu), for O as in PolarizedOrderClasses and mu in O normalizing O
 with mu^2 = -deg*disc(O).}
  require pc_in_scope(O):
    "O must be a maximal or Eichler order of squarefree level in an indefinite division algebra";
  DN := Discriminant(O);
  ok, n := IsScalar(mu^2);
  require ok and n lt 0 and IsIntegral(-n/DN): "mu^2 must be -deg*disc(O)";
  deg := Integers()!(-n/DN);
  nu := mu/deg;
  require nu in O and pc_normalizes(O, mu): "mu must normalize O";
  inv := pc_invariant(O, nu, DN div deg);
  for c in PolarizedOrderClasses(O, deg) do
    if <c`disc_S, c`Q, #c`g eq 0 select 0 else 2*c`g[1] + c`g[2]> eq inv
       and pc_normalizer_conjugate(O, c`nu, nu, DN) then
      return c;
    end if;
  end for;
  error "mu lies in no class of polarized orders: Eichler's count is wrong";
end intrinsic;

intrinsic PolarizedOrderClass(O::AlgQuatOrd, mu::AlgQuatOrdElt) -> Rec
{As PolarizedOrderClass(O, mu) for mu in B.}
  return PolarizedOrderClass(O, QuaternionAlgebra(O)!mu);
end intrinsic;

intrinsic HasPolarizedElementOfDegree(O::AlgQuatOrd,d::RngIntElt : SearchBound := 0) -> BoolElt, AlgQuatElt
  {return an element mu of O such that mu^2 + d*disc(O) = 0 if it exists.
  For a fixed presentation of B (the majorant comes from StandardForm(B)),
  the answer depends only on O as a lattice. The mu returned normalizes O.
  B is assumed indefinite. On a maximal or Eichler order of squarefree level
  in an indefinite division algebra, mu is the representative of class k = 1
  of PolarizedOrderClasses(O, d): mu = d*nu with nu in O (every normalizing
  mu has this form), mu has the largest S = O meet Q(mu), and false means no
  such mu exists; only the classes with that S are listed, and SearchBound
  is passed to their search (an error asks to raise it). On an Eichler order
  of non-squarefree level, false also means that no such mu exists: only the
  least-majorant nu of each candidate is tested, and if none normalizes O,
  mu is the least-majorant element of norm d*disc(O) in a sublattice of O
  all of whose such elements normalize O; the S returned need not be the
  largest. On a non-Eichler order candidates not normalizing O are skipped
  and each search is capped, so false may mean only "not found".}
  assert IsSquarefree(d);
  require SearchBound ge 0: "SearchBound must be nonnegative";
  disc := Discriminant(O);
  B := QuaternionAlgebra(O);
  n := d*disc;
  Rx<x> := PolynomialRing(Rationals());
  if not IsSplittingField(NumberField(x^2 + n), B) then
    return false, _;
  end if;
  if pc_in_scope(O) then
    // Class 1 has the least |disc S| that has a class: list only that one.
    if disc mod d ne 0 then return false, _; end if;
    for dS in pc_discs(disc div d) do
      bound := SearchBound eq 0 select pc_default_bound(disc) else SearchBound;
      found := pc_classes_of_disc(O, d, dS, bound, 0);
      if #found gt 0 then return true, d*found[1][2]; end if;
    end for;
    return false, _;
  end if;
  // Over an Eichler order local embeddability implies global (Eichler), so
  // the search below terminates. On a non-Eichler order the local filter is
  // skipped and each search is capped: it may miss mu or the largest S.
  eichler := IsEichler(O);
  // Squarefree level: mu normalizes O iff mu = d*nu, nu in O pure, so f = d.
  sqf := eichler and IsSquarefree(disc div Discriminant(B));
  bO := Basis(O);
  K := KernelMatrix(Matrix(Integers(), 4, 1, [Integers()!Trace(y) : y in bO]));
  L0 := [&+[K[r][c]*bO[c] : c in [1..4]] : r in [1..3]];
  if eichler and not sqf then
    ok, Lam := nonsqf_normalizing_lattice(O, L0, n, d);
    if not ok then return false, _; end if;
  end if;
  // mu = f*nu with nu in O of trace 0, or nu = 2w - 1 with w in O of trace 1;
  // candidates by increasing |disc|, so on an Eichler order of squarefree
  // level the first that occurs gives the largest S.
  cands := [];
  for f in [f : f in Divisors(n) | n mod f^2 eq 0 and (not sqf or f eq d)] do
    m := n div f^2;
    if m mod 4 eq 3 then Append(~cands, <m, f, 1>); end if;
    Append(~cands, <4*m, f, 0>);
  end for;
  Sort(~cands, func<c1, c2 | c1[1] - c2[1]>);
  for c in cands do
    m := n div c[2]^2;
    t := c[3];
    if eichler and not embeds_at_level(O, t, t eq 1 select (1+m) div 4 else m) then
      continue;
    end if;
    if t eq 0 then
      bas := L0;
    else
      // 2w - 1 runs over the odd coset of Z*(2*w0 - 1) + 2*O^0.
      if not exists(w0){y : y in bO | IsOdd(Integers()!Trace(y))} then continue; end if;
      w0 := w0 - (Integers()!Trace(w0) - 1) div 2;
      H := HermiteForm(Matrix(Integers(), [Eltseq(O!(2*w0 - 1))]
                       cat [[2*K[r][cc] : cc in [1..4]] : r in [1..3]]));
      bas := [&+[H[r][cc]*bO[cc] : cc in [1..4]] : r in [1..3]];
    end if;
    found, nu := least_element_of_norm(B, bas, m, eichler select 0 else 2^10*n);
    if found then
      mu := B!(c[2]*nu);
      assert mu in O and mu^2 + n eq 0;
      // mu^2 is scalar, so mu O mu^-1 in O means mu normalizes O.
      if not forall{y : y in bO | mu*(B!y)*mu^-1 in O} then
        assert not sqf;
        continue;
      end if;
      return true, mu;
    end if;
  end for;
  if eichler and not sqf then
    // Lam has an element of norm n, so this search terminates.
    _, mu := least_element_of_norm(B, Lam, n, 0);
    assert mu in O and mu^2 + n eq 0 and forall{y : y in bO | mu*(B!y)*mu^-1 in O};
    return true, mu;
  end if;
  return false, _;
end intrinsic;


intrinsic DegreeOfPolarizedElement(O::AlgQuatOrd,mu:AlgQuatOrdElt) -> RngIntElt
  {degree of mu}
  tr,nmu:= IsScalar(mu^2);
  assert tr;
  disc:=Discriminant(O);
  del:=SquarefreeFactorization(-nmu/disc);
  assert IsCoercible(Integers(),del);
  assert IsSquarefree(Integers()!del);
  return Integers()!del;
end intrinsic;

intrinsic IsTwisting(O::AlgQuatOrd,mu::AlgQuatElt) -> BoolElt
  {(O,mu) is twisting (of degree del = -mu^2/disc(O)) if there exists chi in O and N_Bx(O)
   such that chi^2 = m, m|Disc(O) and mu*chi = -chi*mu. Return true or false; if true 
   return [mu, chi] up to scaling}

  //assert IsMaximal(O);
  Rx<x>:=PolynomialRing(Rationals());
  tr,nmu:= IsScalar(mu^2);
  assert tr;
  //assert IsSquarefree(Integers()!nmu);
  disc:=Discriminant(O);
  del:=DegreeOfPolarizedElement(O,mu);
  B:=QuaternionAlgebra(O);
  ram:=Divisors(disc);

  //consider the map a |-> mu^-1*a*mu
  assert mu in O;
  mu_GL4:=NormalizingElementToGL4(mu,O);
  basisO:=Basis(O);

  //this is equal to V = { v \in O | mu^-1vmu = -v }
  skew_commuters:=Eigenspace(mu_GL4,-1);
  skew_commuters_gens:=Basis(skew_commuters);
  assert Dimension(skew_commuters) eq 2;
  //The skew-commute set V is equal to Z*v_1 + Z*v_2 for v_1,v_2 in skew_commute_basis
  skew_commute_basis:=[ &+[ Eltseq(skew_commuters_gens[j])[i]*basisO[i] : i in [1..4] ] : j in [1..2] ];
  assert forall(e){ b : b in skew_commute_basis | mu^-1*b*mu eq -b };

  //nrd(x*v_1 + y*v_2) = nrd(v_1)*x^2 + trd(v1\bar{v_2})*x*y + nrd(v_2)*y^2
  // hence we will q(x,y) = -nrd(x*v_1 + y*v_2) be the quadratic form which 
  //we will see if it has any solutions such that q(x,y) | disc(O).
  //TODO: not sure if this is enough when O is not maximal to conclude element is in normalizer
  a:=-Integers()!Norm(skew_commute_basis[1]);
  b:=-Integers()!Trace(skew_commute_basis[1]*Conjugate(skew_commute_basis[2]));
  c:=-Integers()!Norm(skew_commute_basis[2]);
  Dform:=b^2-4*a*c;
  assert Dform lt 0;
  Q:=QuadraticForms(Dform);
  q := Q![a,b,c];
  L:=Lattice(q);
  
  //We loop over short vectors of size <= disc to see if any divide disc
  solns:=ShortVectors(L,disc);
  if #solns eq 0 then 
    return false, [mu];
  end if;


//Note that there might be many candidates for chi.
//Does this mean that there are multiple possibilities for Aut_mu(O) or they generate the same group!?!?
  for soln in solns do 
    if IsDivisibleBy(disc,soln[2]) then
      x,y:=Explode(Eltseq(soln[1]));
      chi:=x*skew_commute_basis[1] + y*skew_commute_basis[2];
      //assert IsDivisibleBy(disc,Norm(chi));
      //assert chi in O;
      //assert mu*chi eq -chi*mu;
      //assert forall(e){ b : b in Basis(O) | chi^-1*b*chi in O };
      //return true, [mu,chi];
      if IsDivisibleBy(disc,Norm(chi)) and (chi in O) and (mu*chi eq -chi*mu) and forall(e){ b : b in Basis(O) | chi^-1*b*chi in O } then 
        return true, [mu,chi];
      end if;
    end if;
  end for;

  return false;

end intrinsic;




