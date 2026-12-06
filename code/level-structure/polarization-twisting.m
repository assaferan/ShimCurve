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

// The element of reduced norm m in the lattice spanned by bas (inside B^0)
// that is least for the majorant |a|x^2+|b|y^2+|ab|z^2 of the standard form,
// ties broken on standard coordinates; its sign makes the first one positive.
// Returns false if none has majorant at most maxnorm (0 means no limit).
function least_element_of_norm(B, bas, m, maxnorm)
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
  // The majorant bounds |nrd| termwise, so a solution has majorant >= m.
  // hi is a majorant bound scaled by dd; it doubles, the last pass at maxnorm.
  hi := 2*dd*m;
  while true do
    if maxnorm ne 0 then hi := Min(hi, dd*maxnorm); end if;
    sols := [];
    // One of w and -w suffices: the solutions for -w are the negatives.
    for w in [[0,0]] cat [Eltseq(pr[1]) : pr in ShortVectors(W, sd*hi)] do
      y := w[1]*bas[2] + w[2]*bas[3];
      bq := l[1]*w[1] + l[2]*w[2];
      cq := Integers()!Norm(y) - m;
      ok, sq := IsSquare(bq^2 - 4*A*cq);
      if not ok then continue; end if;
      for r in [-bq + sq, -bq - sq] do
        if r mod (2*A) ne 0 then continue; end if;
        v := Vector(Integers(), [r div (2*A)] cat w);
        mj := (v*G, v);
        if mj gt hi or IsZero(v) then continue; end if;
        x := v[1]*bas[1] + y;
        c := Eltseq(toS(x));
        if c[Min([l : l in [1..4] | c[l] ne 0])] lt 0 then
          x := -x; c := [-z : z in c];
        end if;
        Append(~sols, <mj, c, x>);
      end for;
    end for;
    if #sols gt 0 then
      Sort(~sols, func<s1, s2 | s1[1] ne s2[1] select s1[1] - s2[1]
                  else (s1[2] lt s2[2] select -1 else (s1[2] eq s2[2] select 0 else 1))>);
      return true, sols[1][3];
    end if;
    if maxnorm ne 0 and hi ge dd*maxnorm then break; end if;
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

intrinsic HasPolarizedElementOfDegree(O::AlgQuatOrd,d::RngIntElt) -> BoolElt, AlgQuatElt
  {return an element mu of O such that mu^2 + d*disc(O) = 0 if it exists.
  For a fixed presentation of B (the majorant comes from StandardForm(B)),
  the answer depends only on O as a lattice. The mu returned normalizes O.
  B is assumed indefinite. On an Eichler order of squarefree level (or a
  maximal order), mu = d*nu with nu in O (every normalizing mu has this
  form), mu has the largest S = O meet Q(mu) among them, then the least
  majorant on the trace zero part. On any Eichler order, false means that
  no such mu exists. On an Eichler order of non-squarefree level, only the
  least-majorant nu of each candidate is tested, and if none normalizes O,
  mu is the least-majorant element of norm d*disc(O) in a sublattice of O
  all of whose such elements normalize O; the S returned need not be the
  largest. On a non-Eichler order candidates not normalizing O are skipped
  and each search is capped, so false may mean only "not found".}
  assert IsSquarefree(d);
  disc := Discriminant(O);
  B := QuaternionAlgebra(O);
  n := d*disc;
  Rx<x> := PolynomialRing(Rationals());
  if not IsSplittingField(NumberField(x^2 + n), B) then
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




