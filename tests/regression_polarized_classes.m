load "tests/test_helpers.m";

print "== regression_polarized_classes ==";

// PolarizedOrderClasses, or false and the error, so that a wrong answer and
// an error inside it both fail a named assertion below.
function PCTry(O, deg : SearchBound := 0)
  try
    cls := PolarizedOrderClasses(O, deg : SearchBound := SearchBound);
    return true, cls;
  catch e
    return false, e`Object;
  end try;
end function;

function PCOrder(D, N)
  B := QuaternionAlgebra(D);
  return N eq 1 select MaximalOrder(B) else Order(MaximalOrder(B), N);
end function;

function PCNormalizes(O, x)
  B := QuaternionAlgebra(O);
  return forall{b : b in Basis(O) | x*(B!b)*x^-1 in O};
end function;

// Elements of O with coordinates in [-r..r] in Basis(O) satisfying f.
function PCSmallElements(O, r, f)
  B := QuaternionAlgebra(O);
  els := [];
  for v in CartesianPower([-r..r], 4) do
    x := &+[v[i]*(B!Basis(O)[i]) : i in [1..4]];
    if f(x) then Append(~els, x); end if;
  end for;
  return els;
end function;

function PCKeyLt(k1, k2)
  return k1[1] lt k2[1] or (k1[1] eq k2[1] and (k1[2] lt k2[2]
         or (k1[2] eq k2[2] and #k1[3] le #k2[3] and k1[3] ne k2[3]
             and (#k1[3] lt #k2[3] or k1[3] lt k2[3]))));
end function;

// Independent N(O)-conjugacy test: is some primitive x in O normalizing O with
// x^-1 nu1 x = +-nu2? Such x have |nrd x| dividing disc(O).
function PCConjugate(O, nu1, nu2)
  B := QuaternionAlgebra(O);
  bas := [B!b : b in Basis(O)];
  DN := Discriminant(O);
  for eps in [1, -1] do
    M := Matrix(Rationals(), [Eltseq(nu1*b - eps*b*nu2) : b in bas]);
    K := KernelMatrix(ChangeRing(Denominator(M)*M, Integers()));
    V := [&+[K[r][c]*bas[c] : c in [1..4]] : r in [1..Nrows(K)]];
    s := Sign(Norm(V[1]));
    G := Matrix(Integers(), [[s*Trace(a*Conjugate(b)) : b in V] : a in V]);
    for sv in ShortVectors(LatticeWithGram(G), 2*DN) do
      x := &+[Eltseq(sv[1])[i]*V[i] : i in [1..#V]];
      if DN mod Integers()!Abs(Norm(x)) eq 0 and PCNormalizes(O, x) then
        return true;
      end if;
    end for;
  end for;
  return false;
end function;

// <D, N, deg, #classes, #O^x-classes of +-mu>, the counts of the prototype
// search (exhaustive in a box 16 times past Eichler's count).
cases := [<35,1,1,3,4>, <58,1,2,2,3>, <69,1,1,2,4>, <87,1,1,4,6>, <15,1,1,2,2>,
          <26,1,1,2,3>, <335,1,1,10,18>, <39,1,1,2,4>, <21,1,3,2,2>, <6,1,2,1,1>,
          <6,5,1,1,2>, <6,5,5,1,2>, <26,11,1,2,6>, <15,2,1,1,2>, <15,2,10,1,2>,
          <10,1,10,0,0>, <6,1,3,0,0>, <6,5,2,0,0>, <6,5,10,0,0>];
for c in cases do
  D, N, deg, ncls, npol := Explode(c);
  name := Sprintf("%o.%o.%o", D, D*N, deg);
  O := PCOrder(D, N);
  ok, cls := PCTry(O, deg);
  TestAssert(ok and #cls eq ncls, Sprintf("%o has %o classes", name, ncls));
  if not ok then continue; end if;
  TestAssertEq(&+[Integers() | r`num_pollack : r in cls], npol,
               Sprintf("%o has %o Pollack pairs", name, npol));
  TestAssertEq([r`k : r in cls], [1..#cls], Sprintf("%o classes are numbered 1..n", name));
  for r in cls do
    mu := r`mu;
    TestAssert(mu in O and r`nu in O and mu eq deg*r`nu and mu^2 eq -deg*Discriminant(O)
               and PCNormalizes(O, mu), Sprintf("%o.%o: mu = deg*nu, nu in O, normalizes O", name, r`k));
  end for;
  TestAssert(forall{<i, j> : i, j in [1..#cls] | i ge j or not PCConjugate(O, cls[i]`nu, cls[j]`nu)},
             Sprintf("%o: no two classes are N(O)-conjugate", name));
  keys := [<Abs(r`disc_S), r`Q, r`g> : r in cls];
  TestAssert(forall{i : i in [2..#keys] | PCKeyLt(keys[i-1], keys[i])},
             Sprintf("%o: classes sorted by |disc S|, Q, g", name));
end for;

// 69.1: two classes with the same S and Q, told apart only by g.
O := PCOrder(69, 1);
ok, cls := PCTry(O, 1);
TestAssert(ok and #cls eq 2 and cls[1]`disc_S eq cls[2]`disc_S and cls[1]`Q eq cls[2]`Q
           and cls[1]`g eq [1,0] and cls[2]`g eq [1,1], "69.69.1: two classes separated by g only");

// 35.1: the three classes of the proposal.
O := PCOrder(35, 1);
_, cls := PCTry(O, 1);
TestAssertEq([<r`disc_S, r`aut_size, r`is_twisting> : r in cls],
             [<-35, 4, true>, <-140, 2, false>, <-140, 4, true>], "35.35.1: S, #Aut, twisting");

// Eichler order 6.30 from its row in quaternion-orders.txt: one class of
// degree 1, made of the two O^x-classes; W_0 has index 2 in W.
B := QuaternionAlgebra(Rationals(), 3, -1);
O := QuaternionOrder([&+[r[1][k]*Basis(B)[k] : k in [1..4]]/r[2] : r in
       [<[1,0,0,0],1>, <[3,-1,-1,3],2>, <[2,-2,-1,1],1>, <[5,-5,-5,5],2>]]);
ok, cls := PCTry(O, 1);
TestAssert(ok and #cls eq 1 and cls[1]`num_pollack eq 2 and cls[1]`aut_norms eq {1,5,6,30},
           "6.30.1: one class of two Pollack pairs, W_0 = {1,5,6,30}");

// The representative and the order of the classes depend on O only as a
// lattice: rebuild O from random unimodular changes of basis. In 21.21.21,
// 21.21.1, 33.33.1 and 6.6.1 the form Q has more than one reduced basis and g
// is nonzero, so g depends on taking the least over them.
SetSeed(4242);
for c in [<35,1,1>, <87,1,1>, <69,1,1>, <335,1,1>, <26,11,1>, <58,1,2>,
          <21,1,21>, <21,1,1>, <33,1,1>, <6,1,1>, <26,1,1>] do
  D, N, deg := Explode(c);
  O := PCOrder(D, N);
  _, cls := PCTry(O, deg);
  for t in [1..4] do
    U := RandomSLnZ(4, 6, 4);
    O2 := QuaternionOrder(Integers(), [&+[U[i][j]*Basis(O)[j] : j in [1..4]] : i in [1..4]]);
    ok, cls2 := PCTry(O2, deg);
    TestAssert(O2 eq O and Basis(O2) ne Basis(O) and ok
               and [r`nu : r in cls2] eq [r`nu : r in cls]
               and [<r`disc_S, r`Q, r`g, r`num_pollack, r`aut_size> : r in cls2]
                   eq [<r`disc_S, r`Q, r`g, r`num_pollack, r`aut_size> : r in cls],
               Sprintf("Same classes and representatives from another basis of %o.%o.%o", D, D*N, deg));
  end for;
end for;

// The representative is the least element of its class: no element of
// majorant at most the representative's lies in the class, other than +-it.
// Ties on the majorant are broken on standard coordinates, signed so that
// the first nonzero one is positive.
function PCMajorant(B, x)
  a, b, _, toS := StandardForm(B);
  c := Eltseq(toS(x));
  if c[Min([i : i in [1..4] | c[i] ne 0])] lt 0 then c := [-z : z in c]; end if;
  return c[2]^2*Abs(a) + c[3]^2*Abs(b) + c[4]^2*Abs(a*b), c;
end function;
for c in [<35,1,1>, <87,1,1>, <26,1,1>] do
  D, N, deg := Explode(c);
  O := PCOrder(D, N); B := QuaternionAlgebra(O);
  _, cls := PCTry(O, deg);
  m := Discriminant(O) div deg;
  // Pure elements of O with small coordinates in Basis(O).
  els := PCSmallElements(O, 6, func<x | Norm(x) eq m and Trace(x) eq 0>);
  ok := true;
  for r in cls do
    mr, cr := PCMajorant(B, r`nu);
    for x in els do
      mx, cx := PCMajorant(B, x);
      if (mx lt mr or (mx eq mr and cx lt cr)) and PCConjugate(O, r`nu, x) then
        ok := false;
      end if;
    end for;
  end for;
  TestAssert(ok, Sprintf("Representatives of %o.%o.%o are least in their class", D, D*N, deg));
end for;

// The same, by brute force over every pure x in O of majorant at most the
// representative's (ShortVectors on O^0 with the majorant as Gram matrix),
// on Eichler orders built from their stored bases, so that the band
// boundaries of the search are the same in every run. A band started one
// majorant unit late changes 10.30.15; one ended a unit early, 33.66.2.
function PCLeastByBruteForce(O, r)
  B := QuaternionAlgebra(O);
  a, b, _, toS := StandardForm(B);
  bO := [B!x : x in Basis(O)];
  K := KernelMatrix(Matrix(Integers(), 4, 1, [Integers()!Trace(y) : y in bO]));
  bas := [&+[K[i][j]*bO[j] : j in [1..4]] : i in [1..3]];
  w := [0, Abs(a), Abs(b), Abs(a*b)];
  cs := [Eltseq(toS(x)) : x in bas];
  G := Matrix(Rationals(), 3, 3, [&+[w[k]*cs[i][k]*cs[j][k] : k in [1..4]] : i, j in [1..3]]);
  d := Denominator(G);
  mr, cr := PCMajorant(B, r`nu);
  for sv in ShortVectors(LatticeWithGram(ChangeRing(d*G, Integers())), Floor(d*mr)) do
    x := &+[Eltseq(sv[1])[i]*bas[i] : i in [1..3]];
    if Norm(x) ne Norm(r`nu) then continue; end if;
    mx, cx := PCMajorant(B, x);
    if (mx lt mr or (mx eq mr and cx lt cr)) and PCConjugate(O, r`nu, x) then
      return false;
    end if;
  end for;
  return true;
end function;
// The stored order of label lab in quaternion-orders.txt.
function PCStoredOrder(lab)
  for l in Split(Read("data/quaternion-orders/quaternion-orders.txt"), "\n") do
    f := Split(l, "|");
    if f[1] ne lab then continue; end if;
    B := QuaternionAlgebra(Rationals(), StringToInteger(f[2]), StringToInteger(f[3]));
    nums := eval ReplaceString(ReplaceString(f[6], "{", "["), "}", "]");
    dens := eval ReplaceString(ReplaceString(f[7], "{", "["), "}", "]");
    return QuaternionOrder([&+[nums[k][c]*Basis(B)[c] : c in [1..4]]/dens[k] : k in [1..4]]);
  end for;
  error "no stored order " cat lab;
end function;
for c in [<"6.42", 1>, <"15.30", 2>, <"15.30", 1>, <"26.286", 1>, <"10.30", 1>, <"10.30", 15>,
          <"33.66", 2>, <"35.105", 1>] do
  O := PCStoredOrder(c[1]);
  _, cls := PCTry(O, c[2]);
  TestAssert(#cls gt 0 and forall{r : r in cls | PCLeastByBruteForce(O, r)},
             Sprintf("Representatives of %o.%o are least in their class (brute force)", c[1], c[2]));
end for;
// 15.30.2 has classes of both disc S = -15 and -60.
TestAssertEq({r`disc_S : r in PolarizedOrderClasses(PCStoredOrder("15.30"), 2)}, {-15, -60},
             "15.30.2: classes of two disc S");

// PolarizedOrderClass is constant on a class: conjugate each representative
// by elements of N(O) (units and elements of norm dividing disc(O)).
O := PCOrder(35, 1); B := QuaternionAlgebra(O);
_, cls := PCTry(O, 1);
norm_els := PCSmallElements(O, 3, func<x | x ne 0 and Abs(Norm(x)) in {1, 5, 7, 35}
                                        and PCNormalizes(O, x)>);
TestAssert(exists{x : x in norm_els | Abs(Norm(x)) eq 1 and x ne 1 and x ne -1}
           and exists{x : x in norm_els | Abs(Norm(x)) eq 35}, "35: found units and w_35 to conjugate by");
TestAssert(forall{<r, x> : r in cls, x in norm_els[1..Min(40, #norm_els)]
                  | PolarizedOrderClass(O, x^-1*r`mu*x)`k eq r`k
                    and PolarizedOrderClass(O, -x^-1*r`mu*x)`k eq r`k},
           "35.35.1: the class of a conjugate of +-mu by N(O) is its class");

// HasPolarizedElementOfDegree returns the representative of class 1, though
// it lists the classes of the least disc S only. Two copies of O, so that
// neither reads the classes cached by the other.
hp_cases := [<D, 1, 1> : D in [6..399] | MoebiusMu(D) eq 1]
  cat [<35,1,5>, <58,1,2>, <87,1,3>, <6,5,1>, <6,5,2>, <6,5,3>, <6,5,30>, <26,11,1>,
       <26,11,13>, <15,2,1>, <15,2,5>, <21,5,7>, <10,3,1>, <22,7,2>, <35,3,1>, <14,5,7>];
bad := [];
for c in hp_cases do
  D, N, deg := Explode(c);
  O := PCOrder(D, N);
  tr, mu := HasPolarizedElementOfDegree(O, deg);
  ok, cls := PCTry(QuaternionOrder(Integers(), [QuaternionAlgebra(O)!b : b in Basis(O)]), deg);
  if not (ok and (#cls eq 0 select not tr else tr and mu eq cls[1]`mu)) then
    Append(~bad, Sprintf("%o.%o.%o", D, D*N, deg));
  end if;
end for;
TestAssert(#bad eq 0 and exists{c : c in hp_cases | c[3] gt 1 and c[2] gt 1},
           Sprintf("HasPolarizedElementOfDegree is class 1 on %o cases; differs on %o", #hp_cases, bad));

// The count check: a search cut off before Eichler's count is met errs
// instead of returning fewer classes.
O := PCOrder(335, 1);
ok, err := PCTry(O, 1 : SearchBound := 400);
TestAssert(not ok and "Eichler's count" in err, "335.335.1: a truncated search errs");

// The default SearchBound stops a search for an overstated count, with the
// error, instead of running on.
for c in [<6,1,1>, <35,1,1>, <6,5,1>] do
  D, N, deg := Explode(c);
  t := Cputime();
  try
    _ := PolarizedOrderClasses(PCOrder(D, N), deg : CountExcess := 1);
    ok, err := true, "";
  catch e
    ok, err := false, e`Object;
  end try;
  TestAssert(not ok and "Eichler's count" in err and Cputime(t) lt 60,
             Sprintf("%o.%o.%o: an overstated count stops at the default bound (%o s)", D, D*N, deg, Cputime(t)));
end for;

// Out of scope: non-squarefree level (6.150) and definite algebras.
B := QuaternionAlgebra(Rationals(), 3, -1);
O := QuaternionOrder([&+[r[1][k]*Basis(B)[k] : k in [1..4]]/r[2] : r in
       [<[1,0,0,0],1>, <[3,-1,-1,3],2>, <[11,-11,-9,9],2>, <[25,-25,-25,25],2>]]);
ok, _ := PCTry(O, 6);
TestAssert(not ok, "6.150: non-squarefree level is refused");
ok, _ := PCTry(MaximalOrder(QuaternionAlgebra(Rationals(), -1, -1)), 1);
TestAssert(not ok, "Definite algebra is refused");

// Labels discB.discO.deg.k and rows of quaternion_orders_polarized.
O := PCOrder(35, 1); B := QuaternionAlgebra(O);
_, cls := PCTry(O, 1);
TestAssertEq([LMFDBLabel(O, r`mu) : r in cls], ["35.35.1.1", "35.35.1.2", "35.35.1.3"],
             "35.35.1: labels");
O6 := PCOrder(6, 1);
TestAssertEq(LMFDBLabel(O6, PolarizedOrderClasses(O6, 2)[1]`mu), "6.6.2.1",
             "6.6.2.1: a maximal order writes discO = discB");
B6 := QuaternionAlgebra(Rationals(), 3, -1);
bas630 := [&+[r[1][k]*Basis(B6)[k] : k in [1..4]]/r[2] : r in
           [<[1,0,0,0],1>, <[3,-1,-1,3],2>, <[2,-2,-1,1],1>, <[5,-5,-5,5],2>]];
O630 := QuaternionOrder(bas630);
TestAssertEq(LMFDBLabel(O630, PolarizedOrderClasses(O630, 1)[1]`mu), "6.30.1.1", "6.30.1.1: label");
x := PCSmallElements(O, 3, func<y | Abs(Norm(y)) eq 35>)[1];
row := Split(LMFDBRowEntry(O, -x^-1*cls[2]`mu*x), "|");
TestAssert(#row eq 16 and row[1] eq "35.35.1.2" and row[11] eq "2" and row[12] eq "-140"
           and row[13] eq "{ 3, -2, 12 }" and row[14] eq "{ 1, 1 }" and row[15] eq "f" and row[16] eq "2",
           "35.35.1.2: the row of a conjugate of mu is the row of its class");
row := Split(LMFDBRowEntry(O630, PolarizedOrderClasses(O630, 1)[1]`mu : OrderBasis := bas630), "|");
mu := &+[c[k]*bas630[k] : k in [1..4]] where c := eval ReplaceString(ReplaceString(row[3], "{", "["), "}", "]");
TestAssert(row[1] eq "6.30.1.1" and mu eq PolarizedOrderClasses(O630, 1)[1]`mu,
           "6.30.1.1: mu is written in the stored basis of O");
