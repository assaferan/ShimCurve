// Check the theorems of docs/polarized-order-classes.md against
// PolarizedOrderClasses, for the Eichler orders listed in CASES.
//
// Run from the repository root:
//   magma -b CASES:="[[6,1],[15,2],[69,1]]" docs/polarized-order-classes/check.m < /dev/null
// Each entry of CASES is [D, N] (all degrees deg | DN are checked) or
// [D, N, deg1, deg2, ...]. Without CASES a small default list is used.
// The last line reports BAD, the number of failed checks; every failure is
// also printed on its own line.

AttachSpec("spec");
SetColumns(0);

if assigned CASES then
  cases := eval CASES;
else
  cases := [[6,1], [10,1], [15,1], [21,1], [35,1], [69,1], [87,1], [6,5],
            [15,2], [26,11], [6,35], [10,21]];
end if;

// Class group of discriminant d, with a lookup from reduced forms.
function ClsGp(d)
  Q := BinaryQuadraticForms(d);
  G, mp := ClassGroup(Q);
  A := AssociativeArray();
  for g in G do A[Eltseq(ReducedForm(mp(g)))] := g; end for;
  return Q, G, A;
end function;
toG := func<Q, A, f | A[Eltseq(ReducedForm(Q!f))]>;

// Theorem B: optimal embeddings of the order of disc dS into an Eichler order
// of level N in B of discriminant D exist iff these local conditions hold.
function Exists(dS, D, N)
  dK := FundamentalDiscriminant(dS); f := Isqrt(dS div dK);
  for p in PrimeDivisors(D) do
    if f mod p eq 0 or KroneckerSymbol(dK, p) eq 1 then return false; end if;
  end for;
  for p in PrimeDivisors(N) do
    if f mod p ne 0 and KroneckerSymbol(dK, p) eq -1 then return false; end if;
  end for;
  return true;
end function;

// The set R of Theorem B: p | DN ramified in K, not dividing cond(S).
function RSet(dS, D, N)
  dK := FundamentalDiscriminant(dS); f := Isqrt(dS div dK);
  return [p : p in PrimeDivisors(D*N) | dK mod p eq 0 and f mod p ne 0];
end function;

// Theorem C: twisting classes exist iff B ~ (-m, e_0 e_r) for some e_r | prod R.
function TwistCrit(dS, D, N, m)
  dK := FundamentalDiscriminant(dS); f := Isqrt(dS div dK);
  e0 := &*[Integers() | p : p in PrimeDivisors(D*N) | dK mod p ne 0 and f mod p ne 0];
  for er in Divisors(&*[Integers() | p : p in RSet(dS, D, N)]) do
    e := e0*er;
    if forall{p : p in PrimeDivisors(2*D*N*e*m) |
              (HilbertSymbol(-m, e, p) eq -1) eq (D mod p eq 0)} then
      return true;
    end if;
  end for;
  return false;
end function;

// The form Qt of Section 7 on Lt = Z g + 2 O_-, GL2-reduced and with its
// content: Q = [a,b,c] in a basis (u,v) and g = s u + t v mod 2 O_- (4Q if g
// is empty).
function QtForm(Qf, g)
  a, b, c := Explode(Qf);
  if #g eq 0 then return [4, a, b, c]; end if;
  s, t := Explode(g);
  if [s, t] eq [1, 0] then f := [a, 2*b, 4*c];          // basis g = u, 2v
  elif [s, t] eq [0, 1] then f := [c, 2*b, 4*a];        // basis g = v, 2u
  else f := [a + b + c, 2*(b + 2*c), 4*c]; end if;      // basis g = u+v, 2v
  ct := Gcd(f); pf := [x div ct : x in f];
  F := BinaryQuadraticForms(pf[2]^2 - 4*pf[1]*pf[3]);
  r1 := Eltseq(ReducedForm(F!pf)); r2 := Eltseq(ReducedForm(F![pf[1], -pf[2], pf[3]]));
  return [ct] cat (r1 le r2 select r1 else r2);
end function;

bad := 0; npairs := 0; ncases := 0; ncoll := 0; nclasses := 0;
procedure Fail(~bad, msg)
  bad +:= 1;
  print "BAD", msg;
end procedure;

for cs in cases do
  D, N := Explode(cs);
  B := QuaternionAlgebra(D);
  O := N eq 1 select MaximalOrder(B) else Order(MaximalOrder(B), N);
  DN := D*N;
  degs := #cs ge 3 select cs[3..#cs] else Divisors(DN);
  for deg in degs do
    m := DN div deg;
    t0 := Cputime();
    cls := PolarizedOrderClasses(O, deg);
    ncases +:= 1; nclasses +:= #cls;
    name := Sprintf("%o.%o.%o", D, DN, deg);
    dSs := (m mod 4 eq 3) select [-m, -4*m] else [-4*m];
    if exists{r : r in cls | r`disc_S notin dSs} then Fail(~bad, name cat ": unexpected disc S"); end if;
    for dS in dSs do
      C := [r : r in cls | r`disc_S eq dS];
      if not Exists(dS, D, N) then
        if #C ne 0 then Fail(~bad, Sprintf("%o dS=%o: classes where Theorem B allows none", name, dS)); end if;
        continue;
      end if;
      npairs +:= 1;
      Q, G, A := ClsGp(dS);
      R := RSet(dS, D, N);
      H := sub<G | [toG(Q, A, PrimeForm(Q, p)) : p in R]>;
      // Corollary 5: |H|.
      if #H ne (m gt 1 select 2^(#R - 1) else 1) then
        Fail(~bad, Sprintf("%o dS=%o: |H| = %o", name, dS, #H));
      end if;
      AA, q := quo<G | H>;
      A2 := [x : x in AA | 2*x eq AA!0];
      // Theorems B and C: number of classes and of twisting classes.
      eps := TwistCrit(dS, D, N, m);
      predTw := eps select #A2 else 0;
      predN := (#AA + predTw) div 2;
      ntw := #[r : r in C | r`is_twisting];
      if #C ne predN or ntw ne predTw then
        Fail(~bad, Sprintf("%o dS=%o: %o classes (predicted %o), %o twisting (predicted %o)",
                           name, dS, #C, predN, ntw, predTw));
        continue;
      end if;
      // Section 3: Q is content times a primitive form of discriminant dS.
      gs := [];
      for r in C do
        ct := Gcd(r`Q); pf := [x div ct : x in r`Q];
        if pf[2]^2 - 4*pf[1]*pf[3] ne dS then
          Fail(~bad, Sprintf("%o dS=%o: Q = %o is not content times a form of disc S", name, dS, r`Q));
          continue r;
        end if;
        Append(~gs, toG(Q, A, pf));
      end for;
      if #gs ne #C then continue; end if;
      // Proposition 6(2): the classes of Q fill a0 Pic(S)^2, up to inversion.
      a0 := gs[1];
      if { {x, -x} : x in gs } ne { {a0 + 2*d, -(a0 + 2*d)} : d in G } then
        Fail(~bad, Sprintf("%o dS=%o: the classes of Q are not a coset of Pic(S)^2", name, dS));
      end if;
      // Proposition 7: a class is twisting iff the class of Q lies in H.
      for i in [1..#C] do
        if C[i]`is_twisting ne (gs[i] in H) then
          Fail(~bad, Sprintf("%o dS=%o: Q = %o twisting flag disagrees with Prop. 7", name, dS, C[i]`Q));
        end if;
      end for;
      // Theorem A: the number of distinct Q is the number of orbits of
      // <iota, Pic(S)[2]/H> on T(S); collisions only for DN odd, m = 1 mod 4.
      c0 := q(a0);
      P2 := sub<AA | [q(x) : x in G | 2*x eq G!0]>;
      orb := { { d + h : h in P2 } join { c0 - d + h : h in P2 } : d in AA };
      nQ := #{r`Q : r in C};
      if nQ ne #orb then
        Fail(~bad, Sprintf("%o dS=%o: %o distinct Q, %o predicted", name, dS, nQ, #orb));
      end if;
      if nQ ne #C then
        ncoll +:= #C - nQ;
        if not (IsOdd(DN) and m mod 4 eq 1) then
          Fail(~bad, Sprintf("%o dS=%o: classes share Q outside case (c)", name, dS));
        end if;
      end if;
      // Theorem A(a) and Section 7: (S,Q,g) and (S,Qt) separate classes.
      if #{<r`Q, r`g> : r in C} ne #C then
        Fail(~bad, Sprintf("%o dS=%o: two classes share (Q, g)", name, dS));
      end if;
      if #{QtForm(r`Q, r`g) : r in C} ne #C then
        Fail(~bad, Sprintf("%o dS=%o: two classes share Qt", name, dS));
      end if;
      // Lemma 3: g is nonempty in case (c).
      if IsOdd(DN) and m mod 4 eq 1 and exists{r : r in C | #r`g eq 0} then
        Fail(~bad, Sprintf("%o dS=%o: g empty in case (c)", name, dS));
      end if;
    end for;
    printf "%o: %o classes, %.2o s\n", name, #cls, Cputime(t0);
  end for;
end for;

printf "cases %o, (case, S) pairs with embeddings %o, classes %o, classes sharing Q %o, BAD %o\n",
       ncases, npairs, nclasses, ncoll, bad;
quit;
