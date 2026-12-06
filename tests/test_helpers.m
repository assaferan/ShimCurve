procedure TestReset();
  // No shared mutable state; kept for API compatibility.
  return;
end procedure;

procedure TestPass(msg);
  printf "[PASS] %o\n", msg;
end procedure;

procedure TestFail(msg);
  printf "[FAIL] %o\n", msg;
  error Sprintf("Test failed: %o", msg);
end procedure;

procedure TestSkip(msg);
  printf "[SKIP] %o\n", msg;
end procedure;

procedure TestAssert(cond, msg);
  if cond then
    TestPass(msg);
  else
    TestFail(msg);
  end if;
end procedure;

procedure TestAssertEq(lhs, rhs, msg);
  if lhs eq rhs then
    TestPass(msg);
  else
    TestFail(Sprintf("%o (lhs=%o, rhs=%o)", msg, lhs, rhs));
  end if;
end procedure;

function TestFailureCount();
  return 0;
end function;

function TestSkipCount();
  return 0;
end function;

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
