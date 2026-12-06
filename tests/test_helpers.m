// User procedures cannot assign globals, so the [pass, fail, skip] counts live
// in an attribute on Integers(), which is the same object in every scope and
// survives each test file reloading this file.
try
  AddAttribute(RngInt, "ShimCurveTestCounts");
catch e
  ;
end try;

function TestCounts();
  Z := Integers();
  return assigned Z`ShimCurveTestCounts select Z`ShimCurveTestCounts else [0, 0, 0];
end function;

procedure TestRestoreCounts(counts);
  Z := Integers();
  Z`ShimCurveTestCounts := counts;
end procedure;

procedure TestBump(i);
  c := TestCounts();
  c[i] +:= 1;
  TestRestoreCounts(c);
end procedure;

procedure TestReset();
  TestRestoreCounts([0, 0, 0]);
end procedure;

procedure TestPass(msg);
  TestBump(1);
  printf "[PASS] %o\n", msg;
end procedure;

procedure TestFail(msg);
  TestBump(2);
  printf "[FAIL] %o\n", msg;
  error Sprintf("Test failed: %o", msg);
end procedure;

procedure TestSkip(msg);
  TestBump(3);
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

function TestPassCount();
  return TestCounts()[1];
end function;

function TestFailureCount();
  return TestCounts()[2];
end function;

function TestSkipCount();
  return TestCounts()[3];
end function;
