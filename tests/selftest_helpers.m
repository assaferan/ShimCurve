load "tests/test_helpers.m";

print "== selftest_helpers ==";

// TestSkip must bump the skip count, and reloading the helpers must keep it.
saved := TestCounts();
TestSkip("selftest_helpers: deliberate skip, removed from the totals below");
after_skip := TestSkipCount();
load "tests/test_helpers.m";
after_reload := TestSkipCount();
TestRestoreCounts(saved);
TestAssertEq(after_skip, saved[3] + 1, "TestSkip increments TestSkipCount");
TestAssertEq(after_reload, saved[3] + 1, "Reloading test_helpers.m keeps the counts");
TestAssertEq(TestPassCount(), saved[1] + 2, "TestPass increments TestPassCount");
