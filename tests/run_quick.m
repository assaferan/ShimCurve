AttachSpec("spec");
load "tests/test_helpers.m";
load "tests/runner_helpers.m";

// Each file runs in its own magma process (tests/runner_helpers.m).
TestRestoreCounts([0, 0, 0]);
RunTestFile("tests/selftest_helpers.m", "");
RunTestFile("tests/smoke_intrinsics.m", "");
RunTestFile("tests/regression_enumerateH_small.m", "");
RunTestFile("tests/regression_polarized_element.m", "");
RunTestFile("tests/regression_gerbiness.m", "");
RunTestFile("tests/regression_aut_mu_O.m", "");
RunTestFile("tests/data_roundtrip.m", "");
FinishTestRun("Quick test run");
