// The paths below are relative to the repository root.
if not OpenTest("tests/runner_helpers.m", "r") then
  print "Run this file from the root of the ShimCurve repository.";
  exit 1;
end if;
AttachSpec("spec");
load "tests/test_helpers.m";
load "tests/runner_helpers.m";
// CHIMP (README, "Tests") is optional: without it the tests that need it are
// skipped and counted. Only the child processes attach it; AttachSpec does not
// raise on a spec whose submodules are missing, so tests/chimp_available.m
// probes for the intrinsics instead.
chimp_spec := GetEnv("CHIMP_SPEC");
if chimp_spec eq "" then
  chimp_spec := "../CHIMP/CHIMP.spec";
end if;
if not OpenTest(chimp_spec, "r") then
  printf "CHIMP spec %o not found; CHIMP tests will be skipped\n", chimp_spec;
  chimp_spec := "";
end if;

// Each file runs in its own magma process (tests/runner_helpers.m).
TestRestoreCounts([0, 0, 0]);
RunTestFile("tests/selftest_helpers.m", chimp_spec);
RunTestFile("tests/smoke_intrinsics.m", chimp_spec);
RunTestFile("tests/regression_enumerateH_small.m", chimp_spec);
RunTestFile("tests/regression_normalizer_plus.m", chimp_spec);
RunTestFile("tests/regression_polarized_element.m", chimp_spec);
RunTestFile("tests/regression_polarized_classes.m", chimp_spec);
RunTestFile("tests/regression_gerbiness.m", chimp_spec);
RunTestFile("tests/regression_aut_mu_O.m", chimp_spec);
RunTestFile("tests/regression_polarized_writers.m", chimp_spec);
RunTestFile("tests/regression_genera_generate.m", chimp_spec);
RunTestFile("tests/data_roundtrip.m", chimp_spec);
RunTestFile("tests/regression_mod2_image.m", chimp_spec);
RunTestFile("tests/regression_mod2_image_cm.m", chimp_spec);
RunTestFile("tests/regression_endo_rep_cyclic.m", chimp_spec);
RunTestFile("tests/regression_endo_rep_lipschitz.m", chimp_spec);
FinishTestRun("Test run");
