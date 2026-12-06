AttachSpec("spec");
load "tests/test_helpers.m";
load "tests/runner_helpers.m";
// CHIMP (README, "Tests") is optional: without it the tests that need it are
// skipped and counted. AttachSpec does not raise on a spec whose submodules
// are missing, so tests/chimp_available.m probes for the intrinsics instead.
chimp_spec := GetEnv("CHIMP_SPEC");
if chimp_spec eq "" then
  chimp_spec := "../CHIMP/CHIMP.spec";
end if;
chimp_found := OpenTest(chimp_spec, "r");
if chimp_found then
  try
    AttachSpec(chimp_spec);
  catch e
    printf "AttachSpec(\"%o\") failed: %o\n", chimp_spec, e`Object;
  end try;
else
  printf "CHIMP spec %o not found; CHIMP tests will be skipped\n", chimp_spec;
  chimp_spec := "";
end if;

// Each file runs in its own magma process (tests/runner_helpers.m).
TestReset();
RunTestFile("tests/selftest_helpers.m", chimp_spec);
RunTestFile("tests/smoke_intrinsics.m", chimp_spec);
RunTestFile("tests/regression_enumerateH_small.m", chimp_spec);
RunTestFile("tests/regression_polarized_element.m", chimp_spec);
RunTestFile("tests/regression_gerbiness.m", chimp_spec);
RunTestFile("tests/regression_aut_mu_O.m", chimp_spec);
RunTestFile("tests/data_roundtrip.m", chimp_spec);
RunTestFile("tests/regression_mod2_image.m", chimp_spec);
FinishTestRun("Test run");
