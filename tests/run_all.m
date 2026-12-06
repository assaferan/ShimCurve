AttachSpec("spec");
load "tests/test_helpers.m";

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
end if;

TestReset();
print "";
print "Running tests/selftest_helpers.m";
load "tests/selftest_helpers.m";

print "";
print "Running tests/smoke_intrinsics.m";
load "tests/smoke_intrinsics.m";

print "";
print "Running tests/regression_enumerateH_small.m";
load "tests/regression_enumerateH_small.m";

print "";
print "Running tests/regression_polarized_element.m";
load "tests/regression_polarized_element.m";

print "";
print "Running tests/regression_gerbiness.m";
load "tests/regression_gerbiness.m";

print "";
print "Running tests/regression_aut_mu_O.m";
load "tests/regression_aut_mu_O.m";

print "";
print "Running tests/data_roundtrip.m";
load "tests/data_roundtrip.m";

print "";
print "Running tests/regression_mod2_image.m";
load "tests/regression_mod2_image.m";

print "";
printf "Test run complete: %o pass(es), %o failure(s), %o skip(s)\n",
  TestPassCount(), TestFailureCount(), TestSkipCount();

if TestFailureCount() gt 0 then
  error Sprintf("ShimCurve tests failed with %o failure(s).", TestFailureCount());
end if;
