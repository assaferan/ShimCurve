AttachSpec("spec");
load "tests/test_helpers.m";

TestReset();
print "";
print "Running tests/smoke_intrinsics.m";
load "tests/smoke_intrinsics.m";

print "";
print "Running tests/regression_enumerateH_small.m";
load "tests/regression_enumerateH_small.m";

print "";
print "Running tests/regression_normalizer_plus.m";
load "tests/regression_normalizer_plus.m";

print "";
print "Running tests/regression_polarized_element.m";
load "tests/regression_polarized_element.m";

print "";
print "Running tests/regression_polarized_classes.m";
load "tests/regression_polarized_classes.m";

print "";
print "Running tests/regression_aut_mu_O.m";
load "tests/regression_aut_mu_O.m";

print "";
print "Running tests/regression_gerbiness.m";
load "tests/regression_gerbiness.m";

print "";
print "Running tests/regression_polarized_writers.m";
load "tests/regression_polarized_writers.m";

print "";
print "Running tests/regression_genera_generate.m";
load "tests/regression_genera_generate.m";

print "";
print "Running tests/data_roundtrip.m";
load "tests/data_roundtrip.m";

print "";
printf "Quick test run complete: %o failure(s), %o skip(s)\n", TestFailureCount(), TestSkipCount();

if TestFailureCount() gt 0 then
  error Sprintf("ShimCurve quick tests failed with %o failure(s).", TestFailureCount());
end if;
