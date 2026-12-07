// Sets chimp_ok and chimp_missing: those of a sample of the CHIMP intrinsics
// that ShimCurve's PQM-surface code calls that are not currently defined.
chimp_missing := [];
for name in ["HeuristicEndomorphismAlgebra", "HeuristicEndomorphismFieldOfDefinition",
             "ComplexFieldExtra", "PeriodMatrix"] do
  try
    _ := eval name;
  catch e
    Append(~chimp_missing, name);
  end try;
end for;
chimp_ok := #chimp_missing eq 0;
