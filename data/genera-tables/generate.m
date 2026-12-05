// Writes data/genera-tables/genera-D6-deg<deg>-N<N>.m. Run from the root of
// the repository, one Magma session per file, with the seed fixed:
//   magma -S 1 deg:=2 N:=4 data/genera-tables/generate.m < /dev/null
// The labels of the subgroups depend on the random state, so a session
// without -S 1 (or running several files) gives other, equally valid rows.
AttachSpec("spec");
deg := StringToInteger(deg);
N := StringToInteger(N);
O := MaximalOrder(QuaternionAlgebra(6));
tr, mu := HasPolarizedElementOfDegree(O, deg);
assert tr;
WriteHeaderAndSubgroupsDataToFile(GenerateDataForGerbiestSurjectiveH(O, mu, N), O);
quit;
