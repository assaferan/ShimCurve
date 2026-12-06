// Writes data/genera-tables/genera-D<order>-deg<deg>-k<k>-N<N>.m, <order>
// the order label: discB for a maximal order (6), discB.discO for an Eichler
// order (6.30), with its basis from quaternion-orders.txt, and k the class of
// (O, +-mu) in PolarizedOrderClasses. Run from the root of the repository,
// one Magma session per file, with the seed fixed:
//   magma -S 1 D:=6.30 deg:=1 k:=1 N:=4 data/genera-tables/generate.m < /dev/null
// D defaults to 6 and k to 1; k ranges over 1..#PolarizedOrderClasses(O, deg),
// and mu is the representative of class k (for k = 1 the one that
// HasPolarizedElementOfDegree returns, the same element); k past the last
// class is an error. The labels of the subgroups depend on the random state,
// so a session without -S 1, or one running several files, gives other,
// equally valid rows (even with SetSeed(1) before each file).
AttachSpec("spec");
if not assigned D then D := "6"; end if;
lab := [StringToInteger(x) : x in Split(D, ".")];
deg := StringToInteger(deg);
N := StringToInteger(N);
if not assigned k then k := "1"; end if;
kk := StringToInteger(k);
if kk lt 1 then error "generate.m: k must be a positive integer, not " cat k; end if;
// O has the basis stored for D in quaternion-orders.txt, in whose
// coordinates the generators column is written
row := [];
f := Open("data/quaternion-orders/quaternion-orders.txt", "r");
repeat
  l := Gets(f);
  if not IsEof(l) and #l gt 0 and Split(l, "|")[1] eq D then row := Split(l, "|"); end if;
until IsEof(l) or #row gt 0;
if #row eq 0 then
  error "generate.m: no order labelled " cat D cat " in quaternion-orders.txt; use its order label there (e.g. \"6\" for the maximal order, not \"6.6\")";
end if;
nums := [StringToInteger(x) : x in Split(row[6], "{}, ")];
dens := [StringToInteger(x) : x in Split(row[7], "{}, ")];
B := QuaternionAlgebra(lab[1]);
assert [Integers()!(B.1^2), Integers()!(B.2^2)] eq [StringToInteger(row[2]), StringToInteger(row[3])];
bas := [B | [nums[4*t+u]/dens[t+1] : u in [1..4]] : t in [0..3]];
if #lab eq 1 or lab[2] eq lab[1] then
  // MaximalOrder gives the stored basis (checked for D < 100 at seed 1)
  O := MaximalOrder(B);
  assert [B!b : b in Basis(O)] eq bas;
else
  // Order(O, N) gives a basis that depends on the random state
  O := QuaternionOrder(bas);
  assert IsEichler(O) and Discriminant(O) eq lab[2];
end if;
if kk eq 1 then
  // the same mu as class 1, but listing every class first changes the random
  // state, hence the labels and generators: keep the shipped k = 1 files
  tr, mu := HasPolarizedElementOfDegree(O, deg);
  assert tr;
else
  cls := PolarizedOrderClasses(O, deg);
  if kk gt #cls then
    error Sprintf("generate.m: k = %o, but %o in degree %o has %o classes in PolarizedOrderClasses", kk, D, deg, #cls);
  end if;
  mu := cls[kk]`mu;
end if;
t := Cputime();
subs := GenerateDataForGerbiestSurjectiveH(O, mu, N);
// the file name takes k from mu_label: check it is the class asked for
assert Split(subs[1]`mu_label, ".")[4] eq k;
WriteHeaderAndSubgroupsDataToFile(subs, O);
printf "GENERATED %o deg %o k %o N %o: %o rows, %o s\n", D, deg, k, N, #subs, Cputime(t);
quit;
