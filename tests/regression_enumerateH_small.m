load "tests/test_helpers.m";

print "== regression_enumerateH_small ==";

// prod [alpha_i,beta_i] prod sigma_j for sigma = [alpha_1, beta_1, ..., sigma_r]
function MonodromyRelation(sigma, h)
  rel := Identity(Parent(sigma[1]));
  for t in [1..h] do
    rel *:= sigma[2*t-1]*sigma[2*t]*sigma[2*t-1]^-1*sigma[2*t]^-1;
  end for;
  for x in sigma[2*h+1..#sigma] do rel *:= x; end for;
  return rel;
end function;

// Keep these cases reasonably small while still exercising the full pipeline:
// D = 6; D = 10 and 14, whose elliptic data are not those of D = 6; and the
// Eichler order of level 3 in D = 14, where Gamma_mu\H has genus 1.
for c in [<6, 1>, <10, 1>, <14, 1>, <14, 3>] do
  D, L := Explode(c);
  del := 1;
  N := 3;
  SetSeed(1);
  B := QuaternionAlgebra(D);
  O := MaximalOrder(B);
  if L gt 1 then O := Order(O, L); end if;
  tr, mu := HasPolarizedElementOfDegree(O, del);
  TestAssert(tr, Sprintf("order %o.%o: polarized element exists for regression case", D, D*L));

  if tr then
    calc := GenerateDataForGerbiestSurjectiveH(O, mu, N);
    TestAssert(#calc gt 0, Sprintf("order %o.%o: GenerateDataForGerbiestSurjectiveH produced records", D, D*L));
    _, _, ords, h := NormalizerPlusData(O, mu);

    top := Minimum(#calc, 10);
    for i in [1..top] do
      s := calc[i];
      if assigned s`ram_data_elts then
        TestAssertEq(EnhancedGenus(s`ram_data_elts : BaseGenus := h), s`genus,
          Sprintf("order %o.%o: genus from ramification matches record (%o)", D, D*L, i));
        nu := EnhancedEllipticPoints(s`ram_data_elts : Orders := ords);
        TestAssertEq([nu[2], nu[3], nu[4], nu[6]], [s`nu2, s`nu3, s`nu4, s`nu6],
          Sprintf("order %o.%o: elliptic points from ramification match record (%o)", D, D*L, i));
      else
        TestSkip(Sprintf("Record %o has no ram_data_elts field", i));
      end if;
    end for;
    // ram_data_elts, as written and read back, satisfies the relation of Gamma_mu
    TestAssert(forall{s : s in calc | IsIdentity(MonodromyRelation(
        [DecodePerm(EncodePerm(x), Degree(Parent(x))) : x in s`ram_data_elts], h))},
      Sprintf("order %o.%o: every ram_data_elts satisfies the relation of Gamma_mu", D, D*L));
    // the rows, written and read back by GeneraFileToRecords, keep the fields
    fn := Sprintf("tests/tmp-genera-%o-%o.m", D, D*L);
    f := Open(fn, "w");
    WriteHeaderToFile(f);
    WriteSubgroupsDataToFile(f, calc, O);
    delete f;
    back := GeneraFileToRecords(fn : sort := false);
    System("rm -f " cat fn);
    TestAssertEq([<r`label, r`genus, r`base_genus, r`fuchsian_index, [r`nu2, r`nu3, r`nu4, r`nu6], r`torsion, [Eltseq(x) : x in r`ram_data_elts], #r`generators> : r in back],
      [<r`label, r`genus, h, r`fuchsian_index, [r`nu2, r`nu3, r`nu4, r`nu6], r`torsion, [Eltseq(x) : x in r`ram_data_elts], #r`generators> : r in calc],
      Sprintf("order %o.%o: the written rows read back with base_genus = h", D, D*L));
  end if;
end for;

// D = 6 (h = 0, orders 2, 4, 6): every ram_data_elts has product one, as the
// demo in qm-mazur needs to feed it to BelyiMap (N = 2 only in degree 1, for time)
SetSeed(1);
O := MaximalOrder(QuaternionAlgebra(6));
for deg in [1, 2, 6] do
  _, mu := HasPolarizedElementOfDegree(O, deg);
  for N in (deg eq 1 select [1, 2, 3] else [1, 3]) do
    calc := GenerateDataForGerbiestSurjectiveH(O, mu, N);
    TestAssert(forall{s : s in calc | #s`ram_data_elts eq 3 and IsIdentity(&*[DecodePerm(EncodePerm(x), Degree(Parent(x))) : x in s`ram_data_elts])},
      Sprintf("D=6 degree %o N=%o: every ram_data_elts (%o rows) has product one", deg, N, #calc));
  end for;
end for;

// EnhancedGenus(H, G, O, mu) takes mu in B or in O
_, mu := HasPolarizedElementOfDegree(O, 1);
calc := GenerateDataForGerbiestSurjectiveH(O, mu, 3);
G := EnhancedImageGL4(Aut(O, mu), O, 3);
H := calc[1]`subgroup;
TestAssertEq([EnhancedGenus(H, G, O, mu), EnhancedGenus(H, G, O, O!mu)], [calc[1]`genus, calc[1]`genus],
  "EnhancedGenus(H, G, O, mu) for mu in B and in O");

// psl2label is read off G1, the kernel of the determinant on G (decision D4).
// Before D4, G1 was the last det-trivial subgroup Subgroups listed, and at
// D = 6, degree 1, N = 3 psl2label changed with the seed.
outs := [];
for s in [1, 2] do
  // a fresh O each time, as in a new session: the seed changes its basis
  SetSeed(s);
  O := MaximalOrder(QuaternionAlgebra(6));
  _, mu := HasPolarizedElementOfDegree(O, 1);
  calc := GenerateDataForGerbiestSurjectiveH(O, mu, 3);
  Append(~outs, Sort([<r`Glabel, r`genus, r`index, r`psl2label, r`scalar_label> : r in calc]));
end for;
TestAssertEq(outs[1], outs[2], "D=6 degree 1 N=3: psl2label and scalar_label do not depend on the seed");

// the stored tables read back: GeneraTableToRecords parses the current format
recs := GeneraTableToRecords(6, 1, 3 : sort := false);
TestAssertEq(#recs, 36, "GeneraTableToRecords reads the 36 rows of genera-D6-deg1-k1-N3.m");
TestAssert(forall{r : r in recs | EnhancedGenus(r`ram_data_elts) eq r`genus},
  "genera-D6-deg1-k1-N3.m: the genus of each row agrees with its ram_data_elts");
TestAssertEq(#GeneraTableToRecords(6, 1, 3 : genus := 0), #[r : r in recs | r`genus eq 0],
  "GeneraTableToRecords filters by genus");
// an Eichler order whose Gamma_mu\H has genus 1: the stored rows say so
recs := GeneraTableToRecords("14.42", 1, 3 : sort := false);
TestAssert(#recs gt 0 and forall{r : r in recs | r`base_genus eq 1 and r`order_label eq "14.42"},
  "genera-D14.42-deg1-k1-N3.m: every row has base_genus 1");
TestAssert(forall{r : r in recs | IsIdentity(MonodromyRelation(r`ram_data_elts, 1)) and
    EnhancedGenus(r`ram_data_elts : BaseGenus := 1) eq r`genus},
  "genera-D14.42-deg1-k1-N3.m: ram_data_elts satisfies the relation and gives the genus");
