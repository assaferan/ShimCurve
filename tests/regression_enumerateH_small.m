load "tests/test_helpers.m";

print "== regression_enumerateH_small ==";

// Keep these cases reasonably small while still exercising the full pipeline:
// D = 6, and D = 10 and 14, whose elliptic data are not those of D = 6.
for D in [6, 10, 14] do
  del := 1;
  N := 3;
  SetSeed(1);
  B := QuaternionAlgebra(D);
  O := MaximalOrder(B);
  tr, mu := HasPolarizedElementOfDegree(O, del);
  TestAssert(tr, Sprintf("D=%o: polarized element exists for regression case", D));

  if tr then
    calc := GenerateDataForGerbiestSurjectiveH(O, mu, N);
    TestAssert(#calc gt 0, Sprintf("D=%o: GenerateDataForGerbiestSurjectiveH produced records", D));
    _, _, ords, h := NormalizerPlusData(O, mu);

    top := Minimum(#calc, 10);
    for i in [1..top] do
      s := calc[i];
      if assigned s`ram_data_elts then
        TestAssertEq(EnhancedGenus(s`ram_data_elts : BaseGenus := h), s`genus,
          Sprintf("D=%o: genus from ramification matches record (%o)", D, i));
        nu := EnhancedEllipticPoints(s`ram_data_elts : Orders := ords);
        TestAssertEq([nu[2], nu[3], nu[4], nu[6]], [s`nu2, s`nu3, s`nu4, s`nu6],
          Sprintf("D=%o: elliptic points from ramification match record (%o)", D, i));
      else
        TestSkip(Sprintf("Record %o has no ram_data_elts field", i));
      end if;
    end for;
  end if;
end for;
