load "tests/test_helpers.m";

print "== regression_genera_generate ==";

// data/genera-tables/generate.m ends in quit, so it runs in its own Magma
// session, in a temporary copy of the repository layout (spec and code
// linked, an empty data/genera-tables).
GGHere := GetCurrentDirectory();
// The running binary, as Magma's own packages find it (MAGMA_CMD, set by the
// launcher); failing that, magma on PATH, which may be another build.
GGMagma := GetEnv("MAGMA_CMD");
GGFromPath := #GGMagma eq 0;
if GGFromPath then GGMagma := "magma"; end if;

// Runs generate.m in dir; returns its output without spaces, newlines and
// backslashes (Magma wraps a long message mid-phrase).
function GGRun(dir, D, deg, k, N)
  lg := dir cat "generate.log";
  System(Sprintf("cd '%o' && '%o' -S 1 D:=%o deg:=%o k:=%o N:=%o '%o/data/genera-tables/generate.m' < /dev/null > '%o' 2>&1",
    dir, GGMagma, D, deg, k, N, GGHere, lg));
  return &cat Split(Read(lg), " \n\\");
end function;

// The new file in dir and the shipped one, byte for byte. The shipped files
// were written by Magma V2.30-1; another build may differ, so do not "fix" them.
function GGSame(dir, name)
  fn := dir cat "data/genera-tables/" cat name;
  return System("test -e '" cat fn cat "'") eq 0 and Read(fn) eq Read(GGHere cat "/data/genera-tables/" cat name);
end function;

if System(Sprintf("command -v '%o' > /dev/null", GGMagma)) ne 0 then
  TestSkip("generate.m: MAGMA_CMD is unset and there is no magma on PATH to run it");
else
  GGVer := Pipe(Sprintf("'%o' -b", GGMagma), "a, b, c := GetVersion(); printf \"V%o.%o-%o\\n\", a, b, c; quit;");
  printf "generate.m runs %o%o, Magma %o", GGMagma, GGFromPath select " (from PATH)" else "", GGVer;
  // Every step after mktemp is in the try: on an error, remove GGTmp and re-raise.
  GGTmp := Pipe("mktemp -d", "");
  GGTmp := GGTmp[1..#GGTmp - 1] cat "/";   // drop mktemp's newline
  try
    System("mkdir -p '" cat GGTmp cat "data/genera-tables' '" cat GGTmp cat "data/quaternion-orders'");
    System(Sprintf("cp data/quaternion-orders/quaternion-orders.txt '%odata/quaternion-orders/'", GGTmp));
    System(Sprintf("ln -s '%o/spec' '%o/code' '%o'", GGHere, GGHere, GGTmp));

    // k = 1 takes mu from HasPolarizedElementOfDegree: the class 1 mu of
    // PolarizedOrderClasses is the same element, but this file changes with it.
    GGOut := GGRun(GGTmp, 15, 1, 1, 1);
    TestAssert(Position(GGOut, "GENERATED15deg1k1N1") gt 0 and GGSame(GGTmp, "genera-D15-deg1-k1-N1.m"),
      "generate.m: D = 15, deg 1, k = 1, N = 1 is the shipped file, byte for byte");

    // 15 has two classes in degree 1; class 2 at level 1 takes about a second
    GGOut := GGRun(GGTmp, 15, 1, 2, 1);
    GGFn := GGTmp cat "data/genera-tables/genera-D15-deg1-k2-N1.m";
    TestAssert(Position(GGOut, "GENERATED15deg1k2N1") gt 0,
      "generate.m: D = 15, deg 1, k = 2 completes");
    GGRows := System("test -e '" cat GGFn cat "'") eq 0 select GeneraFileToRecords(GGFn : sort := false) else [];
    TestAssert(#GGRows gt 0 and forall{r : r in GGRows | r`mu_label eq "15.15.1.2"},
      "generate.m: k = 2 writes rows with mu_label 15.15.1.2");
    TestAssert(GGSame(GGTmp, "genera-D15-deg1-k2-N1.m"),
      "generate.m: D = 15, deg 1, k = 2, N = 1 is the shipped file, byte for byte");

    // a class past the last is refused by name, and nothing is written
    GGOut := GGRun(GGTmp, 15, 1, 3, 1);
    TestAssert(Position(GGOut, "k=3,but15indegree1has2classesinPolarizedOrderClasses") gt 0
      and System("test -e '" cat GGTmp cat "data/genera-tables/genera-D15-deg1-k3-N1.m'") ne 0,
      "generate.m: k = 3 > #PolarizedOrderClasses(O, 1) = 2 is refused");
  catch e
    System("rm -rf '" cat GGTmp cat "'");
    error e;
  end try;
  System("rm -rf '" cat GGTmp cat "'");
end if;
