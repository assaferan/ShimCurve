// Used by tests/run_all.m and tests/run_quick.m after tests/test_helpers.m.
// Magma rejects load inside try and eval, and an error ends a magma -b run
// with exit status 0, so each test file runs in its own magma process; its
// counts come back through a file that TestRestoreCounts keeps up to date.

function RunnerTmp(suffix)
  dir := GetEnv("TMPDIR");
  if dir eq "" then
    dir := "/tmp/";
  elif dir[#dir] ne "/" then
    dir cat:= "/";
  end if;
  return Sprintf("%oshimcurve-tests-%o.%o", dir, Getpid(), suffix);
end function;

// Runs file in a fresh magma with spec, and CHIMP from chimp_spec unless it is
// "". Adds its counts to this process's; an error that is not a TestFail
// counts as one failure, so a file that stops early is never double counted.
procedure RunTestFile(file, chimp_spec)
  driver := RunnerTmp("m");
  counts_file := RunnerTmp("counts");
  done_file := RunnerTmp("done");
  log_file := RunnerTmp("log");
  _ := System(Sprintf("rm -f %o %o %o", counts_file, done_file, log_file));
  chimp := chimp_spec eq "" select "" else
    Sprintf("try AttachSpec(\"%o\"); catch e ; end try;\n", chimp_spec);
  Write(driver, Sprintf(
    "AttachSpec(\"spec\");\n%oload \"tests/test_helpers.m\";\n"
    cat "Z := Integers(); Z`ShimCurveTestCountsFile := \"%o\";\nTestReset();\n"
    cat "load \"%o\";\nWrite(\"%o\", \"done\");\n",
    chimp, counts_file, file, done_file) : Overwrite := true);

  print "";
  print "Running", file;
  _ := System(Sprintf("magma -b %o < /dev/null 2>&1 | tee %o", driver, log_file));

  counts := OpenTest(counts_file, "r") select eval Read(counts_file) else [0, 0, 0];
  if not OpenTest(done_file, "r") and counts[2] eq 0 then
    // Report from the last line that mentions an error to the end of the log.
    lines := OpenTest(log_file, "r") select Split(Read(log_file), "\n") else [];
    i := #lines;
    while i gt 1 and Position(lines[i], "rror") eq 0 do
      i -:= 1;
    end while;
    msg := #lines eq 0 select "no output" else &cat[lines[j] cat " " : j in [i..#lines]];
    printf "[FAIL] %o stopped with an error: %o\n", file, msg;
    counts[2] +:= 1;
  end if;
  TestRestoreCounts([TestCounts()[k] + counts[k] : k in [1..3]]);
  _ := System(Sprintf("rm -f %o %o %o %o", driver, counts_file, done_file, log_file));
end procedure;

// Prints the summary and exits with status 1 if anything failed.
procedure FinishTestRun(label)
  print "";
  printf "%o complete: %o pass(es), %o failure(s), %o skip(s)\n", label,
    TestPassCount(), TestFailureCount(), TestSkipCount();
  if TestFailureCount() gt 0 then
    exit 1;
  end if;
end procedure;
