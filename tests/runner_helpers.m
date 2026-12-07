// Used by tests/run_all.m and tests/run_quick.m. Magma rejects load inside try
// and an error ends a magma -b run with exit status 0 (or skips one statement),
// so each test file runs in its own magma, whose log is scanned for errors and
// whose counts come back through a file TestRestoreCounts keeps updated.

// s quoted for a POSIX shell.
function ShellQuote(s)
  return "'" cat SubstituteString(s, "'", "'\\''") cat "'";
end function;

// s as a Magma string literal.
function MagmaQuote(s)
  s := SubstituteString(s, "\\", "\\\\");
  return "\"" cat SubstituteString(s, "\"", "\\\"") cat "\"";
end function;

function StartsWith(s, prefix)
  return #s ge #prefix and s[1..#prefix] eq prefix;
end function;

// The lines of s, keeping empty ones, which Split drops.
function SplitLines(s)
  lines := [];
  start := 1;
  while start le #s do
    stop := Index(s, "\n", start);
    if stop eq 0 then stop := #s + 1; end if;
    Append(~lines, s[start..stop - 1]);
    start := stop + 1;
  end while;
  return lines;
end function;

// lines with each line that Magma wrapped, ending in a backslash, rejoined.
function Unwrap(lines)
  out := [];
  carry := "";
  for l in lines do
    if #l gt 0 and l[#l] eq "\\" then
      carry cat:= l[1..#l - 1];
    else
      Append(~out, carry cat l);
      carry := "";
    end if;
  end for;
  return carry eq "" select out else out cat [carry];
end function;

// The error lines Magma printed in lines, each with the "In file" line that
// locates it when there is one. TestFail's own error is left out, as the
// child has already counted it. Caught errors print nothing.
function ErrorLines(lines)
  prefixes := ["User error", "Runtime error", "Internal error", "System error",
               "Fatal error", "Syntax error"];
  errs := [];
  for i in [1..#lines] do
    l := lines[i];
    if exists{p : p in prefixes | StartsWith(l, p)} and
       not StartsWith(l, "Runtime error: Test failed:") then
      j := i - 1;
      while j ge Max(1, i - 4) and not StartsWith(lines[j], "In file") do
        j -:= 1;
      end while;
      if j ge Max(1, i - 4) then
        // Magma also wraps the location without a backslash.
        loc := lines[j];
        for k in [j + 1..i - 1] do
          if loc[#loc] eq ":" or lines[k] eq "" or StartsWith(lines[k], ">>") then
            break;
          end if;
          loc cat:= (loc[#loc] eq " " select "" else " ") cat lines[k];
        end for;
        loc := loc[#loc] eq ":" select loc[1..#loc - 1] else loc;
      else
        loc := "";
      end if;
      // Magma wraps the message at a space, which it leaves at the line's end.
      k := i + 1;
      while k le Min(#lines, i + 5) and l[#l] eq " " and lines[k] ne "" do
        l cat:= lines[k];
        k +:= 1;
      end while;
      if loc ne "" then
        l := Sprintf("%o (%o)", l, loc);
      end if;
      Append(~errs, l);
    end if;
  end for;
  return errs;
end function;

function ReadCounts(counts_file)
  if not OpenTest(counts_file, "r") then
    return [0, 0, 0];
  end if;
  try
    counts := eval Read(counts_file);
  catch e
    counts := "unreadable";
  end try;
  error if Type(counts) ne SeqEnum or #counts ne 3 or
    exists{c : c in counts | Type(c) ne RngIntElt},
    "malformed counts file";
  return counts;
end function;

// Runs file in a fresh magma, with CHIMP from chimp_spec unless it is "", in
// the private directory dir. Returns its counts plus one failure if it logged
// an error other than a TestFail, or did not finish without counting one.
function RunInDir(file, chimp_spec, dir)
  driver := dir cat "/driver.m";
  counts_file := dir cat "/counts";
  done_file := dir cat "/done";
  log_file := dir cat "/log";
  chimp := chimp_spec eq "" select "" else Sprintf(
    "try AttachSpec(%o); catch e printf \"AttachSpec failed: %%o\\n\", e`Object; end try;\n",
    MagmaQuote(chimp_spec));
  Write(driver, Sprintf(
    "AttachSpec(\"spec\");\n%oload \"tests/test_helpers.m\";\n"
    cat "Z := Integers(); Z`ShimCurveTestCountsFile := %o;\nTestRestoreCounts([0, 0, 0]);\n"
    cat "load %o;\nWrite(%o, \"done\");\n",
    chimp, MagmaQuote(counts_file), MagmaQuote(file), MagmaQuote(done_file)));

  cmd := GetEnv("MAGMA_CMD");
  if cmd eq "" then
    cmd := "magma";
  end if;
  _ := System(Sprintf("%o -b %o < /dev/null 2>&1 | tee %o",
    ShellQuote(cmd), ShellQuote(driver), ShellQuote(log_file)));

  counts := ReadCounts(counts_file);
  lines := OpenTest(log_file, "r") select Unwrap(SplitLines(Read(log_file))) else [];
  errs := ErrorLines(lines);
  if #errs gt 0 then
    printf "[FAIL] %o: %oerror: %o%o\n", file,
      counts[2] gt 0 select "after a failed check, " else "", errs[1],
      #errs gt 1 select Sprintf(" (and %o more)", #errs - 1) else "";
    counts[2] +:= 1;
  elif not OpenTest(done_file, "r") and counts[2] eq 0 then
    tail := [l : l in lines | l ne ""];
    tail := tail[Max(1, #tail - 2)..#tail];
    printf "[FAIL] %o did not finish (killed, quit, crashed or a rethrown error); last output: %o\n",
      file, #tail eq 0 select "none" else Join(tail, " | ");
    counts[2] +:= 1;
  end if;
  return counts;
end function;

// Adds file's counts to this process's. A missing file, or an error in the
// runner itself, counts as one failure for file.
procedure RunTestFile(file, chimp_spec)
  print "";
  print "Running", file;
  dir := "";
  try
    if not OpenTest(file, "r") then
      printf "[FAIL] %o does not exist or cannot be read\n", file;
      TestBump(2);
    else
      dir := Pipe("mktemp -d \"${TMPDIR:-/tmp}/shimcurve-tests.XXXXXX\"", "");
      dir := dir[#dir] eq "\n" select dir[1..#dir - 1] else dir;
      counts := RunInDir(file, chimp_spec, dir);
      TestRestoreCounts([TestCounts()[k] + counts[k] : k in [1..3]]);
    end if;
  catch e
    // The last line of the message is the error itself.
    msg := [l : l in Split(Sprint(e`Object), "\n") | l ne ""];
    printf "[FAIL] %o: the test runner failed: %o\n", file,
      #msg eq 0 select "no message" else msg[#msg];
    TestBump(2);
  end try;
  if dir ne "" then
    _ := System("rm -rf " cat ShellQuote(dir));
  end if;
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
