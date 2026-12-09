#!/usr/bin/env python3
"""Build code/jacobian_decomp/cmfdata.txt from the LMFDB's public database mirror.

One line per weight 2 newform orbit (LMFDB table mf_newforms), read by CMFLoad
in code/jacobian_decomp/helpers.m:

    label:level:cond:dim:rank:[traces]

  label   LMFDB newform orbit label, e.g. 67.2.a.b
  level   level of the newform
  cond    conductor of the nebentypus (1 = trivial character)
  dim     dimension of the Galois orbit over Q
  rank    analytic rank of the whole Galois orbit, analytic_rank * dim
          (the analytic rank of the abelian variety A_f, LMFDB convention).
          LMFDB's analytic_rank is not always proved; the script reports how
          many records have analytic_rank_proved false.
  traces  trace over the orbit of a_p, one entry for each prime p < 1000

This is the format of Sutherland's cmfdata.txt
(AndrewVSutherland/ell-adic-galois-images, groups/cmfdata.txt) without its
trace_hash field. X0DNdata needs only the trivial character and levels up to
max(D*N) of the table it writes, i.e. 1000 for SignatureTableX0DN_1000_1.txt.

Usage (needs psycopg2, e.g. pip install psycopg2-binary):

    python3 code/jacobian_decomp/make_cmfdata.py [--maxlevel 1000]
        [--out code/jacobian_decomp/cmfdata.txt] [--all-characters]

It reads devmirror.lmfdb.xyz, the LMFDB's public read-only PostgreSQL mirror
(user and password lmfdb), in one query of a few seconds. The web API at
www.lmfdb.org/api serves the same table but answers bulk requests with a
captcha.
"""
import argparse

import psycopg2

PRIMES = [p for p in range(2, 1000) if all(p % q for q in range(2, int(p**0.5) + 1))]
assert len(PRIMES) == 168


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--maxlevel", type=int, default=1000)
    ap.add_argument("--out", default="code/jacobian_decomp/cmfdata.txt")
    ap.add_argument("--all-characters", action="store_true",
                    help="all nebentypes, not only the trivial character")
    a = ap.parse_args()
    conn = psycopg2.connect(host="devmirror.lmfdb.xyz", dbname="lmfdb",
                            user="lmfdb", password="lmfdb", connect_timeout=60)
    cur = conn.cursor()
    q = ("select label, level, char_conductor, dim, analytic_rank, traces, "
         "analytic_rank_proved "
         "from mf_newforms where weight = 2 and level <= %s")
    if not a.all_characters:
        q += " and char_orbit_index = 1"
    q += " order by level, char_orbit_index, hecke_orbit"
    cur.execute(q, (a.maxlevel,))
    n = unproved = 0
    with open(a.out, "w") as f:
        for label, level, cond, dim, ar, traces, proved in cur:
            assert ar is not None, label
            # traces[0] is a_1 = dim; the trace form runs to a_1000.
            assert traces is not None and len(traces) >= 997 and traces[0] == dim, label
            f.write("%s:%d:%d:%d:%d:[%s]\n" % (
                label, level, cond, dim, ar * dim,
                ",".join(str(int(traces[p - 1])) for p in PRIMES)))
            n += 1
            unproved += not proved
    print("wrote %d records to %s, %d with analytic_rank_proved false"
          % (n, a.out, unproved))


if __name__ == "__main__":
    main()
