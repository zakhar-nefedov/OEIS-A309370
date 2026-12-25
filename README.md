# Files for "Sidon subsets of the binary cube"

Tools used: Python 3 with numpy and scipy 1.18.1, gcc, Lean 4.37.1, nauty and Traces 2.8.8,
CaDiCaL 3.1.1, lrat-check from https://github.com/marijnheule/drat-trim.

- `sidon_sets_7_20.txt`: the thirteen sets of Theorem 1.2 and the 24-element set of Section 5,
  one block per n. `code/verify_lower.py` rebuilds them from the orbit representatives and checks
  them against this file.
- `certificates.txt`: the certificates of Table 3, in full, with the value of V worked out
  term by term for every n.
- `code/`: search (`search.cpp`, `sweep.py`), checks (`verify_lower.py`, `verify_upper.py`,
  `check_symmetry.py`), the proof of a(7) = 24 (`a7.c`) and all formal proofs (`SidonProofs.lean`).
- `lp/lp_bounds.py` (Section 4): `python3 lp_bounds.py`. Bounds, integer version, certificates,
  growth. For n = 9 it finds a smaller certificate than the one printed in the paper; both are valid.
- `nauty/make_nauty.py` (Sections 3 and 7): writes the `.dre` files, runs dreadnaut, compares orders.
- `classification/` (Section 5.2): `driver.py` runs `a7 classify` in pieces and can be resumed.
  `lev13.bin` to `lev15.bin` are the representatives of sizes 13 to 15 (64-bit masks).
- `brute_force/count15.c` (Section 5.4): counts the Sidon 15-sets containing 0 (about 5 minutes).
- `sat/` (Sections 5.4 and 9). `encode.py` builds the encodings. `section9.py CADICAL SECONDS` runs
  the four n = 8 cases, `proofs.py CADICAL LRAT_CHECK` makes and checks the proofs for orders 5 and
  7, and `section5_4.py CADICAL SECONDS` (after `gcc -O2 -o a7 ../code/a7.c`) runs the 1700 cases
  of the cross-check. `section5_4.csv` has each result and the SHA-256 of its encoding.
- `dist96` (Section 5.5): enumerates the distance distributions N_0..N_7 that the constraints of Section 5.5 
	allow for a Sidon set of size 25 in {0,1}^7, and counts those with N_7 = 0 and N_7 = 2. Run `./dist96 1` 
	for the count of the paper, which requires N_d to be even for d >= 1; ./dist96 with no argument 
	drops that constraint, for comparison. `dist96.log` has both runs: 96 distributions, 8 of them 
	with N_7 = 0, and 398 without the evenness constraint (about 3 seconds)

The files in `lp`, `nauty`, `classification`, `brute_force` and `sat` were written and run on
23 December 2026. They are new versions, not the files used for the first draft. All results agree
with the paper. The random sample of Section 5.4 is a new one, with a fixed seed.
