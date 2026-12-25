# Electronic supplement

**The locally irregular chromatic index of generalized Petersen graphs of girth at least five**

The proof uses three small, plain-text certificate files. This directory also contains the Lean sources and a separate Python implementation of the coloring algorithm. Extract the archive before running any command. No network connection or third-party Python packages are needed once Python and, for the formal proof, Lean are installed.

## 1. Finite certificates

Use Python 3.10 or later. Open a terminal in this directory and run

    python check.py

Use python3 in place of python if required by your system. Keep assertions enabled. The checker rejects optimized mode. Expected output is in finite-check.txt. The script reads only the text files described below. It imports neither the coloring algorithm nor the Lean development.

- directions.txt contains the 23 rows of Appendix A in order. The first two numbers are the representative (a,b). The next six hexadecimal masks are in the order A0 B0 C0 A1 B1 C1. Bit 0 is the least significant bit. The checker obtains the partition independently from the differences of threshold forms. It checks 3,004 combinations of representative, half and position.
- blocks.txt contains one line per family in Appendix B. Each line is p q r w P U1 U2 ... . The strings P and Ui are octal digit strings with the first column at the left. Their lengths in columns are their digit counts divided by w. The checker tests all 11 periods and 46 closing blocks, prefix agreement, the length bounds and residue coverage.
- words.txt contains 715 lines of the form n k word. Each word has n digits, including any leading zeros. The first digit is column 0 and each digit is 4A+2B+C. These are exactly the pairs remaining after the first two tests in Lemma 11. There are 63,525 digits in all.

The script checks all 24,781 admissible pairs with n below 320. For the exceptional graphs it enumerates the rim colorings separately for each representative of the spoke word under rotations and complement. To test the enumeration on positive instances, it also counts all labeled binary colorings for (5,2) and (11,3).

## 2. Querying an optimal coloring

    python access.py 321 10 0
    python access.py 21 9 12
    python access.py 11 5 3

The arguments are n, k and an index i, reduced modulo n. The output gives the colors of u_i u_(i+1), v_i v_(i+k) and u_i v_i, respectively. The first command in the example returns the triple (0,0,0). After loading the three fixed text files, access.py implements the arithmetic of Corollary 13 without materializing the whole graph. For repeated queries in Python, import prepare from access, call method, at = prepare(n,k) once, then use at(i) for each position. The complexity statement is for word-RAM arithmetic.

    python test_access.py

This additional test checks outputs by building the actual undirected edges and recomputing the degrees in the appropriate color. It covers every admissible pair with 5 <= n <= 360 and 130 larger pairs. See access-test.txt. These are implementation tests. The all-parameter theorem is proved in the manuscript and in Lean.

## 3. Rebuilding the formal proof

Install the official [Lean 4.37.1 distribution](https://github.com/leanprover/lean4/releases/tag/v4.37.1), including leanchecker. No Mathlib, external solver or network service is used by the build. The pinned version is recorded in lean/lean-toolchain. Work from the lean directory.

    cd lean
    python verify.py --fresh

If needed, pass the path to the distribution's bin directory using --bin. For example, on Windows with a portable distribution use

    python verify.py --fresh --bin "D:\lean-4.37.1-windows\bin"

Without --fresh the script still builds the 27 modules into an empty temporary directory, checks the axiom lists and runs leanchecker on every local module. The --fresh switch additionally replays Main and its imported declarations into an empty environment. Both replay modes use Lean's kernel. The build needs temporary write access to the lean directory. Use --jobs 1 to reduce the number of concurrent compiler processes.

The sources are identical to those in the recorded clean build. The file lean/logs/clean-build.txt gives the source hashes and the per-module checks. The separate record lean/logs/fresh.txt is the result of running leanchecker --fresh -v Main on the same clean build. The final PASS line from verify.py lists GP.paper53, GP.classification and GP.exceptions.

### Proof map

| Mathematical object | File or declaration in lean/ |
| --- | --- |
| Main theorem, isomorphism formulation, exact index | Main.lean, GP.paper53, GP.classification, GP.exceptions |
| Undirected endpoints, adjacency and girth | Petersen.lean |
| Enumeration of incident edges by color | Incidence.lean, GP.endpoint_iff |
| Local degree tests and signed pullback | Graph.lean, Base.lean |
| Explicit relabelings of the exceptional graphs | Isomorphism.lean |
| Rational approximation and existence of a branch | Near.lean, ShortRelations.lean |
| Transfer of the threshold order and all direction tables | Order.lean, Panel.lean, Tables.lean |
| Wraparound between the two halves | Circle.lean |
| Validity of insertions and block data | Grid.lean, Join.lean, Board.lean, Families.lean |
| Finite scans and row certificates | Finite.lean, Range.lean, CasesA.lean through CasesD.lean, Small.lean |
| Boolean refutations and three-color witnesses | Normalize.lean, No7.lean, No11.lean, Exceptions.lean |

The formal proof needs the covering implication of Lemma 3. The disjointness observation and the word-RAM analysis in Corollary 13 are proved in the manuscript. The Lean sources do not trust outputs of the Python utilities. The optional lean/witness.py reads its data from the Lean sources and prints a full coloring. It may choose a different valid projection from access.py. Its separate test run is recorded in lean/logs/witness.log.

SHA256SUMS lists all files in this directory except the checksum manifest itself, with relative paths. The checksums identify the distributed files.
