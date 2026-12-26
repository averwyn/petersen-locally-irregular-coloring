# Reproducing the paper

Use Python 3.10 or later with assertions enabled. The Python checks use the standard library. From the repository root, enter `supplement/` before running these commands. Use `python3` if needed.

| Command | Evidence |
|---|---|
| `sha256sum --check --strict SHA256SUMS` | Check supplement integrity with GNU coreutils |
| `python -B check.py` | Check finite certificates. Expect `PASS: all finite checks` |
| `python -B access.py 321 10 0` | Read the three edge colors at index zero. All should be zero |
| `python -B test_access.py` | Test the separate coloring implementation |
| `python -B lean/verify.py --fresh --jobs 2` | Build and replay 27 Lean modules including a fresh replay of Main and its imports |

For the last command use [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) with leanchecker. Pass `--bin` followed by the distribution's bin directory if needed. The full workflow downloads the pinned Linux archive and verifies its SHA-256 before extraction. Allow several minutes for the build and replay.

The [formal statements](supplement/lean/Main.lean) include `GP.paper53`, `GP.classification` and `GP.exceptions`. See the [supplement](supplement/README.md) for the distinction between the classification, the covering implication of Lemma 3 and the separate running-time analysis.

## Automated checks

The [workflow](https://github.com/averwyn/petersen-locally-irregular-coloring/actions/workflows/verify.yml) runs the first three commands on pushes to main and pull requests. For the full suite, choose **Run workflow**, select a revision and enable the **full** option. A successful default run does not certify the optional checks.

For a discrepancy, report the commit, command, tool versions and first failing check in an [issue](https://github.com/averwyn/petersen-locally-irregular-coloring/issues). For a proof question include the result number and step in the [proof map](docs/proof-map.md).
