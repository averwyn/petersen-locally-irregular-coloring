# The locally irregular chromatic index of generalized Petersen graphs of girth at least five

[![Verify research artifacts](https://github.com/averwyn/petersen-locally-irregular-coloring/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/averwyn/petersen-locally-irregular-coloring/actions/workflows/verify.yml)

[中文导读](README.zh-CN.md) · [Proof dependencies](docs/proof-map.md) · [Reproduction](REPRODUCTION.md) · [Citation](#citation-and-reuse) · [Changes](CHANGELOG.md)

[Read the manuscript (PDF)](paper/Manuscript.pdf) · [LaTeX source](paper/Manuscript.tex) · [Verification guide](supplement/README.md) · [Lean theorems](supplement/lean/Main.lean)

**Status** — Anonymous working draft. This version has not undergone journal peer review.

A locally irregular edge-coloring requires the endpoints of each edge to have different degrees in the color of that edge. The manuscript gives a proof of [Conjecture 5.3 of Lužar et al.](https://arxiv.org/pdf/2210.04649#page=15) for generalized Petersen graphs of girth at least five. Two colors suffice except for two isomorphism classes, represented by GP(7,2) and GP(11,2). Both require three colors.

For large graphs, a rational approximation leads to one of two constructions. The first uses step functions on a circle. The second inserts periodic blocks into shorter colorings. The remaining finite cases have explicit certificates.

## Check the finite cases

From the repository root, run the following commands with Python 3.10 or later. No third-party Python packages are required.

```sh
cd supplement
python check.py
python access.py 321 10 0
```

The checker should end with `PASS: all finite checks`. The example returns color 0 on each of the three edges at index 0, in the order outer edge, inner edge, spoke. See [the certificate tables and test instructions](supplement/README.md) for details.

## Check the classification in Lean

With [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) and `leanchecker` installed, start from the repository root.

```sh
cd supplement/lean
python verify.py --fresh
```

The formal proof covers the classification for all admissible parameters. The main declarations are `GP.paper53`, `GP.classification` and `GP.exceptions`. The disjointness argument in Lemma 3 and the word-RAM running-time bounds in Corollary 13 are proved in the manuscript only.

## Use of generative AI

OpenAI Codex contributed to the mathematical arguments, the search for coloring certificates, the Lean formalization, the verification programs, and the drafting and revision of the manuscript. Section 7 describes the checks and their scope.

## Citation and reuse

For the verification software, see [CITATION.cff](CITATION.cff). Cite the mathematical result separately, for example,

> *The locally irregular chromatic index of generalized Petersen graphs of girth at least five*, Theorem 1, working paper, [version 1.0.0](https://github.com/averwyn/petersen-locally-irregular-coloring/blob/v1.0.0/paper/Manuscript.pdf).

Original Python and Lean sources in the supplement are covered by the [MIT License](LICENSE-MIT), including identical copies in the release. The paper, independent documentation, data and separate certificates are excluded. See [license scope](LICENSE).

[Report a discrepancy](https://github.com/averwyn/petersen-locally-irregular-coloring/issues) · [Download v1.0.0](https://github.com/averwyn/petersen-locally-irregular-coloring/releases/tag/v1.0.0) · [Related snark research](https://github.com/averwyn/snark-coloring-notes)
