# Proof map for Theorem 1

[Paper](../paper/Manuscript.pdf) · [Source](../paper/Manuscript.tex) · [Verification guide](../REPRODUCTION.md)

Arrows indicate selected inputs to an argument. Read the numbered statements in the paper for their exact hypotheses.

## Two constructions and the finite cases

```mermaid
flowchart TD
    D["Lemma 3 · dichotomy for n at least 320"] --> A["Half-turn condition"]
    D --> B["Short relation"]
    A --> P["Proposition 5 · circle construction"]
    B --> Q["Proposition 8 · periodic blocks"]
    I["Lemma 9 · insertion"] --> Q
    P --> T["Theorem 1 · classification"]
    Q --> T
    F["Lemma 11 · remaining pairs below 320"] --> T
    E["Lemma 12 · two exceptional classes"] --> T
    L["Equal degrees exclude one color"] --> T
```

For large parameters, Lemma 3 supplies at least one construction. Proposition 8 already applies from 42 under its stated hypotheses. The proof of Theorem 1 uses the split at 320. For smaller parameters, separate the exceptional isomorphism classes before applying Lemma 11.

## What to audit

| Claim | Evidence |
|---|---|
| Finite cases and exceptional classes | [Certificate checker](../supplement/check.py) and [input formats](../supplement/README.md) |
| Classification for all admissible parameters | [Main.lean](../supplement/lean/Main.lean), including GP.paper53, GP.classification and GP.exceptions |
| Mutually exclusive alternatives in Lemma 3 | Manuscript, Section 3. The classification needs only coverage |
| Running time in Corollary 13 | Manuscript, Section 6. Tests of [access.py](../supplement/access.py) check sample outputs |

The finite Python checks and Lean replay are independent. The Lean proof does not use Python output as an axiom.
