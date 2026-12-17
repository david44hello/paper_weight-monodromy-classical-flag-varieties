# Deligne's Weight-Monodromy Conjecture Proved for Complete Intersections in Classical Flag Varieties

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Deligne's Weight-Monodromy Conjecture Proved for Complete Intersections in Classical Flag Varieties*.

## Summary

Over any finite extension `k` of `ℚ_p` and any prime `ℓ ≠ p`, we prove Deligne's `ℓ`-adic weight-monodromy conjecture in every cohomological degree for every smooth projective set-theoretic complete intersection of hypersurfaces in a polarized classical flag variety `(G/P) × T`, where `G` is any connected reductive group whose geometric simple factors have classical types `A_n`, `B_n`, `C_n`, or `D_n`, `P` is any parabolic subgroup, and `T` is any smooth projective toric variety. More generally, we prove the conjecture for every smooth zero locus of a regular section of a direct sum of nontrivial polynomial Schur-functor bundles on a product of Grassmannians and smooth projective toric varieties, including smooth complete intersections in Grassmannians, symplectic and orthogonal Grassmannians, Fano varieties of `(d - 1)`-planes, Gushel–Mukai varieties, and Debarre–Voisin fourfolds.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/weight_monodromy_classical_flag_varieties_v1.pdf` | Frozen `v1` manuscript PDF (20 pages) |
| `paper/weight_monodromy_classical_flag_varieties.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`WMFlags`, `32` `PROVED` mapped declarations across `18` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`32` `PROVED` mapped declarations, `0` custom axioms; Theorems A and B, Corollary C, and Theorem 6.1 kept in paper):** Algebraic and combinatorial steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including Lemma 2.1 for Weil `q`-numbers, uniqueness of the monodromy filtration, the sign-projection and Vandermonde computations of Propositions 3.2 and 3.3, the linear algebra of Theorem 4.1, root uniqueness in Lemma 5.2, roots-of-unity calculations in Lemma 5.3, and the counts of Section 7 and Corollary C, together with the final algebraic deductions of Corollary 2.2, Theorem 6.1, and Theorem B taking their geometric inputs as hypotheses. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
