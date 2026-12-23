# Deligne's Weight-Monodromy Conjecture Proved for Complete Intersections in Classical Flag Varieties

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/SFZJZ.UEBVH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25563473  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25320744  
**Hexagon:** https://hexagonmath.org/2612.03664  

## Summary

Over any finite extension `k` of `ℚ_p` and any prime `ℓ ≠ p`, we prove Deligne's `ℓ`-adic weight-monodromy conjecture in every cohomological degree for every smooth projective set-theoretic complete intersection of hypersurfaces in a polarized classical flag variety `(G/P) × T`, where `G` is any connected reductive group whose geometric simple factors have classical types `A_n`, `B_n`, `C_n`, or `D_n`, `P` is any parabolic subgroup, and `T` is any smooth projective toric variety. More generally, we prove the conjecture for every smooth zero locus of a regular section of a direct sum of nontrivial polynomial Schur-functor bundles on a product of Grassmannians and smooth projective toric varieties, including smooth complete intersections in Grassmannians, symplectic and orthogonal Grassmannians, Fano varieties of `(d - 1)`-planes, Gushel–Mukai varieties, and Debarre–Voisin fourfolds.

## Repository Contents

- `paper/weight_monodromy_classical_flag_varieties_v2.pdf` — Frozen `v2` manuscript PDF (20 pages).
- `paper/weight_monodromy_classical_flag_varieties_v2.tex` — Standalone public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_weight-monodromy-classical-flag-varieties/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_weight-monodromy-classical-flag-varieties/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_weight-monodromy-classical-flag-varieties/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 28 of 32 checked statements are proved unconditionally (Weil q-number weight and inversion lemmas in Section 1, the constant-ratio remark for Theorem A, Lemma 2.1 and uniqueness of the monodromy filtration, Section 3 dimension counts, sign-projection idempotence, pigeonhole vanishing, surviving monomials, Vandermonde expansion, reversal sign, and polynomial Gysin pushforward identities in Propositions 3.2 and 3.3, abstract 1-jet surjectivity under per-factor surjectivity hypotheses and the dimension count in Theorem 4.1, polynomial nonvanishing on infinite grids in Corollary 4.2, root uniqueness in Lemma 5.2, root-of-unity steps in Lemma 5.3, the dimension count of Proposition 7.1, type-D exponent identities in Section 7.1, anti-symmetry of quadratic minors and the Gysin constant in Proposition 7.2, and the dimension and rank counts in Corollary C), and 4 (weight symmetry in Corollary 2.2, the injectivity step of Theorem 6.1, and the final deduction and Frobenius-power descent steps of Theorem B) are proved from unformalized cohomological and geometric premises established in the paper or cited: the duality isomorphism of Corollary 2.2 from cohomology duality and Hard Lefschetz, the test-pairing existence of Theorem 6.1, Deligne's equal-characteristic weight-monodromy theorem, and the Galois identification over the finite extension in Theorem B, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A and B, Corollary C, Theorem 6.1, Propositions 3.2, 3.3, 5.4, 7.1, and 7.2, Lemmas 3.1, 5.1, 5.2, and 5.3, Theorem 4.1, Corollary 4.2, and the l-adic cohomological, adic, perfectoid-tilting, and geometric arguments are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:39:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
