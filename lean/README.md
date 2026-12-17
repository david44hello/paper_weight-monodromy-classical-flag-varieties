# Lean proofs: the algebraic steps of weight-monodromy for complete intersections in classical flag varieties

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_weight-monodromy-classical-flag-varieties).

The paper's theorems are statements about the étale cohomology of varieties over p-adic fields and about perfectoid spaces. Lean's mathematical library (Mathlib) does not yet have the weights, monodromy operators, perfectoid spaces and tilting comparisons that they need, so they are not formalized here. This folder proves in Lean 4, with Mathlib, the algebra and combinatorics on which their proofs run: Lemma 2.1 (weight-monodromy passes to a weight-symmetric subspace) for Weil q-numbers, the uniqueness of the monodromy filtration, the weight symmetry of Corollary 2.2, the final deductions in the proof of Theorem B, the sign-projection and Vandermonde computations of Propositions 3.2 and 3.3, the linear algebra and dimension count of Theorem 4.1 and the density of grids in Corollary 4.2, the uniqueness of roots in Lemma 5.2, the roots of unity in Lemma 5.3, the final step of Theorem 6.1, and the counts of Section 7 and Corollary C. They are proved from Lean's three standard axioms, with no other axiom, no cited result and no computer check assumed.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 32 distinct declarations across 32 mapped rows (25 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
