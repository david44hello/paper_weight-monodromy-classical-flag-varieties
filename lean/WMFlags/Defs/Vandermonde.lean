-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The Vandermonde class and the sign projection (Sections 3.2 and 3.3)

For one Grassmannian block of rank `k`, the classes `ξ_1, …, ξ_k` of Section 3 are modelled by the
variables `X b` (`b : Fin k`) of a polynomial ring. The symmetric group `S_k` permutes the variables.

* `vandermondeΔ R k` is the paper's `Δ_k = ∏_{a < b} (ξ_a - ξ_b)`.
* `signSum f = ∑_σ sgn(σ) σ·f` is the sign projection `e_χ` of Section 3.2 without the factor
  `1/k!` (that factor does not change which classes it kills).
* `gysinPush p f` models the pushforward along a product of `k` projective bundles of rank `k`: a
  monomial `∏_b ξ_b^{m_b}` goes to `∏_b p (m_b)`, where `p m` is the pushforward of `ξ^m` along one
  `ℙ^{k-1}`-bundle. The paper uses only `p m = 0` for `m < k - 1` and `p (k - 1) = 1`; the values of
  `p` above `k - 1` (which depend on the Chern classes of the bundle) are left arbitrary.
-/

@[expose] public section

namespace WMFlags

open MvPolynomial

/-- The Vandermonde class `Δ_k = ∏_{a < b} (ξ_a - ξ_b)` of one block of rank `k`. -/
noncomputable def vandermondeΔ (R : Type*) [CommRing R] (k : ℕ) : MvPolynomial (Fin k) R :=
  ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (X a - X b)

/-- The sign projection `∑_σ sgn(σ) σ·f` (the paper's `e_χ` up to the factor `1/k!`). -/
noncomputable def signSum {R : Type*} [CommRing R] {k : ℕ} (f : MvPolynomial (Fin k) R) :
    MvPolynomial (Fin k) R :=
  ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : R) • rename σ f

/-- The basis monomial `∏_b ξ_b^{a_b}`. -/
noncomputable def basisMonomial (R : Type*) [CommRing R] {k : ℕ} (a : Fin k → ℕ) :
    MvPolynomial (Fin k) R :=
  ∏ b : Fin k, X b ^ a b

/-- The Gysin pushforward along a product of `k` projective bundles of rank `k`, sending the monomial
`∏_b ξ_b^{m_b}` to `∏_b p (m_b)` and extended linearly. -/
noncomputable def gysinPush {R : Type*} [CommRing R] {k : ℕ} (p : ℕ → R)
    (f : MvPolynomial (Fin k) R) : R :=
  (AddMonoidAlgebra.coeff f).sum fun m c => c * ∏ b : Fin k, p (m b)

end WMFlags
