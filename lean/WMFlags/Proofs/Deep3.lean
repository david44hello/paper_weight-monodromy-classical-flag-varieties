-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WMFlags.Defs.Vandermonde
public import WMFlags.Proofs.Vandermonde
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Span.Basic

/-! # Deepening rows: idempotence of the sign projection, span by `Δ_k`, density of grids

* `sec3_2_signSum_idem_proved`: `(∑_σ sgn σ σ)² = k! · ∑_σ sgn σ σ`.
* `prop3_3_1_span_proved`: the sign projection of a combination of the basis monomials with
  exponents `0, …, k - 1` is a multiple of `Δ_k`.
* `cor4_2_grid_proved`: a nonzero polynomial over a field does not vanish on a product of
  infinite sets.
-/

open Equiv Finset

public section
namespace WMFlags
open MvPolynomial

/-- Applying `σ` and then multiplying by `sgn σ` fixes every sign projection. -/
theorem h4_signSum_rename {R : Type*} [CommRing R] {k : ℕ} (σ : Perm (Fin k))
    (f : MvPolynomial (Fin k) R) :
    ((Perm.sign σ : ℤ) : R) • rename σ (signSum f) = signSum f := by
  unfold signSum
  rw [map_sum, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_smul, rename_rename, smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Perm.sign_mul,
    Equiv.coe_mulLeft, Perm.coe_mul]

theorem sec3_2_signSum_idem_proved (R : Type*) [CommRing R] (k : ℕ) (f : MvPolynomial (Fin k) R) :
    signSum (signSum f) = (k.factorial : R) • signSum f := by
  rw [show signSum (signSum f) =
      ∑ σ : Perm (Fin k), ((Perm.sign σ : ℤ) : R) • rename σ (signSum f) from rfl]
  simp_rw [h4_signSum_rename]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

/-- The sign projection as an `R`-linear map. -/
noncomputable def h4_signSumLin (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial (Fin k) R →ₗ[R] MvPolynomial (Fin k) R :=
  ∑ σ : Perm (Fin k), ((Perm.sign σ : ℤ) : R) • (rename (σ : Fin k → Fin k)).toLinearMap

theorem h4_signSumLin_apply (R : Type*) [CommRing R] (k : ℕ) (f : MvPolynomial (Fin k) R) :
    h4_signSumLin R k f = signSum f := by
  simp [h4_signSumLin, signSum, LinearMap.sum_apply]

/-- The generator case: the sign projection of `∏_b ξ_b^{a_b}` with `a : Fin k → Fin k` is a
multiple of `Δ_k` (a sign if `a` is a permutation, zero otherwise). -/
theorem h4_signSum_gen (R : Type*) [CommRing R] (k : ℕ) (a : Fin k → Fin k) :
    ∃ c : R, signSum (basisMonomial R (fun b => (a b : ℕ))) = c • vandermondeΔ R k := by
  by_cases ha : Function.Injective a
  · let τ : Perm (Fin k) := Equiv.ofBijective a (Finite.injective_iff_bijective.mp ha)
    obtain ⟨ε, -, hε⟩ := prop3_3_1_vandermonde_proved R k τ
    exact ⟨(ε : R), hε⟩
  · obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp ha
    refine ⟨0, ?_⟩
    rw [zero_smul]
    exact signSum_repeat (fun b => (a b : ℕ)) hne (congrArg Fin.val heq)

theorem prop3_3_1_span_proved (R : Type*) [CommRing R] (k : ℕ) (f : MvPolynomial (Fin k) R)
    (hf : f ∈ Submodule.span R
      (Set.range fun a : Fin k → Fin k => basisMonomial R (fun b => (a b : ℕ)))) :
    ∃ c : R, signSum f = c • vandermondeΔ R k := by
  have hle : Submodule.span R
      (Set.range fun a : Fin k → Fin k => basisMonomial R (fun b => (a b : ℕ))) ≤
      (Submodule.span R {vandermondeΔ R k}).comap (h4_signSumLin R k) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := h4_signSum_gen R k a
    change h4_signSumLin R k _ ∈ Submodule.span R {vandermondeΔ R k}
    rw [h4_signSumLin_apply, hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have hm := hle hf
  rw [Submodule.mem_comap, h4_signSumLin_apply, Submodule.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, hc.symm⟩

theorem cor4_2_grid_proved {K : Type*} [Field K] {n : ℕ} (S : Fin n → Set K)
    (hS : ∀ i, (S i).Infinite) (g : MvPolynomial (Fin n) K) (hg : g ≠ 0) :
    ∃ x : Fin n → K, (∀ i, x i ∈ S i) ∧ MvPolynomial.eval x g ≠ 0 := by
  by_contra! h
  apply hg
  refine MvPolynomial.funext_set S hS fun x hx => ?_
  rw [map_zero]
  exact h x fun i => hx i (Set.mem_univ i)

end WMFlags
