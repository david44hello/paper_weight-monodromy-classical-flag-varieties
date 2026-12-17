-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WMFlags.Defs.Vandermonde
public import WMFlags.Defs.WeightMonodromy
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Sections 6 and 7: small algebraic and combinatorial claims

Proofs of `thm6_1_injective`, `prop7_1_dimension`, `section7_1_typeD`,
`theoremA_constant_ratio`, `prop7_2_plucker`, `corC_rank`, `corC_numbers`.
-/

public section

namespace WMFlags

open MvPolynomial

/-- **Theorem 6.1, final step.** -/
theorem thm6_1_injective_proved {K : Type*} [Field K] {V U V₂ U₂ : Type*} [AddCommGroup V]
    [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup V₂] [Module K V₂] [AddCommGroup U₂] [Module K U₂]
    (f : V →ₗ[K] U) (g : V₂ →ₗ[K] U₂) (pairV : V →ₗ[K] V₂ →ₗ[K] K)
    (pairU : U →ₗ[K] U₂ →ₗ[K] K)
    (htest : ∀ a : V, a ≠ 0 → ∃ b : V₂, ∃ m : K, m ≠ 0 ∧ pairV a b ≠ 0 ∧
      pairU (f a) (g b) = m * pairV a b) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  obtain ⟨b, m, hm, hab, heq⟩ := htest a hne
  rw [ha, map_zero, LinearMap.zero_apply] at heq
  exact hab ((mul_eq_zero.mp heq.symm).resolve_left hm)

/-- **Proposition 7.1, dimension count.** -/
theorem prop7_1_dimension_proved (n : ℤ) (d : ℕ → ℤ) (r : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.Icc 1 r, d j * (n - d j) - ∑ j ∈ Finset.Ico 1 r, d j * (n - d (j + 1)) =
      ∑ j ∈ Finset.Ico 1 r, d j * (d (j + 1) - d j) + d r * (n - d r) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hk,
      Finset.sum_Ico_succ_top hk]
    linear_combination ih

/-- **Section 7.1, type `D_m` with both spinor nodes omitted.** -/
theorem section7_1_typeD_proved {Λ ι : Type*} [AddCommGroup Λ] (J : Finset ι) (ω : ι → Λ)
    (ωm1 ωm : Λ) (c : ι → ℤ) (a b : ℤ) (hc : ∀ j ∈ J, 0 ≤ c j) (ha : 0 ≤ a) (hab : a ≤ b) :
    (2 : ℤ) • (∑ j ∈ J, c j • ω j + a • ωm1 + b • ωm) =
      ∑ j ∈ J, (2 * c j) • ω j + (2 * a) • (ωm1 + ωm) + (b - a) • ((2 : ℤ) • ωm) ∧
    (∀ j ∈ J, 0 ≤ 2 * c j) ∧ 0 ≤ 2 * a ∧ 0 ≤ b - a := by
  have hs : ∑ j ∈ J, (2 * c j) • ω j = (2 : ℤ) • ∑ j ∈ J, c j • ω j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul 2 (c j) (ω j)
  refine ⟨?_, fun j hj => by linarith [hc j hj], by linarith, by linarith⟩
  rw [hs]
  module

/-- **Theorem A, remark after the statement.** -/
theorem theoremA_constant_ratio_proved {ι : Type*} (a b : ℤ) (d : ι → ℤ) (hd : ∀ r, 1 ≤ d r) :
    (∀ r, d r * a ≥ d r * b) ∨ (∀ r, d r * a ≤ d r * b) := by
  rcases le_total b a with h | h
  · exact Or.inl fun r => mul_le_mul_of_nonneg_left h (by linarith [hd r])
  · exact Or.inr fun r => mul_le_mul_of_nonneg_left h (by linarith [hd r])

/-- **Proposition 7.2, the Plücker coordinates are anti-invariant under the swap.** -/
theorem prop7_2_plucker_proved (R : Type*) [CommRing R] (i j : Fin 5) :
    -(rename (fun z : Fin 2 × Fin 5 => (Equiv.swap (0 : Fin 2) 1 z.1, z.2))
        ((X (0, i) * X (1, j) - X (0, j) * X (1, i) : MvPolynomial (Fin 2 × Fin 5) R))) =
      X (0, i) * X (1, j) - X (0, j) * X (1, i) := by
  simp only [map_sub, map_mul, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- **Corollary C(2), the expected codimension.** -/
theorem corC_rank_proved (d m : ℕ) (hd : 1 ≤ d) :
    Fintype.card (Sym (Fin d) m) = Nat.choose (m + d - 1) (d - 1) := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show d + m - 1 = m + d - 1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- **Corollary C(3) and Proposition 7.2, dimension counts.** -/
theorem corC_numbers_proved :
    Nat.choose 6 3 = 20 ∧ 6 * (10 - 6) - Nat.choose 6 3 = 4 ∧ 4 + 4 + 1 = 9 := by
  refine ⟨by decide, by decide, by decide⟩

end WMFlags
