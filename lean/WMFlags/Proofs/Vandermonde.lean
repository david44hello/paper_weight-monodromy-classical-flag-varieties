-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WMFlags.Defs.Vandermonde
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Fiber integral of a squared Vandermonde

Only the values below and at the top fiber degree enter the computation.
The higher moments may vary even between the different factors.
-/

open Equiv Finset

public section
namespace WMFlags
open MvPolynomial

variable {n : ℕ} {A R : Type*} [CommRing A] [CommRing R]

theorem sign_reversal (n : ℕ) :
    Perm.sign (@Fin.revPerm n) = (-1) ^ (n * (n - 1) / 2) := by
  rw [Perm.sign_eq_prod_prod_Iio]
  calc
    _ = ∏ j : Fin n, (-1 : ℤˣ) ^ j.val := by
      refine prod_congr rfl fun j _ => ?_
      rw [← Fin.card_Iio j, ← prod_const]
      exact prod_congr rfl fun i hi =>
        ite_eq_right (not_lt.mpr (Fin.rev_lt_rev.mpr (mem_Iio.mp hi)).le)
    _ = _ := by
      rw [prod_pow_eq_pow_sum, ← sum_range_id, Fin.sum_univ_eq_sum_range (fun i => i)]

/-- If the second permutation is not the reversed first permutation, some
pair of exponents has sum strictly below the top degree. -/
theorem low_exponent (σ τ : Perm (Fin n)) (h : τ ≠ Fin.revPerm * σ) :
    ∃ i, (σ i).val + (τ i).val < n - 1 := by
  by_contra! hmin
  have hle : ∀ i, ((@Fin.revPerm n * σ) i).val ≤ (τ i).val := by
    intro i
    simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    specialize hmin i
    omega
  apply h
  ext i
  apply le_antisymm _ (hle i)
  by_contra! hlt
  have hs := sum_lt_sum (s := univ) (fun j _ => hle j) ⟨i, mem_univ i, hlt⟩
  rw [Equiv.sum_comp (@Fin.revPerm n * σ) Fin.val, Equiv.sum_comp τ Fin.val] at hs
  exact lt_irrefl _ hs

theorem vandermonde_moments (m : Fin n → ℕ → R)
    (below : ∀ i d, d < n - 1 → m i d = 0)
    (top : ∀ i, m i (n - 1) = 1) :
    (∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
      (((Perm.sign σ * Perm.sign τ : ℤˣ) : ℤ) : R) *
      ∏ i, m i ((σ i).val + (τ i).val)) =
      (-1 : R) ^ (n * (n - 1) / 2) * n.factorial := by
  calc
    _ = ∑ _ : Perm (Fin n), (-1 : R) ^ (n * (n - 1) / 2) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_eq_single_of_mem (Fin.revPerm * σ) (mem_univ _)]
      · have hr : ∀ i, (σ i).val + ((@Fin.revPerm n * σ) i).val = n - 1 := by
          intro i
          simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
          omega
        rw [Perm.sign_mul, mul_left_comm, Int.units_mul_self, mul_one, sign_reversal]
        simp only [hr, top, prod_const_one, mul_one]
        simp
      · intro τ _ hτ
        obtain ⟨i, hi⟩ := low_exponent σ τ hτ
        rw [prod_eq_zero (mem_univ i) (below i _ hi), mul_zero]
    _ = _ := by simp [sum_const, Fintype.card_perm, nsmul_eq_mul, mul_comm]

/-- Proposition 3.3(3), one block. The assumption on monomials is the
projective-bundle pushforward formula, with no restriction above degree n−1. -/
theorem vandermonde_push (x : Fin n → A) (push : A →+ R) (m : Fin n → ℕ → R)
    (monomial : ∀ d : Fin n → ℕ, push (∏ i, x i ^ d i) = ∏ i, m i (d i))
    (below : ∀ i d, d < n - 1 → m i d = 0)
    (top : ∀ i, m i (n - 1) = 1) :
    push ((∏ i, ∏ j ∈ Ioi i, (x i - x j)) ^ 2) =
      (-1 : R) ^ (n * (n - 1) / 2) * n.factorial := by
  have hsq : (∏ i, ∏ j ∈ Ioi i, (x i - x j)) ^ 2 =
      (Matrix.vandermonde x).det ^ 2 := by
    rw [Matrix.det_vandermonde]
    simp only [← prod_pow]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [← neg_sub (x j), neg_sq]
  rw [hsq, ← Matrix.det_transpose, Matrix.det_apply', pow_two, sum_mul]
  simp only [mul_sum, map_sum, Matrix.transpose_apply, Matrix.vandermonde_apply]
  refine Eq.trans ?_ (vandermonde_moments m below top)
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  rw [mul_mul_mul_comm, ← prod_mul_distrib, ← Int.cast_mul, ← zsmul_eq_mul,
    map_zsmul, zsmul_eq_mul, Units.val_mul]
  simp_rw [← pow_add]
  rw [monomial]


theorem prop3_3_3_revSign_proved (k : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) = (-1) ^ (k * (k - 1) / 2) := by
  exact sign_reversal k

theorem gysin_basis (p : ℕ → R) (a : Fin n → ℕ) :
    gysinPush p (basisMonomial R a) = ∏ i, p (a i) := by
  unfold gysinPush basisMonomial
  simp_rw [X_pow_eq_monomial, ← monomial_sum_one]
  rw [sum_monomial_eq (by simp), one_mul]
  refine prod_congr rfl fun b _ => ?_
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem prop3_3_3_gysin_proved (R : Type*) [CommRing R] (k : ℕ) (p : ℕ → R)
    (hlow : ∀ m < k - 1, p m = 0) (htop : p (k - 1) = 1) :
    gysinPush p (vandermondeΔ R k ^ 2) = (-1 : R) ^ (k * (k - 1) / 2) * (k.factorial : R) := by
  let push : MvPolynomial (Fin k) R →+ R :=
    { toFun := gysinPush p
      map_zero' := by simp [gysinPush]
      map_add' := by
        intro f g
        unfold gysinPush
        rw [AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _) }
  exact vandermonde_push (fun i => X i) push (fun _ => p)
    (fun d => gysin_basis p d) (fun _ => hlow) (fun _ => htop)

theorem prop3_3_3_nonzero_proved (t : ℕ) (k : Fin t → ℕ) :
    ∏ j, ((-1 : ℤ) ^ (k j * (k j - 1) / 2) * ((k j).factorial : ℤ)) ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun j _ => mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem prop7_2_gysin_proved (R : Type*) [CommRing R] (p : ℕ → R) (h0 : p 0 = 0) (h1 : p 1 = 1) :
    gysinPush p (vandermondeΔ R 2 ^ 2) = -2 := by
  have h := prop3_3_3_gysin_proved R 2 p (fun m hm => by
    obtain rfl : m = 0 := by omega
    exact h0) h1
  simpa [Nat.factorial] using h

theorem rename_basis (a : Fin n → ℕ) (σ : Perm (Fin n)) :
    rename σ (basisMonomial R a) = basisMonomial R (a ∘ ⇑(σ⁻¹)) := by
  simp only [basisMonomial, map_prod, map_pow, rename_X]
  rw [← Equiv.prod_comp σ (fun i => (X i : MvPolynomial (Fin n) R) ^ (a ∘ ⇑(σ⁻¹)) i)]
  simp

theorem signSum_repeat (a : Fin n → ℕ) {i j : Fin n} (hne : i ≠ j) (heq : a i = a j) :
    signSum (basisMonomial R a) = 0 := by
  have hs : a ∘ swap i j = a := by
    ext b
    simp only [Function.comp_apply, swap_apply_def]
    split_ifs with hi hj
    · rw [hi, heq]
    · rw [hj, heq]
    · rfl
  unfold signSum
  refine sum_involution (fun σ _ => σ * swap i j) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro σ _
    have he : a ∘ ⇑((σ * swap i j)⁻¹) = a ∘ ⇑(σ⁻¹) := by
      rw [mul_inv_rev, show (swap i j)⁻¹ = swap i j from Equiv.symm_swap i j]
      exact congrArg (fun f => f ∘ ⇑(σ⁻¹)) hs
    rw [rename_basis, rename_basis, he, Perm.sign_mul, Perm.sign_swap hne]
    simp
  · intro σ _ _ he
    have hf : swap i j = (1 : Perm (Fin n)) := mul_left_cancel (he.trans (mul_one σ).symm)
    exact hne (by simpa using (Equiv.congr_fun hf i).symm)
  · intro σ _
    simp [mul_assoc]

theorem prop3_2_pigeonhole_proved (R : Type*) [CommRing R] (k r : ℕ) (hrk : r < k) (a : Fin k → ℕ)
    (ha : ∀ b, a b < r) : signSum (basisMonomial R a) = 0 := by
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨a i, ha i⟩ : Fin r)) (by simpa using hrk)
  exact signSum_repeat a hne (congrArg Fin.val heq)

theorem prop3_3_1_survivors_proved (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) (a : Fin k → ℕ)
    (_ha : ∀ b, a b < k) : signSum (basisMonomial R a) ≠ 0 ↔ Function.Injective a := by
  -- Coefficient extraction works even without the exponent bound.
  constructor
  · intro h i j heq
    exact of_not_not fun hne => h (signSum_repeat a hne heq)
  · intro hinj h
    let index : (Fin k → ℕ) → (Fin k →₀ ℕ) := fun d => ∑ i, Finsupp.single i (d i)
    have ev (d : Fin k → ℕ) (b : Fin k) : index d b = d b := by
      simp [index, Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hm (d : Fin k → ℕ) : basisMonomial R d = monomial (index d) 1 := by
      simp only [basisMonomial, X_pow_eq_monomial, index, monomial_sum_one]
    have hc := congrArg (fun f => (f : MvPolynomial (Fin k) R).coeff (index a)) h
    simp only [signSum, coeff_sum, coeff_smul, rename_basis] at hc
    simp only [hm, coeff_monomial] at hc
    rw [sum_eq_single_of_mem 1 (mem_univ _)] at hc
    · simp at hc
    · intro σ _ hσ
      have hg : index (a ∘ ⇑(σ⁻¹)) ≠ index a := by
        intro hg
        apply hσ
        ext b
        have hb := congrArg (fun m => m (σ b)) hg
        rw [ev, ev, Function.comp_apply] at hb
        simp only [Perm.inv_def, Equiv.symm_apply_apply] at hb
        exact congrArg Fin.val (hinj hb.symm)
      rw [ite_eq_right hg, smul_zero]

theorem delta_as_det (R : Type*) [CommRing R] (k : ℕ) :
    vandermondeΔ R k = ((-1 : R) ^ (k * (k - 1) / 2)) •
      (Matrix.vandermonde (fun b : Fin k => X b : Fin k → MvPolynomial (Fin k) R)).det := by
  have hp : (∏ i : Fin k, ∏ _j ∈ Ioi i, (-1 : MvPolynomial (Fin k) R)) =
      (-1) ^ (k * (k - 1) / 2) := by
    calc
      _ = ∏ i : Fin k, ∏ _j ∈ Iio i, (-1 : MvPolynomial (Fin k) R) := by
        apply Finset.prod_comm' (by simp)
      _ = _ := by
        simp only [prod_const, Fin.card_Iio]
        rw [prod_pow_eq_pow_sum, ← sum_range_id, Fin.sum_univ_eq_sum_range (fun i => i)]
  rw [vandermondeΔ, smul_eq_C_mul, map_pow, map_neg, map_one, ← hp,
    Matrix.det_vandermonde, ← prod_mul_distrib]
  simp only [← prod_mul_distrib, neg_one_mul, neg_sub]

theorem prop3_3_3_expansion_proved (R : Type*) [CommRing R] (k : ℕ) :
    vandermondeΔ R k = ((-1 : R) ^ (k * (k - 1) / 2)) •
      ∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : R) • basisMonomial R (fun b => (τ b : ℕ)) := by
  rw [delta_as_det, ← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, basisMonomial,
    smul_eq_C_mul, map_intCast]

theorem signSum_perm (R : Type*) [CommRing R] (k : ℕ) (τ : Perm (Fin k)) :
    signSum (basisMonomial R (fun b => (τ b : ℕ))) =
      ((Perm.sign τ : ℤ) : R) •
        ∑ σ : Perm (Fin k), ((Perm.sign σ : ℤ) : R) • basisMonomial R (fun b => (σ b : ℕ)) := by
  unfold signSum
  rw [← Equiv.sum_comp ((Equiv.inv (Perm (Fin k))).trans (Equiv.mulRight τ)),
    Finset.smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  change ((Perm.sign (σ⁻¹ * τ) : ℤ) : R) • rename (σ⁻¹ * τ) _ = _
  have h : (fun b => (τ b : ℕ)) ∘ ⇑((σ⁻¹ * τ)⁻¹) = fun b => (σ b : ℕ) := by
    funext b
    simp
  rw [rename_basis, h, Perm.sign_mul, Perm.sign_inv, Units.val_mul, Int.cast_mul,
    smul_smul, mul_comm]

theorem prop3_3_1_vandermonde_proved (R : Type*) [CommRing R] (k : ℕ) (τ : Equiv.Perm (Fin k)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      signSum (basisMonomial R (fun b => (τ b : ℕ))) = (ε : R) • vandermondeΔ R k := by
  let ε := Perm.sign τ * Perm.sign (@Fin.revPerm k)
  refine ⟨ε.val, ?_, ?_⟩
  · rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  · rw [signSum_perm, prop3_3_3_expansion_proved, smul_smul]
    dsimp [ε]
    rw [Int.cast_mul]
    have he : ((Perm.sign (@Fin.revPerm k) : ℤ) : R) = (-1 : R) ^ (k * (k - 1) / 2) := by
      simp [sign_reversal]
    rw [← he, mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, mul_one]

end WMFlags
