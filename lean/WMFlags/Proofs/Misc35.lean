-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Module.Pi

/-!
# Section 3 dimensions, Theorem 4.1, Lemmas 5.2 and 5.3

Proofs of the rows `section3_dimensions`, `thm4_1_count`, `thm4_1_jet_surjective`,
`lemma5_2_unique`, `lemma5_3_mu_inj`, `lemma5_3_mu_roots`.
-/

public section

namespace WMFlags

/-! ## Section 3: dimensions -/

/-- Per-factor identity `k(n-k) + k(k-1) = k(n-1)` for `k < n` (natural subtraction). -/
theorem h2_term_identity (k n : ℕ) (hkn : k < n) : k * (n - k) + k * (k - 1) = k * (n - 1) := by
  rw [← mul_add]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [hk]
  · congr 1
    omega

theorem section3_dimensions_proved (t : ℕ) (k n : Fin t → ℕ) (hkn : ∀ j, k j < n j) (dT R : ℕ)
    (hR : R ≤ ∑ j, k j * (n j - k j) + dT) :
    2 ∣ ∑ j, k j * (k j - 1) ∧
    (∑ j, k j * (n j - k j) + dT) + ∑ j, k j * (k j - 1) = ∑ j, k j * (n j - 1) + dT ∧
    (∑ j, k j * (n j - k j) + dT - R) + ∑ j, k j * (k j - 1) = (∑ j, k j * (n j - 1) + dT) - R := by
  have hdiv : 2 ∣ ∑ j, k j * (k j - 1) :=
    Finset.dvd_sum fun j _ => (Nat.even_mul_pred_self (k j)).two_dvd
  have hsum : ∑ j, k j * (n j - k j) + ∑ j, k j * (k j - 1) = ∑ j, k j * (n j - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => h2_term_identity (k j) (n j) (hkn j)
  refine ⟨hdiv, by omega, ?_⟩
  generalize ∑ j, k j * (n j - k j) = a at hR hsum ⊢
  generalize ∑ j, k j * (k j - 1) = b at hsum ⊢
  generalize ∑ j, k j * (n j - 1) = c at hsum ⊢
  omega

/-! ## Section 4: the Bertini dimension count -/

theorem thm4_1_jet_surjective_proved {F : Type*} [Field F] {S I : Type*} [Fintype S] [Fintype I]
    [DecidableEq I] (Ω : I → Type*) [∀ v, AddCommGroup (Ω v)] [∀ v, Module F (Ω v)]
    (H : S → Type*) [∀ r, AddCommGroup (H r)] [∀ r, Module F (H r)]
    (A : S → Finset I) (val : ∀ r, H r →ₗ[F] F) (d : ∀ r, H r →ₗ[F] (∀ v, Ω v))
    (hsupp : ∀ r (h : H r) v, v ∉ A r → d r h v = 0)
    (hjet : ∀ r (c : F) (ω : ∀ v, Ω v), ∃ h : H r, val r h = c ∧ ∀ v ∈ A r, d r h v = ω v)
    (lam : S → F) (hlam : ∀ r, lam r ≠ 0) (c : S → F) (ω : ∀ v, Ω v) :
    ∃ h : ∀ r, H r, (∀ r, val r (h r) = c r) ∧
      ∀ v ∈ Finset.univ.biUnion A, ∑ r, lam r • d r (h r) v = ω v := by
  classical
  -- For each `v` in some `A r'`, the chosen index `Classical.choose` carries all of `ω v`.
  let ωr : ∀ r : S, ∀ v, Ω v := fun r v =>
    if hv : ∃ r', v ∈ A r' then (if Classical.choose hv = r then (lam r)⁻¹ • ω v else 0) else 0
  choose h hval hd using fun r => hjet r (c r) (ωr r)
  refine ⟨h, hval, ?_⟩
  intro v hv
  have hex : ∃ r', v ∈ A r' := by simpa using hv
  have hterm : ∀ r, lam r • d r (h r) v = if Classical.choose hex = r then ω v else 0 := by
    intro r
    by_cases hvr : v ∈ A r
    · rw [hd r v hvr]
      simp only [ωr]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      split_ifs with heq
      · rw [smul_smul, mul_inv_cancel₀ (hlam r), one_smul]
      · rw [smul_zero]
    · rw [hsupp r (h r) v hvr, smul_zero]
      have hne : Classical.choose hex ≠ r := fun heq => hvr (heq ▸ Classical.choose_spec hex)
      simp [hne]
  rw [Finset.sum_congr rfl fun r _ => hterm r]
  simp

theorem thm4_1_count_proved (D s V : ℕ) (hs : 1 ≤ s) (hV : s + D ≤ V) :
    D + (s - 1) + (V - s - D) = V - 1 := by
  omega

/-! ## Section 5: Kummer classes -/

/-- An element congruent to `1` modulo `I` maps to `1` in `A ⧸ I`. -/
theorem h2_mk_eq_one {A : Type*} [CommRing A] (I : Ideal A) {v : A} (hv : v - 1 ∈ I) :
    Ideal.Quotient.mk I v = 1 := by
  rw [← map_one (Ideal.Quotient.mk I)]
  exact Ideal.Quotient.eq.mpr hv

/-- If `n` is a unit and `S - n` lies in the Jacobson radical, then `S` is a unit. -/
theorem h2_isUnit_of_sub_unit_mem {A : Type*} [CommRing A] {n S : A} (hn : IsUnit n)
    (hS : S - n ∈ Ideal.jacobson (⊥ : Ideal A)) : IsUnit S := by
  obtain ⟨u, rfl⟩ := hn
  have hmem : (↑u⁻¹ * S) - 1 ∈ Ideal.jacobson (⊥ : Ideal A) := by
    have heq : (↑u⁻¹ * S) - 1 = ↑u⁻¹ * (S - ↑u) := by
      rw [mul_sub, Units.inv_mul]
    rw [heq]
    exact Ideal.mul_mem_left _ _ hS
  have hunit := Ideal.isUnit_of_sub_one_mem_jacobson_bot _ hmem
  have hS' : S = ↑u * (↑u⁻¹ * S) := by rw [← mul_assoc, Units.mul_inv, one_mul]
  rw [hS']
  exact u.isUnit.mul hunit

theorem lemma5_2_unique_proved {A : Type*} [CommRing A] (I : Ideal A)
    (hI : I ≤ Ideal.jacobson (⊥ : Ideal A)) (n : ℕ) (hn : IsUnit (n : A)) (v₁ v₂ : A)
    (h₁ : v₁ - 1 ∈ I) (h₂ : v₂ - 1 ∈ I) (h : v₁ ^ n = v₂ ^ n) : v₁ = v₂ := by
  set S : A := ∑ i ∈ Finset.range n, v₁ ^ i * v₂ ^ (n - 1 - i) with hSdef
  have hSn : S - (n : A) ∈ I := by
    rw [← Ideal.Quotient.eq]
    simp [hSdef, map_sum, map_mul, map_pow, h2_mk_eq_one I h₁, h2_mk_eq_one I h₂]
  have hSunit : IsUnit S := h2_isUnit_of_sub_unit_mem hn (hI hSn)
  have hprod : S * (v₁ - v₂) = 0 := by
    rw [hSdef, geom_sum₂_mul, h, sub_self]
  exact sub_eq_zero.mp ((hSunit.mul_right_eq_zero).mp hprod)

theorem lemma5_3_mu_inj_proved {M : Type*} [Monoid M] (p ℓ n ν : ℕ) (hpl : Nat.Coprime p ℓ)
    (x : M) (hp : x ^ (p ^ n) = 1) (hl : x ^ (ℓ ^ ν) = 1) : x = 1 :=
  (pow_eq_one_iff_of_coprime (Nat.Coprime.pow n ν hpl)).mp ⟨hp, hl⟩

/-- Bézout root: with `a = gcdA p L`, every `L`-torsion `z` satisfies `(z ^ a) ^ p = z`. -/
theorem h2_root {M : Type*} [CommGroup M] (p L : ℕ) (hpL : Nat.Coprime p L) (z : M)
    (hz : z ^ L = 1) : (z ^ Nat.gcdA p L) ^ p = z := by
  have hb : ((p : ℤ) * Nat.gcdA p L + (L : ℤ) * Nat.gcdB p L) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hpL.gcd_eq_one, Nat.cast_one]
  calc (z ^ Nat.gcdA p L) ^ p = z ^ ((p : ℤ) * Nat.gcdA p L) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm]
    _ = z ^ ((p : ℤ) * Nat.gcdA p L) * (z ^ L) ^ Nat.gcdB p L := by rw [hz, one_zpow, mul_one]
    _ = z ^ ((p : ℤ) * Nat.gcdA p L + (L : ℤ) * Nat.gcdB p L) := by
        rw [zpow_add, zpow_mul (z) (L : ℤ), zpow_natCast]
    _ = z := by rw [hb, zpow_one]

theorem lemma5_3_mu_roots_proved {M : Type*} [CommGroup M] (p ℓ ν : ℕ) (hpl : Nat.Coprime p ℓ)
    (ζ : M) (hζ : ζ ^ (ℓ ^ ν) = 1) :
    ∃ y : ℕ → M, (y 0 = ζ ∧ (∀ n, y (n + 1) ^ p = y n) ∧ ∀ n, y n ^ (ℓ ^ ν) = 1) ∧
      ∀ y' : ℕ → M, y' 0 = ζ → (∀ n, y' (n + 1) ^ p = y' n) → (∀ n, y' n ^ (ℓ ^ ν) = 1) →
        y' = y := by
  have hpL : Nat.Coprime p (ℓ ^ ν) := Nat.Coprime.pow_right ν hpl
  set a : ℤ := Nat.gcdA p (ℓ ^ ν) with ha
  let f : M → M := fun z => z ^ a
  have htors : ∀ n, (f^[n] ζ) ^ (ℓ ^ ν) = 1 := by
    intro n
    induction n with
    | zero => simpa using hζ
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change ((f^[n] ζ) ^ a) ^ (ℓ ^ ν) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ih, one_zpow]
  refine ⟨fun n => f^[n] ζ, ⟨rfl, ?_, htors⟩, ?_⟩
  · intro n
    show (f^[n + 1] ζ) ^ p = f^[n] ζ
    rw [Function.iterate_succ_apply']
    exact h2_root p (ℓ ^ ν) hpL _ (htors n)
  · intro y' h0 hstep htors'
    funext n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, ← hstep n]
      change y' (n + 1) = (y' (n + 1) ^ p) ^ a
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        h2_root p (ℓ ^ ν) hpL _ (htors' (n + 1))]

end WMFlags
