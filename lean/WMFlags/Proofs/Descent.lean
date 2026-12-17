-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WMFlags.Proofs.WeilReal
public import WMFlags.Proofs.MonodromyUnique

/-! # Untwisting and descent for Frobenius operators

For a fixed lift of Frobenius, descend from a positive power of that lift.
The underlying space and monodromy operator are held fixed. Identifying
the Galois representations under base change is a geometric input.
-/

public section
namespace WMFlags

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {Φ N : End F V} {L : ℤ → Submodule F V}

theorem frobenius_pow_intertwine {a : F} (comm : N * Φ = a • (Φ * N))
    (n : ℕ) (x : V) : (N ^ n) (Φ x) = a ^ n • Φ ((N ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' N n, End.mul_apply, ih, map_smul, ← End.mul_apply N Φ, comm,
      LinearMap.smul_apply, End.mul_apply, smul_smul, pow_succ a, End.mul_apply]

/-- Frobenius respects the monodromy filtration even before any purity is known. -/
theorem frobenius_stable {a : F} (ha : a ≠ 0) (comm : N * Φ = a • (Φ * N))
    (h : IsMonodromyFiltration N L) : ∀ i, ∀ x ∈ L i, Φ x ∈ L i := by
  obtain ⟨b, hb⟩ := h.separated
  have pos (s : ℕ) (hs : ∀ y ∈ L (-(s : ℤ) - 2), Φ y ∈ L (-(s : ℤ) - 2))
      (x : V) (hx : x ∈ L (s : ℤ)) : Φ x ∈ L (s : ℤ) := by
    rw [h1_mem_iff h, frobenius_pow_intertwine comm]
    exact Submodule.smul_mem _ _ (hs _ ((h1_mem_iff h s x).mp hx))
  have step : ∀ n : ℕ, ∀ i ≤ b + n, ∀ x ∈ L i, Φ x ∈ L i := by
    intro n
    induction n with
    | zero =>
      intro i hi x hx
      have hz := h.mono (show i ≤ b by omega) hx
      rw [hb, Submodule.mem_bot] at hz
      rw [hz, map_zero]
      exact (L i).zero_mem
    | succ n ih =>
      intro i hi x hx
      by_cases hpos : 0 ≤ i
      · lift i to ℕ using hpos
        exact pos i (ih _ (by omega)) x hx
      obtain ⟨s, rfl⟩ : ∃ s : ℕ, i = -(s : ℤ) := ⟨(-i).toNat, by omega⟩
      obtain ⟨v, hv, hu⟩ := h.gr_surj s x hx
      have h₁ := ih _ (by omega : -(s : ℤ) - 1 ≤ b + n) _ hu
      have h₂ := pos s (ih _ (by omega)) v hv
      have h₃ := h1_pow_mem h s _ _ h₂
      rw [show (s : ℤ) - 2 * s = -s by omega, frobenius_pow_intertwine comm] at h₃
      have h₄ := (L (-(s : ℤ))).smul_mem ((a ^ s)⁻¹) h₃
      rw [inv_smul_smul₀ (pow_ne_zero s ha)] at h₄
      rw [map_sub] at h₁
      simpa only [sub_add_cancel] using (L (-(s : ℤ))).add_mem
        (h.mono (show -(s : ℤ) - 1 ≤ -s by omega) h₁) h₄
  exact fun i => step (i - b).toNat i (by omega)

theorem power_on_grade {P : Submodule F V} (stable : ∀ v ∈ P, Φ v ∈ P) {x : V} {α : F}
    (hx : Φ x - α • x ∈ P) (m : ℕ) : (Φ ^ m) x - α ^ m • x ∈ P := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := P.add_mem (stable _ ih) (P.smul_mem (α ^ m) hx)
    rw [map_sub, map_smul, smul_sub, smul_smul, sub_add_sub_cancel] at h
    rwa [pow_succ' Φ, End.mul_apply, pow_succ α]

variable [CharZero F] {q : ℕ}

theorem IsWeilNumber.of_power {m : ℕ} (hm : 0 < m) {α : F} {w : ℤ}
    (h : IsWeilNumber (q ^ m) (α ^ m) w) : IsWeilNumber q α w := by
  obtain ⟨b, hb, hσ⟩ := h
  have ha : α ∈ algebraicClosure ℚ F := by
    rw [mem_algebraicClosure_iff]
    apply IsAlgebraic.of_pow hm
    rw [← hb, ← mem_algebraicClosure_iff]
    exact b.property
  let a : algebraicClosure ℚ F := ⟨α, ha⟩
  refine ⟨a, rfl, fun σ => ?_⟩
  have he : b = a ^ m := Subtype.ext (by simpa [a] using hb)
  specialize hσ σ
  rw [he, map_pow, norm_pow, Nat.cast_pow] at hσ
  apply (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg q) _) hm.ne').mp
  exact hσ.trans (Real.rpow_pow_comm (Nat.cast_nonneg q) _ _).symm

omit [CharZero F] in
/-- Remove a negative Tate twist by applying the weight shift repeatedly. -/
theorem untwist_weight {a α : F} {w : ℤ} (ww : WeilWeights F a) (ha : a ≠ 0)
    (δ : ℕ) (h : ww.IsWeight (a ^ δ * α) w) : ww.IsWeight α (w - 2 * δ) := by
  induction δ generalizing w with
  | zero => simpa using h
  | succ δ ih =>
    have hs := ww.shift _ _ h
    rw [pow_succ', mul_assoc, inv_mul_cancel_left₀ ha] at hs
    rw [show w - 2 * (↑(δ + 1) : ℤ) = w - 2 - 2 * δ by omega]
    exact ih hs

theorem theoremB_descent_proved {F : Type*} [Field F] [CharZero F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q m i δ : ℕ) (hq : 1 < q) (hm : 0 < m) (Φ N : Module.End F V)
    (hcomm : N * Φ = (q : F) • (Φ * N))
    (ww : WeilWeights F (q : F)) (wwm : WeilWeights F ((q : F) ^ m))
    (hw : ∀ α w, ww.IsWeight α w ↔ IsWeilNumber q α w)
    (hwm : ∀ α w, wwm.IsWeight α w ↔ IsWeilNumber (q ^ m) α w)
    (hext : HasWM wwm (((q : F) ^ m) ^ δ • (Φ ^ m)) N ((i : ℤ) + 2 * δ)) :
    AllMonodromyPure ww Φ N i := by
  obtain ⟨G, hG, pG⟩ := hext
  intro L hL
  rw [monodromy_filtration_unique_proved _ _ _ hL hG]
  have hq' : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have stable := frobenius_stable hq' hcomm hG
  refine ⟨stable, ?_⟩
  intro r α x hx hx' hα
  have ht : wwm.IsWeight (((q : F) ^ m) ^ δ * α ^ m) ((i : ℤ) + 2 * δ + r) := by
    apply pG.2 _ _ x hx hx'
    rw [LinearMap.smul_apply, mul_smul, ← smul_sub]
    exact (G (r - 1)).smul_mem _ (power_on_grade (stable _) hα m)
  have hu := untwist_weight wwm (pow_ne_zero m hq') δ ht
  rw [show (i : ℤ) + 2 * δ + r - 2 * δ = i + r by omega] at hu
  exact (hw _ _).mpr (IsWeilNumber.of_power hm ((hwm _ _).mp hu))

end WMFlags
