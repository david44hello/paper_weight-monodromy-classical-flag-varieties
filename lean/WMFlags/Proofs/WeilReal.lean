-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WMFlags.Defs.WeightMonodromy
public import WMFlags.Defs.WeilNumber
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The weight rules for Weil numbers

Every algebraic subfield admits a complex embedding. One such embedding
suffices for uniqueness. The shift and inversion formulas hold for all of them.
-/

@[expose] public section

namespace WMFlags

variable {F : Type*} [Field F] [CharZero F] {q : ℕ}

theorem wn_unique (hq : 1 < q) (α : F) (w w' : ℤ)
    (h : IsWeilNumber q α w) (h' : IsWeilNumber q α w') : w = w' := by
  obtain ⟨a, ha, hn⟩ := h
  obtain ⟨b, hb, hn'⟩ := h'
  have he : a = b := Subtype.ext (ha.trans hb.symm)
  let σ : algebraicClosure ℚ F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hh := (hn σ).symm.trans ((congrArg (fun x => ‖σ x‖) he).trans (hn' σ))
  rw [Real.rpow_right_inj (zero_lt_one.trans hq') hq'.ne',
    div_left_inj' (two_ne_zero : (2 : ℝ) ≠ 0)] at hh
  exact_mod_cast hh

theorem wn_shift (hq : 1 < q) (α : F) (w : ℤ)
    (h : IsWeilNumber q α w) : IsWeilNumber q ((q : F)⁻¹ * α) (w - 2) := by
  obtain ⟨a, rfl, hn⟩ := h
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨(q : algebraicClosure ℚ F)⁻¹ * a, by simp, fun σ => ?_⟩
  rw [map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, Complex.norm_natCast, hn,
    Int.cast_sub, Int.cast_ofNat, sub_div, div_self (two_ne_zero : (2 : ℝ) ≠ 0),
    Real.rpow_sub hq', Real.rpow_one, mul_comm, ← div_eq_mul_inv]

/-- The concrete weight data used by the transfer theorem. -/
def wn_weights (F : Type*) [Field F] [CharZero F] (q : ℕ) (hq : 1 < q) :
    WeilWeights F (q : F) where
  IsWeight := IsWeilNumber q
  unique := wn_unique hq
  shift := wn_shift hq

/-- This same choice satisfies the inversion hypothesis of Corollary 2.2. -/
theorem wn_inverse (hq : 1 < q) (α : F) (w : ℤ)
    (h : (wn_weights F q hq).IsWeight α w) :
    (wn_weights F q hq).IsWeight α⁻¹ (-w) := by
  obtain ⟨a, rfl, hn⟩ := h
  refine ⟨a⁻¹, by simp, fun σ => ?_⟩
  rw [map_inv₀, norm_inv, hn, Int.cast_neg, neg_div, Real.rpow_neg (Nat.cast_nonneg q)]

theorem weil_numbers_weights_proved {F : Type*} [Field F] [CharZero F] (q : ℕ) (hq : 1 < q) :
    ∃ ww : WeilWeights F (q : F), ∀ (α : F) (w : ℤ), ww.IsWeight α w ↔ IsWeilNumber q α w := by
  exact ⟨wn_weights F q hq, fun _ _ => Iff.rfl⟩

end WMFlags
