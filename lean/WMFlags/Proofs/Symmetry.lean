-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WMFlags.Proofs.Transfer
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Weight symmetry from twisted self-duality

No semisimplicity or choice of eigenbasis is needed. Generalized eigenspaces
can pair nontrivially only if the product of their eigenvalues is the
similitude factor. Restriction to opposite weights therefore stays perfect.
-/

public section

namespace WMFlags

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {q : F} {ww : WeilWeights F q} {Φ : End F V}

/-- Twisted self-duality supplies a pairing for which Frobenius acts by
similitudes with multiplier q raised to the central weight. -/
theorem pairing_of_duality (hq : q ≠ 0) (hunit : IsUnit Φ) (c : ℕ)
    (e : Dual F V ≃ₗ[F] V)
    (he : ∀ φ : Dual F V, e (((hunit.unit⁻¹ : (End F V)ˣ) : End F V).dualMap φ) =
        (q ^ c)⁻¹ • Φ (e φ)) (x y : V) :
    e.symm (Φ x) (Φ y) = q ^ c * e.symm x y := by
  let Ψ := ((hunit.unit⁻¹ : (End F V)ˣ) : End F V)
  have hΨ : Ψ * Φ = 1 := hunit.unit.inv_mul
  have h : e.symm (Φ x) = q ^ c • Ψ.dualMap (e.symm x) := by
    rw [e.symm_apply_eq, map_smul, he, e.apply_symm_apply, smul_inv_smul₀ (pow_ne_zero c hq)]
  rw [h, LinearMap.smul_apply, LinearMap.dualMap_apply, ← End.mul_apply, hΨ,
    End.one_apply, smul_eq_mul]

/-- Orthogonality for generalized eigenspaces of a similitude. -/
theorem generalized_orthogonality (B : V →ₗ[F] Dual F V) {d α β : F}
    (hB : ∀ x y, B (Φ x) (Φ y) = d * B x y)
    (hne : α * β ≠ d) (x : V) (hx : x ∈ Φ.maxGenEigenspace α)
    (y : V) (hy : y ∈ Φ.maxGenEigenspace β) : B x y = 0 := by
  obtain ⟨n, hn⟩ := (Φ.mem_maxGenEigenspace α x).mp hx
  clear hx
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, End.one_apply] at hn
    simp [hn]
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at hn
    have step (v : V) (hv : v ∈ Φ.maxGenEigenspace β) :
        d * B x v = α * B x (Φ v) := by
      have h := ih ((Φ - α • 1) x) (Φ v)
        (End.mapsTo_maxGenEigenspace_of_comm (Commute.refl Φ) β hv) hn
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub,
        map_smul, hB, smul_eq_mul] at h
      exact sub_eq_zero.mp h
    obtain ⟨m, hm⟩ := (Φ.mem_maxGenEigenspace β y).mp hy
    clear hy
    induction m generalizing y with
    | zero =>
      rw [pow_zero, End.one_apply] at hm
      simp [hm]
    | succ m ih' =>
      have hs := step y ((Φ.mem_maxGenEigenspace β y).mpr ⟨m+1, hm⟩)
      rw [pow_succ, End.mul_apply] at hm
      have h := ih' _ hm
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub,
        map_smul, smul_eq_mul] at h
      rw [sub_eq_zero.mp h, ← mul_assoc] at hs
      exact (mul_eq_zero.mp (show (α * β - d) * B x y = 0 by
        rw [sub_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- Inversion after the c-fold downward twist reflects weights about c. -/
theorem WeilWeights.opposite (hq : q ≠ 0)
    (hinv : ∀ (α : F) (w : ℤ), ww.IsWeight α w → ww.IsWeight α⁻¹ (-w))
    {α β : F} {w : ℤ} {c : ℕ} (ha : ww.IsWeight α w) (hab : α * β = q ^ c) :
    ww.IsWeight β (2 * c - w) := by
  have ht : ∀ n : ℕ, ww.IsWeight ((q ^ n)⁻¹ * α) (w - 2 * n) := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ, mul_inv_rev, mul_assoc, show w - 2 * (↑(n + 1) : ℤ) = w - 2 * n - 2 by omega]
      exact ww.shift _ _ ih
  have he : ((q ^ c)⁻¹ * α)⁻¹ = β := by
    have ha0 : α ≠ 0 := left_ne_zero_of_mul (hab ▸ pow_ne_zero c hq)
    rw [mul_inv_rev, inv_inv, ← hab, inv_mul_cancel_left₀ ha0]
  have hr := hinv _ _ (ht c)
  rwa [he, neg_sub] at hr

variable [IsAlgClosed F] [FiniteDimensional F V]

/-- Restrict the pairing to a weight and its reflection. A left kernel
vector pairs to zero with *all* generalized eigenspaces and hence is zero. -/
theorem reflected_weight_bound (hq : q ≠ 0)
    (hinv : ∀ (α : F) (w : ℤ), ww.IsWeight α w → ww.IsWeight α⁻¹ (-w))
    (c : ℕ) (B : V ≃ₗ[F] Dual F V) (hB : ∀ x y, B (Φ x) (Φ y) = q ^ c * B x y)
    (w : ℤ) : finrank F (weightPart ww Φ w) ≤ finrank F (weightPart ww Φ (2 * c - w)) := by
  let P := weightPart ww Φ w
  let Q := weightPart ww Φ (2 * c - w)
  let f : P →ₗ[F] Dual F Q := Q.dualRestrict.comp (B.toLinearMap.comp P.subtype)
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hall : (⊤ : Submodule F V) ≤ LinearMap.ker (B x.val) := by
      rw [← Φ.iSup_maxGenEigenspace_eq_top]
      refine iSup_le fun β y hy => ?_
      rw [LinearMap.mem_ker]
      by_cases hβ : ww.IsWeight β (2 * c - w)
      · have hq' : y ∈ Q := by
          have hle : Φ.maxGenEigenspace β ≤ Q :=
            le_iSup_of_le β (le_iSup_of_le hβ le_rfl)
          exact hle hy
        exact LinearMap.congr_fun hx ⟨y, hq'⟩
      · have hp : P ≤ LinearMap.ker (B.toLinearMap.flip y) := by
          refine iSup₂_le fun α hα z hz => ?_
          exact generalized_orthogonality B.toLinearMap hB
            (fun he => hβ (WeilWeights.opposite hq hinv hα he)) z hz y hy
        exact hp x.property
    apply Subtype.ext
    change x.val = 0
    apply B.injective
    rw [map_zero]
    exact LinearMap.ext fun y => LinearMap.mem_ker.mp (hall (show y ∈ (⊤ : Submodule F V) from trivial))
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans_eq Subspace.dual_finrank_eq

theorem symmetry_from_duality (hq : q ≠ 0)
    (hinv : ∀ (α : F) (w : ℤ), ww.IsWeight α w → ww.IsWeight α⁻¹ (-w))
    (hunit : IsUnit Φ) (c : ℕ) (e : Dual F V ≃ₗ[F] V)
    (he : ∀ φ : Dual F V, e (((hunit.unit⁻¹ : (End F V)ˣ) : End F V).dualMap φ) =
        (q ^ c)⁻¹ • Φ (e φ)) (r : ℕ) :
    finrank F (weightPart ww Φ ((c : ℤ) + r)) = finrank F (weightPart ww Φ ((c : ℤ) - r)) := by
  have bound := reflected_weight_bound hq hinv c e.symm (pairing_of_duality hq hunit c e he)
  apply le_antisymm
  · have h := bound ((c : ℤ) + r)
    rwa [show 2 * (c : ℤ) - (c + r) = c - r by omega] at h
  · have h := bound ((c : ℤ) - r)
    rwa [show 2 * (c : ℤ) - (c - r) = c + r by omega] at h

theorem cor2_2_symmetry_proved {F : Type*} [Field F] [IsAlgClosed F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {q : F} (hq : q ≠ 0) (ww : WeilWeights F q)
    (hinv : ∀ (α : F) (w : ℤ), ww.IsWeight α w → ww.IsWeight α⁻¹ (-w))
    (Φ : Module.End F V) (hunit : IsUnit Φ)
    (_hall : ∀ α : F, Φ.HasEigenvalue α → ∃ w : ℤ, ww.IsWeight α w) (w₀ : ℕ)
    (e : Module.Dual F V ≃ₗ[F] V)
    (he : ∀ φ : Module.Dual F V,
      e (((hunit.unit⁻¹ : (Module.End F V)ˣ) : Module.End F V).dualMap φ) = (q ^ w₀)⁻¹ • Φ (e φ)) :
    ∀ r : ℕ, Module.finrank F (weightPart ww Φ ((w₀ : ℤ) + r)) =
      Module.finrank F (weightPart ww Φ ((w₀ : ℤ) - r)) := by
  exact symmetry_from_duality hq hinv hunit w₀ e he

theorem theoremB_final_step_proved {F : Type*} [Field F] [IsAlgClosed F] {q : F} (hq : q ≠ 0)
    (ww : WeilWeights F q) (hinv : ∀ (α : F) (w : ℤ), ww.IsWeight α w → ww.IsWeight α⁻¹ (-w))
    {V Wc : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [AddCommGroup Wc]
    [Module F Wc] [FiniteDimensional F Wc] (ΦV NV : Module.End F V) (ΦW NW : Module.End F Wc)
    (_hNW : IsNilpotent NW) (_hcomm : NW * ΦW = q • (ΦW * NW)) (f : V →ₗ[F] Wc)
    (hf : Function.Injective f) (hΦf : ∀ v, ΦW (f v) = f (ΦV v)) (hNf : ∀ v, NW (f v) = f (NV v))
    (w₀ : ℕ) (hW : HasWM ww ΦW NW w₀) (hunit : IsUnit ΦV) (e : Module.Dual F V ≃ₗ[F] V)
    (he : ∀ φ : Module.Dual F V,
      e (((hunit.unit⁻¹ : (Module.End F V)ˣ) : Module.End F V).dualMap φ) = (q ^ w₀)⁻¹ • ΦV (e φ)) :
    HasWM ww ΦV NV w₀ := by
  exact transfer_embedding f hf hΦf hNf hW (symmetry_from_duality hq hinv hunit w₀ e he)

end WMFlags
