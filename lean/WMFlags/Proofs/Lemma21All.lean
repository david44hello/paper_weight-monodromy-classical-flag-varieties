-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WMFlags.Proofs.Transfer
public import WMFlags.Proofs.MonodromyUnique

/-!
# Lemma 2.1 for every monodromy filtration of `V`

Lemma 2.1 gives one pure-graded monodromy filtration of `N` on `V`; the monodromy filtration is
unique, so every monodromy filtration of `N` on `V` is that one.
-/

@[expose] public section

namespace WMFlags

theorem lemma2_1_all_proved {F : Type*} [Field F] [IsAlgClosed F] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {q : F} (hq : q ≠ 0) (ww : WeilWeights F q)
    (Φ N : Module.End F W) (hN : IsNilpotent N) (hcomm : N * Φ = q • (Φ * N)) (w₀ : ℤ)
    (hW : HasWM ww Φ N w₀) (V : Submodule F W) (hΦV : ∀ v ∈ V, Φ v ∈ V) (hNV : ∀ v ∈ V, N v ∈ V)
    (hsym : ∀ r : ℕ, Module.finrank F (weightPart ww (Φ.restrict hΦV) (w₀ + r)) =
      Module.finrank F (weightPart ww (Φ.restrict hΦV) (w₀ - r))) :
    AllMonodromyPure ww (Φ.restrict hΦV) (N.restrict hNV) w₀ := by
  intro Fil hFil
  obtain ⟨Fil', hFil', hpure⟩ := lemma2_1_proved hq ww Φ N hN hcomm w₀ hW V hΦV hNV hsym
  have hEq : Fil' = Fil := monodromy_filtration_unique_proved (N.restrict hNV) Fil' Fil hFil' hFil
  exact hEq ▸ hpure

end WMFlags
