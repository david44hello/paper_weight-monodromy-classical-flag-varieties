-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WMFlags.Defs.WeightMonodromy

/-!
# Uniqueness of the monodromy filtration ([Sch12, Definition/Proposition 9.2])

Quotient-free proof. For a monodromy filtration `M` of `N`:

* `r ≥ 0`: `M r = (N ^ (r + 1))⁻¹ (M (-r - 2))` (`h1_mem_iff`);
* `s ≥ 0`: `M (-s) = N ^ s (M s) ⊔ M (-s - 1)` (`h1_neg_eq`).

So `M r` is determined by `N` and the values of `M` at indices `< r`; both filtrations vanish below a
common index, and upward induction gives equality everywhere.
-/

public section

namespace WMFlags

section Helpers

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]

/-- `N ^ k` maps `Fil r` into `Fil (r - 2k)`. -/
theorem h1_pow_mem {N : Module.End F W} {Fil : ℤ → Submodule F W}
    (h : IsMonodromyFiltration N Fil) (k : ℕ) :
    ∀ r : ℤ, ∀ v ∈ Fil r, (N ^ k) v ∈ Fil (r - 2 * k) := by
  induction k with
  | zero => intro r v hv; simpa using hv
  | succ k ih =>
    intro r v hv
    rw [pow_succ', Module.End.mul_apply]
    have hN := h.shift _ _ (ih r v hv)
    have e : r - 2 * ((k + 1 : ℕ) : ℤ) = r - 2 * (k : ℤ) - 2 := by push_cast; ring
    rw [e]
    exact hN

/-- For `n ≥ 0`: `v ∈ Fil n ↔ N ^ (n + 1) v ∈ Fil (-n - 2)`. -/
theorem h1_mem_iff {N : Module.End F W} {Fil : ℤ → Submodule F W}
    (h : IsMonodromyFiltration N Fil) (n : ℕ) (v : W) :
    v ∈ Fil (n : ℤ) ↔ (N ^ (n + 1)) v ∈ Fil (-(n : ℤ) - 2) := by
  constructor
  · intro hv
    have hp := h1_pow_mem h (n + 1) n v hv
    have e : (n : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 2 := by push_cast; ring
    rwa [e] at hp
  · intro hv
    have key : ∀ t : ℕ, v ∈ Fil ((n : ℤ) + t) → v ∈ Fil (n : ℤ) := by
      intro t
      induction t with
      | zero => intro h0; simpa using h0
      | succ t ih =>
        intro ht
        apply ih
        have hmem : v ∈ Fil ((n + t + 1 : ℕ) : ℤ) := by
          have e1 : ((n + t + 1 : ℕ) : ℤ) = (n : ℤ) + ((t + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [e1]
          exact ht
        have himg : (N ^ (n + t + 1)) v ∈ Fil (-((n + t + 1 : ℕ) : ℤ) - 1) := by
          have e2 : n + t + 1 = t + (n + 1) := by omega
          rw [e2, pow_add, Module.End.mul_apply]
          have hp := h1_pow_mem h t _ _ hv
          exact h.mono (by push_cast; omega) hp
        have hres := h.gr_inj (n + t + 1) v hmem himg
        have e3 : ((n + t + 1 : ℕ) : ℤ) - 1 = (n : ℤ) + (t : ℤ) := by push_cast; ring
        rw [e3] at hres
        exact hres
    obtain ⟨r₁, hr₁⟩ := h.exhaustive
    apply key (r₁ - n).toNat
    have hle : Fil r₁ ≤ Fil ((n : ℤ) + ((r₁ - n).toNat : ℕ)) := h.mono (by omega)
    exact hle (hr₁ ▸ Submodule.mem_top)

/-- For `s ≥ 0`: `Fil (-s) = N ^ s (Fil s) ⊔ Fil (-s - 1)`. -/
theorem h1_neg_eq {N : Module.End F W} {Fil : ℤ → Submodule F W}
    (h : IsMonodromyFiltration N Fil) (s : ℕ) :
    Fil (-(s : ℤ)) = Submodule.map (N ^ s) (Fil (s : ℤ)) ⊔ Fil (-(s : ℤ) - 1) := by
  apply le_antisymm
  · intro u hu
    obtain ⟨v, hv, huv⟩ := h.gr_surj s u hu
    have e : u = (N ^ s) v + (u - (N ^ s) v) := by abel
    rw [e]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hv) huv
  · apply sup_le
    · rw [Submodule.map_le_iff_le_comap]
      intro v hv
      have hp := h1_pow_mem h s s v hv
      have e : (s : ℤ) - 2 * (s : ℤ) = -(s : ℤ) := by ring
      rw [e] at hp
      exact Submodule.mem_comap.mpr hp
    · exact h.mono (by omega)

/-- Two monodromy filtrations that agree below `r` agree at `r`. -/
theorem h1_eq_of_lt {N : Module.End F W} {Fil₁ Fil₂ : ℤ → Submodule F W}
    (h₁ : IsMonodromyFiltration N Fil₁) (h₂ : IsMonodromyFiltration N Fil₂) (r : ℤ)
    (ih : ∀ r' < r, Fil₁ r' = Fil₂ r') : Fil₁ r = Fil₂ r := by
  rcases le_or_gt 0 r with hr | hr
  · lift r to ℕ using hr
    ext v
    rw [h1_mem_iff h₁, h1_mem_iff h₂, ih (-(r : ℤ) - 2) (by omega)]
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = -(s : ℤ) := ⟨(-r).toNat, by omega⟩
    have hs : Fil₁ (s : ℤ) = Fil₂ (s : ℤ) := by
      ext v
      rw [h1_mem_iff h₁, h1_mem_iff h₂, ih (-(s : ℤ) - 2) (by omega)]
    rw [h1_neg_eq h₁ s, h1_neg_eq h₂ s, hs, ih (-(s : ℤ) - 1) (by omega)]

end Helpers

/-- **Uniqueness of the monodromy filtration** ([Sch12, Definition/Proposition 9.2]). -/
theorem monodromy_filtration_unique_proved {F : Type*} [Field F] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] (N : Module.End F W) (Fil₁ Fil₂ : ℤ → Submodule F W)
    (h₁ : IsMonodromyFiltration N Fil₁) (h₂ : IsMonodromyFiltration N Fil₂) : Fil₁ = Fil₂ := by
  obtain ⟨a, ha⟩ := h₁.separated
  obtain ⟨b, hb⟩ := h₂.separated
  obtain ⟨m, hma, hmb⟩ : ∃ m : ℤ, m ≤ a ∧ m ≤ b := ⟨min a b, min_le_left _ _, min_le_right _ _⟩
  have base : ∀ r ≤ m, Fil₁ r = Fil₂ r := by
    intro r hr
    have e1 : Fil₁ r = ⊥ := le_bot_iff.mp ((h₁.mono (hr.trans hma)).trans ha.le)
    have e2 : Fil₂ r = ⊥ := le_bot_iff.mp ((h₂.mono (hr.trans hmb)).trans hb.le)
    rw [e1, e2]
  have step : ∀ k : ℕ, ∀ r ≤ m + k, Fil₁ r = Fil₂ r := by
    intro k
    induction k with
    | zero => intro r hr; exact base r (by omega)
    | succ k ih =>
      intro r hr
      rcases le_or_gt r (m + k) with hle | hlt
      · exact ih r hle
      · exact h1_eq_of_lt h₁ h₂ r (fun r' hr' => ih r' (by omega))
  funext r
  exact step (r - m).toNat r (by omega)

end WMFlags
