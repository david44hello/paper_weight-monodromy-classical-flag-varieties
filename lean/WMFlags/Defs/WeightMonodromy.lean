-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Monodromy filtrations, weights and weight-monodromy (Section 2)

The setting of Lemma 2.1: a finite-dimensional vector space `W` over a field `F` (in the paper
`F = \overline{ℚ}_ℓ`), a Frobenius element `Φ` and a nilpotent monodromy operator `N` with
`N Φ = q Φ N`.

* `IsMonodromyFiltration N Fil`: `Fil` is an increasing, separated, exhaustive filtration with
  `N (Fil r) ⊆ Fil (r - 2)` such that `N^r` induces an isomorphism `gr_r → gr_{-r}` for every `r ≥ 0`
  ([Sch12, Definition/Proposition 9.2]). The isomorphism is written without quotient spaces: injective
  (`gr_inj`) and surjective (`gr_surj`) on graded pieces.
* `WeilWeights F q`: the notion "`α` is a Weil `q`-number of weight `w`" enters Lemma 2.1 only through
  two facts: a number has at most one weight, and `q⁻¹ α` has weight `w - 2` when `α` has weight `w`.
  Weil `q`-numbers in `\overline{ℚ}_ℓ` (with `q > 1`) have both properties; the statements below hold
  for every weight notion with these two properties.
* `PureGraded ww Φ Fil w₀`: `Fil` is `Φ`-stable and every eigenvalue of `Φ` on `gr_r` has weight
  `w₀ + r` (an eigenvalue of `Φ` on `gr_r` is an `α` with a vector `v ∈ Fil r`, `v ∉ Fil (r - 1)`,
  `Φ v - α v ∈ Fil (r - 1)`).
* `HasWM ww Φ N w₀`: weight-monodromy centred at `w₀`: some monodromy filtration of `N` is pure-graded.
  `AllMonodromyPure ww Φ N w₀`: every monodromy filtration of `N` is pure-graded.
  (The monodromy filtration is unique, [Sch12, Definition/Proposition 9.2], so the two say the same.)
* `weightPart ww Φ w`: the sum `V_w` of the generalized `Φ`-eigenspaces for eigenvalues of weight `w`.
-/

@[expose] public section

namespace WMFlags

variable {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]

/-- `Fil` is a monodromy filtration of the nilpotent operator `N` ([Sch12, Def./Prop. 9.2]). -/
structure IsMonodromyFiltration (N : Module.End F W) (Fil : ℤ → Submodule F W) : Prop where
  mono : Monotone Fil
  separated : ∃ r₀ : ℤ, Fil r₀ = ⊥
  exhaustive : ∃ r₁ : ℤ, Fil r₁ = ⊤
  shift : ∀ r : ℤ, ∀ v ∈ Fil r, N v ∈ Fil (r - 2)
  gr_inj : ∀ r : ℕ, ∀ v ∈ Fil (r : ℤ), (N ^ r) v ∈ Fil (-(r : ℤ) - 1) → v ∈ Fil ((r : ℤ) - 1)
  gr_surj : ∀ r : ℕ, ∀ u ∈ Fil (-(r : ℤ)),
    ∃ v ∈ Fil (r : ℤ), u - (N ^ r) v ∈ Fil (-(r : ℤ) - 1)

/-- A notion of weight for the eigenvalues: `IsWeight α w` reads "`α` is a Weil `q`-number of
weight `w`". Only uniqueness of the weight and the shift by `q⁻¹` are assumed. -/
structure WeilWeights (F : Type*) [Field F] (q : F) where
  IsWeight : F → ℤ → Prop
  unique : ∀ (α : F) (w w' : ℤ), IsWeight α w → IsWeight α w' → w = w'
  shift : ∀ (α : F) (w : ℤ), IsWeight α w → IsWeight (q⁻¹ * α) (w - 2)

variable {q : F}

/-- `Fil` is `Φ`-stable and every eigenvalue of `Φ` on `gr_r` is of weight `w₀ + r`. -/
def PureGraded (ww : WeilWeights F q) (Φ : Module.End F W) (Fil : ℤ → Submodule F W)
    (w₀ : ℤ) : Prop :=
  (∀ r : ℤ, ∀ v ∈ Fil r, Φ v ∈ Fil r) ∧
  ∀ (r : ℤ) (α : F), ∀ v ∈ Fil r, v ∉ Fil (r - 1) → Φ v - α • v ∈ Fil (r - 1) →
    ww.IsWeight α (w₀ + r)

/-- Weight-monodromy centred at `w₀`: some monodromy filtration of `N` is pure-graded. -/
def HasWM (ww : WeilWeights F q) (Φ N : Module.End F W) (w₀ : ℤ) : Prop :=
  ∃ Fil : ℤ → Submodule F W, IsMonodromyFiltration N Fil ∧ PureGraded ww Φ Fil w₀

/-- Every monodromy filtration of `N` is pure-graded. -/
def AllMonodromyPure (ww : WeilWeights F q) (Φ N : Module.End F W) (w₀ : ℤ) : Prop :=
  ∀ Fil : ℤ → Submodule F W, IsMonodromyFiltration N Fil → PureGraded ww Φ Fil w₀

/-- The weight-`w` part `V_w`: the sum of the generalized `Φ`-eigenspaces for eigenvalues of
weight `w`. -/
def weightPart (ww : WeilWeights F q) (Φ : Module.End F W) (w : ℤ) : Submodule F W :=
  ⨆ (α : F) (_ : ww.IsWeight α w), Φ.maxGenEigenspace α

end WMFlags
