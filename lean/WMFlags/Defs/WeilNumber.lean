-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weil `q`-numbers (Section 1)

In a field `F` of characteristic `0` (in the paper `F = \overline{ℚ}_ℓ`), let `\overline{ℚ}` be the
algebraic closure of `ℚ` inside `F`. An element `α` is a Weil `q`-number of weight `w` if it lies in
`\overline{ℚ}` and `|ι(α)| = q^{w/2}` for every embedding `ι : \overline{ℚ} ↪ ℂ`.
-/

@[expose] public section

namespace WMFlags

/-- `α` is a Weil `q`-number of weight `w`. -/
def IsWeilNumber {F : Type*} [Field F] [CharZero F] (q : ℕ) (α : F) (w : ℤ) : Prop :=
  ∃ a : algebraicClosure ℚ F, (a : F) = α ∧
    ∀ ι : algebraicClosure ℚ F →ₐ[ℚ] ℂ, ‖ι a‖ = (q : ℝ) ^ ((w : ℝ) / 2)

end WMFlags
