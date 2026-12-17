-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WMFlags.Proofs.WeilReal

/-!
# Weil `q`-numbers under inversion

The weight structure `wn_weights` of `WeilReal.lean` is `IsWeilNumber` itself, so its inversion lemma
`wn_inverse` is the statement for Weil `q`-numbers.
-/

@[expose] public section

namespace WMFlags

theorem weil_numbers_inverse_proved {F : Type*} [Field F] [CharZero F] (q : ℕ) (hq : 1 < q) (α : F)
    (w : ℤ) (h : IsWeilNumber q α w) : IsWeilNumber q α⁻¹ (-w) :=
  wn_inverse hq α w h

end WMFlags
