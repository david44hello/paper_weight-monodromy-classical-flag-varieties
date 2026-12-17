-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WMFlags.Defs.WeightMonodromy
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Purity for a weight-symmetric invariant subspace

We pull back the ambient filtration. Purity passes immediately to the pullback.
Generalized eigenspaces identify complementary subspaces for each graded piece.
The remaining surjectivity follows by dimension from weight symmetry.
-/

public section

namespace WMFlags

open Module

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] {q : F} {ww : WeilWeights F q} {w₀ : ℤ}
  {Φ N : End F V} {L : ℤ → Submodule F V}

/-- Every nonzero vector has a first filtration step. -/
theorem first_grade (mono : Monotone L) (lo : ∃ i, L i = ⊥) (hi : ∃ i, L i = ⊤)
    {x : V} (hx : x ≠ 0) : ∃ i, x ∈ L i ∧ x ∉ L (i - 1) := by
  classical
  obtain ⟨a, ha⟩ := lo
  obtain ⟨b, hb⟩ := hi
  have h : ∃ n : ℕ, x ∈ L (a + n) :=
    ⟨(b - a).toNat, mono (show b ≤ a + (b - a).toNat by omega) (by rw [hb]; trivial)⟩
  let n := Nat.find h
  refine ⟨a + n, Nat.find_spec h, fun hprev => ?_⟩
  by_cases hn : n = 0
  · have hz := mono (show a + n - 1 ≤ a by omega) hprev
    rw [ha, Submodule.mem_bot] at hz
    exact hx hz
  · have hmin := Nat.find_min h (show n - 1 < n by omega)
    rw [show a + ((n - 1 : ℕ) : ℤ) = a + n - 1 by omega] at hmin
    exact hmin hprev

/-- Purity on eigenvectors of the quotient also controls generalized eigenvectors. -/
theorem PureGraded.weight_of_generalized (pureL : PureGraded ww Φ L w₀)
    {i : ℤ} {α : F} {x : V} (hx : x ∈ L i) (hx' : x ∉ L (i - 1))
    (he : x ∈ Φ.maxGenEigenspace α) : ww.IsWeight α (w₀ + i) := by
  obtain ⟨n, hn⟩ := (Φ.mem_maxGenEigenspace α x).mp he
  clear he
  induction n generalizing x with
  | zero =>
    rw [pow_zero, End.one_apply] at hn
    exact (hx' (hn ▸ (L (i - 1)).zero_mem)).elim
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at hn
    by_cases hy : Φ x - α • x ∈ L (i - 1)
    · exact pureL.2 i α x hx hx' hy
    · exact ih ((L i).sub_mem (pureL.1 i x hx) ((L i).smul_mem _ hx)) hy hn

theorem PureGraded.weightPart_le (pureL : PureGraded ww Φ L w₀)
    (mono : Monotone L) (lo : ∃ i, L i = ⊥) (hi : ∃ i, L i = ⊤) (i : ℤ) :
    weightPart ww Φ (w₀ + i) ≤ L i := by
  refine iSup₂_le fun α hα x hx => ?_
  by_cases hz : x = 0
  · exact hz.symm ▸ (L i).zero_mem
  obtain ⟨j, hj, hj'⟩ := first_grade mono lo hi hz
  have he := ww.unique _ _ _ (pureL.weight_of_generalized hj hj' hx) hα
  exact mono (show j ≤ i by omega) hj

variable [IsAlgClosed F] [FiniteDimensional F V]

/-- An invariant filtration step splits into its intersections with the
generalized eigenspaces, including when Frobenius is not semisimple. -/
theorem PureGraded.split_step (pureL : PureGraded ww Φ L w₀) (i : ℤ) :
    L i = ⨆ α, L i ⊓ Φ.maxGenEigenspace α :=
  Submodule.eq_iSup_inf_genEigenspace ⊤ (pureL.1 i) Φ.iSup_maxGenEigenspace_eq_top

theorem PureGraded.disjoint_weight (pureL : PureGraded ww Φ L w₀)
    (mono : Monotone L) (lo : ∃ i, L i = ⊥) (hi : ∃ i, L i = ⊤) (i : ℤ) :
    Disjoint (L (i - 1)) (weightPart ww Φ (w₀ + i)) := by
  let s := {α : F | ww.IsWeight α (w₀ + i)}
  have hd : Disjoint (⨆ α ∈ sᶜ, Φ.maxGenEigenspace α) (⨆ α ∈ s, Φ.maxGenEigenspace α) :=
    Φ.independent_maxGenEigenspace.disjoint_biSup_biSup disjoint_compl_left
  refine hd.mono_left ?_
  rw [pureL.split_step (i - 1)]
  refine iSup_le fun α => ?_
  by_cases hα : α ∈ s
  · intro x hx
    rcases hx with ⟨hx, he⟩
    by_cases hz : x = 0
    · rw [hz]; exact Submodule.zero_mem _
    obtain ⟨j, hj, hj'⟩ := first_grade mono lo hi hz
    have heq := ww.unique _ _ _ (pureL.weight_of_generalized hj hj' he) hα
    exact (hj' (mono (show i - 1 ≤ j - 1 by omega) hx)).elim
  · refine inf_le_right.trans ?_
    exact le_iSup_of_le α (le_iSup_of_le (show α ∈ sᶜ from hα) le_rfl)

theorem PureGraded.split_weight (pureL : PureGraded ww Φ L w₀)
    (mono : Monotone L) (lo : ∃ i, L i = ⊥) (hi : ∃ i, L i = ⊤) (i : ℤ) :
    L (i - 1) ⊔ weightPart ww Φ (w₀ + i) = L i := by
  refine le_antisymm (sup_le (mono (by omega)) (pureL.weightPart_le mono lo hi i)) ?_
  rw [pureL.split_step i]
  refine iSup_le fun α => ?_
  by_cases hα : ww.IsWeight α (w₀ + i)
  · refine inf_le_right.trans (le_trans ?_ le_sup_right)
    unfold weightPart
    exact le_iSup_of_le α (le_iSup_of_le hα le_rfl)
  · refine le_trans ?_ le_sup_left
    rintro x ⟨hx, he⟩
    exact of_not_not fun hx' => hα (pureL.weight_of_generalized hx hx' he)

omit [IsAlgClosed F] in
/-- A map injective modulo the lower step fills the target quotient
if its source and the target complement have equal dimension. -/
theorem image_spans_modulo {P Q U T : Submodule F V} {f : End F V}
    (target : Q ⊔ T = U) (dt : Disjoint Q T)
    (into : P.map f ≤ U) (inj : ∀ x ∈ P, f x ∈ Q → x = 0)
    (dim : finrank F P = finrank F T) : Q ⊔ P.map f = U := by
  have d : Disjoint Q (P.map f) := by
    rw [Submodule.disjoint_def]
    rintro _ hq ⟨x, hx, rfl⟩
    rw [inj x hx hq, map_zero]
  have hi : Function.Injective (f.domRestrict P) := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply inj _ (P.sub_mem x.property y.property)
    rw [map_sub, show f x.val = f y.val from hxy, sub_self]
    exact Q.zero_mem
  have dm : finrank F P = finrank F (P.map f) := by
    rw [← LinearMap.range_domRestrict]
    exact (LinearEquiv.ofInjective _ hi).finrank_eq
  have hu := Q.finrank_sup_add_finrank_inf_eq T
  have hv := Q.finrank_sup_add_finrank_inf_eq (P.map f)
  rw [dt.eq_bot, target, finrank_bot, add_zero] at hu
  rw [d.eq_bot, finrank_bot, add_zero] at hv
  exact Submodule.eq_of_le_of_finrank_eq (sup_le (le_sup_left.trans target.le) into)
    (hv.trans (by rw [← dm, dim, hu]))

omit [IsAlgClosed F] [FiniteDimensional F V] in
theorem pow_lowers (shift : ∀ i, ∀ x ∈ L i, N x ∈ L (i - 2)) (r : ℕ)
    (i : ℤ) {x : V} (hx : x ∈ L i) : (N ^ r) x ∈ L (i - 2 * r) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ', End.mul_apply, show i - 2 * (↑(r + 1) : ℤ) = i - 2 * r - 2 by omega]
    exact shift _ _ ih

theorem monodromy_of_injective_graded
    (mono : Monotone L) (lo : ∃ i, L i = ⊥) (hi : ∃ i, L i = ⊤)
    (shift : ∀ i, ∀ x ∈ L i, N x ∈ L (i - 2))
    (gr : ∀ r : ℕ, ∀ v ∈ L (r : ℤ), (N ^ r) v ∈ L (-(r : ℤ) - 1) → v ∈ L ((r : ℤ) - 1))
    (pureL : PureGraded ww Φ L w₀)
    (symmetry : ∀ r : ℕ, finrank F (weightPart ww Φ (w₀ + r)) =
      finrank F (weightPart ww Φ (w₀ - r))) : IsMonodromyFiltration N L := by
  refine ⟨mono, lo, hi, shift, gr, ?_⟩
  intro r u hu
  have hp := pureL.weightPart_le mono lo hi r
  have hd := pureL.disjoint_weight mono lo hi r
  have hmap : (weightPart ww Φ (w₀ + r)).map (N ^ r) ≤ L (-(r : ℤ)) := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [show (r : ℤ) - 2 * r = -r by omega] using pow_lowers shift r r (hp hx)
  have hsum := image_spans_modulo (pureL.split_weight mono lo hi (-r))
    (pureL.disjoint_weight mono lo hi (-r)) hmap
    (fun x hx h => Submodule.disjoint_def.mp hd x (gr r x (hp hx) h) hx)
    (by rw [← sub_eq_add_neg]; exact symmetry r)
  rw [← hsum, Submodule.mem_sup] at hu
  rcases hu with ⟨z, hz, _, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨v, hp hv, by simpa only [add_sub_cancel_right] using hz⟩

/-- Transfer through any injective map intertwining both operators.
We only need the weights to be single-valued. The degree shift of the
monodromy operator is already part of the ambient filtration. -/
theorem transfer_embedding {Ψ M : End F W}
    (f : V →ₗ[F] W) (hf : Function.Injective f)
    (hp : ∀ x, Ψ (f x) = f (Φ x)) (hn : ∀ x, M (f x) = f (N x))
    (hw : HasWM ww Ψ M w₀)
    (symmetry : ∀ r : ℕ, finrank F (weightPart ww Φ (w₀ + r)) =
      finrank F (weightPart ww Φ (w₀ - r))) : HasWM ww Φ N w₀ := by
  obtain ⟨G, hg, pg⟩ := hw
  let L := fun i => (G i).comap f
  have mono : Monotone L := fun _ _ h _ hx => hg.mono h hx
  have lo : ∃ i, L i = ⊥ := by
    obtain ⟨i, hi⟩ := hg.separated
    refine ⟨i, eq_bot_iff.mpr ?_⟩
    intro x hx
    change f x ∈ G i at hx
    rw [hi, Submodule.mem_bot] at hx
    rw [Submodule.mem_bot]
    exact hf (hx.trans (map_zero f).symm)
  have hi : ∃ i, L i = ⊤ := by
    obtain ⟨i, hi⟩ := hg.exhaustive
    exact ⟨i, by simp [L, hi]⟩
  have pureL : PureGraded ww Φ L w₀ := by
    constructor
    · intro i x hx
      change f (Φ x) ∈ G i
      rw [← hp]
      exact pg.1 i _ hx
    · intro i α x hx hx' he
      apply pg.2 i α (f x) hx hx'
      rw [hp, ← map_smul, ← map_sub]
      exact he
  refine ⟨L, monodromy_of_injective_graded mono lo hi ?_ ?_ pureL symmetry, pureL⟩
  · intro i x hx
    change f (N x) ∈ G (i - 2)
    rw [← hn]
    exact hg.shift i _ hx
  · intro r x hx h
    apply hg.gr_inj r (f x) hx
    have eq : (M ^ r) (f x) = f ((N ^ r) x) := by
      clear hx h
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', pow_succ' N, End.mul_apply, End.mul_apply, ih, hn]
    rw [eq]
    exact h

theorem lemma2_1_proved {F : Type*} [Field F] [IsAlgClosed F] {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {q : F} (_hq : q ≠ 0) (ww : WeilWeights F q)
    (Φ N : Module.End F W) (_hN : IsNilpotent N) (_hcomm : N * Φ = q • (Φ * N)) (w₀ : ℤ)
    (hW : HasWM ww Φ N w₀) (V : Submodule F W) (hΦV : ∀ v ∈ V, Φ v ∈ V) (hNV : ∀ v ∈ V, N v ∈ V)
    (hsym : ∀ r : ℕ, Module.finrank F (weightPart ww (Φ.restrict hΦV) (w₀ + r)) =
      Module.finrank F (weightPart ww (Φ.restrict hΦV) (w₀ - r))) :
    HasWM ww (Φ.restrict hΦV) (N.restrict hNV) w₀ := by
  exact transfer_embedding V.subtype V.subtype_injective (fun _ => rfl) (fun _ => rfl) hW hsym

end WMFlags
