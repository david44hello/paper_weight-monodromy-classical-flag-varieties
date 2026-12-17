-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import WMFlags.Defs.Vandermonde
public import WMFlags.Defs.WeightMonodromy
public import WMFlags.Defs.WeilNumber
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fin.Rev
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.Jacobson.Ideal
public import WMFlags.Proofs.Vandermonde
public import WMFlags.Proofs.Transfer
public import WMFlags.Proofs.Misc67
public import WMFlags.Proofs.Misc35
public import WMFlags.Proofs.MonodromyUnique
public import WMFlags.Proofs.Lemma21All
public import WMFlags.Proofs.Symmetry
public import WMFlags.Proofs.WeilInverse
public import WMFlags.Proofs.WeilReal
public import WMFlags.Proofs.Deep3
public import WMFlags.Proofs.Descent

/-!
# Statements: the algebraic and combinatorial claims of the paper

One theorem per formalized claim, named by the paper's numbering. The geometric statements
(Theorems A and B, Corollary C, Theorem 6.1, Propositions 3.2, 3.3, 5.4, 7.1, 7.2 as statements about
étale cohomology of varieties and perfectoid spaces) are not formalized: Mathlib has no weights,
monodromy or tilting for étale cohomology. What is formalized is the algebra and combinatorics on
which those proofs run.
-/

@[expose] public section

namespace WMFlags

open MvPolynomial

/-! ## Section 2: weight-symmetric subrepresentations -/

/-- **Lemma 2.1.** A `(Φ, N)`-stable subspace `V` of a representation `W` that satisfies weight-monodromy
centred at `w₀`, whose weights are symmetric about `w₀`, satisfies weight-monodromy centred at `w₀`. -/
theorem lemma2_1 {F : Type*} [Field F] [IsAlgClosed F] {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {q : F} (hq : q ≠ 0) (ww : WeilWeights F q)
    (Φ N : Module.End F W) (hN : IsNilpotent N) (hcomm : N * Φ = q • (Φ * N)) (w₀ : ℤ)
    (hW : HasWM ww Φ N w₀) (V : Submodule F W) (hΦV : ∀ v ∈ V, Φ v ∈ V) (hNV : ∀ v ∈ V, N v ∈ V)
    (hsym : ∀ r : ℕ, Module.finrank F (weightPart ww (Φ.restrict hΦV) (w₀ + r)) =
      Module.finrank F (weightPart ww (Φ.restrict hΦV) (w₀ - r))) :
    HasWM ww (Φ.restrict hΦV) (N.restrict hNV) w₀ :=
  lemma2_1_proved hq ww Φ N hN hcomm w₀ hW V hΦV hNV hsym

/-- **Uniqueness of the monodromy filtration** ([Sch12, Definition/Proposition 9.2], used in the proof
of Lemma 2.1). -/
theorem monodromy_filtration_unique {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (N : Module.End F W) (Fil₁ Fil₂ : ℤ → Submodule F W)
    (h₁ : IsMonodromyFiltration N Fil₁) (h₂ : IsMonodromyFiltration N Fil₂) : Fil₁ = Fil₂ :=
  monodromy_filtration_unique_proved N Fil₁ Fil₂ h₁ h₂

/-- **Lemma 2.1, for the monodromy filtration of `V`.** Under the hypotheses of Lemma 2.1, every
monodromy filtration of `N` on `V` is pure-graded centred at `w₀`. -/
theorem lemma2_1_all {F : Type*} [Field F] [IsAlgClosed F] {W : Type*} [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {q : F} (hq : q ≠ 0) (ww : WeilWeights F q)
    (Φ N : Module.End F W) (hN : IsNilpotent N) (hcomm : N * Φ = q • (Φ * N)) (w₀ : ℤ)
    (hW : HasWM ww Φ N w₀) (V : Submodule F W) (hΦV : ∀ v ∈ V, Φ v ∈ V) (hNV : ∀ v ∈ V, N v ∈ V)
    (hsym : ∀ r : ℕ, Module.finrank F (weightPart ww (Φ.restrict hΦV) (w₀ + r)) =
      Module.finrank F (weightPart ww (Φ.restrict hΦV) (w₀ - r))) :
    AllMonodromyPure ww (Φ.restrict hΦV) (N.restrict hNV) w₀ :=
  lemma2_1_all_proved hq ww Φ N hN hcomm w₀ hW V hΦV hNV hsym

/-- **Corollary 2.2 (weight symmetry from self-duality).** If `Φ` is invertible, every eigenvalue of
`Φ` has a weight, weights change sign under inversion, and `V^∨ ≅ V(w₀)` (the dual representation
`φ ↦ φ ∘ Φ⁻¹` against `Φ` twisted by `q^{-w₀}`), then `dim V_{w₀+r} = dim V_{w₀-r}` for all `r ≥ 0`.
(The isomorphism `V^∨ ≅ V(i + 2δ)` itself comes from Poincaré duality and Hard Lefschetz; it is the
hypothesis `he` here.) -/
theorem cor2_2_symmetry {F : Type*} [Field F] [IsAlgClosed F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {q : F} (hq : q ≠ 0) (ww : WeilWeights F q)
    (hinv : ∀ (α : F) (w : ℤ), ww.IsWeight α w → ww.IsWeight α⁻¹ (-w))
    (Φ : Module.End F V) (hunit : IsUnit Φ)
    (hall : ∀ α : F, Φ.HasEigenvalue α → ∃ w : ℤ, ww.IsWeight α w) (w₀ : ℕ)
    (e : Module.Dual F V ≃ₗ[F] V)
    (he : ∀ φ : Module.Dual F V,
      e (((hunit.unit⁻¹ : (Module.End F V)ˣ) : Module.End F V).dualMap φ) = (q ^ w₀)⁻¹ • Φ (e φ)) :
    ∀ r : ℕ, Module.finrank F (weightPart ww Φ ((w₀ : ℤ) + r)) =
      Module.finrank F (weightPart ww Φ ((w₀ : ℤ) - r)) :=
  cor2_2_symmetry_proved hq ww hinv Φ hunit hall w₀ e he

/-! ## Section 3: pigeonhole vanishing and the Vandermonde class -/

/-- **Proposition 3.2, inductive step (pigeonhole).** If `r < k`, every basis monomial
`∏_b ξ_b^{a_b}` with all exponents `a_b ≤ r - 1` is killed by the sign projection. -/
theorem prop3_2_pigeonhole (R : Type*) [CommRing R] (k r : ℕ) (hrk : r < k) (a : Fin k → ℕ)
    (ha : ∀ b, a b < r) : signSum (basisMonomial R a) = 0 :=
  prop3_2_pigeonhole_proved R k r hrk a ha

/-- **Proposition 3.3(1), surviving monomials.** A basis monomial with exponents `0 ≤ a_b ≤ k - 1`
survives the sign projection if and only if its exponents are pairwise distinct (a permutation of
`(0, 1, …, k - 1)`). -/
theorem prop3_3_1_survivors (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) (a : Fin k → ℕ)
    (ha : ∀ b, a b < k) : signSum (basisMonomial R a) ≠ 0 ↔ Function.Injective a :=
  prop3_3_1_survivors_proved R k a ha

/-- **Proposition 3.3(1), the surviving orbit.** For every permutation `τ`, the sign projection of
`∏_b ξ_b^{τ(b)}` is `± Δ_k`. -/
theorem prop3_3_1_vandermonde (R : Type*) [CommRing R] (k : ℕ) (τ : Equiv.Perm (Fin k)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      signSum (basisMonomial R (fun b => (τ b : ℕ))) = (ε : R) • vandermondeΔ R k :=
  prop3_3_1_vandermonde_proved R k τ

/-- **Proposition 3.3(3), expansion of `Δ_k`.**
`Δ_k = (-1)^{k(k-1)/2} ∑_τ sgn(τ) ∏_b ξ_b^{τ(b)}` (exponents `0, …, k - 1`). -/
theorem prop3_3_3_expansion (R : Type*) [CommRing R] (k : ℕ) :
    vandermondeΔ R k = ((-1 : R) ^ (k * (k - 1) / 2)) •
      ∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : R) • basisMonomial R (fun b => (τ b : ℕ)) :=
  prop3_3_3_expansion_proved R k

/-- **Proposition 3.3(3), sign of the reversal.** The permutation `b ↦ k + 1 - b` has sign
`(-1)^{k(k-1)/2}`. -/
theorem prop3_3_3_revSign (k : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) = (-1) ^ (k * (k - 1) / 2) :=
  prop3_3_3_revSign_proved k

/-- **Proposition 3.3(3), the Gysin self-intersection.** For one block of rank `k`, if the
pushforward of `ξ^m` along a `ℙ^{k-1}`-bundle is `0` for `m < k - 1` and `1` for `m = k - 1`
(and arbitrary for `m ≥ k`), then the pushforward of `Δ_k²` is `(-1)^{k(k-1)/2} k!`. -/
theorem prop3_3_3_gysin (R : Type*) [CommRing R] (k : ℕ) (p : ℕ → R)
    (hlow : ∀ m < k - 1, p m = 0) (htop : p (k - 1) = 1) :
    gysinPush p (vandermondeΔ R k ^ 2) = (-1 : R) ^ (k * (k - 1) / 2) * (k.factorial : R) :=
  prop3_3_3_gysin_proved R k p hlow htop

/-- **Proposition 3.3(3), nonvanishing of the constant.** The product over blocks
`∏_j (-1)^{k_j(k_j-1)/2} k_j!` is a nonzero integer. -/
theorem prop3_3_3_nonzero (t : ℕ) (k : Fin t → ℕ) :
    ∏ j, ((-1 : ℤ) ^ (k j * (k j - 1) / 2) * ((k j).factorial : ℤ)) ≠ 0 :=
  prop3_3_3_nonzero_proved t k

/-- **Section 3, dimensions.** `δ = ½ ∑_j k_j(k_j - 1)` is an integer, and
`dim B + 2δ = N`, i.e. `∑_j k_j(n_j - k_j) + dim T + ∑_j k_j(k_j - 1) = ∑_j k_j(n_j - 1) + dim T`;
hence `d_{\hat X} = d_X + 2δ = N - R` whenever `R ≤ dim B`. -/
theorem section3_dimensions (t : ℕ) (k n : Fin t → ℕ) (hkn : ∀ j, k j < n j) (dT R : ℕ)
    (hR : R ≤ ∑ j, k j * (n j - k j) + dT) :
    2 ∣ ∑ j, k j * (k j - 1) ∧
    (∑ j, k j * (n j - k j) + dT) + ∑ j, k j * (k j - 1) = ∑ j, k j * (n j - 1) + dT ∧
    (∑ j, k j * (n j - k j) + dT - R) + ∑ j, k j * (k j - 1) = (∑ j, k j * (n j - 1) + dT) - R :=
  section3_dimensions_proved t k n hkn dT R hR

/-! ## Section 4: the Bertini dimension count -/

/-- **Theorem 4.1, the 1-jet map `J_{S,x,λ}` is surjective.** Sections indexed by `r ∈ S` with values
in `F` and differentials in `⊕_v Ω_v`, each `1`-jet surjective onto its active factors `A(r)`; for
nonzero `λ_r`, the values and the combined differential `∑_r λ_r d h_r` can be prescribed
arbitrarily on `A(S) = ⋃_r A(r)`. -/
theorem thm4_1_jet_surjective {F : Type*} [Field F] {S I : Type*} [Fintype S] [Fintype I]
    [DecidableEq I] (Ω : I → Type*) [∀ v, AddCommGroup (Ω v)] [∀ v, Module F (Ω v)]
    (H : S → Type*) [∀ r, AddCommGroup (H r)] [∀ r, Module F (H r)]
    (A : S → Finset I) (val : ∀ r, H r →ₗ[F] F) (d : ∀ r, H r →ₗ[F] (∀ v, Ω v))
    (hsupp : ∀ r (h : H r) v, v ∉ A r → d r h v = 0)
    (hjet : ∀ r (c : F) (ω : ∀ v, Ω v), ∃ h : H r, val r h = c ∧ ∀ v ∈ A r, d r h v = ω v)
    (lam : S → F) (hlam : ∀ r, lam r ≠ 0) (c : S → F) (ω : ∀ v, Ω v) :
    ∃ h : ∀ r, H r, (∀ r, val r (h r) = c r) ∧
      ∀ v ∈ Finset.univ.biUnion A, ∑ r, lam r • d r (h r) v = ω v :=
  thm4_1_jet_surjective_proved Ω H A val d hsupp hjet lam hlam c ω

/-- **Theorem 4.1, the dimension count.**
`D(S) + (|S| - 1) + (dim V_S - |S| - D(S)) = dim V_S - 1`. -/
theorem thm4_1_count (D s V : ℕ) (hs : 1 ≤ s) (hV : s + D ≤ V) :
    D + (s - 1) + (V - s - D) = V - 1 :=
  thm4_1_count_proved D s V hs hV

/-! ## Section 5: Kummer classes -/

/-- **Lemma 5.2, uniqueness of the root.** If `n` is a unit, `I` lies in the Jacobson radical, and
`v₁, v₂ ∈ 1 + I` have `v₁ⁿ = v₂ⁿ`, then `v₁ = v₂`. -/
theorem lemma5_2_unique {A : Type*} [CommRing A] (I : Ideal A)
    (hI : I ≤ Ideal.jacobson (⊥ : Ideal A)) (n : ℕ) (hn : IsUnit (n : A)) (v₁ v₂ : A)
    (h₁ : v₁ - 1 ∈ I) (h₂ : v₂ - 1 ∈ I) (h : v₁ ^ n = v₂ ^ n) : v₁ = v₂ :=
  lemma5_2_unique_proved I hI n hn v₁ v₂ h₁ h₂ h

/-- **Lemma 5.3, `♯` is injective on `ℓ^ν`-th roots of unity.** An element killed by `p^n` and by
`ℓ^ν` with `gcd(p, ℓ) = 1` is trivial. -/
theorem lemma5_3_mu_inj {M : Type*} [Monoid M] (p ℓ n ν : ℕ) (hpl : Nat.Coprime p ℓ) (x : M)
    (hp : x ^ (p ^ n) = 1) (hl : x ^ (ℓ ^ ν) = 1) : x = 1 :=
  lemma5_3_mu_inj_proved p ℓ n ν hpl x hp hl

/-- **Lemma 5.3, compatible `p`-power roots of an `ℓ^ν`-th root of unity.** Every `ζ` with
`ζ^{ℓ^ν} = 1` has a unique system of `p`-power roots `(y_n)` with `y_0 = ζ`, `y_{n+1}^p = y_n` and
every `y_n` an `ℓ^ν`-th root of unity. -/
theorem lemma5_3_mu_roots {M : Type*} [CommGroup M] (p ℓ ν : ℕ) (hpl : Nat.Coprime p ℓ) (ζ : M)
    (hζ : ζ ^ (ℓ ^ ν) = 1) :
    ∃ y : ℕ → M, (y 0 = ζ ∧ (∀ n, y (n + 1) ^ p = y n) ∧ ∀ n, y n ^ (ℓ ^ ν) = 1) ∧
      ∀ y' : ℕ → M, y' 0 = ζ → (∀ n, y' (n + 1) ^ p = y' n) → (∀ n, y' n ^ (ℓ ^ ν) = 1) →
        y' = y :=
  lemma5_3_mu_roots_proved p ℓ ν hpl ζ hζ

/-! ## Section 6: the final step of Theorem 6.1 and of Theorem B -/

/-- **Theorem 6.1, final step.** Let `f : V → U` (degree `i`) and `g : V₂ → U₂` (the complementary
degree `2d_X - i`) be linear, with pairings `V × V₂ → K` and `U × U₂ → K`. If for every nonzero `a`
there is a test vector `b` whose pairing with `a` is nonzero and with
`⟨f a, g b⟩ = m ⟨a, b⟩` for some `m ≠ 0`, then `f` is injective. -/
theorem thm6_1_injective {K : Type*} [Field K] {V U V₂ U₂ : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup V₂] [Module K V₂] [AddCommGroup U₂] [Module K U₂]
    (f : V →ₗ[K] U) (g : V₂ →ₗ[K] U₂) (pairV : V →ₗ[K] V₂ →ₗ[K] K)
    (pairU : U →ₗ[K] U₂ →ₗ[K] K)
    (htest : ∀ a : V, a ≠ 0 → ∃ b : V₂, ∃ m : K, m ≠ 0 ∧ pairV a b ≠ 0 ∧
      pairU (f a) (g b) = m * pairV a b) :
    Function.Injective f :=
  thm6_1_injective_proved f g pairV pairU htest

/-- **Proof of Theorem B, final step.** If `V` embeds `(Φ, N)`-equivariantly into a representation
satisfying weight-monodromy centred at `w₀ ≥ 0` (Theorem 6.1 and Deligne's theorem), and
`V^∨ ≅ V(w₀)` (Corollary 2.2), then `V` satisfies weight-monodromy centred at `w₀` (Lemma 2.1). -/
theorem theoremB_final_step {F : Type*} [Field F] [IsAlgClosed F] {q : F} (hq : q ≠ 0)
    (ww : WeilWeights F q) (hinv : ∀ (α : F) (w : ℤ), ww.IsWeight α w → ww.IsWeight α⁻¹ (-w))
    {V Wc : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [AddCommGroup Wc]
    [Module F Wc] [FiniteDimensional F Wc] (ΦV NV : Module.End F V) (ΦW NW : Module.End F Wc)
    (hNW : IsNilpotent NW) (hcomm : NW * ΦW = q • (ΦW * NW)) (f : V →ₗ[F] Wc)
    (hf : Function.Injective f) (hΦf : ∀ v, ΦW (f v) = f (ΦV v)) (hNf : ∀ v, NW (f v) = f (NV v))
    (w₀ : ℕ) (hW : HasWM ww ΦW NW w₀) (hunit : IsUnit ΦV) (e : Module.Dual F V ≃ₗ[F] V)
    (he : ∀ φ : Module.Dual F V,
      e (((hunit.unit⁻¹ : (Module.End F V)ˣ) : Module.End F V).dualMap φ) = (q ^ w₀)⁻¹ • ΦV (e φ)) :
    HasWM ww ΦV NV w₀ :=
  theoremB_final_step_proved hq ww hinv ΦV NV ΦW NW hNW hcomm f hf hΦf hNf w₀ hW hunit e he

/-! ## Section 7: flag varieties, Gushel–Mukai varieties, Corollary C -/

/-- **Proposition 7.1, dimension count.** For `r ≥ 1`,
`∑_{j=1}^r d_j(n - d_j) - ∑_{j=1}^{r-1} d_j(n - d_{j+1}) = ∑_{j=1}^{r-1} d_j(d_{j+1} - d_j) + d_r(n - d_r)`. -/
theorem prop7_1_dimension (n : ℤ) (d : ℕ → ℤ) (r : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.Icc 1 r, d j * (n - d j) - ∑ j ∈ Finset.Ico 1 r, d j * (n - d (j + 1)) =
      ∑ j ∈ Finset.Ico 1 r, d j * (d (j + 1) - d j) + d r * (n - d r) :=
  prop7_1_dimension_proved n d r hr

/-- **Section 7.1, type `D_m` with both spinor nodes omitted.** For
`L = ∑_j c_j ω_{d_j} + a ω_{m-1} + b ω_m` with `c_j, a ≥ 0` and `b ≥ a`,
`2L = ∑_j (2c_j) ω_{d_j} + (2a)(ω_{m-1} + ω_m) + (b - a)(2 ω_m)` with nonnegative exponents. -/
theorem section7_1_typeD {Λ ι : Type*} [AddCommGroup Λ] (J : Finset ι) (ω : ι → Λ)
    (ωm1 ωm : Λ) (c : ι → ℤ) (a b : ℤ) (hc : ∀ j ∈ J, 0 ≤ c j) (ha : 0 ≤ a) (hab : a ≤ b) :
    (2 : ℤ) • (∑ j ∈ J, c j • ω j + a • ωm1 + b • ωm) =
      ∑ j ∈ J, (2 * c j) • ω j + (2 * a) • (ωm1 + ωm) + (b - a) • ((2 : ℤ) • ωm) ∧
    (∀ j ∈ J, 0 ≤ 2 * c j) ∧ 0 ≤ 2 * a ∧ 0 ≤ b - a :=
  section7_1_typeD_proved J ω ωm1 ωm c a b hc ha hab

/-- **Theorem A, remark after the statement.** If `(a_r, b_r) = d_r (a, b)` with `d_r ≥ 1` for all
`r`, then either `a_r ≥ b_r` for all `r` or `a_r ≤ b_r` for all `r`. -/
theorem theoremA_constant_ratio {ι : Type*} (a b : ℤ) (d : ι → ℤ) (hd : ∀ r, 1 ≤ d r) :
    (∀ r, d r * a ≥ d r * b) ∨ (∀ r, d r * a ≤ d r * b) :=
  theoremA_constant_ratio_proved a b d hd

/-- **Proposition 7.2, the Plücker coordinates are anti-invariant under the swap.** With
`p_{ij}(x, y) = x_i y_j - x_j y_i` on `ℙ^4 × ℙ^4`, swapping `x` and `y` sends `p_{ij}` to `-p_{ij}`,
so the anti-symmetric linearization fixes `p_{ij}`. -/
theorem prop7_2_plucker (R : Type*) [CommRing R] (i j : Fin 5) :
    -(rename (fun z : Fin 2 × Fin 5 => (Equiv.swap (0 : Fin 2) 1 z.1, z.2))
        ((X (0, i) * X (1, j) - X (0, j) * X (1, i) : MvPolynomial (Fin 2 × Fin 5) R))) =
      X (0, i) * X (1, j) - X (0, j) * X (1, i) :=
  prop7_2_plucker_proved R i j

/-- **Proposition 7.2, the constant for `k = 2`.** `(π)_*(Δ_2²) = -2`. -/
theorem prop7_2_gysin (R : Type*) [CommRing R] (p : ℕ → R) (h0 : p 0 = 0) (h1 : p 1 = 1) :
    gysinPush p (vandermondeΔ R 2 ^ 2) = -2 :=
  prop7_2_gysin_proved R p h0 h1

/-- **Corollary C(2), the expected codimension.** The rank of `Sym^m(E^*)` for `E` of rank `d ≥ 1`,
counted as the number of degree-`m` monomials in `d` variables, is `binom(m + d - 1, d - 1)`. -/
theorem corC_rank (d m : ℕ) (hd : 1 ≤ d) :
    Fintype.card (Sym (Fin d) m) = Nat.choose (m + d - 1) (d - 1) :=
  corC_rank_proved d m hd

/-- **Corollary C(3) and Proposition 7.2, dimension counts.** A Debarre–Voisin fourfold has
codimension `binom(6, 3) = 20` in `Gr(6, 10)` (of dimension `6 · 4 = 24`), hence dimension `4`; and
`W'` has dimension `4 + 4 + 1 = 9`. -/
theorem corC_numbers : Nat.choose 6 3 = 20 ∧ 6 * (10 - 6) - Nat.choose 6 3 = 4 ∧ 4 + 4 + 1 = 9 :=
  corC_numbers_proved

/-! ## Deepening rows -/

/-- **Weil `q`-numbers are a weight notion (Section 1, used in Lemma 2.1).** For `q > 1`, the Weil
`q`-numbers in a field of characteristic `0` satisfy the two properties of `WeilWeights`: a number
has at most one weight, and `q⁻¹ α` has weight `w - 2` when `α` has weight `w`. So Lemma 2.1 and the
rows built on it apply to Weil `q`-numbers. -/
theorem weil_numbers_weights {F : Type*} [Field F] [CharZero F] (q : ℕ) (hq : 1 < q) :
    ∃ ww : WeilWeights F (q : F), ∀ (α : F) (w : ℤ), ww.IsWeight α w ↔ IsWeilNumber q α w :=
  weil_numbers_weights_proved q hq

/-- **Weil `q`-numbers under inversion (used with Corollary 2.2 and Theorem B).** If `α` is a Weil
`q`-number of weight `w`, then `α⁻¹` is a Weil `q`-number of weight `-w`. -/
theorem weil_numbers_inverse {F : Type*} [Field F] [CharZero F] (q : ℕ) (hq : 1 < q) (α : F) (w : ℤ)
    (h : IsWeilNumber q α w) : IsWeilNumber q α⁻¹ (-w) :=
  weil_numbers_inverse_proved q hq α w h

/-- **Section 3.2, `e_χ` is a projection.** The sign projection satisfies
`(∑_σ sgn σ σ)² = k! · ∑_σ sgn σ σ`, so `e_χ = (1/k!) ∑_σ sgn σ σ` is idempotent. -/
theorem sec3_2_signSum_idem (R : Type*) [CommRing R] (k : ℕ) (f : MvPolynomial (Fin k) R) :
    signSum (signSum f) = (k.factorial : R) • signSum f :=
  sec3_2_signSum_idem_proved R k f

/-- **Proposition 3.3(1), the `χ`-part is spanned by `Δ_k`.** The sign projection of any combination
of the basis monomials with exponents `0, …, k - 1` is a multiple of `Δ_k`. -/
theorem prop3_3_1_span (R : Type*) [CommRing R] (k : ℕ) (f : MvPolynomial (Fin k) R)
    (hf : f ∈ Submodule.span R
      (Set.range fun a : Fin k → Fin k => basisMonomial R (fun b => (a b : ℕ)))) :
    ∃ c : R, signSum f = c • vandermondeΔ R k :=
  prop3_3_1_span_proved R k f hf

/-- **Corollary 4.2, Zariski density of grids.** A nonzero polynomial over a field does not vanish
on all of a product of infinite sets; so a product grid meets every nonempty Zariski-open set
`{g ≠ 0}`. -/
theorem cor4_2_grid {K : Type*} [Field K] {n : ℕ} (S : Fin n → Set K) (hS : ∀ i, (S i).Infinite)
    (g : MvPolynomial (Fin n) K) (hg : g ≠ 0) :
    ∃ x : Fin n → K, (∀ i, x i ∈ S i) ∧ MvPolynomial.eval x g ≠ 0 :=
  cor4_2_grid_proved S hS g hg

/-- **Proof of Theorem B, last sentence (descent and untwisting).** For compatible Frobenius lifts
over a finite extension of residue cardinality `q^m` (`m > 0`), suppose the extension's operator is
`Φ^m` on the identified space, with `N` unchanged. Twisting by `(-δ)` multiplies that operator by
`(q^m)^δ`. If the result has weight-monodromy centred at `i + 2δ` for Weil `q^m`-numbers, then `Φ`
has weight-monodromy centred at `i` for Weil `q`-numbers. (The Galois argument giving compatible
operators is outside Lean; it is the hypothesis `hext`.) -/
theorem theoremB_descent {F : Type*} [Field F] [CharZero F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q m i δ : ℕ) (hq : 1 < q) (hm : 0 < m) (Φ N : Module.End F V)
    (hcomm : N * Φ = (q : F) • (Φ * N))
    (ww : WeilWeights F (q : F)) (wwm : WeilWeights F ((q : F) ^ m))
    (hw : ∀ α w, ww.IsWeight α w ↔ IsWeilNumber q α w)
    (hwm : ∀ α w, wwm.IsWeight α w ↔ IsWeilNumber (q ^ m) α w)
    (hext : HasWM wwm (((q : F) ^ m) ^ δ • (Φ ^ m)) N ((i : ℤ) + 2 * δ)) :
    AllMonodromyPure ww Φ N i :=
  theoremB_descent_proved q m i δ hq hm Φ N hcomm ww wwm hw hwm hext

end WMFlags
