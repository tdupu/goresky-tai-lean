import Rohlfs
import GammaArithmetic
import BlackBox.BorelSerreH1

/-!
# Finiteness of `H¹(θ_j, Γ_j)`, modulo black box B1

Rohlfs' lemma (`Rohlfs.lean`) indexes the fixed locus of `σ` on the chart of `g` by the nonabelian
cohomology `H¹(θ, Δ)` of an involution `θ` of `Δ`: cocycles `γ θ(γ) = 1` modulo
`γ ∼ θ(δ) γ δ⁻¹`. This file identifies that set with Tau Ceti's `NonabelianH1 ℤˣ A` for the
`ℤˣ`-group `A ≅ Δ` on which `-1` acts by `θ` (`h1EquivNonabelianH1`), and deduces from box B1
(Borel–Serre 1964, Prop. 3.8(ii), `TauCeti.AdelicPoints.finite_nonabelianH1_of_isArithmetic`)
that `H¹(θ_g, Γ_g)` is finite for every compact open level `K` over `R = 𝓞 ℚ`
(`finite_h1_gammaG`).

## The bijection

A cocycle `f : ℤˣ → A` is determined by `a = f(-1)`, subject to `a · ((-1) • a) = f 1 = 1`, which
is Rohlfs' cocycle condition. Tau Ceti's relation `f' u = b⁻¹ f(u) (u • b)` at `u = -1` reads
`a' = b⁻¹ a θ(b)`, Rohlfs' `γ' = θ(δ) γ δ⁻¹` with `δ = θ(b)⁻¹`.

## Main declarations

* `RealLocus.H1Finite.cocyclesEquiv`, `RealLocus.H1Finite.h1EquivNonabelianH1`: for
  `φ : Δ ≃* A` with `φ (θ δ) = (-1) • φ δ`, the bijection `H¹(θ, Δ) ≃ NonabelianH1 ℤˣ A`.
* `RealLocus.H1Finite.ratSubgroupEquiv`: `Γ ≃* Γ.comap (G(ℚ) ≃ Hom(𝒪(G), ℚ))`.
* `RealLocus.H1Finite.h1EquivNonabelianH1Stable`: for `Γ ≤ G(ℚ)` and Rohlfs data with
  `θ(γ) = q⁻¹ (e γ e⁻¹) q`, the bijection with `NonabelianH1 ℤˣ` of the transported subgroup
  under `GammaArithmetic.stableAction`.
* `RealLocus.H1Finite.finite_h1_of_isArithmetic`: finiteness for arithmetic `Γ` (box B1).
* `RealLocus.H1Finite.finite_h1_gammaG`: finiteness for `Γ_g = G(ℚ)₊ ∩ g K g⁻¹`, `K` compact open.
  `Γ_g` is written out; it is definitionally `MainTheorem.gammaG D a (𝓞 ℚ) K g` (with
  `ha = ha0 a`), so `T.rohlfs hKe` applies with `hθ := fun _ => rfl`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel; they
have not been reviewed by a human.
-/

open NumberField TauCeti.AdelicPoints

noncomputable section

namespace RealLocus.H1Finite

open RealLocus.Rohlfs TauCeti.NonabelianH1

/-! ### `ℤˣ` is discrete (Mathlib instance), so every map out of `ℤˣ` is continuous -/

example : DiscreteTopology ℤˣ := inferInstance

/-! ### Rohlfs' `H¹` as `NonabelianH1 ℤˣ` -/

section Generic

variable {Δ X A : Type*} [Group Δ] [MulAction Δ X] (S : RohlfsData Δ X)
  [Group A] [TopologicalSpace A] [MulDistribMulAction ℤˣ A] (φ : Δ ≃* A) (hφ : ∀ δ, φ (S.θ δ) = (-1 : ℤˣ) • φ δ)

theorem neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide

omit [TopologicalSpace A] in
include hφ in
theorem symm_neg_one_smul (x : A) : φ.symm ((-1 : ℤˣ) • x) = S.θ (φ.symm x) := by
  apply φ.injective
  rw [hφ, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- The cocycle `u ↦ (1 if u = 1, x if u = -1)` of `ℤˣ` with values in `A`, for
`x · ((-1) • x) = 1`. -/
def unitsCocycle (x : A) (hx : x * (-1 : ℤˣ) • x = 1) : Cocycle ℤˣ A where
  toFun u := if u = 1 then 1 else x
  continuous_toFun := continuous_of_discreteTopology
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
        simp [hx]

@[simp]
theorem unitsCocycle_neg_one (x : A) (hx : x * (-1 : ℤˣ) • x = 1) :
    unitsCocycle x hx (-1) = x := by
  show (if (-1 : ℤˣ) = 1 then (1 : A) else x) = x
  simp

include hφ in
/-- Rohlfs' cocycles `γ θ(γ) = 1` are Tau Ceti's cocycles `ℤˣ → A`, via `γ ↦ (u ↦ φ γ^{[u=-1]})`. -/
def cocyclesEquiv : S.Cocycles ≃ Cocycle ℤˣ A where
  toFun γ := unitsCocycle (φ γ.1) (by
    rw [← hφ, ← map_mul, γ.2, _root_.map_one])
  invFun f := ⟨φ.symm (f (-1)), by
    show φ.symm (f (-1)) * S.θ (φ.symm (f (-1))) = 1
    rw [← symm_neg_one_smul S φ hφ, ← map_mul, ← f.apply_mul]
    simp⟩
  left_inv γ := Subtype.ext (by simp)
  right_inv f := by
    ext u
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [unitsCocycle]
    · simp

@[simp]
theorem cocyclesEquiv_apply_neg_one (γ : S.Cocycles) :
    cocyclesEquiv S φ hφ γ (-1) = φ γ.1 := by
  show (if (-1 : ℤˣ) = 1 then (1 : A) else φ γ.1) = φ γ.1
  simp

include hφ in
theorem cohomologous_iff (γ γ' : S.Cocycles) :
    S.Cohomologous γ.1 γ'.1 ↔ cocyclesEquiv S φ hφ γ ≈ cocyclesEquiv S φ hφ γ' := by
  rw [Cocycle.equiv_iff]
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨(φ (S.θ δ))⁻¹, fun u => ?_⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [cocyclesEquiv, unitsCocycle]
    · rw [cocyclesEquiv_apply_neg_one, cocyclesEquiv_apply_neg_one, hδ, smul_inv', ← hφ,
        S.θ_θ, inv_inv, map_mul, map_mul, map_inv]
  · rintro ⟨b, hb⟩
    have h := hb (-1)
    rw [cocyclesEquiv_apply_neg_one, cocyclesEquiv_apply_neg_one] at h
    refine ⟨(S.θ (φ.symm b))⁻¹, φ.injective ?_⟩
    rw [h]
    simp only [map_mul, map_inv, inv_inv, S.θ_θ, MulEquiv.apply_symm_apply, hφ]

/-- **Rohlfs' `H¹(θ, Δ)` is Tau Ceti's `NonabelianH1 ℤˣ A`**, for `φ : Δ ≃* A` intertwining `θ`
with the action of `-1`. -/
def h1EquivNonabelianH1 : S.H1 ≃ TauCeti.NonabelianH1 ℤˣ A :=
  Quotient.congr (cocyclesEquiv S φ hφ) (cohomologous_iff S φ hφ)

include hφ in
theorem finite_h1_of_finite [Finite (TauCeti.NonabelianH1 ℤˣ A)] : Finite S.H1 :=
  Finite.of_equiv _ (h1EquivNonabelianH1 S φ hφ).symm

end Generic

/-! ### The groups `Γ ≤ G(ℚ)` -/

open RealLocus.ShimuraComplex RealLocus.Concrete RealLocus.GSpinScheme RealLocus.GammaArithmetic

variable {D : Datum} {a : ℚ}

/-- `Γ ≃* Γ.comap (Hom(𝒪(G), ℚ) ≃* G(ℚ))`. -/
def ratSubgroupEquiv (Γ : Subgroup (G D a)) :
    Γ ≃* Γ.comap (gspinHopfRationalPointsMulEquiv D a).toMonoidHom where
  toFun γ := ⟨(gspinHopfRationalPointsMulEquiv D a).symm γ, by
    simp [Subgroup.mem_comap]⟩
  invFun x := ⟨gspinHopfRationalPointsMulEquiv D a x, x.2⟩
  left_inv γ := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' γ δ := Subtype.ext
    (map_mul (gspinHopfRationalPointsMulEquiv D a).symm (γ : G D a) (δ : G D a))

@[simp]
theorem coe_ratSubgroupEquiv (Γ : Subgroup (G D a)) (γ : Γ) :
    (ratSubgroupEquiv Γ γ : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) =
      (gspinHopfRationalPointsMulEquiv D a).symm (γ : G D a) :=
  rfl

variable {X : Type*} {Γ : Subgroup (G D a)} [MulAction Γ X] (S : RohlfsData Γ X)
  (ha : a ≠ 0) {q : G D a} (hq : conjEG D ha q * q = 1)
  (hθ : ∀ γ : Γ, (S.θ γ : G D a) = q⁻¹ * conjEG D ha γ * q)

include hθ in
theorem stable_of_theta : ∀ γ ∈ Γ, q⁻¹ * conjEG D ha γ * q ∈ Γ := fun γ hγ => by
  rw [← hθ ⟨γ, hγ⟩]
  exact (S.θ ⟨γ, hγ⟩).2

include hθ in
theorem ratSubgroupEquiv_theta (δ : Γ) :
    letI := stableAction ha hq (stable_of_theta S ha hθ)
    ratSubgroupEquiv Γ (S.θ δ) = (-1 : ℤˣ) • ratSubgroupEquiv Γ δ := by
  apply Subtype.ext
  apply (gspinHopfRationalPointsMulEquiv D a).injective
  rw [ratEquiv_neg_one_smul ha hq (stable_of_theta S ha hθ), coe_ratSubgroupEquiv,
    coe_ratSubgroupEquiv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hθ]

/-- **The bridge.** For Rohlfs data on `Γ ≤ G(ℚ)` with `θ(γ) = q⁻¹ (e γ e⁻¹) q`, `H¹(θ, Γ)` is
Tau Ceti's `NonabelianH1 ℤˣ` of `Γ` (on rational points of the Hopf algebra), for the
`ℤˣ`-action `GammaArithmetic.stableAction` through the Hopf automorphism
`θ = Inn(q⁻¹) ∘ Ad(e)`. -/
def h1EquivNonabelianH1Stable :
    letI := stableAction ha hq (stable_of_theta S ha hθ)
    S.H1 ≃ TauCeti.NonabelianH1 ℤˣ (Γ.comap (gspinHopfRationalPointsMulEquiv D a).toMonoidHom) :=
  letI := stableAction ha hq (stable_of_theta S ha hθ)
  h1EquivNonabelianH1 S (ratSubgroupEquiv Γ) (ratSubgroupEquiv_theta S ha hq hθ)

include ha hq hθ in
/-- **`H¹(θ, Γ)` is finite for arithmetic `Γ`**, modulo box B1 (Borel–Serre 1964,
Prop. 3.8(ii)). -/
theorem finite_h1_of_isArithmetic
    (hΓ : IsArithmetic (Γ.comap (gspinHopfRationalPointsMulEquiv D a).toMonoidHom)) :
    Finite S.H1 := by
  let _ := stableAction ha hq (stable_of_theta S ha hθ)
  have : Finite (TauCeti.NonabelianH1 ℤˣ
      (Γ.comap (gspinHopfRationalPointsMulEquiv D a).toMonoidHom)) :=
    finite_nonabelianH1_of_isArithmetic (rhoTheta ha hq) hΓ (fun _ _ => rfl)
  exact Finite.of_equiv _ (h1EquivNonabelianH1Stable S ha hq hθ).symm

/-- **`H¹(θ_g, Γ_g)` is finite** for `Γ_g = G(ℚ)₊ ∩ g K g⁻¹` and a compact open level `K` over
`𝓞 ℚ`, modulo box B1. Here `Γ_g` is `MainTheorem.gammaG D a (𝓞 ℚ) K g` (definitionally, with
`ha = ha0 a`) and `ShimuraComplex.Gamma` for `g = g_j`; for a twist datum `T`, `S = T.rohlfs hKe`
satisfies `hθ` by `fun _ => rfl`. -/
theorem finite_h1_gammaG (ha : 0 < a) (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ))))
    (g : GAf D a (𝓞 ℚ)) {X : Type*}
    [MulAction (GPlusQ D a ha.ne' ⊓
      K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp (diagQ D a (𝓞 ℚ))) : Subgroup (G D a)) X]
    (S : RohlfsData (GPlusQ D a ha.ne' ⊓
      K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp (diagQ D a (𝓞 ℚ))) : Subgroup (G D a)) X)
    {q : G D a} (hq : conjEG D ha.ne' q * q = 1)
    (hθ : ∀ γ, (S.θ γ : G D a) = q⁻¹ * conjEG D ha.ne' γ * q) :
    Finite S.H1 :=
  finite_h1_of_isArithmetic S ha.ne' hq hθ (isArithmetic_gammaPts D ha K hKc hKo g)

end RealLocus.H1Finite
