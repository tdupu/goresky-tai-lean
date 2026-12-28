import RealAnalytic
import ShManifold

/-!
# Theorem 1.1(2): `Γ \ ℋ_M → Sh_K(ℂ)` is a real-analytic embedding

`latex/real-locus/gt-short.tex`, Theorem 1.1(2) (`item:m-component`): for `Γ = Spin_M(ℚ) ∩ K`,
`Γ \ ℍ_M → Sh_K(ℂ)^σ`, `[w] ↦ [x_w, 1]`, is a real-analytic diffeomorphism onto a connected
component. This file closes the quotient-level half of divergence D6 (REVIEW-2026-12-21.md).

## Structures (all from Mathlib or this project, nothing assumed)

* `ℋ_M`: the real-analytic manifold of RealAnalyticSheet.lean.
* `Γ \ ℋ_M`: Mathlib's quotient manifold (`MulAction.instChartedSpaceQuotient`, and the
  `IsManifold` instance of `Mathlib.Geometry.Manifold.Instances.Quotient`), which needs the
  action to be free, properly discontinuous and by analytic maps. These are proved here for
  every level with `[IsNeatOpenLevel D a R K]` (ShManifold.lean: `K` open, neat, arithmetic
  groups properly discontinuous on `𝒟`; e.g. every Pink-neat compact open `K` over `𝓞 ℚ`,
  `isNeatOpenLevel_of_isPinkNeat`):
  `properlyDiscontinuousSMul_gammaSpin`, `isCancelSMul_gammaSpin`, `contMDiffConstSMul_gammaSpin`.
  The quotient map `ℋ_M → Γ \ ℋ_M` is a real-analytic local diffeomorphism
  (ShManifold's `isLocalDiffeomorph_quotientMk`).
* `Sh_K(ℂ)`: the complex-analytic manifold of ShManifold.lean (`instIsManifoldSh`), with its
  underlying real-analytic structure (`instIsManifoldShReal`, same charts).

## Main results

* `spinComponentMap_realAnalytic`: for `[IsNeatOpenLevel D a R K]` and compact `K`, the map
  `Φ : Γ \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, is real-analytic (`ContMDiff … ω`), an immersion
  at every point (`IsDiffImmersionAt`, differential with continuous left inverse), a
  topological embedding, and its image is contained in `Fix(σ)` and is the connected component
  in `Fix(σ)` of each of its points.
* `gt_short_thm_main_part2_realAnalytic`: the same for every Pink-neat compact open `K` over
  `𝓞 ℚ` with `e K e⁻¹ ⊆ K` (the levels of gt-short), with no further hypothesis.

## Remaining gap

"Real-analytic diffeomorphism onto its image" is formalized as: analytic + immersion +
topological embedding (an analytic embedding). Mathlib has no notion of the analytic manifold
structure on the image of an embedding (embedded submanifolds), so "the inverse
`image → Γ \ ℋ_M` is analytic" is not stated at the quotient level; at the cover level it is
(`RealAnalytic.planeOfHyperboloid_realAnalyticEmbedding`: an analytic retraction on `𝒟⁺`).
Mathlib's chart-form `IsImmersion`/`IsSmoothEmbedding` is not used; `IsDiffImmersionAt` is the
finite-dimensional notion (injective differential), and Mathlib does not yet prove the
equivalence.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open scoped ContDiff Manifold
open Topology Set
open TauCeti.AdelicPoints IsDedekindDomain NumberField

set_option linter.unusedSectionVars false

noncomputable section

namespace RealLocus.RealAnalyticQuotient

open RealLocus.ShimuraComplex RealLocus.Concrete RealLocus.MainTheorem RealLocus.ShManifold
  OrientedPositivePlanes

variable (D : Datum) (a : ℚ) [Fact (0 < a)]
  (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (K : Subgroup (GAf D a R))

/-! ### `Γ = Spin_M(ℚ) ∩ K` acting on `ℋ_M` -/

theorem gammaSpin_mem_levelGroup (γ : GammaSpin D a R K) :
    (γ : G D a) ∈ levelGroup D a R K 1 :=
  (Subgroup.mem_inf.mp γ.2).2

/-- `x_{γ w} = γ x_w` for `γ ∈ Γ`. -/
theorem planeOfHyperboloid_gammaSpin_smul (γ : GammaSpin D a R K) (w : UpperHyperboloid D) :
    planeOfHyperboloid D a (ha0 a) (γ • w) = (γ : G D a) • planeOfHyperboloid D a (ha0 a) w :=
  planeOfHyperboloid_rhoSheet_smul (gammaSpinToGPlusE D a R K γ) w

instance continuousConstSMul_gammaSpin :
    ContinuousConstSMul (GammaSpin D a R K) (UpperHyperboloid D) :=
  ⟨fun γ => continuous_const_smul (rhoSheet D a (gammaSpinToGPlusE D a R K γ))⟩

/-- **`Γ` acts on `ℋ_M` by real-analytic maps.** -/
instance contMDiffConstSMul_gammaSpin :
    ContMDiffConstSMul 𝓘(ℝ, SheetModel D) ω (GammaSpin D a R K) (UpperHyperboloid D) :=
  ⟨fun γ => contMDiff_sheet_smul D (rhoSheet D a (gammaSpinToGPlusE D a R K γ))⟩

section Neat

variable [IsNeatOpenLevel D a R K]

/-- **`Γ` acts properly discontinuously on `ℋ_M`.** -/
instance properlyDiscontinuousSMul_gammaSpin :
    ProperlyDiscontinuousSMul (GammaSpin D a R K) (UpperHyperboloid D) := by
  refine ⟨fun {C L} hC hL => ?_⟩
  have hcont := (contMDiff_planeOfHyperboloid D a).continuous
  have hfin := IsNeatOpenLevel.properlyDiscontinuous (D := D) (a := a) (R := R) (K := K) 1 _ _
    (hC.image hcont) (hL.image hcont)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨_, ⟨w, hw, rfl⟩, hwL⟩
  refine ⟨gammaSpin_mem_levelGroup D a R K γ, (γ : G D a) • planeOfHyperboloid D a (ha0 a) w,
    ⟨planeOfHyperboloid D a (ha0 a) w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
  rw [← planeOfHyperboloid_gammaSpin_smul]
  exact ⟨_, hwL, rfl⟩

theorem gammaSpin_eq_one_of_smul_eq {γ : GammaSpin D a R K} {w : UpperHyperboloid D}
    (h : γ • w = w) : γ = 1 := by
  apply Subtype.ext
  refine levelGroup_eq_one_of_smul_eq D a R K (IsNeatOpenLevel.neat (D := D) (a := a))
    (IsNeatOpenLevel.properlyDiscontinuous (D := D) (a := a) (R := R) (K := K)) 1
    (gammaSpin_mem_levelGroup D a R K γ) (x := planeOfHyperboloid D a (ha0 a) w) ?_
  rw [← planeOfHyperboloid_gammaSpin_smul, h]

/-- **`Γ` acts freely on `ℋ_M`.** -/
instance isCancelSMul_gammaSpin : IsCancelSMul (GammaSpin D a R K) (UpperHyperboloid D) where
  left_cancel' γ x y h := by
    have := congrArg (γ⁻¹ • ·) h
    simpa only [inv_smul_smul] using this
  right_cancel' γ δ x h := by
    have h1 : (δ⁻¹ * γ) • x = x := by rw [mul_smul, h, inv_smul_smul]
    have h2 := gammaSpin_eq_one_of_smul_eq D a R K h1
    rw [inv_mul_eq_one] at h2
    exact h2.symm

/-- `Γ \ ℋ_M` is a real-analytic manifold (Mathlib's quotient manifold structure). -/
example : IsManifold 𝓘(ℝ, SheetModel D) ω
    (MulAction.orbitRel.Quotient (GammaSpin D a R K) (UpperHyperboloid D)) :=
  inferInstance

/-- **The quotient map `ℋ_M → Γ \ ℋ_M` is a real-analytic local diffeomorphism.** -/
theorem isLocalDiffeomorph_quotientMk_gammaSpin :
    IsLocalDiffeomorph 𝓘(ℝ, SheetModel D) 𝓘(ℝ, SheetModel D) ω
      (Quotient.mk (MulAction.orbitRel (GammaSpin D a R K) (UpperHyperboloid D))) :=
  isLocalDiffeomorph_quotientMk

/-- **`Sh_K(ℂ)` is a real-analytic manifold** (the underlying real structure of its complex
structure). -/
instance instIsManifoldShReal : IsManifold 𝓘(ℝ, TubeSpace D) ω (Sh D a R (ha0 a) K) :=
  isManifold_real_of_complex

/-- `x ↦ [x, g]`, `𝒟⁺ → Sh_K(ℂ)`, is a real-analytic local diffeomorphism. -/
theorem isLocalDiffeomorph_shMk_real (g : GAf D a R) :
    IsLocalDiffeomorph 𝓘(ℝ, TubeSpace D) 𝓘(ℝ, TubeSpace D) ω
      (fun y : domainPlusOpens D a => Sh.mk D a R (ha0 a) K (y : RealDomain D a) g) :=
  fun y => isLocalDiffeomorphAt_real_of_complex (isLocalDiffeomorph_shMk D a R K g y)

end Neat

/-! ### `w ↦ x_w` into `𝒟⁺` -/

/-- `w ↦ x_w` as a map to the open set `𝒟⁺`. -/
def planePlus (w : UpperHyperboloid D) : domainPlusOpens D a :=
  ⟨planeOfHyperboloid D a (ha0 a) w, planeOfHyperboloid_mem_domainPlus D a (ha0 a) w⟩

theorem contMDiff_planePlus :
    ContMDiff 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) ω (planePlus D a) :=
  (contMDiff_subtypeVal_comp_iff (domainPlusOpens D a) _).mp (contMDiff_planeOfHyperboloid D a)

theorem isDiffImmersionAt_planePlus (w : UpperHyperboloid D) :
    IsDiffImmersionAt 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) (planePlus D a) w := by
  refine isDiffImmersionAt_of_leftInverse (r := fun y : domainPlusOpens D a =>
    domainRetract D a (y : RealDomain D a)) (contMDiff_planePlus D a w) ?_
    (fun w => domainRetract_planeOfHyperboloid D a w)
  exact (contMDiffAt_domainRetract D a (planePlus D a w).2).comp _
    contMDiff_subtypeVal.contMDiffAt

/-! ### Theorem 1.1(2), real-analytic form -/

variable {D a R K}

/-- **Theorem 1.1(2) of `gt-short`, real-analytic form.** Let `K` be compact with
`[IsNeatOpenLevel D a R K]` (open, neat, arithmetic groups properly discontinuous on `𝒟`) and
`e K e⁻¹ ⊆ K`, and `Γ = Spin_M(ℚ) ∩ K` acting on `ℋ_M` through `Ad`. With Mathlib's quotient
manifold structure on `Γ \ ℋ_M` and the real-analytic structure of `Sh_K(ℂ)`, the map
`Φ : Γ \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, is real-analytic, an immersion at every point, and a
topological embedding; its image lies in `Fix(σ)` and is the connected component in `Fix(σ)`
of each of its points. -/
theorem spinComponentMap_realAnalytic [IsNeatOpenLevel D a R K]
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K)
    (hR : ∀ r : R, ∃ n : ℤ, algebraMap R ℚ r = n) (hKc : IsCompact (K : Set (GAf D a R))) :
    ContMDiff 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) ω (spinComponentMap D a R K hKe hR hKc) ∧
    (∀ q, IsDiffImmersionAt 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D)
      (spinComponentMap D a R K hKe hR hKc) q) ∧
    IsEmbedding (spinComponentMap D a R K hKe hR hKc) ∧
    Set.range (spinComponentMap D a R K hKe hR hKc) ⊆ fixSh D a R K hKe ∧
    ∀ z : fixSh D a R K hKe, (z : Sh D a R (ha0 a) K) ∈
        Set.range (spinComponentMap D a R K hKe hR hKc) →
      ((↑) ⁻¹' Set.range (spinComponentMap D a R K hKe hR hKc) : Set (fixSh D a R K hKe)) =
        connectedComponent z := by
  set Φ := spinComponentMap D a R K hKe hR hKc
  set π := Quotient.mk (MulAction.orbitRel (GammaSpin D a R K) (UpperHyperboloid D))
  set S := fun y : domainPlusOpens D a => Sh.mk D a R (ha0 a) K (y : RealDomain D a) 1
  have hfac : Φ ∘ π = S ∘ planePlus D a := rfl
  have hSf : ContMDiff 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) ω (S ∘ planePlus D a) :=
    (isLocalDiffeomorph_shMk_real D a R K 1).contMDiff.comp (contMDiff_planePlus D a)
  have hπ := isLocalDiffeomorph_quotientMk_gammaSpin D a R K
  obtain ⟨h1, h2, h3⟩ := main_component_spin hKe hR (IsNeatOpenLevel.neat (D := D) (a := a))
    (IsNeatOpenLevel.properlyDiscontinuous (D := D) (a := a) (R := R) (K := K))
    (IsNeatOpenLevel.isOpen (D := D) (a := a) (R := R) (K := K)) hKc
  refine ⟨fun q => ?_, fun q => ?_, h1, h2, h3⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    have hw := hπ w
    have hev : Φ =ᶠ[𝓝 (π w)] (S ∘ planePlus D a) ∘ hw.localInverse := by
      filter_upwards [hw.localInverse.open_source.mem_nhds hw.localInverse_mem_source]
        with q' hq'
      exact (congrArg Φ (hw.localInverse_right_inv hq')).symm
    exact ((hSf _).comp _ hw.contMDiffAt_localInverse).congr_of_eventuallyEq hev
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    refine (IsDiffImmersionAt.comp_isLocalDiffeomorphAt_left_iff (f := Φ) rfl (hπ w)
      (by simp)).mpr ?_
    rw [hfac]
    exact (isDiffImmersionAt_planePlus D a w).comp_isLocalDiffeomorphAt_right
      (isLocalDiffeomorph_shMk_real D a R K 1 _) (by simp)

/-- **Theorem 1.1(2) of `gt-short`, real-analytic form, for the levels of gt-short**: every
Pink-neat compact open `K ≤ G(𝔸_f)` over `𝓞 ℚ` with `e K e⁻¹ ⊆ K`. No further hypothesis. -/
theorem gt_short_thm_main_part2_realAnalytic (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    (hK : LevelN.IsPinkNeat K) (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K) :
    haveI := isNeatOpenLevel_of_isPinkNeat D a K hKo hKc hK
    ContMDiff 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) ω
      (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) ∧
    (∀ q, IsDiffImmersionAt 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D)
      (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) q) ∧
    IsEmbedding (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) ∧
    Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) ⊆
      fixSh D a (𝓞 ℚ) K hKe ∧
    ∀ z : fixSh D a (𝓞 ℚ) K hKe, (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈
        Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) →
      ((↑) ⁻¹' Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) :
          Set (fixSh D a (𝓞 ℚ) K hKe)) = connectedComponent z :=
  haveI := isNeatOpenLevel_of_isPinkNeat D a K hKo hKc hK
  spinComponentMap_realAnalytic hKe ringOfIntegers_hR hKc

end RealLocus.RealAnalyticQuotient

end

#print axioms RealLocus.RealAnalyticQuotient.properlyDiscontinuousSMul_gammaSpin
#print axioms RealLocus.RealAnalyticQuotient.isCancelSMul_gammaSpin
#print axioms RealLocus.RealAnalyticQuotient.contMDiffConstSMul_gammaSpin
#print axioms RealLocus.RealAnalyticQuotient.isLocalDiffeomorph_quotientMk_gammaSpin
#print axioms RealLocus.RealAnalyticQuotient.instIsManifoldShReal
#print axioms RealLocus.RealAnalyticQuotient.isLocalDiffeomorph_shMk_real
#print axioms RealLocus.RealAnalyticQuotient.spinComponentMap_realAnalytic
#print axioms RealLocus.RealAnalyticQuotient.gt_short_thm_main_part2_realAnalytic
