import RealAnalyticSheet
import DomainComplex
import Mathlib.Geometry.Manifold.ImmersionDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# `w ↦ x_w` is a real-analytic embedding `ℋ_M → 𝒟`

`latex/real-locus/gt-short.tex`, Theorem 1.1(2) (`item:m-component`: "real-analytic
diffeomorphism onto its image"), at the level of the universal cover `ℋ_M`. This closes the
cover-level half of divergence D6 (REVIEW-2026-12-21.md); the quotient level is
RealAnalyticQuotient.lean.

## Structures

* `ℋ_M` carries the real-analytic structure of RealAnalyticSheet.lean (global chart
  `w = ((y, z), x) ↦ (x, y)`).
* `𝒟` carries DomainComplex's single tube chart `domainChart : 𝒟 → W_ℂ`. DomainComplex makes it a
  complex-analytic manifold (`𝓘(ℂ, W_ℂ)`); `instIsManifoldRealDomainReal` records the same
  chart as a real-analytic manifold (`𝓘(ℝ, W_ℂ)`, `W_ℂ` as a real vector space), the underlying
  real-analytic manifold of the complex manifold `𝒟`.
* Generic restriction of scalars (`contMDiff_real_of_complex`, `isManifold_real_of_complex`,
  `isLocalDiffeomorphAt_real_of_complex`): a holomorphic map between manifolds modelled on
  complex vector spaces is real-analytic for the underlying real structures.

## The fixed-locus inclusion in the tube chart

For `w ∈ ℋ_M` with chart coordinates `(x, y)` (`y > 0`) and `s = √a`,
`domainChart (x_w) = (y⁻¹ x, 0) + i (0, -(y s)⁻¹)` (`domainChart_planeOfHyperboloid`), a rational
map of `(x, y)`. The map `τ ↦ (-(s η_e)⁻¹ σ_V, -(s η_e)⁻¹)` (`τ = σ + iη`, `tubeRetract`) is
analytic on `{η_e < 0}` and inverts it; on `𝒟` this is an analytic retraction
`domainRetract : 𝒟⁺ → ℋ_M` of `x` (`𝒟⁺ = {η_e < 0}`, DomainComplex's `mem_domainPlus_iff_chart`).

## Main results

* `contMDiff_planeOfHyperboloid`: `w ↦ x_w` is real-analytic.
* `isDiffImmersionAt_planeOfHyperboloid`: it is an immersion at every point (Mathlib's
  `IsDiffImmersionAt`: the differential has a continuous left inverse; in particular it is
  injective, `mfderiv_injective_planeOfHyperboloid`).
* `isEmbedding_planeOfHyperboloid`: it is a topological embedding.
* `contMDiffOn_domainRetract`, `domainRetract_planeOfHyperboloid`: its inverse on the image
  extends to a real-analytic map on the open set `𝒟⁺ ⊇ ℋ_e`.
* `contMDiff_smul_domain_real`: isometries of `M̃_ℝ` act real-analytically on `𝒟`;
  `contMDiff_sheet_smul` (RealAnalyticSheet.lean): sheet-preserving isometries of `M_ℝ` act
  real-analytically on `ℋ_M`.
* `isSmoothEmbedding_planeOfHyperboloid`: it is a `C^ω` embedding in Mathlib's sense
  (`IsSmoothEmbedding`: chart-form immersion, via the adapted chart `sheetAdaptedChart` and the
  splitting `tubeSplitEquiv`, plus topological embedding).
* `planeOfHyperboloid_realAnalyticEmbedding`: the bundle.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open scoped ContDiff Manifold
open Topology Set

noncomputable section

namespace RealLocus

/-! ### Restriction of scalars from `ℂ` to `ℝ` for manifolds modelled on complex spaces -/

section RestrictScalars

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] {n : WithTop ℕ∞}

theorem contMDiffWithinAt_real_of_complex {f : M → N} {s : Set M} {x : M}
    (h : ContMDiffWithinAt 𝓘(ℂ, E) 𝓘(ℂ, F) n f s x) :
    ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, F) n f s x := by
  rw [contMDiffWithinAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2.restrict_scalars ℝ
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Set.range_id, Set.inter_univ, Function.id_comp,
    Function.comp_id] at h2 ⊢
  exact h2

theorem contMDiffOn_real_of_complex {f : M → N} {s : Set M}
    (h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) n f s) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) n f s :=
  fun x hx => contMDiffWithinAt_real_of_complex (h x hx)

theorem contMDiffAt_real_of_complex {f : M → N} {x : M}
    (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) n f x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n f x :=
  contMDiffWithinAt_real_of_complex h

theorem contMDiff_real_of_complex {f : M → N}
    (h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) n f) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) n f :=
  fun x => contMDiffAt_real_of_complex (h x)

/-- **A complex-analytic manifold is a real-analytic manifold** (same charts). -/
theorem isManifold_real_of_complex [IsManifold 𝓘(ℂ, E) ω M] : IsManifold 𝓘(ℝ, E) ω M := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have hc : e.symm ≫ₕ e' ∈ contDiffGroupoid ω 𝓘(ℂ, E) := HasGroupoid.compatible he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hc
  have h2 := hc.1.restrict_scalars ℝ
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.inter_univ, Set.preimage_id, Function.id_comp, Function.comp_id] at h2 ⊢
  exact h2

/-- A holomorphic partial diffeomorphism, as a real-analytic one. -/
def partialDiffeomorphRealOfComplex (Φ : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) M N n) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M N n where
  toPartialEquiv := Φ.toPartialEquiv
  open_source := Φ.open_source
  open_target := Φ.open_target
  contMDiffOn_toFun := contMDiffOn_real_of_complex Φ.contMDiffOn_toFun
  contMDiffOn_invFun := contMDiffOn_real_of_complex Φ.contMDiffOn_invFun

/-- A holomorphic local diffeomorphism is a real-analytic local diffeomorphism. -/
theorem isLocalDiffeomorphAt_real_of_complex {f : M → N} {x : M}
    (h : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) n f x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) n f x := by
  obtain ⟨Φ, hx, heq⟩ := h
  exact ⟨partialDiffeomorphRealOfComplex Φ, hx, heq⟩

end RestrictScalars

/-! ### Immersions from analytic left inverses -/

section LeftInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ω M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N]

/-- If `r ∘ f = id` with `f` analytic at `x` and `r` analytic at `f x`, then `f` is an immersion
at `x` (its differential has the continuous left inverse `mfderiv r (f x)`). -/
theorem isDiffImmersionAt_of_leftInverse {f : M → N} {r : N → M} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ω f x) (hr : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ω r (f x))
    (hrf : Function.LeftInverse r f) : IsDiffImmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x := by
  refine IsDiffImmersionAt.of_comp (hf.mdifferentiableAt (by simp))
    (hr.mdifferentiableAt (by simp)) ?_
  have h : r ∘ f = id := funext hrf
  rw [h]
  have := ((Diffeomorph.refl 𝓘(ℝ, E) M ω).isLocalDiffeomorph x).isDiffImmersionAt (by simp)
  simpa using this

end LeftInverse

namespace Concrete

open OrientedPositivePlanes

variable (D : Datum) (a : ℚ)

/-! ### `𝒟` as a real-analytic manifold -/

/-- **`𝒟` is a real-analytic manifold** (the underlying real structure of DomainComplex's
complex structure: the same single tube chart, `W_ℂ` regarded as a real vector space). -/
instance instIsManifoldRealDomainReal [Fact (0 < a)] :
    IsManifold 𝓘(ℝ, TubeSpace D) ω (RealDomain D a) :=
  (domainChartHomeomorph D a).isManifold_singleton (domainChartHomeomorph_source D a)

/-- **Isometries of `M̃_ℝ` act real-analytically on `𝒟`.** -/
theorem contMDiff_smul_domain_real [Fact (0 < a)] (g : isometryGroup (realFormMtilde D a)) :
    ContMDiff 𝓘(ℝ, TubeSpace D) 𝓘(ℝ, TubeSpace D) ω (fun x : RealDomain D a => g • x) :=
  contMDiff_real_of_complex (contMDiff_smul_domain D a g)

/-! ### Real-linear coordinates on `W_ℂ` -/

/-- `(σ, η) ↦ σ + iη` as a real-linear map. -/
def ofReImL : (LorentzCoords D × LorentzCoords D) →ₗ[ℝ] TubeSpace D where
  toFun p := ofReIm D p.1 p.2
  map_add' p q := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;>
      (simp [ofReIm]; try ring)
  map_smul' c p := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;>
      (simp [ofReIm, Complex.real_smul]; try ring)

/-- `τ ↦ Re τ` as a real-linear map. -/
def reTL : TubeSpace D →ₗ[ℝ] LorentzCoords D where
  toFun := reT D
  map_add' p q := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;> simp [reT]
  map_smul' c p := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;> simp [reT, Complex.real_smul]

/-- `τ ↦ Im τ` as a real-linear map. -/
def imTL : TubeSpace D →ₗ[ℝ] LorentzCoords D where
  toFun := imT D
  map_add' p q := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;> simp [imT]
  map_smul' c p := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;> simp [imT, Complex.real_smul]

theorem contDiff_ofReIm : ContDiff ℝ ω fun p : LorentzCoords D × LorentzCoords D =>
    ofReIm D p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (ofReImL D)).contDiff

theorem contDiff_reT : ContDiff ℝ ω (reT D) :=
  (LinearMap.toContinuousLinearMap (reTL D)).contDiff

theorem contDiff_imT : ContDiff ℝ ω (imT D) :=
  (LinearMap.toContinuousLinearMap (imTL D)).contDiff

/-! ### `x_w` in the tube chart -/

/-- `s = √a`. -/
def sqrtA : ℝ := Real.sqrt (a : ℝ)

theorem sqrtA_pos [Fact (0 < a)] : 0 < sqrtA a :=
  Real.sqrt_pos.mpr (Rat.cast_pos.mpr Fact.out)

theorem sqrtA_sq [Fact (0 < a)] : sqrtA a ^ 2 = (a : ℝ) :=
  Real.sq_sqrt (Rat.cast_pos.mpr Fact.out).le

/-- The tube coordinate of `x_w` for `w` with chart coordinates `p = (x, y)`:
`(y⁻¹ x, 0) + i (0, -(y √a)⁻¹)`. -/
def tubePoint (p : SheetModel D) : TubeSpace D :=
  ofReIm D (p.2⁻¹ • p.1, 0) (0, -(p.2 * sqrtA a)⁻¹)

theorem ha0' [Fact (0 < a)] : 0 < a := Fact.out

theorem lorentzForm_imT_tubePoint [Fact (0 < a)] (p : SheetModel D) (hp : 0 < p.2) :
    lorentzForm D a (imT D (tubePoint D a p)) = (p.2 ^ 2)⁻¹ := by
  have hs := sqrtA_sq a
  have hs0 := (sqrtA_pos a).ne'
  rw [tubePoint, imT_ofReIm, lorentzForm_apply, map_zero, sub_zero, ← hs]
  field_simp

theorem tubePoint_mem [Fact (0 < a)] (p : SheetModel D) (hp : 0 < p.2) :
    tubePoint D a p ∈ tubeSet D a := by
  show 0 < lorentzForm D a (imT D (tubePoint D a p))
  rw [lorentzForm_imT_tubePoint D a p hp]
  positivity

/-- **`x_w` in the tube chart.** -/
theorem planeOfHyperboloid_eq_tubeToDomain [Fact (0 < a)] (w : UpperHyperboloid D) :
    planeOfHyperboloid D a (ha0' a) w =
      tubeToDomain D a ⟨tubePoint D a (sheetChart D w),
        tubePoint_mem D a _ (sheetChart_pos D w)⟩ := by
  obtain ⟨⟨⟨y, z⟩, x⟩, hQ, ht⟩ := w
  have hy : 0 < y := UpperHyperboloid.y_pos D ⟨((y, z), x), hQ, ht⟩
  have hQ' : y * z - realVectorNorm D x = 1 := by
    have h := hQ
    rw [realFormM_apply] at h
    exact h
  have hs := sqrtA_sq a
  have hs0 := sqrtA_pos a
  apply Quotient.sound'
  show FrameRel (realE D, hyperboloidVector D ((y, z), x))
    (tubeU D a (tubePoint D a (x, y)), tubeV D a (tubePoint D a (x, y)))
  refine ⟨0, y⁻¹, -(y * sqrtA a)⁻¹, 0, ?_, ?_, ?_⟩
  · have : 0 < y⁻¹ * (y * sqrtA a)⁻¹ := by positivity
    linarith
  · simp only [tubeU, tubePoint, reT_ofReIm, imT_ofReIm, mkPt, realE, hyperboloidVector]
    rw [lorentzForm_apply, lorentzForm_apply, map_zero, QuadraticMap.map_smul]
    have hz : z = (1 + realVectorNorm D x) / y := by
      field_simp; linarith
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
    · simp [hy.ne']
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [hz, ← hs]
      field_simp
      ring
    · simp
    · simp
  · simp only [tubeV, tubePoint, reT_ofReIm, imT_ofReIm, mkPt, realE, hyperboloidVector]
    have hpol : QuadraticMap.polar (lorentzForm D a) (y⁻¹ • x, (0 : ℝ))
        ((0 : RealVectorCoords D), -(y * sqrtA a)⁻¹) = 0 := by
      simp only [QuadraticMap.polar, lorentzForm_apply, Prod.fst_add, Prod.snd_add, add_zero,
        zero_add, map_zero]
      ring
    rw [hpol]
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_ <;> simp

theorem domainChart_planeOfHyperboloid [Fact (0 < a)] (w : UpperHyperboloid D) :
    domainChart D a (planeOfHyperboloid D a (ha0' a) w) = tubePoint D a (sheetChart D w) := by
  rw [planeOfHyperboloid_eq_tubeToDomain, domainChart_tubeToDomain]

theorem contDiffOn_tubePoint [Fact (0 < a)] : ContDiffOn ℝ ω (tubePoint D a) {p | 0 < p.2} := by
  have h1 : ContDiffOn ℝ ω (fun p : SheetModel D => p.2⁻¹) {p | 0 < p.2} :=
    contDiff_snd.contDiffOn.inv (fun p hp => ne_of_gt hp)
  have h2 : ContDiffOn ℝ ω (fun p : SheetModel D => (p.2 * sqrtA a)⁻¹) {p | 0 < p.2} :=
    (contDiff_snd.mul contDiff_const).contDiffOn.inv
      (fun p hp => mul_ne_zero (ne_of_gt hp) (sqrtA_pos a).ne')
  have hin : ContDiffOn ℝ ω (fun p : SheetModel D =>
      (((p.2⁻¹ • p.1, (0 : ℝ)) : LorentzCoords D),
        (((0 : RealVectorCoords D), -(p.2 * sqrtA a)⁻¹) : LorentzCoords D))) {p | 0 < p.2} :=
    ((h1.smul contDiff_fst.contDiffOn).prodMk contDiffOn_const).prodMk
      (contDiffOn_const.prodMk h2.neg)
  exact ((contDiff_ofReIm D).comp_contDiffOn hin).congr fun p _ => rfl

/-- **`w ↦ x_w` is real-analytic** `ℋ_M → 𝒟`. -/
theorem contMDiff_planeOfHyperboloid [Fact (0 < a)] :
    ContMDiff 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) ω (planeOfHyperboloid D a (ha0' a)) := by
  apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_domainChart D a)
  have h := (contDiffOn_tubePoint D a).contMDiffOn.comp_contMDiff (contMDiff_sheetChart D)
    (fun w => sheetChart_pos D w)
  have heq : (domainChart D a ∘ planeOfHyperboloid D a (ha0' a)) =
      tubePoint D a ∘ sheetChart D :=
    funext fun w => domainChart_planeOfHyperboloid D a w
  rw [heq]
  exact h

/-! ### The analytic retraction `𝒟⁺ → ℋ_M` -/

/-- `τ = σ + iη ↦ (-(√a η_e)⁻¹ σ_V, -(√a η_e)⁻¹)`. -/
def tubeRetract (τ : TubeSpace D) : SheetModel D :=
  (-(sqrtA a * (imT D τ).2)⁻¹ • (reT D τ).1, -(sqrtA a * (imT D τ).2)⁻¹)

theorem tubeRetract_tubePoint [Fact (0 < a)] (p : SheetModel D) (hp : 0 < p.2) :
    tubeRetract D a (tubePoint D a p) = p := by
  have hs0 := (sqrtA_pos a).ne'
  have hk : -(sqrtA a * -(p.2 * sqrtA a)⁻¹)⁻¹ = p.2 := by
    field_simp
  simp only [tubeRetract, tubePoint, reT_ofReIm, imT_ofReIm]
  rw [hk, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

theorem tubeRetract_pos [Fact (0 < a)] {τ : TubeSpace D} (hτ : (imT D τ).2 < 0) :
    0 < (tubeRetract D a τ).2 := by
  have : sqrtA a * (imT D τ).2 < 0 := mul_neg_of_pos_of_neg (sqrtA_pos a) hτ
  simp only [tubeRetract, neg_pos, inv_lt_zero]
  exact this

theorem contDiffOn_tubeRetract [Fact (0 < a)] :
    ContDiffOn ℝ ω (tubeRetract D a) {τ | (imT D τ).2 < 0} := by
  have hi : ContDiffOn ℝ ω (fun τ : TubeSpace D => -(sqrtA a * (imT D τ).2)⁻¹)
      {τ | (imT D τ).2 < 0} :=
    ((contDiff_const.mul (contDiff_snd.comp (contDiff_imT D))).contDiffOn.inv
      (fun τ hτ => (mul_neg_of_pos_of_neg (sqrtA_pos a) hτ).ne)).neg
  exact (hi.smul (contDiff_fst.comp (contDiff_reT D)).contDiffOn).prodMk hi

/-- The chart of `ℋ_M` as an open partial homeomorphism. -/
def sheetChartPH : OpenPartialHomeomorph (UpperHyperboloid D) (SheetModel D) :=
  (isOpenEmbedding_sheetChart D).toOpenPartialHomeomorph _

/-- **The retraction** `r = sheetChart⁻¹ ∘ tubeRetract ∘ domainChart : 𝒟 → ℋ_M` (analytic on
`𝒟⁺`, `contMDiffOn_domainRetract`). -/
def domainRetract [Fact (0 < a)] (x : RealDomain D a) : UpperHyperboloid D :=
  (sheetChartPH D).symm (tubeRetract D a (domainChart D a x))

theorem domainRetract_planeOfHyperboloid [Fact (0 < a)] (w : UpperHyperboloid D) :
    domainRetract D a (planeOfHyperboloid D a (ha0' a) w) = w := by
  rw [domainRetract, domainChart_planeOfHyperboloid,
    tubeRetract_tubePoint D a _ (sheetChart_pos D w)]
  exact (isOpenEmbedding_sheetChart D).toOpenPartialHomeomorph_left_inv

theorem leftInverse_domainRetract [Fact (0 < a)] :
    Function.LeftInverse (domainRetract D a) (planeOfHyperboloid D a (ha0' a)) :=
  domainRetract_planeOfHyperboloid D a

/-- **The retraction is real-analytic on `𝒟⁺`.** -/
theorem contMDiffOn_domainRetract [Fact (0 < a)] :
    ContMDiffOn 𝓘(ℝ, TubeSpace D) 𝓘(ℝ, SheetModel D) ω (domainRetract D a) (domainPlus D a) := by
  have h1 : ContMDiff 𝓘(ℝ, TubeSpace D) 𝓘(ℝ, TubeSpace D) ω (domainChart D a) :=
    contMDiff_isOpenEmbedding (isOpenEmbedding_domainChart D a)
  have h2 := (contDiffOn_tubeRetract D a).contMDiffOn.comp h1.contMDiffOn
    (fun x hx => (mem_domainPlus_iff_chart D a x).mp hx)
  have h3 := contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, SheetModel D)) (n := ω)
    (isOpenEmbedding_sheetChart D)
  refine h3.comp h2 ?_
  intro x hx
  rw [range_sheetChart]
  exact tubeRetract_pos D a ((mem_domainPlus_iff_chart D a x).mp hx)

theorem contMDiffAt_domainRetract [Fact (0 < a)] {x : RealDomain D a}
    (hx : x ∈ domainPlus D a) :
    ContMDiffAt 𝓘(ℝ, TubeSpace D) 𝓘(ℝ, SheetModel D) ω (domainRetract D a) x :=
  (contMDiffOn_domainRetract D a).contMDiffAt ((isOpen_domainPlus D a).mem_nhds hx)

/-! ### Immersion and embedding -/

/-- **`w ↦ x_w` is an immersion** at every point. -/
theorem isDiffImmersionAt_planeOfHyperboloid [Fact (0 < a)] (w : UpperHyperboloid D) :
    IsDiffImmersionAt 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) (planeOfHyperboloid D a (ha0' a)) w :=
  isDiffImmersionAt_of_leftInverse (contMDiff_planeOfHyperboloid D a w)
    (contMDiffAt_domainRetract D a (planeOfHyperboloid_mem_domainPlus D a (ha0' a) w))
    (leftInverse_domainRetract D a)

theorem mfderiv_injective_planeOfHyperboloid [Fact (0 < a)] (w : UpperHyperboloid D) :
    Function.Injective (mfderiv 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D)
      (planeOfHyperboloid D a (ha0' a)) w) :=
  (isDiffImmersionAt_planeOfHyperboloid D a w).mfderiv_injective

/-- **`w ↦ x_w` is a topological embedding** (it has a continuous left inverse on the open set
`𝒟⁺` containing its image). -/
theorem isEmbedding_planeOfHyperboloid [Fact (0 < a)] :
    IsEmbedding (planeOfHyperboloid D a (ha0' a)) := by
  let f' : UpperHyperboloid D → domainPlus D a := fun w =>
    ⟨planeOfHyperboloid D a (ha0' a) w, planeOfHyperboloid_mem_domainPlus D a (ha0' a) w⟩
  have hf' : Continuous f' := (contMDiff_planeOfHyperboloid D a).continuous.subtype_mk _
  have hr : Continuous fun x : domainPlus D a => domainRetract D a x :=
    (contMDiffOn_domainRetract D a).continuousOn.comp_continuous continuous_subtypeVal
      (fun x => x.2)
  have he : IsEmbedding f' := Function.LeftInverse.isEmbedding
    (f := fun x : domainPlus D a => domainRetract D a x) (g := f')
    (fun w => domainRetract_planeOfHyperboloid D a w) hr hf'
  exact IsEmbedding.subtypeVal.comp he

/-! ### Chart-form immersion: Mathlib's `IsSmoothEmbedding`

In the adapted chart `(x, y) ↦ (u, t) = (y⁻¹ x, -(y √a)⁻¹)` of `ℋ_M` (`sheetAdaptedChart`, in the
maximal analytic atlas) and the tube chart of `𝒟`, the map `w ↦ x_w` is the linear inclusion
`(u, t) ↦ (u, 0) + i (0, t)`, i.e. `u ↦ equiv (u, 0)` for the splitting
`W_ℂ ≅ (V_ℝ × ℝ) × (ℝ × V_ℝ)`, `σ + iη ↦ ((σ_V, η_e), (σ_e, η_V))` (`tubeSplitEquiv`). -/

/-- `W_ℂ ≅ (V_ℝ × ℝ) × (ℝ × V_ℝ)`, `((u, t), (c, v)) ↦ (u, c) + i (v, t)`. -/
def tubeSplitLinearEquiv : (SheetModel D × (ℝ × RealVectorCoords D)) ≃ₗ[ℝ] TubeSpace D where
  toFun q := ofReIm D (q.1.1, q.2.1) (q.2.2, q.1.2)
  invFun τ := (((reT D τ).1, (imT D τ).2), ((reT D τ).2, (imT D τ).1))
  map_add' q q' := (ofReImL D).map_add ((q.1.1, q.2.1), (q.2.2, q.1.2))
    ((q'.1.1, q'.2.1), (q'.2.2, q'.1.2))
  map_smul' c q := (ofReImL D).map_smul c ((q.1.1, q.2.1), (q.2.2, q.1.2))
  left_inv q := by simp
  right_inv τ := by simp [ofReIm_reT_imT]

/-- The splitting as a continuous linear equivalence. -/
def tubeSplitEquiv : (SheetModel D × (ℝ × RealVectorCoords D)) ≃L[ℝ] TubeSpace D :=
  (tubeSplitLinearEquiv D).toContinuousLinearEquiv

/-- `(x, y) ↦ (y⁻¹ x, -(y √a)⁻¹)`, an analytic diffeomorphism `{y > 0} → {t < 0}`. -/
def sheetStraighten [Fact (0 < a)] : OpenPartialHomeomorph (SheetModel D) (SheetModel D) where
  toFun p := (p.2⁻¹ • p.1, -(p.2 * sqrtA a)⁻¹)
  invFun q := (-(sqrtA a * q.2)⁻¹ • q.1, -(sqrtA a * q.2)⁻¹)
  source := {p | 0 < p.2}
  target := {q | q.2 < 0}
  map_source' p hp := by
    show -(p.2 * sqrtA a)⁻¹ < 0
    have : 0 < (p.2 * sqrtA a)⁻¹ := inv_pos.mpr (mul_pos hp (sqrtA_pos a))
    linarith
  map_target' q hq := by
    show 0 < -(sqrtA a * q.2)⁻¹
    exact neg_pos.mpr (inv_lt_zero.mpr (mul_neg_of_pos_of_neg (sqrtA_pos a) hq))
  left_inv' p hp := by
    have hp' : (0 : ℝ) < p.2 := hp
    have hs0 := (sqrtA_pos a).ne'
    have hk : -(sqrtA a * -(p.2 * sqrtA a)⁻¹)⁻¹ = p.2 := by field_simp
    show (-(sqrtA a * -(p.2 * sqrtA a)⁻¹)⁻¹ • p.2⁻¹ • p.1, -(sqrtA a * -(p.2 * sqrtA a)⁻¹)⁻¹) = p
    rw [hk, smul_smul, mul_inv_cancel₀ hp'.ne', one_smul]
  right_inv' q hq := by
    have hq' : q.2 < 0 := hq
    have hs0 := (sqrtA_pos a).ne'
    have hc : -(sqrtA a * q.2)⁻¹ ≠ 0 := by
      have := mul_neg_of_pos_of_neg (sqrtA_pos a) hq'
      simp only [ne_eq, neg_eq_zero, inv_eq_zero]
      exact this.ne
    have hk : -(-(sqrtA a * q.2)⁻¹ * sqrtA a)⁻¹ = q.2 := by
      have := hq'.ne
      field_simp
    show ((-(sqrtA a * q.2)⁻¹)⁻¹ • -(sqrtA a * q.2)⁻¹ • q.1, -(-(sqrtA a * q.2)⁻¹ * sqrtA a)⁻¹) = q
    rw [hk, smul_smul, inv_mul_cancel₀ hc, one_smul]
  open_source := isOpen_lt continuous_const continuous_snd
  open_target := isOpen_lt continuous_snd continuous_const
  continuousOn_toFun := by
    have h1 : ContDiffOn ℝ ω (fun p : SheetModel D => p.2⁻¹) {p | 0 < p.2} :=
      contDiff_snd.contDiffOn.inv (fun p hp => ne_of_gt hp)
    have h2 : ContDiffOn ℝ ω (fun p : SheetModel D => (p.2 * sqrtA a)⁻¹) {p | 0 < p.2} :=
      (contDiff_snd.mul contDiff_const).contDiffOn.inv
        (fun p hp => mul_ne_zero (ne_of_gt hp) (sqrtA_pos a).ne')
    exact ((h1.smul contDiff_fst.contDiffOn).prodMk h2.neg).continuousOn
  continuousOn_invFun := by
    have hi : ContDiffOn ℝ ω (fun q : SheetModel D => -(sqrtA a * q.2)⁻¹) {q | q.2 < 0} :=
      ((contDiff_const.mul contDiff_snd).contDiffOn.inv
        (fun q hq => (mul_neg_of_pos_of_neg (sqrtA_pos a) hq).ne)).neg
    exact ((hi.smul contDiff_fst.contDiffOn).prodMk hi).continuousOn

theorem contDiffOn_sheetStraighten [Fact (0 < a)] :
    ContDiffOn ℝ ω (sheetStraighten D a) {p | 0 < p.2} := by
  have h1 : ContDiffOn ℝ ω (fun p : SheetModel D => p.2⁻¹) {p | 0 < p.2} :=
    contDiff_snd.contDiffOn.inv (fun p hp => ne_of_gt hp)
  have h2 : ContDiffOn ℝ ω (fun p : SheetModel D => (p.2 * sqrtA a)⁻¹) {p | 0 < p.2} :=
    (contDiff_snd.mul contDiff_const).contDiffOn.inv
      (fun p hp => mul_ne_zero (ne_of_gt hp) (sqrtA_pos a).ne')
  exact (h1.smul contDiff_fst.contDiffOn).prodMk h2.neg

theorem contDiffOn_sheetStraighten_symm [Fact (0 < a)] :
    ContDiffOn ℝ ω (sheetStraighten D a).symm {q | q.2 < 0} := by
  have hi : ContDiffOn ℝ ω (fun q : SheetModel D => -(sqrtA a * q.2)⁻¹) {q | q.2 < 0} :=
    ((contDiff_const.mul contDiff_snd).contDiffOn.inv
      (fun q hq => (mul_neg_of_pos_of_neg (sqrtA_pos a) hq).ne)).neg
  exact (hi.smul contDiff_fst.contDiffOn).prodMk hi

/-- The adapted chart `w ↦ (y⁻¹ x, -(y √a)⁻¹)` of `ℋ_M`. -/
def sheetAdaptedChart [Fact (0 < a)] : OpenPartialHomeomorph (UpperHyperboloid D) (SheetModel D) :=
  (sheetChartPH D).trans (sheetStraighten D a)

theorem sheetAdaptedChart_mem_maximalAtlas [Fact (0 < a)] :
    sheetAdaptedChart D a ∈ IsManifold.maximalAtlas 𝓘(ℝ, SheetModel D) ω (UpperHyperboloid D) := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · have h := (contDiffOn_sheetStraighten D a).contMDiffOn.comp_contMDiff (contMDiff_sheetChart D)
      (fun w => sheetChart_pos D w)
    exact h.contMDiffOn.congr fun w _ => rfl
  · have h3 := contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, SheetModel D)) (n := ω)
      (isOpenEmbedding_sheetChart D)
    have h4 : ContMDiffOn 𝓘(ℝ, SheetModel D) 𝓘(ℝ, SheetModel D) ω (sheetStraighten D a).symm
        {q | q.2 < 0} := (contDiffOn_sheetStraighten_symm D a).contMDiffOn
    have ht : ∀ q ∈ (sheetAdaptedChart D a).target, q ∈ (sheetStraighten D a).target := by
      intro q hq
      rw [sheetAdaptedChart, OpenPartialHomeomorph.trans_target] at hq
      exact hq.1
    refine (h3.comp (h4.mono fun q hq => ht q hq) ?_).congr fun q _ => rfl
    intro q hq
    rw [range_sheetChart]
    exact (sheetStraighten D a).map_target (ht q hq)

/-- **`w ↦ x_w` is an immersion in Mathlib's chart sense** (`IsImmersionAtOfComplement`, with
complement `ℝ × V_ℝ`): in the adapted chart and the tube chart it is `u ↦ equiv (u, 0)`. -/
theorem isImmersionAtOfComplement_planeOfHyperboloid [Fact (0 < a)] (w : UpperHyperboloid D) :
    Manifold.IsImmersionAtOfComplement (ℝ × RealVectorCoords D) 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) ω
      (planeOfHyperboloid D a (ha0' a)) w := by
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts (tubeSplitEquiv D) (sheetAdaptedChart D a)
    (domainChartHomeomorph D a) ?_ ?_ (sheetAdaptedChart_mem_maximalAtlas D a)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, TubeSpace D)) (n := ω)
      (planeOfHyperboloid D a (ha0' a) w)) ?_ ?_
  · exact ⟨trivial, sheetChart_pos D w⟩
  · rw [domainChartHomeomorph_source]; trivial
  · intro y _
    show planeOfHyperboloid D a (ha0' a) y ∈ (domainChartHomeomorph D a).source
    rw [domainChartHomeomorph_source]; trivial
  · intro p hp
    have hp' : p ∈ (sheetAdaptedChart D a).target := by
      simpa [OpenPartialHomeomorph.extend_target] using hp
    have hr : sheetStraighten D a (sheetChart D ((sheetAdaptedChart D a).symm p)) = p :=
      (sheetAdaptedChart D a).right_inv hp'
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id]
    show domainChart D a (planeOfHyperboloid D a (ha0' a) ((sheetAdaptedChart D a).symm p)) =
      tubeSplitEquiv D (p, 0)
    rw [domainChart_planeOfHyperboloid]
    calc tubePoint D a (sheetChart D ((sheetAdaptedChart D a).symm p))
        = ofReIm D ((sheetStraighten D a (sheetChart D ((sheetAdaptedChart D a).symm p))).1, 0)
            (0, (sheetStraighten D a (sheetChart D ((sheetAdaptedChart D a).symm p))).2) := rfl
      _ = ofReIm D (p.1, 0) (0, p.2) := by rw [hr]
      _ = tubeSplitEquiv D (p, 0) := rfl

theorem isImmersion_planeOfHyperboloid [Fact (0 < a)] :
    Manifold.IsImmersion 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) ω (planeOfHyperboloid D a (ha0' a)) :=
  Manifold.IsImmersionOfComplement.isImmersion (F := ℝ × RealVectorCoords D)
    (isImmersionAtOfComplement_planeOfHyperboloid D a)

/-- **`w ↦ x_w` is a real-analytic embedding in Mathlib's sense** (`IsSmoothEmbedding … ω`:
a chart-form `C^ω` immersion and a topological embedding). -/
theorem isSmoothEmbedding_planeOfHyperboloid [Fact (0 < a)] :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) ω (planeOfHyperboloid D a (ha0' a)) :=
  ⟨isImmersion_planeOfHyperboloid D a, isEmbedding_planeOfHyperboloid D a⟩

/-- **Theorem 1.1(2), cover level: `ℋ_M → 𝒟`, `w ↦ x_w`, is a real-analytic embedding with
real-analytic inverse on its image.** It is a Mathlib `IsSmoothEmbedding … ω` (chart-form
analytic immersion and topological embedding); it is real-analytic, an immersion at every point, a
topological embedding, its image lies in the open set `𝒟⁺`, and it has a left inverse that is
real-analytic on `𝒟⁺`. -/
theorem planeOfHyperboloid_realAnalyticEmbedding [Fact (0 < a)] :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) ω (planeOfHyperboloid D a (ha0' a)) ∧
    ContMDiff 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D) ω (planeOfHyperboloid D a (ha0' a)) ∧
    (∀ w, IsDiffImmersionAt 𝓘(ℝ, SheetModel D) 𝓘(ℝ, TubeSpace D)
      (planeOfHyperboloid D a (ha0' a)) w) ∧
    IsEmbedding (planeOfHyperboloid D a (ha0' a)) ∧
    Set.range (planeOfHyperboloid D a (ha0' a)) ⊆ domainPlus D a ∧
    ∃ r : RealDomain D a → UpperHyperboloid D,
      ContMDiffOn 𝓘(ℝ, TubeSpace D) 𝓘(ℝ, SheetModel D) ω r (domainPlus D a) ∧
      Function.LeftInverse r (planeOfHyperboloid D a (ha0' a)) :=
  ⟨isSmoothEmbedding_planeOfHyperboloid D a, contMDiff_planeOfHyperboloid D a,
    isDiffImmersionAt_planeOfHyperboloid D a,
    isEmbedding_planeOfHyperboloid D a,
    by rintro _ ⟨w, rfl⟩; exact planeOfHyperboloid_mem_domainPlus D a (ha0' a) w,
    domainRetract D a, contMDiffOn_domainRetract D a, leftInverse_domainRetract D a⟩

end Concrete

end RealLocus

end

#print axioms RealLocus.isManifold_real_of_complex
#print axioms RealLocus.isLocalDiffeomorphAt_real_of_complex
#print axioms RealLocus.Concrete.contMDiff_smul_domain_real
#print axioms RealLocus.Concrete.domainChart_planeOfHyperboloid
#print axioms RealLocus.Concrete.contMDiff_planeOfHyperboloid
#print axioms RealLocus.Concrete.contMDiffOn_domainRetract
#print axioms RealLocus.Concrete.isDiffImmersionAt_planeOfHyperboloid
#print axioms RealLocus.Concrete.isEmbedding_planeOfHyperboloid
#print axioms RealLocus.Concrete.isSmoothEmbedding_planeOfHyperboloid
#print axioms RealLocus.Concrete.planeOfHyperboloid_realAnalyticEmbedding
