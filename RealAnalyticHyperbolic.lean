import RealAnalyticSheet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# `ℋ_M` is a copy of `ℍ^{n+1}`: the hyperboloid model

`latex/real-locus/gt-short.tex`, Theorem 1.1(4) (`item:m-hyperbolic`): each piece is "a copy of
`ℍ^{n+1}`". Neither Mathlib (3b556f8) nor Tau Ceti (59c6e45) has a hyperbolic space of
dimension `> 2` (only `UpperHalfPlane`), so we use the standard **hyperboloid model**

  `ℍ^m = {(t, v) ∈ ℝ × ℝ^m : t² − ‖v‖² = 1, t > 0}`  (`HyperboloidModel m`),

with `ℝ^m = EuclideanSpace ℝ (Fin m)`, the Minkowski form `t² − ‖v‖²` (`minkowskiForm m`), and
the real-analytic structure of the global chart `(t, v) ↦ v` (inverse `v ↦ (√(1 + ‖v‖²), v)`).
Its hyperbolic metric is the restriction of `−B` (`B` the polar bilinear form) to tangent
spaces, and `cosh d(p, q) = B(p, q)`.

For `M_ℝ = ℝy ⊕ ℝz ⊕ V_ℝ` with `Q = yz − x₀² − Σ cᵢ xᵢ²` (`realFormM D`), the coordinates
`t = (y+z)/2`, `s = (y−z)/2`, `x₀`, `√cᵢ xᵢ` give a linear isometry of quadratic spaces
`(M_ℝ, Q) ≅ (ℝ × ℝ^{rank+2}, t² − ‖v‖²)` (`minkowskiIsometryEquiv`). Here
`rank + 2 = n + 1` with `n = dim Vec(C) = rank + 1`.

## Main declarations

* `minkowskiIsometryEquiv D : realFormM D.IsometryEquiv (minkowskiForm (D.rank + 2))`, and
  `polar_minkowskiEquiv`: it preserves the bilinear form `B`.
* `instIsManifoldModel`: `ℍ^m` is a real-analytic manifold.
* `sheetModelDiffeomorph D`: **`ℋ_M ≅ ℍ^{n+1}` as real-analytic manifolds** (a Mathlib
  `Diffeomorph` for `n = ω`), whose underlying map is the linear isometry
  (`sheetModelDiffeomorph_apply`).
* `hypCoshModel`, `hypCoshSheet`, `hypDistModel`, `hypDistSheet`, `hypDist_sheetModel`: the
  diffeomorphism preserves `B` on the sheets, hence `cosh d = B` and `d = arcosh B`.
* `minkowskiSheetGroup m` (the sheet-preserving isometries `O⁺(1, m)` of the Minkowski form),
  `sheetGroupEquiv D : sheetOrthogonalGroup D ≃* minkowskiSheetGroup (D.rank + 2)`,
  `g ↦ L g L⁻¹`, and `sheetModelDiffeomorph_smul`: the diffeomorphism is equivariant.

## Remaining gap

The Riemannian metric itself is not formalized (Mathlib has no induced Riemannian metric on a
submanifold of a pseudo-Euclidean space); "isometry" is proved as preservation of the
bilinear form `B` (equivalently of `cosh d = B`), which determines the hyperbolic metric.
`hypDistModel` is not proved to be a metric (triangle inequality) here.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open scoped ContDiff Manifold
open Topology

noncomputable section

namespace RealLocus.Concrete

/-! ### The Minkowski space and the hyperboloid model -/

/-- Minkowski space `ℝ × ℝ^m`. -/
abbrev MinkowskiSpace (m : ℕ) := ℝ × EuclideanSpace ℝ (Fin m)

/-- The Minkowski form `t² − ‖v‖²`. -/
def minkowskiForm (m : ℕ) : QuadraticForm ℝ (MinkowskiSpace m) :=
  (QuadraticMap.sq : QuadraticForm ℝ ℝ).prod
    (-LinearMap.BilinMap.toQuadraticMap (innerₗ (EuclideanSpace ℝ (Fin m))))

theorem minkowskiForm_apply (m : ℕ) (p : MinkowskiSpace m) :
    minkowskiForm m p = p.1 ^ 2 - ‖p.2‖ ^ 2 := by
  simp [minkowskiForm, QuadraticMap.prod_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    real_inner_self_eq_norm_sq, pow_two, sub_eq_add_neg]

/-- **The hyperboloid model** `ℍ^m = {(t, v) : t² − ‖v‖² = 1, t > 0}`. -/
abbrev HyperboloidModel (m : ℕ) := {p : MinkowskiSpace m // minkowskiForm m p = 1 ∧ 0 < p.1}

/-- The global chart `(t, v) ↦ v`. -/
def modelChart (m : ℕ) (p : HyperboloidModel m) : EuclideanSpace ℝ (Fin m) := p.1.2

/-- `v ↦ (√(1 + ‖v‖²), v)`. -/
def modelLift (m : ℕ) (v : EuclideanSpace ℝ (Fin m)) : MinkowskiSpace m :=
  (√(1 + ‖v‖ ^ 2), v)

theorem one_add_norm_sq_pos (m : ℕ) (v : EuclideanSpace ℝ (Fin m)) : 0 < 1 + ‖v‖ ^ 2 := by
  positivity

/-- The point of `ℍ^m` over `v`. -/
def modelOf (m : ℕ) (v : EuclideanSpace ℝ (Fin m)) : HyperboloidModel m :=
  ⟨modelLift m v, by
    rw [minkowskiForm_apply, modelLift, Real.sq_sqrt (one_add_norm_sq_pos m v).le]
    ring, Real.sqrt_pos.mpr (one_add_norm_sq_pos m v)⟩

theorem modelLift_modelChart (m : ℕ) (p : HyperboloidModel m) :
    modelLift m (modelChart m p) = p.1 := by
  have h := p.2.1
  rw [minkowskiForm_apply] at h
  have h1 : 1 + ‖p.1.2‖ ^ 2 = p.1.1 ^ 2 := by linarith
  refine Prod.ext ?_ rfl
  show √(1 + ‖p.1.2‖ ^ 2) = p.1.1
  rw [h1, Real.sqrt_sq p.2.2.le]

theorem contDiff_modelLift (m : ℕ) : ContDiff ℝ ω (modelLift m) := by
  have h : ContDiff ℝ ω fun v : EuclideanSpace ℝ (Fin m) => √(1 + ‖v‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => (one_add_norm_sq_pos m v).ne'
  exact h.prodMk contDiff_id

/-- `ℍ^m ≃ₜ ℝ^m`, `(t, v) ↦ v`. -/
def modelHomeomorph (m : ℕ) : HyperboloidModel m ≃ₜ EuclideanSpace ℝ (Fin m) where
  toFun := modelChart m
  invFun := modelOf m
  left_inv p := Subtype.ext (modelLift_modelChart m p)
  right_inv v := rfl
  continuous_toFun := continuous_snd.comp continuous_subtypeVal
  continuous_invFun := (contDiff_modelLift m).continuous.subtype_mk _

theorem isOpenEmbedding_modelChart (m : ℕ) : IsOpenEmbedding (modelChart m) :=
  (modelHomeomorph m).isOpenEmbedding

instance instNonemptyModel (m : ℕ) : Nonempty (HyperboloidModel m) := ⟨modelOf m 0⟩

/-- `ℍ^m` is charted on `ℝ^m` by `(t, v) ↦ v`. -/
instance instChartedSpaceModel (m : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin m)) (HyperboloidModel m) :=
  (isOpenEmbedding_modelChart m).singletonChartedSpace

/-- **`ℍ^m` is a real-analytic manifold.** -/
instance instIsManifoldModel (m : ℕ) :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ω (HyperboloidModel m) :=
  (isOpenEmbedding_modelChart m).isManifold_singleton

theorem contMDiff_modelChart (m : ℕ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ω (modelChart m) :=
  contMDiff_isOpenEmbedding (isOpenEmbedding_modelChart m)

/-- The inclusion `ℍ^m → ℝ × ℝ^m` is analytic. -/
theorem contMDiff_model_val (m : ℕ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, MinkowskiSpace m) ω
      (fun p : HyperboloidModel m => p.1) := by
  have h := (contDiff_modelLift m).contMDiff.comp (contMDiff_modelChart m)
  have heq : (modelLift m ∘ modelChart m) = fun p : HyperboloidModel m => p.1 := by
    funext p; exact modelLift_modelChart m p
  rw [← heq]
  exact h

/-! ### The linear isometry `(M_ℝ, Q) ≅ (ℝ × ℝ^{rank+2}, t² − ‖v‖²)` -/

variable (D : Datum)

theorem coefficient_real_pos (i : Fin D.rank) : (0 : ℝ) < D.coefficient i :=
  Rat.cast_pos.mpr (D.positive i)

/-- Coordinates `((y, z), (x₀, x)) ↦ ((y+z)/2, ((y−z)/2, x₀, √cᵢ xᵢ))`, in plain functions. -/
def minkFun (m : RealM D) : ℝ × (Fin (D.rank + 2) → ℝ) :=
  ((m.1.1 + m.1.2) / 2, (Fin.cons ((m.1.1 - m.1.2) / 2)
    (Fin.cons m.2.1 (fun i => √(D.coefficient i : ℝ) * m.2.2 i) : Fin (D.rank + 1) → ℝ) :
      Fin (D.rank + 2) → ℝ))

/-- The inverse coordinates. -/
def minkInv (p : ℝ × (Fin (D.rank + 2) → ℝ)) : RealM D :=
  ((p.1 + p.2 0, p.1 - p.2 0), (p.2 (Fin.succ 0),
    fun i => p.2 i.succ.succ / √(D.coefficient i : ℝ)))

/-- The coordinate change as a linear equivalence onto `ℝ × (Fin (rank+2) → ℝ)`. -/
def minkFunEquiv : RealM D ≃ₗ[ℝ] ℝ × (Fin (D.rank + 2) → ℝ) where
  toFun := minkFun D
  invFun := minkInv D
  map_add' m m' := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [minkFun, Prod.fst_add, Prod.snd_add]; ring
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
        simp [minkFun] <;> ring
  map_smul' c m := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [minkFun, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
        simp [minkFun] <;> ring
  left_inv m := by
    have hc : ∀ i, √(D.coefficient i : ℝ) ≠ 0 := fun i =>
      (Real.sqrt_pos.mpr (coefficient_real_pos D i)).ne'
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (funext fun i => ?_)) <;>
      simp [minkFun, minkInv]
    · ring
    · ring
    · exact mul_div_cancel_left₀ _ (hc i)
  right_inv p := by
    have hc : ∀ i, √(D.coefficient i : ℝ) ≠ 0 := fun i =>
      (Real.sqrt_pos.mpr (coefficient_real_pos D i)).ne'
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [minkFun, minkInv] <;> ring
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · simp [minkFun, minkInv] <;> ring
      · simp [minkFun, minkInv]
      · have := hc k
        simp [minkFun, minkInv]
        field_simp

/-- **The linear isomorphism `L : M_ℝ ≃ ℝ × ℝ^{rank+2}`.** -/
def minkowskiEquiv : RealM D ≃ₗ[ℝ] MinkowskiSpace (D.rank + 2) :=
  (minkFunEquiv D).trans
    ((LinearEquiv.refl ℝ ℝ).prodCongr (WithLp.linearEquiv 2 ℝ (Fin (D.rank + 2) → ℝ)).symm)

theorem minkowskiEquiv_fst (m : RealM D) : (minkowskiEquiv D m).1 = (m.1.1 + m.1.2) / 2 := rfl

theorem minkowskiEquiv_symm_time (p : MinkowskiSpace (D.rank + 2)) :
    ((minkowskiEquiv D).symm p).1.1 + ((minkowskiEquiv D).symm p).1.2 = 2 * p.1 := by
  show (p.1 + _) + (p.1 - _) = _
  ring

theorem norm_sq_toLp {m : ℕ} (f : Fin m → ℝ) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (Fin m))‖ ^ 2 = ∑ i, f i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- **`L` is an isometry**: `t² − ‖v‖² = yz − nrd(x)`. -/
theorem minkowskiForm_equiv (m : RealM D) :
    minkowskiForm (D.rank + 2) (minkowskiEquiv D m) = realFormM D m := by
  have hc : ∀ i, √(D.coefficient i : ℝ) ^ 2 = D.coefficient i := fun i =>
    Real.sq_sqrt (coefficient_real_pos D i).le
  rw [minkowskiForm_apply, realFormM_apply, realVectorNorm_apply, realSmallForm_apply]
  show ((m.1.1 + m.1.2) / 2) ^ 2 - ‖(WithLp.toLp 2 (minkFun D m).2 :
    EuclideanSpace ℝ (Fin (D.rank + 2)))‖ ^ 2 = _
  rw [norm_sq_toLp]
  simp only [minkFun, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_pow, hc]
  ring

theorem minkowskiForm_equiv_symm (p : MinkowskiSpace (D.rank + 2)) :
    realFormM D ((minkowskiEquiv D).symm p) = minkowskiForm (D.rank + 2) p := by
  rw [← minkowskiForm_equiv, LinearEquiv.apply_symm_apply]

/-- **`(M_ℝ, Q) ≅ (ℝ × ℝ^{rank+2}, t² − ‖v‖²)`** as quadratic spaces. -/
def minkowskiIsometryEquiv :
    (realFormM D).IsometryEquiv (minkowskiForm (D.rank + 2)) :=
  { minkowskiEquiv D with map_app' := minkowskiForm_equiv D }

/-- `L` preserves the bilinear form `B` (`polar`). -/
theorem polar_minkowskiEquiv (m m' : RealM D) :
    QuadraticMap.polar (minkowskiForm (D.rank + 2)) (minkowskiEquiv D m) (minkowskiEquiv D m') =
      QuadraticMap.polar (realFormM D) m m' := by
  simp only [QuadraticMap.polar, ← map_add, minkowskiForm_equiv]

/-! ### The analytic diffeomorphism `ℋ_M ≅ ℍ^{rank+2}` -/

/-- `w ↦ L w`, `ℋ_M → ℍ^{rank+2}`. -/
def sheetToModel (w : UpperHyperboloid D) : HyperboloidModel (D.rank + 2) :=
  ⟨minkowskiEquiv D w.1, by rw [minkowskiForm_equiv]; exact w.2.1, by
    rw [minkowskiEquiv_fst]; have := w.2.2; linarith⟩

/-- `p ↦ L⁻¹ p`, `ℍ^{rank+2} → ℋ_M`. -/
def modelToSheet (p : HyperboloidModel (D.rank + 2)) : UpperHyperboloid D :=
  ⟨(minkowskiEquiv D).symm p.1, by rw [minkowskiForm_equiv_symm]; exact p.2.1, by
    rw [minkowskiEquiv_symm_time]; have := p.2.2; linarith⟩

theorem contDiff_minkowskiEquiv : ContDiff ℝ ω (minkowskiEquiv D) :=
  (minkowskiEquiv D).toContinuousLinearEquiv.contDiff

theorem contDiff_minkowskiEquiv_symm : ContDiff ℝ ω (minkowskiEquiv D).symm :=
  (minkowskiEquiv D).symm.toContinuousLinearEquiv.contDiff

/-- **`ℋ_M` is a copy of `ℍ^{n+1}`**: the restriction of the linear isometry `L` is a
real-analytic diffeomorphism `ℋ_M ≅ ℍ^{rank+2}` (`rank + 2 = n + 1`). -/
def sheetModelDiffeomorph :
    Diffeomorph 𝓘(ℝ, SheetModel D) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.rank + 2)))
      (UpperHyperboloid D) (HyperboloidModel (D.rank + 2)) ω where
  toEquiv :=
    { toFun := sheetToModel D
      invFun := modelToSheet D
      left_inv := fun w => Subtype.ext ((minkowskiEquiv D).symm_apply_apply w.1)
      right_inv := fun p => Subtype.ext ((minkowskiEquiv D).apply_symm_apply p.1) }
  contMDiff_toFun := by
    apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_modelChart (D.rank + 2))
    have h : ContDiff ℝ ω fun m : RealM D => (minkowskiEquiv D m).2 :=
      contDiff_snd.comp (contDiff_minkowskiEquiv D)
    exact h.contMDiff.comp (contMDiff_sheet_val D)
  contMDiff_invFun := by
    apply contMDiff_sheet_of_comp
    have h : ContDiff ℝ ω fun p : MinkowskiSpace (D.rank + 2) =>
        ((((minkowskiEquiv D).symm p).2, ((minkowskiEquiv D).symm p).1.1) : SheetModel D) :=
      (contDiff_snd.comp (contDiff_minkowskiEquiv_symm D)).prodMk
        (contDiff_fst.comp (contDiff_fst.comp (contDiff_minkowskiEquiv_symm D)))
    exact h.contMDiff.comp (contMDiff_model_val (D.rank + 2))

theorem sheetModelDiffeomorph_apply (w : UpperHyperboloid D) :
    (sheetModelDiffeomorph D w).1 = minkowskiEquiv D w.1 := rfl

theorem sheetModelDiffeomorph_symm_apply (p : HyperboloidModel (D.rank + 2)) :
    ((sheetModelDiffeomorph D).symm p).1 = (minkowskiEquiv D).symm p.1 := rfl

/-! ### The hyperbolic distance `cosh d = B` is preserved -/

/-- `cosh d(p, q) = B(p, q)` on `ℍ^m` (`B = polar / 2`). -/
def hypCoshModel {m : ℕ} (p q : HyperboloidModel m) : ℝ :=
  QuadraticMap.polar (minkowskiForm m) p.1 q.1 / 2

/-- `cosh d(w, w') = B(w, w')` on `ℋ_M`. -/
def hypCoshSheet (w w' : UpperHyperboloid D) : ℝ :=
  QuadraticMap.polar (realFormM D) w.1 w'.1 / 2

/-- The hyperbolic distance `d = arcosh B` on `ℍ^m`. -/
def hypDistModel {m : ℕ} (p q : HyperboloidModel m) : ℝ := Real.arcosh (hypCoshModel p q)

/-- The hyperbolic distance `d = arcosh B` on `ℋ_M`. -/
def hypDistSheet (w w' : UpperHyperboloid D) : ℝ := Real.arcosh (hypCoshSheet D w w')

theorem hypCosh_sheetModel (w w' : UpperHyperboloid D) :
    hypCoshModel (sheetModelDiffeomorph D w) (sheetModelDiffeomorph D w') =
      hypCoshSheet D w w' := by
  simp only [hypCoshModel, hypCoshSheet, sheetModelDiffeomorph_apply, polar_minkowskiEquiv]

/-- **The diffeomorphism `ℋ_M ≅ ℍ^{rank+2}` is an isometry for `d = arcosh B`.** -/
theorem hypDist_sheetModel (w w' : UpperHyperboloid D) :
    hypDistModel (sheetModelDiffeomorph D w) (sheetModelDiffeomorph D w') =
      hypDistSheet D w w' := by
  simp only [hypDistModel, hypDistSheet, hypCosh_sheetModel]

/-! ### Equivariance: `O⁺(M_ℝ, Q) ≅ O⁺(1, rank+2)` -/

theorem minkowski_time_ne_zero {m : ℕ} {p : MinkowskiSpace m} (hp : minkowskiForm m p = 1) :
    p.1 ≠ 0 := by
  intro h
  rw [minkowskiForm_apply, h] at hp
  nlinarith [sq_nonneg ‖p.2‖]

/-- The sheet-preserving isometries `O⁺(1, m)` of the Minkowski form. -/
def minkowskiSheetGroup (m : ℕ) : Subgroup (MinkowskiSpace m ≃ₗ[ℝ] MinkowskiSpace m) where
  carrier := {g | (∀ v, minkowskiForm m (g v) = minkowskiForm m v) ∧
    ∀ p, minkowskiForm m p = 1 → 0 < p.1 → 0 < (g p).1}
  one_mem' := ⟨fun _ => rfl, fun _ _ ht => ht⟩
  mul_mem' {g h} hg hh := ⟨fun v => by
      show minkowskiForm m (g (h v)) = _
      rw [hg.1, hh.1], fun p hp ht => by
      show 0 < (g (h p)).1
      exact hg.2 _ (by rw [hh.1, hp]) (hh.2 p hp ht)⟩
  inv_mem' {g} hg := by
    have hs : ∀ v, minkowskiForm m (g.symm v) = minkowskiForm m v := fun v => by
      have := hg.1 (g.symm v); rw [LinearEquiv.apply_symm_apply] at this; exact this.symm
    refine ⟨hs, fun p hp ht => ?_⟩
    show 0 < (g.symm p).1
    have hu : minkowskiForm m (g.symm p) = 1 := by rw [hs, hp]
    rcases lt_or_gt_of_ne (minkowski_time_ne_zero hu) with hneg | hpos
    · exfalso
      have hnu : minkowskiForm m (-g.symm p) = 1 := by rw [QuadraticMap.map_neg, hu]
      have hnt : 0 < (-g.symm p).1 := by simp only [Prod.fst_neg]; linarith
      have := hg.2 _ hnu hnt
      rw [map_neg, LinearEquiv.apply_symm_apply] at this
      simp only [Prod.fst_neg] at this
      linarith
    · exact hpos

/-- `O⁺(1, m)` acts on `ℍ^m`. -/
instance instMulActionModel (m : ℕ) : MulAction (minkowskiSheetGroup m) (HyperboloidModel m) where
  smul g p := ⟨(g : MinkowskiSpace m ≃ₗ[ℝ] MinkowskiSpace m) p.1, by rw [g.2.1, p.2.1],
    g.2.2 _ p.2.1 p.2.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem minkowskiSheetGroup_smul_val {m : ℕ} (g : minkowskiSheetGroup m) (p : HyperboloidModel m) :
    (g • p).1 = (g : MinkowskiSpace m ≃ₗ[ℝ] MinkowskiSpace m) p.1 := rfl

theorem conj_mem_minkowskiSheetGroup (g : sheetOrthogonalGroup D) :
    (minkowskiEquiv D).symm.trans ((g : RealM D ≃ₗ[ℝ] RealM D).trans (minkowskiEquiv D)) ∈
      minkowskiSheetGroup (D.rank + 2) := by
  refine ⟨fun v => ?_, fun p hp ht => ?_⟩
  · simp only [LinearEquiv.trans_apply]
    rw [minkowskiForm_equiv, g.2.1, minkowskiForm_equiv_symm]
  · simp only [LinearEquiv.trans_apply]
    rw [minkowskiEquiv_fst]
    have h1 : realFormM D ((minkowskiEquiv D).symm p) = 1 := by rw [minkowskiForm_equiv_symm, hp]
    have h2 : 0 < ((minkowskiEquiv D).symm p).1.1 + ((minkowskiEquiv D).symm p).1.2 := by
      rw [minkowskiEquiv_symm_time]; linarith
    have := g.2.2 _ h1 h2
    linarith

theorem conj_symm_mem_sheetOrthogonalGroup (h : minkowskiSheetGroup (D.rank + 2)) :
    (minkowskiEquiv D).trans
        ((h : MinkowskiSpace (D.rank + 2) ≃ₗ[ℝ] MinkowskiSpace (D.rank + 2)).trans
          (minkowskiEquiv D).symm) ∈ sheetOrthogonalGroup D := by
  refine ⟨fun v => ?_, fun w hw ht => ?_⟩
  · simp only [LinearEquiv.trans_apply]
    rw [minkowskiForm_equiv_symm, h.2.1, minkowskiForm_equiv]
  · simp only [LinearEquiv.trans_apply]
    rw [minkowskiEquiv_symm_time]
    have h1 : minkowskiForm (D.rank + 2) (minkowskiEquiv D w) = 1 := by
      rw [minkowskiForm_equiv, hw]
    have h2 : 0 < (minkowskiEquiv D w).1 := by rw [minkowskiEquiv_fst]; linarith
    have := h.2.2 _ h1 h2
    linarith

/-- **`O⁺(M_ℝ, Q) ≅ O⁺(1, rank+2)`**, `g ↦ L g L⁻¹`. -/
def sheetGroupEquiv : sheetOrthogonalGroup D ≃* minkowskiSheetGroup (D.rank + 2) where
  toFun g := ⟨_, conj_mem_minkowskiSheetGroup D g⟩
  invFun h := ⟨_, conj_symm_mem_sheetOrthogonalGroup D h⟩
  left_inv g := Subtype.ext (LinearEquiv.ext fun v => by simp)
  right_inv h := Subtype.ext (LinearEquiv.ext fun v => by simp)
  map_mul' g h := Subtype.ext (LinearEquiv.ext fun v => by
    show minkowskiEquiv D ((g : RealM D ≃ₗ[ℝ] RealM D) ((h : RealM D ≃ₗ[ℝ] RealM D)
        ((minkowskiEquiv D).symm v))) =
      minkowskiEquiv D ((g : RealM D ≃ₗ[ℝ] RealM D) ((minkowskiEquiv D).symm
        (minkowskiEquiv D ((h : RealM D ≃ₗ[ℝ] RealM D) ((minkowskiEquiv D).symm v)))))
    rw [LinearEquiv.symm_apply_apply])

theorem sheetGroupEquiv_apply (g : sheetOrthogonalGroup D) (v : MinkowskiSpace (D.rank + 2)) :
    ((sheetGroupEquiv D g : minkowskiSheetGroup (D.rank + 2)) :
        MinkowskiSpace (D.rank + 2) ≃ₗ[ℝ] MinkowskiSpace (D.rank + 2)) v =
      minkowskiEquiv D ((g : RealM D ≃ₗ[ℝ] RealM D) ((minkowskiEquiv D).symm v)) := rfl

/-- **The diffeomorphism is equivariant**: `Ψ(g • w) = (L g L⁻¹) • Ψ(w)`. -/
theorem sheetModelDiffeomorph_smul (g : sheetOrthogonalGroup D) (w : UpperHyperboloid D) :
    sheetModelDiffeomorph D (g • w) = sheetGroupEquiv D g • sheetModelDiffeomorph D w := by
  apply Subtype.ext
  rw [minkowskiSheetGroup_smul_val, sheetGroupEquiv_apply, sheetModelDiffeomorph_apply,
    sheetModelDiffeomorph_apply, LinearEquiv.symm_apply_apply]
  rfl

end RealLocus.Concrete

end

#print axioms RealLocus.Concrete.minkowskiIsometryEquiv
#print axioms RealLocus.Concrete.polar_minkowskiEquiv
#print axioms RealLocus.Concrete.instIsManifoldModel
#print axioms RealLocus.Concrete.sheetModelDiffeomorph
#print axioms RealLocus.Concrete.sheetModelDiffeomorph_apply
#print axioms RealLocus.Concrete.hypDist_sheetModel
#print axioms RealLocus.Concrete.sheetGroupEquiv
#print axioms RealLocus.Concrete.sheetModelDiffeomorph_smul
