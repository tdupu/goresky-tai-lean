import HyperboloidTopology
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# The real-analytic structure on the hyperboloid sheet `ℋ_M`

`latex/real-locus/gt-short.tex`, §1.1 ("The hyperbolic space"). The sheet
`ℋ_M = {w ∈ M_ℝ : Q(w) = 1, y + z > 0}` (`UpperHyperboloid D`) is given the single global chart
`w = ((y, z), x) ↦ (x, y)` onto the open half-space `{(x, y) : y > 0}` of `V_ℝ × ℝ`
(`sheetChart`; HyperboloidTopology's `hyperboloidHomeomorph`). Its inverse is
`(x, y) ↦ ((y, (1 + nrd x)/y), x)` (`sheetLift`), a rational map, so this chart is the graph
chart of the analytic submanifold `ℋ_M ⊆ M_ℝ` (solving `Q = 1` for `z`).

## Main declarations

* `instChartedSpaceSheet`, `instIsManifoldSheet`: `ℋ_M` is a real-analytic (`ω`) manifold
  modelled on `𝓘(ℝ, V_ℝ × ℝ)`.
* `contMDiff_sheet_val`: the inclusion `ℋ_M → M_ℝ` is analytic.
* `contMDiff_sheet_smul`, `instContMDiffConstSMulSheet`: every sheet-preserving isometry of
  `(M_ℝ, Q)` (`sheetOrthogonalGroup`) acts analytically on `ℋ_M`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open scoped ContDiff Manifold
open Topology

namespace RealLocus.Concrete

variable (D : Datum)

/-- The model space `V_ℝ × ℝ` of `ℋ_M`. -/
abbrev SheetModel := RealVectorCoords D × ℝ

/-- The global chart `w = ((y, z), x) ↦ (x, y)` of `ℋ_M`. -/
def sheetChart (w : UpperHyperboloid D) : SheetModel D := (w.1.2, w.1.1.1)

/-- The inverse chart `(x, y) ↦ ((y, (1 + nrd x)/y), x)`, as a map to `M_ℝ`. -/
noncomputable def sheetLift (p : SheetModel D) : RealM D :=
  ((p.2, (1 + realVectorNorm D p.1) / p.2), p.1)

theorem isOpenEmbedding_sheetChart : IsOpenEmbedding (sheetChart D) := by
  have h1 : IsOpenEmbedding (Prod.map (id : RealVectorCoords D → RealVectorCoords D)
      (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) :=
    IsOpenEmbedding.id.prodMap isOpen_Ioi.isOpenEmbedding_subtypeVal
  exact h1.comp (hyperboloidHomeomorph D).isOpenEmbedding

theorem sheetChart_pos (w : UpperHyperboloid D) : 0 < (sheetChart D w).2 :=
  UpperHyperboloid.y_pos D w

theorem sheetLift_sheetChart (w : UpperHyperboloid D) : sheetLift D (sheetChart D w) = w.1 :=
  congrArg Subtype.val (hyperboloidToHalf_halfTo D w)

/-- The point of `ℋ_M` with chart coordinates `(x, y)`, `y > 0`. -/
noncomputable def sheetOfCoords (p : SheetModel D) (hp : 0 < p.2) : UpperHyperboloid D :=
  prodToHyperboloid D (p.1, ⟨p.2, hp⟩)

theorem sheetChart_sheetOfCoords (p : SheetModel D) (hp : 0 < p.2) :
    sheetChart D (sheetOfCoords D p hp) = p := rfl

theorem range_sheetChart : Set.range (sheetChart D) = {p | 0 < p.2} := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    exact sheetChart_pos D w
  · intro hp
    exact ⟨sheetOfCoords D p hp, rfl⟩

instance instNonemptySheet : Nonempty (UpperHyperboloid D) := ⟨hyperboloidBasepoint D⟩

/-- `ℋ_M` is charted on `V_ℝ × ℝ` by `sheetChart`. -/
noncomputable instance instChartedSpaceSheet : ChartedSpace (SheetModel D) (UpperHyperboloid D) :=
  (isOpenEmbedding_sheetChart D).singletonChartedSpace

/-- **`ℋ_M` is a real-analytic manifold.** -/
instance instIsManifoldSheet : IsManifold 𝓘(ℝ, SheetModel D) ω (UpperHyperboloid D) :=
  (isOpenEmbedding_sheetChart D).isManifold_singleton

theorem chartAt_sheet (w : UpperHyperboloid D) :
    ⇑(chartAt (SheetModel D) w) = sheetChart D := rfl

/-! ### Analytic maps out of and into `ℋ_M` -/

theorem contDiff_realVectorNorm : ContDiff ℝ ω fun x : RealVectorCoords D => realVectorNorm D x := by
  have h : (fun x : RealVectorCoords D => realVectorNorm D x) =
      fun x => x.1 ^ 2 + ∑ i, (D.coefficient i : ℝ) * x.2 i ^ 2 := by
    funext x; rw [realVectorNorm_apply, realSmallForm_apply]
  rw [h]
  fun_prop

theorem contDiffOn_sheetLift : ContDiffOn ℝ ω (sheetLift D) {p | 0 < p.2} := by
  have hN := contDiff_realVectorNorm D
  have hz : ContDiffOn ℝ ω (fun p : SheetModel D => (1 + realVectorNorm D p.1) / p.2)
      {p | 0 < p.2} :=
    (contDiff_const.add (hN.comp contDiff_fst)).contDiffOn.div contDiff_snd.contDiffOn
      (fun p hp => ne_of_gt hp)
  exact (contDiff_snd.contDiffOn.prodMk hz).prodMk contDiff_fst.contDiffOn

/-- The chart is analytic (it is the chart). -/
theorem contMDiff_sheetChart :
    ContMDiff 𝓘(ℝ, SheetModel D) 𝓘(ℝ, SheetModel D) ω (sheetChart D) :=
  contMDiff_isOpenEmbedding (isOpenEmbedding_sheetChart D)

/-- **The inclusion `ℋ_M → M_ℝ` is analytic.** -/
theorem contMDiff_sheet_val :
    ContMDiff 𝓘(ℝ, SheetModel D) 𝓘(ℝ, RealM D) ω (fun w : UpperHyperboloid D => w.1) := by
  have h := (contDiffOn_sheetLift D).contMDiffOn.comp_contMDiff (contMDiff_sheetChart D)
    (fun w => sheetChart_pos D w)
  have heq : (sheetLift D ∘ sheetChart D) = fun w : UpperHyperboloid D => w.1 := by
    funext w; exact sheetLift_sheetChart D w
  rw [← heq]
  exact h

/-- A map into `ℋ_M` is analytic once its chart coordinates are. -/
theorem contMDiff_sheet_of_comp {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {f : M' → UpperHyperboloid D}
    (hf : ContMDiff I' 𝓘(ℝ, SheetModel D) ω (sheetChart D ∘ f)) :
    ContMDiff I' 𝓘(ℝ, SheetModel D) ω f :=
  ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_sheetChart D) hf

/-! ### The action of the sheet-preserving orthogonal group is analytic -/

/-- The action of `g` in the chart: `(x, y) ↦ (x', y')` with `((y', z'), x') = g ((y, z), x)`. -/
noncomputable def sheetAct (g : sheetOrthogonalGroup D) (p : SheetModel D) : SheetModel D :=
  ((sheetGroupToCLM D g (sheetLift D p)).2, (sheetGroupToCLM D g (sheetLift D p)).1.1)

theorem sheetChart_smul (g : sheetOrthogonalGroup D) (w : UpperHyperboloid D) :
    sheetChart D (g • w) = sheetAct D g (sheetChart D w) := by
  simp only [sheetAct, sheetLift_sheetChart]
  rfl

theorem contDiffOn_sheetAct (g : sheetOrthogonalGroup D) :
    ContDiffOn ℝ ω (sheetAct D g) {p | 0 < p.2} := by
  have h := (sheetGroupToCLM D g).contDiff.comp_contDiffOn (contDiffOn_sheetLift D)
  exact (contDiff_snd.comp_contDiffOn h).prodMk
    (contDiff_fst.comp_contDiffOn (contDiff_fst.comp_contDiffOn h))

/-- **Each sheet-preserving isometry acts analytically on `ℋ_M`.** -/
theorem contMDiff_sheet_smul (g : sheetOrthogonalGroup D) :
    ContMDiff 𝓘(ℝ, SheetModel D) 𝓘(ℝ, SheetModel D) ω (fun w : UpperHyperboloid D => g • w) := by
  apply contMDiff_sheet_of_comp
  have hR := (contDiffOn_sheetAct D g).contMDiffOn.comp_contMDiff (contMDiff_sheetChart D)
    (fun w => sheetChart_pos D w)
  have heq : (sheetChart D ∘ fun w : UpperHyperboloid D => g • w) =
      sheetAct D g ∘ sheetChart D := by
    funext w; exact sheetChart_smul D g w
  rw [heq]
  exact hR

instance instContMDiffConstSMulSheet :
    ContMDiffConstSMul 𝓘(ℝ, SheetModel D) ω (sheetOrthogonalGroup D) (UpperHyperboloid D) :=
  ⟨contMDiff_sheet_smul D⟩

end RealLocus.Concrete

#print axioms RealLocus.Concrete.instIsManifoldSheet
#print axioms RealLocus.Concrete.contMDiff_sheet_val
#print axioms RealLocus.Concrete.contMDiff_sheet_smul
