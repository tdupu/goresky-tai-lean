import HyperboloidCoordinates
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Topology of the positive hyperboloid sheet

The sheet `ℍ_M = {w ∈ M_ℝ : Q(w) = 1, y + z > 0}` (gt-short.tex §1.1, "The hyperbolic
space") carries the subspace topology from the finite-dimensional real space `M_ℝ`.

* `hyperboloidHomeomorph`: `ℍ_M ≃ₜ V_ℝ × (0, ∞)`, where `V_ℝ = ℝ × ℝ^rank` are the real
  Clifford-vector coordinates. Hence `ℍ_M` is homeomorphic to an open subset of
  `ℝ^(rank + 2)`.
* `hyperboloidEquivHalf_homeomorph`: the coordinate equivalence of
  `HyperboloidCoordinates.lean` is a homeomorphism for the matching topology on
  `UpperHalfCoordinates`.
* `ℍ_M` is connected, locally compact and Hausdorff.
* `sheetOrthogonalGroup`: the isometries of `(M_ℝ, Q)` that map the sheet into itself
  form a subgroup (they automatically map it onto itself), and it acts continuously on
  `ℍ_M`, jointly continuously for the operator-norm topology on the group.
-/

namespace RealLocus.Concrete

open Topology

/-- The positive-time unit sheet as a subset of `M_ℝ`. -/
def hyperboloidSheet (D : Datum) : Set (RealM D) :=
  {w | realFormM D w = 1 ∧ 0 < w.1.1 + w.1.2}

/-- The time coordinate `y + z`. -/
def timeCoord (D : Datum) (w : RealM D) : ℝ := w.1.1 + w.1.2

/-- Subspace topology on the sheet. -/
instance (D : Datum) : TopologicalSpace (UpperHyperboloid D) :=
  inferInstanceAs (TopologicalSpace {w : RealM D // realFormM D w = 1 ∧ 0 < w.1.1 + w.1.2})

instance (D : Datum) : T2Space (UpperHyperboloid D) :=
  inferInstanceAs (T2Space {w : RealM D // realFormM D w = 1 ∧ 0 < w.1.1 + w.1.2})

theorem continuous_upperHyperboloid_val (D : Datum) :
    Continuous (fun w : UpperHyperboloid D => w.1) :=
  continuous_subtypeVal

theorem continuous_realVectorNorm (D : Datum) :
    Continuous (fun x : RealVectorCoords D => realVectorNorm D x) := by
  have h : (fun x : RealVectorCoords D => realVectorNorm D x) =
      fun x => x.1 ^ 2 + ∑ i, (D.coefficient i : ℝ) * x.2 i ^ 2 := by
    funext x; rw [realVectorNorm_apply, realSmallForm_apply]
  rw [h]
  fun_prop

/-- `ℍ_M` to `V_ℝ × (0, ∞)`, `w ↦ (x, y)`. -/
def hyperboloidToProd (D : Datum) (w : UpperHyperboloid D) :
    RealVectorCoords D × Set.Ioi (0 : ℝ) :=
  (w.1.2, ⟨w.1.1.1, UpperHyperboloid.y_pos D w⟩)

/-- `V_ℝ × (0, ∞)` to `ℍ_M`, `(x, y) ↦ (y, (1 + nrd x)/y, x)`. -/
noncomputable def prodToHyperboloid (D : Datum)
    (p : RealVectorCoords D × Set.Ioi (0 : ℝ)) : UpperHyperboloid D :=
  halfToHyperboloid D ⟨p.1, p.2.1, p.2.2⟩

/-- The sheet is homeomorphic to `V_ℝ × (0, ∞)`. -/
noncomputable def hyperboloidHomeomorph (D : Datum) :
    UpperHyperboloid D ≃ₜ RealVectorCoords D × Set.Ioi (0 : ℝ) where
  toFun := hyperboloidToProd D
  invFun := prodToHyperboloid D
  left_inv w := hyperboloidToHalf_halfTo D w
  right_inv p := by rcases p with ⟨x, y, hy⟩; rfl
  continuous_toFun := by
    unfold hyperboloidToProd
    have hv := continuous_upperHyperboloid_val D
    refine Continuous.prodMk (continuous_snd.comp hv) ?_
    exact Continuous.subtype_mk (continuous_fst.comp (continuous_fst.comp hv)) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hy : Continuous (fun p : RealVectorCoords D × Set.Ioi (0 : ℝ) => (p.2 : ℝ)) :=
      continuous_subtypeVal.comp continuous_snd
    have hN : Continuous (fun p : RealVectorCoords D × Set.Ioi (0 : ℝ) =>
        realVectorNorm D p.1) := (continuous_realVectorNorm D).comp continuous_fst
    refine Continuous.prodMk (Continuous.prodMk hy ?_) continuous_fst
    exact (continuous_const.add hN).div hy (fun p => ne_of_gt p.2.2)

/-- Topology on `UpperHalfCoordinates` transported from `V_ℝ × (0, ∞)`. -/
def halfCoordsEquivProd (D : Datum) :
    UpperHalfCoordinates D ≃ RealVectorCoords D × Set.Ioi (0 : ℝ) where
  toFun c := (c.x, ⟨c.y, c.y_pos⟩)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (D : Datum) : TopologicalSpace (UpperHalfCoordinates D) :=
  TopologicalSpace.induced (halfCoordsEquivProd D) inferInstance

/-- `UpperHalfCoordinates` is homeomorphic to `V_ℝ × (0, ∞)`. -/
def halfCoordsHomeomorph (D : Datum) :
    UpperHalfCoordinates D ≃ₜ RealVectorCoords D × Set.Ioi (0 : ℝ) :=
  (halfCoordsEquivProd D).toHomeomorphOfIsInducing ⟨rfl⟩

/-- The coordinate equivalence `hyperboloidEquivHalf` as a homeomorphism. -/
noncomputable def hyperboloidHomeomorphHalf (D : Datum) :
    UpperHyperboloid D ≃ₜ UpperHalfCoordinates D :=
  (hyperboloidHomeomorph D).trans (halfCoordsHomeomorph D).symm

theorem hyperboloidHomeomorphHalf_toEquiv (D : Datum) :
    (hyperboloidHomeomorphHalf D).toEquiv = hyperboloidEquivHalf D := by
  ext w; rfl

/-- The equivalence of `HyperboloidCoordinates.lean` is continuous with continuous
inverse. -/
theorem hyperboloidEquivHalf_homeomorph (D : Datum) :
    Continuous (hyperboloidEquivHalf D) ∧ Continuous (hyperboloidEquivHalf D).symm := by
  rw [← hyperboloidHomeomorphHalf_toEquiv]
  exact ⟨(hyperboloidHomeomorphHalf D).continuous,
    (hyperboloidHomeomorphHalf D).symm.continuous⟩

/-! ## Topological properties -/

instance (D : Datum) : ConnectedSpace (UpperHyperboloid D) := by
  have : ConnectedSpace (Set.Ioi (0 : ℝ)) := Subtype.connectedSpace isConnected_Ioi
  exact (hyperboloidHomeomorph D).symm.surjective.connectedSpace
    (hyperboloidHomeomorph D).symm.continuous

instance (D : Datum) : LocallyCompactSpace (UpperHyperboloid D) := by
  have : LocallyCompactSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  exact (hyperboloidHomeomorph D).isClosedEmbedding.locallyCompactSpace

theorem upperHyperboloid_connected (D : Datum) : ConnectedSpace (UpperHyperboloid D) :=
  inferInstance

theorem upperHyperboloid_locallyCompact (D : Datum) :
    LocallyCompactSpace (UpperHyperboloid D) := inferInstance

theorem upperHyperboloid_t2 (D : Datum) : T2Space (UpperHyperboloid D) := inferInstance

/-- `V_ℝ × (0, ∞)` is an open subset of `V_ℝ × ℝ ≅ ℝ^(rank+2)`. -/
theorem isOpen_halfSpace (D : Datum) :
    IsOpen {p : RealVectorCoords D × ℝ | 0 < p.2} :=
  isOpen_lt continuous_const continuous_snd

theorem finrank_halfSpaceAmbient (D : Datum) :
    Module.finrank ℝ (RealVectorCoords D × ℝ) = D.rank + 2 := by
  simp [RealVectorCoords, Module.finrank_prod]
  omega

/-! ## The orthogonal group and its sheet-preserving subgroup -/

/-- The real orthogonal group `O(M_ℝ, Q)`. -/
def realOrthogonalGroup (D : Datum) : Subgroup (RealM D ≃ₗ[ℝ] RealM D) where
  carrier := {g | ∀ v, realFormM D (g v) = realFormM D v}
  one_mem' v := rfl
  mul_mem' {g h} hg hh v := by
    rw [LinearEquiv.mul_apply, hg, hh]
  inv_mem' {g} hg v := by
    have := hg (g.symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm

/-- A vector with `Q(v) = 1` has nonzero time coordinate. -/
theorem timeCoord_ne_zero_of_form_eq_one (D : Datum) (v : RealM D)
    (hv : realFormM D v = 1) : v.1.1 + v.1.2 ≠ 0 := by
  intro h
  rw [realFormM_apply] at hv
  have hn := realVectorNorm_nonneg D v.2
  have hz : v.1.2 = -v.1.1 := by linarith
  rw [hz] at hv
  nlinarith [sq_nonneg v.1.1]

/-- `g` maps the positive sheet into itself. -/
def PreservesSheet (D : Datum) (g : RealM D ≃ₗ[ℝ] RealM D) : Prop :=
  ∀ w, realFormM D w = 1 → 0 < w.1.1 + w.1.2 → 0 < (g w).1.1 + (g w).1.2

/-- An isometry mapping the sheet into itself has inverse mapping it into itself. -/
theorem preservesSheet_symm (D : Datum) (g : RealM D ≃ₗ[ℝ] RealM D)
    (hg : g ∈ realOrthogonalGroup D) (hs : PreservesSheet D g) :
    PreservesSheet D g.symm := by
  intro w hw ht
  have hu : realFormM D (g.symm w) = 1 := by
    have := hg (g.symm w); rw [LinearEquiv.apply_symm_apply] at this; rw [← this, hw]
  rcases lt_or_gt_of_ne (timeCoord_ne_zero_of_form_eq_one D _ hu) with hneg | hpos
  · exfalso
    have hnu : realFormM D (-g.symm w) = 1 := by rw [QuadraticMap.map_neg, hu]
    have hnt : 0 < (-g.symm w).1.1 + (-g.symm w).1.2 := by
      simp only [Prod.fst_neg, Prod.snd_neg]; linarith
    have := hs _ hnu hnt
    rw [map_neg, LinearEquiv.apply_symm_apply] at this
    simp only [Prod.fst_neg, Prod.snd_neg] at this
    linarith
  · exact hpos

/-- The subgroup of `O(M_ℝ, Q)` preserving the positive sheet. -/
def sheetOrthogonalGroup (D : Datum) : Subgroup (RealM D ≃ₗ[ℝ] RealM D) where
  carrier := {g | g ∈ realOrthogonalGroup D ∧ PreservesSheet D g}
  one_mem' := ⟨(realOrthogonalGroup D).one_mem, fun _ _ ht => ht⟩
  mul_mem' {g h} hg hh := ⟨(realOrthogonalGroup D).mul_mem hg.1 hh.1,
    fun w hw ht => by
      rw [LinearEquiv.mul_apply]
      exact hg.2 _ (by rw [hh.1, hw]) (hh.2 w hw ht)⟩
  inv_mem' {g} hg := ⟨(realOrthogonalGroup D).inv_mem hg.1,
    preservesSheet_symm D g hg.1 hg.2⟩

/-- A sheet-preserving isometry maps the sheet onto itself. -/
theorem sheetOrthogonalGroup_image (D : Datum) (g : sheetOrthogonalGroup D) :
    (g : RealM D ≃ₗ[ℝ] RealM D) '' hyperboloidSheet D = hyperboloidSheet D := by
  ext v
  constructor
  · rintro ⟨w, ⟨hw, ht⟩, rfl⟩
    exact ⟨by rw [g.2.1, hw], g.2.2 w hw ht⟩
  · intro ⟨hv, ht⟩
    have hi := (sheetOrthogonalGroup D).inv_mem g.2
    refine ⟨(g : RealM D ≃ₗ[ℝ] RealM D).symm v, ⟨?_, hi.2 v hv ht⟩, by simp⟩
    rw [show (g : RealM D ≃ₗ[ℝ] RealM D).symm v = ((g : RealM D ≃ₗ[ℝ] RealM D)⁻¹) v
      from rfl, hi.1, hv]

/-- The action of the sheet-preserving group on `ℍ_M`. -/
instance (D : Datum) : MulAction (sheetOrthogonalGroup D) (UpperHyperboloid D) where
  smul g w := ⟨(g : RealM D ≃ₗ[ℝ] RealM D) w.1, by rw [g.2.1, w.2.1],
    g.2.2 w.1 w.2.1 w.2.2⟩
  one_smul w := rfl
  mul_smul g h w := rfl

theorem sheetOrthogonalGroup_smul_val (D : Datum) (g : sheetOrthogonalGroup D)
    (w : UpperHyperboloid D) : (g • w).1 = (g : RealM D ≃ₗ[ℝ] RealM D) w.1 := rfl

/-- The underlying continuous linear map of an element (automatic in finite dimension). -/
noncomputable def sheetGroupToCLM (D : Datum) (g : sheetOrthogonalGroup D) :
    RealM D →L[ℝ] RealM D :=
  LinearMap.toContinuousLinearMap ((g : RealM D ≃ₗ[ℝ] RealM D) : RealM D →ₗ[ℝ] RealM D)

/-- Topology on the group induced from the operator-norm topology. -/
noncomputable instance (D : Datum) : TopologicalSpace (sheetOrthogonalGroup D) :=
  TopologicalSpace.induced (sheetGroupToCLM D) inferInstance

/-- The action on `ℍ_M` is jointly continuous. -/
instance (D : Datum) : ContinuousSMul (sheetOrthogonalGroup D) (UpperHyperboloid D) := by
  constructor
  apply Continuous.subtype_mk
  have h0 : Continuous (sheetGroupToCLM D) := continuous_induced_dom
  have h1 : Continuous (fun p : sheetOrthogonalGroup D × UpperHyperboloid D =>
      sheetGroupToCLM D p.1) := h0.comp continuous_fst
  have h2 : Continuous (fun p : sheetOrthogonalGroup D × UpperHyperboloid D => p.2.1) :=
    continuous_subtypeVal.comp continuous_snd
  exact h1.clm_apply h2

/-- Each element acts by a homeomorphism of `ℍ_M`. -/
theorem sheetOrthogonalGroup_continuous_smul (D : Datum) (g : sheetOrthogonalGroup D) :
    Continuous (fun w : UpperHyperboloid D => g • w) :=
  continuous_const_smul g

#print axioms hyperboloidHomeomorph
#print axioms hyperboloidEquivHalf_homeomorph
#print axioms upperHyperboloid_connected
#print axioms upperHyperboloid_locallyCompact
#print axioms upperHyperboloid_t2
#print axioms finrank_halfSpaceAmbient
#print axioms sheetOrthogonalGroup_image
#print axioms sheetOrthogonalGroup_continuous_smul

end RealLocus.Concrete
