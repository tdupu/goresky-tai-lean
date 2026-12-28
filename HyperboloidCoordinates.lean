import RealQuadraticSpace

/-!
# Coordinates on the positive hyperboloid sheet

The hyperboloid equation solves uniquely for `z` after choosing `y > 0` and
the Clifford-vector coordinate. This gives a concrete half-space chart.
-/

namespace RealLocus.Concrete

/-- Coordinates for the positive sheet: a real Clifford vector and a
positive `y` coordinate. -/
structure UpperHalfCoordinates (D : Datum) where
  x : RealVectorCoords D
  y : ℝ
  y_pos : 0 < y

/-- Extract the free coordinates from a point on the upper hyperboloid. -/
def hyperboloidToHalf (D : Datum) (w : UpperHyperboloid D) :
    UpperHalfCoordinates D where
  x := w.1.2
  y := w.1.1.1
  y_pos := UpperHyperboloid.y_pos D w

/-- Reconstruct `z` from `yz - nrd(x) = 1`. -/
noncomputable def halfToHyperboloid (D : Datum) (c : UpperHalfCoordinates D) :
    UpperHyperboloid D := by
  let z : ℝ := (1 + realVectorNorm D c.x) / c.y
  have hy : c.y ≠ 0 := ne_of_gt c.y_pos
  have hz : 0 < z := by
    dsimp [z]
    apply div_pos
    · have hn := realVectorNorm_nonneg D c.x
      linarith
    · exact c.y_pos
  refine ⟨((c.y, z), c.x), ?_, ?_⟩
  · rw [realFormM_apply]
    dsimp [z]
    field_simp
    ring
  · exact add_pos c.y_pos hz

theorem halfToHyperboloid_toHalf (D : Datum) (c : UpperHalfCoordinates D) :
    hyperboloidToHalf D (halfToHyperboloid D c) = c := by
  cases c
  rfl

theorem hyperboloidToHalf_halfTo (D : Datum) (w : UpperHyperboloid D) :
    halfToHyperboloid D (hyperboloidToHalf D w) = w := by
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · have hQ := w.2.1
      rw [realFormM_apply] at hQ
      have hy := UpperHyperboloid.y_pos D w
      dsimp [halfToHyperboloid, hyperboloidToHalf]
      field_simp
      nlinarith
  · rfl

/-- The upper hyperboloid is equivalent, as a set, to a vector space times
a positive real half-line. -/
noncomputable def hyperboloidEquivHalf (D : Datum) :
    UpperHyperboloid D ≃ UpperHalfCoordinates D where
  toFun := hyperboloidToHalf D
  invFun := halfToHyperboloid D
  left_inv := hyperboloidToHalf_halfTo D
  right_inv := halfToHyperboloid_toHalf D

#print axioms hyperboloidEquivHalf

end RealLocus.Concrete
