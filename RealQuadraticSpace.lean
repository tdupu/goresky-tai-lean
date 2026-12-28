import QuadraticSpace
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# The real hyperboloid in the manuscript's quadratic space

These are the real coordinate forms obtained from the rational coefficients.
The upper sheet is selected by the positive time coordinate `y + z`.
-/

namespace RealLocus.Concrete

/-- Scalar and degree-one coordinates of a real Clifford vector. -/
abbrev RealVectorCoords (D : Datum) := ℝ × (Fin D.rank → ℝ)

/-- Real coordinates of `M`. -/
abbrev RealM (D : Datum) := (ℝ × ℝ) × RealVectorCoords D

/-- The real extension of the positive form `q`. -/
def realSmallForm (D : Datum) : QuadraticForm ℝ (Fin D.rank → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun i => (D.coefficient i : ℝ))

/-- The real extension of the reduced norm on Clifford vectors. -/
def realVectorNorm (D : Datum) : QuadraticForm ℝ (RealVectorCoords D) :=
  (QuadraticMap.sq : QuadraticForm ℝ ℝ).prod (realSmallForm D)

/-- The real extension of `Q(y,z,x) = yz - nrd(x)`. -/
def realFormM (D : Datum) : QuadraticForm ℝ (RealM D) :=
  (QuadraticMap.linMulLin (LinearMap.fst ℝ ℝ ℝ)
    (LinearMap.snd ℝ ℝ ℝ)).prod (-(realVectorNorm D))

/-- Real coordinates for `M̃_a`. -/
abbrev RealMtilde (D : Datum) := RealM D × ℝ

/-- The real form on `M̃_a`. -/
def realFormMtilde (D : Datum) (a : ℚ) : QuadraticForm ℝ (RealMtilde D) :=
  (realFormM D).prod ((a : ℝ) • (QuadraticMap.sq : QuadraticForm ℝ ℝ))

/-- Embed rational Clifford-vector coordinates in their real counterparts. -/
def vectorCoordsToReal (D : Datum) (x : VectorCoords D) : RealVectorCoords D :=
  ((x.1 : ℝ), fun i => (x.2 i : ℝ))

/-- Embed rational `M` coordinates in their real counterparts. -/
def MToReal (D : Datum) (m : M D) : RealM D :=
  (((m.1.1 : ℝ), (m.1.2 : ℝ)), vectorCoordsToReal D m.2)

/-- Embed rational `M̃_a` coordinates in their real counterparts. -/
def MtildeToReal (D : Datum) (v : Mtilde D) : RealMtilde D :=
  (MToReal D v.1, (v.2 : ℝ))

/-- The distinguished vector in the real quadratic space. -/
def realE (D : Datum) : RealMtilde D := (0, 1)

/-- The copy of the hyperboloid vector orthogonal to `e`. -/
def hyperboloidVector (D : Datum) (w : RealM D) : RealMtilde D := (w, 0)

theorem realSmallForm_apply (D : Datum) (w : Fin D.rank → ℝ) :
    realSmallForm D w = ∑ i, (D.coefficient i : ℝ) * w i ^ 2 := by
  simp [realSmallForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
    pow_two]

theorem realSmallForm_rat (D : Datum) (w : Fin D.rank → ℚ) :
    realSmallForm D (fun i => (w i : ℝ)) = (smallForm D w : ℝ) := by
  simp [realSmallForm_apply, smallForm, QuadraticMap.weightedSumSquares_apply,
    smul_eq_mul, pow_two]

theorem realSmallForm_nonneg (D : Datum) (w : Fin D.rank → ℝ) :
    0 ≤ realSmallForm D w := by
  rw [realSmallForm_apply]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (le_of_lt (Rat.cast_pos.mpr (D.positive i))) (sq_nonneg _)

theorem realVectorNorm_apply (D : Datum) (x : RealVectorCoords D) :
    realVectorNorm D x = x.1 ^ 2 + realSmallForm D x.2 := by
  simp [realVectorNorm, QuadraticMap.prod_apply, QuadraticMap.sq_apply, pow_two]

theorem realVectorNorm_rat (D : Datum) (x : VectorCoords D) :
    realVectorNorm D (vectorCoordsToReal D x) = (vectorNorm D x : ℝ) := by
  simp [realVectorNorm_apply, vectorNorm_apply, vectorCoordsToReal,
    realSmallForm_rat]

theorem realVectorNorm_nonneg (D : Datum) (x : RealVectorCoords D) :
    0 ≤ realVectorNorm D x := by
  rw [realVectorNorm_apply]
  exact add_nonneg (sq_nonneg _) (realSmallForm_nonneg D x.2)

theorem realFormM_apply (D : Datum) (m : RealM D) :
    realFormM D m = m.1.1 * m.1.2 - realVectorNorm D m.2 := by
  simp only [realFormM, QuadraticMap.prod_apply, QuadraticMap.linMulLin_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, neg_apply]
  ring

theorem realFormM_rat (D : Datum) (m : M D) :
    realFormM D (MToReal D m) = (formM D m : ℝ) := by
  simp [realFormM_apply, formM_apply, MToReal, realVectorNorm_rat,
    vectorNorm_apply]

theorem realFormMtilde_apply (D : Datum) (a : ℚ) (v : RealMtilde D) :
    realFormMtilde D a v = realFormM D v.1 + (a : ℝ) * v.2 ^ 2 := by
  simp only [realFormMtilde, QuadraticMap.prod_apply, QuadraticMap.sq_apply,
    smul_apply, smul_eq_mul]
  ring

theorem realFormMtilde_rat (D : Datum) (a : ℚ) (v : Mtilde D) :
    realFormMtilde D a (MtildeToReal D v) = (formMtilde D a v : ℝ) := by
  simp [realFormMtilde_apply, formMtilde_apply, MtildeToReal, realFormM_rat]

theorem realFormMtilde_e (D : Datum) (a : ℚ) :
    realFormMtilde D a (realE D) = (a : ℝ) := by
  simp [realE, realFormMtilde_apply]

/-- The component of the unit hyperboloid with positive time coordinate. -/
def UpperHyperboloid (D : Datum) :=
  {w : RealM D // realFormM D w = 1 ∧ 0 < w.1.1 + w.1.2}

/-- The point with `y = z = 1` and zero Clifford vector. -/
def hyperboloidBasepoint (D : Datum) : UpperHyperboloid D :=
  ⟨((1, 1), 0), by simp [realFormM_apply, realVectorNorm_apply], by norm_num⟩

/-- The quadratic form on the ordered plane spanned by `e` and a unit
hyperboloid vector is diagonal with entries `a` and `1`. -/
theorem realFormMtilde_plane (D : Datum) (a : ℚ)
    (w : UpperHyperboloid D) (s t : ℝ) :
    realFormMtilde D a (s • realE D + t • hyperboloidVector D w.1) =
      (a : ℝ) * s ^ 2 + t ^ 2 := by
  rw [realFormMtilde_apply]
  simp only [realE, hyperboloidVector, Prod.smul_mk, Prod.add_def,
    smul_zero, zero_add, add_zero]
  rw [QuadraticMap.map_smul]
  simp [w.2.1, smul_eq_mul]
  ring

theorem realFormMtilde_plane_pos (D : Datum) (a : ℚ) (ha : 0 < a)
    (w : UpperHyperboloid D) (s t : ℝ) (hst : s ≠ 0 ∨ t ≠ 0) :
    0 < realFormMtilde D a
      (s • realE D + t • hyperboloidVector D w.1) := by
  rw [realFormMtilde_plane]
  have ha' : (0 : ℝ) < a := Rat.cast_pos.mpr ha
  rcases hst with hs | ht
  · have hs' : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    nlinarith [sq_nonneg t]
  · have ht' : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    nlinarith [sq_nonneg s, mul_nonneg (le_of_lt ha') (sq_nonneg s)]

theorem UpperHyperboloid.y_pos (D : Datum) (w : UpperHyperboloid D) :
    0 < w.1.1.1 := by
  have hQ := w.2.1
  have ht := w.2.2
  rw [realFormM_apply] at hQ
  have hn := realVectorNorm_nonneg D w.1.2
  nlinarith

theorem UpperHyperboloid.z_pos (D : Datum) (w : UpperHyperboloid D) :
    0 < w.1.1.2 := by
  have hQ := w.2.1
  have ht := w.2.2
  rw [realFormM_apply] at hQ
  have hn := realVectorNorm_nonneg D w.1.2
  nlinarith

#print axioms realSmallForm_nonneg
#print axioms realFormMtilde_rat
#print axioms realFormMtilde_plane_pos
#print axioms UpperHyperboloid.y_pos
#print axioms UpperHyperboloid.z_pos

end RealLocus.Concrete
