import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# The rational quadratic space in the real-locus theorem

This file defines the spaces `M` and `M̃_a` from `latex/real-locus/gt-short.tex`
in scalar-plus-degree-one coordinates for the Clifford vectors.  The
identification of these coordinates with the Clifford submodule `Vec(C)`, and
the spin-group action, are separate bridges.
-/

namespace RealLocus.Concrete

open QuadraticMap

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

/-- The manuscript's positive form `q` on the degree-one coordinates. -/
structure Datum where
  rank : ℕ
  coefficient : Fin rank → ℚ
  positive : ∀ i, 0 < coefficient i

/-- `q(w) = ∑ᵢ dᵢ wᵢ²`. -/
def smallForm (D : Datum) : QuadraticForm ℚ (Fin D.rank → ℚ) :=
  weightedSumSquares ℚ D.coefficient

/-- Scalar and degree-one coordinates of a Clifford vector. -/
abbrev VectorCoords (D : Datum) := ℚ × (Fin D.rank → ℚ)

/-- The reduced norm on Clifford-vector coordinates: `r² + q(w)`. -/
def vectorNorm (D : Datum) : QuadraticForm ℚ (VectorCoords D) :=
  (sq : QuadraticForm ℚ ℚ).prod (smallForm D)

/-- Coordinates `(y,z,x)` of `M = ℚ² ⊕ Vec(C)`. -/
abbrev M (D : Datum) := (ℚ × ℚ) × VectorCoords D

/-- The hyperbolic-plane form `(y,z) ↦ yz`. -/
def hypYZ : QuadraticForm ℚ (ℚ × ℚ) :=
  linMulLin (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)

/-- `Q(y,z,x) = yz - nrd(x)` on `M`. -/
def formM (D : Datum) : QuadraticForm ℚ (M D) :=
  hypYZ.prod (-(vectorNorm D))

/-- Coordinates `(m,t)` of `M̃_a = M ⊥ ℚe`. -/
abbrev Mtilde (D : Datum) := M D × ℚ

/-- `Q̃_a(m,t) = Q(m) + a t²`. -/
def formMtilde (D : Datum) (a : ℚ) : QuadraticForm ℚ (Mtilde D) :=
  (formM D).prod (a • (sq : QuadraticForm ℚ ℚ))

/-- The vector `e` in the final orthogonal summand. -/
def e (D : Datum) : Mtilde D := (0, 1)

theorem vectorNorm_apply (D : Datum) (x : VectorCoords D) :
    vectorNorm D x = x.1 ^ 2 + smallForm D x.2 := by
  simp [vectorNorm, QuadraticMap.prod_apply, QuadraticMap.sq_apply, pow_two]

theorem formM_apply (D : Datum) (m : M D) :
    formM D m = m.1.1 * m.1.2 - (m.2.1 ^ 2 + smallForm D m.2.2) := by
  simp only [formM, QuadraticMap.prod_apply, QuadraticMap.linMulLin_apply,
    hypYZ, LinearMap.fst_apply, LinearMap.snd_apply, neg_apply, vectorNorm_apply]
  ring

theorem formMtilde_apply (D : Datum) (a : ℚ) (v : Mtilde D) :
    formMtilde D a v = formM D v.1 + a * v.2 ^ 2 := by
  simp only [formMtilde, QuadraticMap.prod_apply, QuadraticMap.sq_apply,
    smul_apply, smul_eq_mul]
  ring

theorem formMtilde_e (D : Datum) (a : ℚ) : formMtilde D a (e D) = a := by
  simp [e, formMtilde_apply]

/-- The copy of `M` in `M̃_a` has its original form, independently of `a`. -/
theorem formMtilde_inclusion (D : Datum) (a : ℚ) (m : M D) :
    formMtilde D a (m, 0) = formM D m := by
  simp [formMtilde_apply]

/-- The extra vector is orthogonal to the distinguished copy of `M`. -/
theorem formMtilde_add_e (D : Datum) (a : ℚ) (m : M D) (t : ℚ) :
    formMtilde D a ((m, 0) + t • e D) = formM D m + a * t ^ 2 := by
  simp [formMtilde_apply, e, Prod.smul_mk]

theorem smallForm_nondegenerate (D : Datum) : (smallForm D).Nondegenerate := by
  refine QuadraticMap.nondegenerate_weightedSumSquares_iff.mpr fun i => ?_
  exact isRegular_iff_ne_zero.mpr (ne_of_gt (D.positive i))

theorem hypYZ_nondegenerate : hypYZ.Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hxQ, h⟩ := QuadraticMap.mem_radical_iff'.mp hx
  have hy := h (0, 1)
  have hz := h (1, 0)
  change x.1 * x.2 = 0 at hxQ
  simp only [hypYZ, QuadraticMap.linMulLin_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, Prod.fst_add, Prod.snd_add, add_zero,
    zero_mul] at hy hz
  have h1 : x.1 = 0 := by nlinarith
  have h2 : x.2 = 0 := by nlinarith
  exact Prod.ext h1 h2

theorem vectorNorm_nondegenerate (D : Datum) : (vectorNorm D).Nondegenerate := by
  have hsq : (sq : QuadraticForm ℚ ℚ).Nondegenerate := by
    simpa only [one_smul] using
      (QuadraticMap.nondegenerate_smul_sq (one_ne_zero : (1 : ℚ) ≠ 0))
  exact hsq.prod (smallForm_nondegenerate D)

theorem formM_nondegenerate (D : Datum) : (formM D).Nondegenerate := by
  exact hypYZ_nondegenerate.prod
    ((QuadraticMap.nondegenerate_neg _).mpr (vectorNorm_nondegenerate D))

theorem formMtilde_nondegenerate (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    (formMtilde D a).Nondegenerate := by
  exact (formM_nondegenerate D).prod (QuadraticMap.nondegenerate_smul_sq ha)

end RealLocus.Concrete

#print axioms RealLocus.Concrete.formM_apply
#print axioms RealLocus.Concrete.formMtilde_e
#print axioms RealLocus.Concrete.formMtilde_add_e
#print axioms RealLocus.Concrete.formMtilde_nondegenerate
