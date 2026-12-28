import RealQuadraticSpace
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Signatures of the real quadratic spaces

This uses Tau Ceti's signature theorems, including additivity for orthogonal
products, to verify the signatures claimed in the manuscript.
-/

namespace RealLocus.Concrete

open QuadraticMap

noncomputable local instance : Invertible (2 : ℝ) :=
  invertibleOfNonzero (by norm_num)

private noncomputable def realHypYZ : QuadraticForm ℝ (ℝ × ℝ) :=
  linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

private theorem realHypYZ_nondegenerate : realHypYZ.Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hxQ, h⟩ := QuadraticMap.mem_radical_iff'.mp hx
  have hy := h (0, 1)
  have hz := h (1, 0)
  change x.1 * x.2 = 0 at hxQ
  simp only [realHypYZ, QuadraticMap.linMulLin_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, Prod.fst_add, Prod.snd_add, add_zero,
    zero_mul] at hy hz
  have h1 : x.1 = 0 := by nlinarith
  have h2 : x.2 = 0 := by nlinarith
  exact Prod.ext h1 h2

private theorem realHypYZ_sigPos : sigPos realHypYZ = 1 := by
  have hp : sigPos realHypYZ ≠ 0 := by
    intro h
    have hnonpos := (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero realHypYZ).mpr h
    have hbad := hnonpos (1, 1)
    norm_num [realHypYZ, QuadraticMap.linMulLin_apply] at hbad
  have hn : sigNeg realHypYZ ≠ 0 := by
    intro h
    have hnonneg := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero realHypYZ).mpr h
    have hbad := hnonneg (1, -1)
    norm_num [realHypYZ, QuadraticMap.linMulLin_apply] at hbad
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    realHypYZ realHypYZ_nondegenerate
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim] at hsum
  omega

private theorem realHypYZ_sigNeg : sigNeg realHypYZ = 1 := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    realHypYZ realHypYZ_nondegenerate
  rw [realHypYZ_sigPos] at hsum
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim] at hsum
  omega

private theorem realSmallForm_nondegenerate (D : Datum) :
    (realSmallForm D).Nondegenerate := by
  refine QuadraticMap.nondegenerate_weightedSumSquares_iff.mpr fun i => ?_
  exact isRegular_iff_ne_zero.mpr
    (ne_of_gt (Rat.cast_pos.mpr (D.positive i)))

private theorem realVectorNorm_nondegenerate (D : Datum) :
    (realVectorNorm D).Nondegenerate := by
  have hsq : (sq : QuadraticForm ℝ ℝ).Nondegenerate := by
    simpa only [one_smul] using
      (QuadraticMap.nondegenerate_smul_sq (one_ne_zero : (1 : ℝ) ≠ 0))
  exact hsq.prod (realSmallForm_nondegenerate D)

private theorem realVectorNorm_sigNeg (D : Datum) :
    sigNeg (realVectorNorm D) = 0 :=
  (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mp
    (realVectorNorm_nonneg D)

private theorem realVectorNorm_sigPos (D : Datum) :
    sigPos (realVectorNorm D) = D.rank + 1 := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    (realVectorNorm D) (realVectorNorm_nondegenerate D)
  rw [realVectorNorm_sigNeg, add_zero] at hsum
  simp [RealVectorCoords, Module.finrank_prod] at hsum
  omega

private theorem realSq_sigNeg :
    sigNeg (sq : QuadraticForm ℝ ℝ) = 0 := by
  apply (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mp
  intro x
  simpa [QuadraticMap.sq_apply, pow_two] using (sq_nonneg x)

private theorem realSq_sigPos :
    sigPos (sq : QuadraticForm ℝ ℝ) = 1 := by
  have hsq : (sq : QuadraticForm ℝ ℝ).Nondegenerate := by
    simpa only [one_smul] using
      (QuadraticMap.nondegenerate_smul_sq (one_ne_zero : (1 : ℝ) ≠ 0))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hsq
  simpa [realSq_sigNeg] using hsum

/-- The real form on `M` has signature `(1, rank + 2)`. -/
theorem realFormM_signature (D : Datum) :
    sigPos (realFormM D) = 1 ∧
    sigNeg (realFormM D) = D.rank + 2 := by
  have hform : realFormM D = realHypYZ.prod (-(realVectorNorm D)) := rfl
  rw [hform]
  constructor
  · rw [QuadraticForm.sigPos_prod, sigPos_neg,
      realHypYZ_sigPos, realVectorNorm_sigNeg]
  · rw [QuadraticForm.sigNeg_prod, sigNeg_neg,
      realHypYZ_sigNeg, realVectorNorm_sigPos]
    omega

/-- For `a > 0`, the real form on `M̃_a` has signature `(2, rank + 2)`. -/
theorem realFormMtilde_signature (D : Datum) (a : ℚ) (ha : 0 < a) :
    sigPos (realFormMtilde D a) = 2 ∧
    sigNeg (realFormMtilde D a) = D.rank + 2 := by
  have ha' : (0 : ℝ) < a := Rat.cast_pos.mpr ha
  unfold realFormMtilde
  constructor
  · rw [QuadraticForm.sigPos_prod, QuadraticForm.sigPos_smul_of_pos _ ha',
      realSq_sigPos, (realFormM_signature D).1]
  · rw [QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_smul_of_pos _ ha',
      realSq_sigNeg, (realFormM_signature D).2]

#print axioms realFormM_signature
#print axioms realFormMtilde_signature

end RealLocus.Concrete
