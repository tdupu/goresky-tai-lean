import QuadraticSpace
import CliffordVectorBridge
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy
import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import TauCeti.NumberTheory.QuadraticForm.Global.Rat
import TauCeti.Algebra.Quaternion.SplittingCriterion

/-!
# The Witt index of `M̃_a` (Theorem 1.3(3) of `latex/real-locus/gt-short.tex`)

`M̃_a = ℚ² ⊥ (Vec(C), -nrd) ⊥ ⟨a⟩`. We use Tau Ceti's Witt index
`TauCeti.RegularFormClass.wittIndex` of the isometry class `formClass` of the regular form
`Q̃_a`: the number of hyperbolic planes in its Witt decomposition.

Here `n = D.rank + 1 = dim Vec(C)` (the manuscript's `q` lives on `ℚ^{n-1}`).

* `wittIndex_formMtilde_le_two`: the Witt index is at most `2`, for every `a ≠ 0`.
* `wittIndex_formMtilde_eq_two_iff`: it is `2` iff `a = r² + q(w)` for rational `(r,w)`, and
  `wittIndex_formMtilde_eq_two_iff_exists_nrd`: iff `a = nrd(x)` for a literal Clifford vector
  `x ∈ Vec(C)`.
* `wittIndex_formMtilde_eq_two_of_three_le_rank`: for `n ≥ 4` and `a > 0` this always holds,
  by the Hasse–Minkowski theorem (Tau Ceti `QuadraticForm.not_anisotropic_of_isLocallyIsotropic`).
* `wittIndex_quadDatum_eq_two_iff_split`: for `n = 2`, `q = ⟨-d⟩`, `d < 0`, it holds iff
  `a = u² - d v²` has a rational solution iff `ℍ[ℚ, d, a] ≅ M₂(ℚ)` (Tau Ceti's splitting
  criterion `TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_tfae`).

The manuscript's appeal to Witt cancellation is replaced by the uniqueness of the Witt
decomposition (Tau Ceti `TauCeti.eq_of_nsmul_hyperbolicClass_add_eq`, which rests on Tau Ceti's
Witt cancellation `TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation`).
-/

namespace RealLocus.Concrete

open QuadraticMap TauCeti
open scoped Quaternion

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

theorem smallForm_apply' (D : Datum) (w : Fin D.rank → ℚ) :
    smallForm D w = ∑ i, D.coefficient i * (w i * w i) := by
  simp [smallForm, weightedSumSquares_apply, smul_eq_mul]

/-- The reduced norm on `Vec(C)` is anisotropic (it is positive definite). -/
theorem vectorNorm_anisotropic (D : Datum) : (vectorNorm D).Anisotropic := by
  intro x hx
  rw [vectorNorm_apply, smallForm_apply'] at hx
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ D.coefficient j * (x.2 j * x.2 j) :=
    fun j _ => mul_nonneg (D.positive j).le (mul_self_nonneg _)
  have hs : 0 ≤ ∑ i, D.coefficient i * (x.2 i * x.2 i) := Finset.sum_nonneg hnn
  have hr : x.1 = 0 := by nlinarith [sq_nonneg x.1]
  have hs0 : ∑ i, D.coefficient i * (x.2 i * x.2 i) = 0 := by nlinarith [sq_nonneg x.1]
  have hw : x.2 = 0 := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs0 i (Finset.mem_univ _)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (D.positive i).ne'
    · exact mul_self_eq_zero.mp h
  exact Prod.ext hr hw

/-- The form `(Vec(C), -nrd) ⊥ ⟨a⟩`. -/
def tailForm (D : Datum) (a : ℚ) : QuadraticForm ℚ (VectorCoords D × ℚ) :=
  (-(vectorNorm D)).prod (a • (sq : QuadraticForm ℚ ℚ))

theorem tailForm_apply (D : Datum) (a : ℚ) (v : VectorCoords D × ℚ) :
    tailForm D a v = -vectorNorm D v.1 + a * v.2 ^ 2 := by
  simp [tailForm, QuadraticMap.prod_apply, QuadraticMap.sq_apply, smul_eq_mul, pow_two]

theorem negVectorNorm_nondegenerate (D : Datum) : (-(vectorNorm D)).Nondegenerate :=
  (QuadraticMap.nondegenerate_neg _).mpr (vectorNorm_nondegenerate D)

theorem tailForm_nondegenerate (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    (tailForm D a).Nondegenerate :=
  (negVectorNorm_nondegenerate D).prod (QuadraticMap.nondegenerate_smul_sq ha)

/-- `(Vec(C), -nrd) ⊥ ⟨a⟩` is isotropic iff `a` is a reduced norm. -/
theorem not_anisotropic_tailForm_iff (D : Datum) (a : ℚ) :
    ¬ (tailForm D a).Anisotropic ↔ ∃ x : VectorCoords D, vectorNorm D x = a := by
  constructor
  · intro h
    unfold QuadraticMap.Anisotropic at h
    push Not at h
    obtain ⟨⟨x, t⟩, hQ, hne⟩ := h
    rw [tailForm_apply] at hQ
    have ht : t ≠ 0 := by
      rintro rfl
      have hx : vectorNorm D x = 0 := by simpa using hQ
      exact hne (Prod.ext (vectorNorm_anisotropic D x hx) rfl)
    refine ⟨t⁻¹ • x, ?_⟩
    rw [QuadraticMap.map_smul, smul_eq_mul]
    have : vectorNorm D x = a * t ^ 2 := by linarith
    rw [this]
    field_simp
  · rintro ⟨x, hx⟩ hA
    have h0 := hA (x, 1) (by rw [tailForm_apply, hx]; ring)
    exact one_ne_zero (congrArg Prod.snd h0)

/-- The plane `(y,z) ↦ yz` is the hyperbolic class. -/
theorem formClass_hypYZ :
    formClass hypYZ hypYZ_nondegenerate = hyperbolicClass ℚ := by
  apply RegularFormClass.eq_hyperbolicClass_of_rank_eq_two_of_not_anisotropic
  · rw [rank_formClass]; simp
  · rw [QuadraticForm.anisotropic_formClass]
    intro hA
    have h0 := hA (1, 0) (by simp [hypYZ, QuadraticMap.linMulLin_apply])
    exact one_ne_zero (congrArg Prod.fst h0)

/-- The class of `M̃_a` is a hyperbolic plane plus the class of `(Vec(C), -nrd) ⊥ ⟨a⟩`. -/
theorem formClass_formMtilde (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    formClass (formMtilde D a) (formMtilde_nondegenerate D ha) =
      hyperbolicClass ℚ + formClass (tailForm D a) (tailForm_nondegenerate D ha) := by
  have h1 : formClass (formMtilde D a) (formMtilde_nondegenerate D ha) =
      formClass (formM D) (formM_nondegenerate D) +
        formClass _ (QuadraticMap.nondegenerate_smul_sq ha) :=
    formClass_prod _ _ _ _
  have h2 : formClass (formM D) (formM_nondegenerate D) =
      formClass hypYZ hypYZ_nondegenerate +
        formClass (-(vectorNorm D)) (negVectorNorm_nondegenerate D) :=
    formClass_prod _ _ _ _
  have h3 : formClass (tailForm D a) (tailForm_nondegenerate D ha) =
      formClass (-(vectorNorm D)) (negVectorNorm_nondegenerate D) +
        formClass _ (QuadraticMap.nondegenerate_smul_sq ha) :=
    formClass_prod _ _ _ _
  rw [h1, h2, h3, formClass_hypYZ, add_assoc]

/-- The tail `(Vec(C), -nrd) ⊥ ⟨a⟩` has Witt index at most one. -/
theorem wittIndex_tailForm_le_one (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    RegularFormClass.wittIndex (formClass (tailForm D a) (tailForm_nondegenerate D ha)) ≤ 1 := by
  have hline : ((a : ℚ) • (QuadraticMap.sq : QuadraticForm ℚ ℚ)).Equivalent
      (presentedForm ⟨1, fun _ => Units.mk0 a ha⟩) :=
    ⟨⟨(LinearEquiv.funUnique (Fin 1) ℚ ℚ).symm, fun v => by rw [presentedForm_apply]; simp⟩⟩
  have hclass : formClass (tailForm D a) (tailForm_nondegenerate D ha) =
      Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ => Units.mk0 a ha⟩ +
        formClass (-(vectorNorm D)) (negVectorNorm_nondegenerate D) := by
    have h3 : formClass (tailForm D a) (tailForm_nondegenerate D ha) =
        formClass (-(vectorNorm D)) (negVectorNorm_nondegenerate D) +
          formClass _ (QuadraticMap.nondegenerate_smul_sq ha) :=
      formClass_prod _ _ _ _
    rw [h3, formClass_mk _ _ _ hline, add_comm]
  have hani : RegularFormClass.Anisotropic
      (formClass (-(vectorNorm D)) (negVectorNorm_nondegenerate D)) := by
    rw [QuadraticForm.anisotropic_formClass]
    intro x hx
    exact vectorNorm_anisotropic D x (by simpa using hx)
  rw [hclass]
  exact hani.wittIndex_mk_rankOne_add_le_one _

theorem wittIndex_formMtilde_eq (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    RegularFormClass.wittIndex (formClass (formMtilde D a) (formMtilde_nondegenerate D ha)) =
      1 + RegularFormClass.wittIndex (formClass (tailForm D a) (tailForm_nondegenerate D ha)) := by
  rw [formClass_formMtilde D ha]
  have := RegularFormClass.wittIndex_nsmul_hyperbolicClass_add 1
    (formClass (tailForm D a) (tailForm_nondegenerate D ha))
  rwa [one_nsmul] at this

/-- `M̃_a` has Witt index at most `2`. -/
theorem wittIndex_formMtilde_le_two (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    RegularFormClass.wittIndex (formClass (formMtilde D a) (formMtilde_nondegenerate D ha)) ≤ 2 := by
  rw [wittIndex_formMtilde_eq D ha]
  have := wittIndex_tailForm_le_one D ha
  omega

/-- **Theorem 1.3(3), first part (coordinates).** `M̃_a` has Witt index `2` iff
`a = r² + q(w)` for some rational `(r, w)`, i.e. `a = nrd(x)` for a Clifford vector `x`. -/
theorem wittIndex_formMtilde_eq_two_iff (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    RegularFormClass.wittIndex (formClass (formMtilde D a) (formMtilde_nondegenerate D ha)) = 2 ↔
      ∃ x : VectorCoords D, vectorNorm D x = a := by
  rw [wittIndex_formMtilde_eq D ha, ← not_anisotropic_tailForm_iff,
    ← QuadraticForm.anisotropic_formClass _ (tailForm_nondegenerate D ha),
    ← RegularFormClass.wittIndex_eq_zero_iff]
  have := wittIndex_tailForm_le_one D ha
  omega

/-- `algebraMap ℚ Clf(q)` is injective. -/
theorem algebraMap_clifford_injective (D : Datum) :
    Function.Injective (algebraMap ℚ (Clifford D)) := by
  intro r s h
  have := CliffordAlgebra.scalarAddVector_injective (-(smallForm D))
    (a₁ := (r, 0)) (a₂ := (s, 0)) (by
      simp only [CliffordAlgebra.scalarAddVector_apply, map_zero, add_zero]; exact h)
  exact congrArg Prod.fst this

/-- **Theorem 1.3(3), first part (literal).** `M̃_a` has Witt index `2` iff `a = nrd(x)` for
some `x ∈ Vec(C) ⊆ Clf(q)`, with `nrd(x) = x x̄`. -/
theorem wittIndex_formMtilde_eq_two_iff_exists_nrd (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    RegularFormClass.wittIndex (formClass (formMtilde D a) (formMtilde_nondegenerate D ha)) = 2 ↔
      ∃ x : CliffordVectors D,
        RealLocus.Clifford.nrd (smallForm D) x.1 = algebraMap ℚ (Clifford D) a := by
  rw [wittIndex_formMtilde_eq_two_iff D ha]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨toCliffordVector D x, by rw [nrd_toCliffordVector, hx]⟩
  · rintro ⟨v, hv⟩
    obtain ⟨x, rfl⟩ := toCliffordVector_surjective D v
    exact ⟨x, algebraMap_clifford_injective D (by rw [← nrd_toCliffordVector, hv])⟩

/-- For `n ≥ 4` (`rank q ≥ 3`) and `a > 0`, the form `(Vec(C), -nrd) ⊥ ⟨a⟩` is isotropic, by
Hasse–Minkowski: it has rank `≥ 5`, so it is isotropic at every finite place, and it is
indefinite. -/
theorem not_anisotropic_tailForm_of_three_le_rank (D : Datum) (hD : 3 ≤ D.rank) {a : ℚ}
    (ha : 0 < a) : ¬ (tailForm D a).Anisotropic := by
  apply QuadraticForm.not_anisotropic_of_isLocallyIsotropic
  refine ⟨fun v => ?_, fun w => ?_⟩
  · refine QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank _ ?_ v
    simp [VectorCoords, Module.finrank_prod]
    omega
  · rw [QuadraticForm.anisotropic_atRealPlace_iff_realNegativeIndex_eq_zero_or_realPositiveIndex_eq_zero
      (tailForm_nondegenerate D ha.ne') w, QuadraticForm.realNegativeIndex_eq_sigNeg_rat,
      QuadraticForm.realPositiveIndex_eq_sigPos_rat]
    rintro (h | h)
    · have h' := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).mpr h ((1, 0), 0)
      rw [tailForm_apply, vectorNorm_apply] at h'
      norm_num [smallForm_apply'] at h'
    · have h' := (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mpr h (0, 1)
      rw [tailForm_apply] at h'
      simp at h'
      linarith

/-- **Theorem 1.3(3), second part.** For `n ≥ 4` every `a > 0` is a reduced norm. -/
theorem exists_vectorNorm_eq_of_three_le_rank (D : Datum) (hD : 3 ≤ D.rank) {a : ℚ}
    (ha : 0 < a) : ∃ x : VectorCoords D, vectorNorm D x = a :=
  (not_anisotropic_tailForm_iff D a).mp (not_anisotropic_tailForm_of_three_le_rank D hD ha)

/-- **Theorem 1.3(3), second part.** For `n ≥ 4` and `a > 0`, `M̃_a` has Witt index `2`. -/
theorem wittIndex_formMtilde_eq_two_of_three_le_rank (D : Datum) (hD : 3 ≤ D.rank) {a : ℚ}
    (ha : 0 < a) :
    RegularFormClass.wittIndex
      (formClass (formMtilde D a) (formMtilde_nondegenerate D ha.ne')) = 2 :=
  (wittIndex_formMtilde_eq_two_iff D ha.ne').mpr (exists_vectorNorm_eq_of_three_le_rank D hD ha)

/-- The datum for `n = 2`, `C = ℚ(√d)`: `q = ⟨-d⟩` on `ℚ¹`, for `d < 0`. -/
abbrev quadDatum (d : ℚ) (hd : d < 0) : Datum where
  rank := 1
  coefficient := fun _ => -d
  positive := fun _ => by linarith

/-- For `n = 2`, the reduced norm is the norm form `u² - d v²` of `ℚ(√d)`. -/
theorem exists_vectorNorm_quadDatum_iff (d : ℚ) (hd : d < 0) (a : ℚ) :
    (∃ x : VectorCoords (quadDatum d hd), vectorNorm (quadDatum d hd) x = a) ↔
      ∃ u v : ℚ, a = u ^ 2 - d * v ^ 2 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x.1, x.2 0, ?_⟩
    rw [← hx, vectorNorm_apply, smallForm_apply']
    simp [quadDatum]
    ring
  · rintro ⟨u, v, h⟩
    refine ⟨(u, fun _ => v), ?_⟩
    rw [h, vectorNorm_apply, smallForm_apply']
    simp [quadDatum]
    ring

/-- **Theorem 1.3(3), third part.** For `n = 2`, `C = ℚ(√d)` with `d < 0`, and `a ≠ 0`:
`M̃_a` has Witt index `2` iff `a` is a norm from `ℚ(√d)`. -/
theorem wittIndex_quadDatum_eq_two_iff_norm (d : ℚ) (hd : d < 0) {a : ℚ} (ha : a ≠ 0) :
    RegularFormClass.wittIndex (formClass (formMtilde (quadDatum d hd) a)
      (formMtilde_nondegenerate (quadDatum d hd) ha)) = 2 ↔
      ∃ u v : ℚ, a = u ^ 2 - d * v ^ 2 := by
  rw [wittIndex_formMtilde_eq_two_iff _ ha, exists_vectorNorm_quadDatum_iff]

/-- **Theorem 1.3(3), third part (quaternion form).** For `n = 2`, `C = ℚ(√d)` with `d < 0`,
and `a ≠ 0`: `M̃_a` has Witt index `2` iff the quaternion algebra `(d, a)_ℚ` is split. -/
theorem wittIndex_quadDatum_eq_two_iff_split (d : ℚ) (hd : d < 0) {a : ℚ} (ha : a ≠ 0) :
    RegularFormClass.wittIndex (formClass (formMtilde (quadDatum d hd) a)
      (formMtilde_nondegenerate (quadDatum d hd) ha)) = 2 ↔
      Nonempty (ℍ[ℚ, d, a] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [wittIndex_quadDatum_eq_two_iff_norm d hd ha]
  have h := QuaternionAlgebra.nonempty_algEquiv_matrix_tfae (Units.mk0 d hd.ne)
    (Units.mk0 a ha)
  simp only [Units.val_mk0] at h
  exact (h.out 1 3).symm

end RealLocus.Concrete

#print axioms RealLocus.Concrete.wittIndex_formMtilde_le_two
#print axioms RealLocus.Concrete.wittIndex_formMtilde_eq_two_iff
#print axioms RealLocus.Concrete.wittIndex_formMtilde_eq_two_iff_exists_nrd
#print axioms RealLocus.Concrete.wittIndex_formMtilde_eq_two_of_three_le_rank
#print axioms RealLocus.Concrete.wittIndex_quadDatum_eq_two_iff_norm
#print axioms RealLocus.Concrete.wittIndex_quadDatum_eq_two_iff_split
