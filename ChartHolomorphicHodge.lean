import ChartHolomorphicTube
import ChartHolomorphicFrames

/-!
# The Hodge idempotents along the chart (gap (H), Hodge layer)

For `τ` in the tube and `x = tubeToDomain τ`, with `λ = q_W(Im τ)` and `Φ̄(τ) = Φ(τ̄)`:

* `JR_tube`: `J_x = λ⁻¹ γ(ι u_τ) γ(ι v_τ)`;
* `ePlus_tube`, `eMinus_tube`: `e₊(x) = Φ Φ̄ / 4λ`, `e₋(x) = Φ̄ Φ / 4λ`;
* `tmap_ePlus`, `tmap_eMinus`: the idempotents over `E₂ = ℂ[ℤ²]` are the images of those over `ℂ`;
* `coords_X2_smul_mem`: the coordinates of `X^m ⊗ c` lie in `negSubalg` when `m.1 ≤ 0`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open TensorProduct CliffordAlgebra RealLocus.GSpinScheme RealLocus.Concrete

noncomputable section

namespace RealLocus.ChartHol

variable (D : Datum) (a : ℚ)

local notation "CC" => ℂ ⊗[ℚ] CliffordAlgebra (formMtilde D a)

/-- `λ = q_W(Im τ)`. -/
abbrev lam (τ : TubeSpace D) : ℝ := lorentzForm D a (imT D τ)

/-- `γ(ι u_τ) γ(ι v_τ)`. -/
abbrev uvC (τ : TubeSpace D) : CC := gR D a (tubeU D a τ) * gR D a (tubeV D a τ)

/-- `Φ̄(τ) = γ(ι u_τ) - i γ(ι v_τ)`. -/
abbrev PhiBar (τ : TubeSpace D) : CC := gR D a (tubeU D a τ) - Complex.I • gR D a (tubeV D a τ)

theorem Phi_star (τ : TubeSpace D) : Phi D a (star τ) = PhiBar D a τ := by
  have h : gR D a (-tubeV D a τ) = -gR D a (tubeV D a τ) := by simp [gR]
  rw [Phi, gC, tubeU_star, tubeV_star, h, smul_neg, ← sub_eq_add_neg]

theorem gRu_sq (τ : TubeSpace D) :
    gR D a (tubeU D a τ) * gR D a (tubeU D a τ) = (lam D a τ : ℂ) • (1 : CC) := by
  have h := gR_anticomm D a (tubeU D a τ) (tubeU D a τ)
  have hu := realFormMtilde_tube_combo D a τ 1 0
  simp only [one_smul, zero_smul, add_zero] at hu
  rw [polar_self, hu] at h
  have h2 : (2 : ℂ) • (gR D a (tubeU D a τ) * gR D a (tubeU D a τ)) =
      (2 : ℂ) • ((lam D a τ : ℂ) • (1 : CC)) := by
    rw [two_smul, h, smul_smul]; push_cast; ring_nf
  exact smul_right_injective _ two_ne_zero h2

theorem gRv_sq (τ : TubeSpace D) :
    gR D a (tubeV D a τ) * gR D a (tubeV D a τ) = (lam D a τ : ℂ) • (1 : CC) := by
  have h := gR_anticomm D a (tubeV D a τ) (tubeV D a τ)
  have hv := realFormMtilde_tube_combo D a τ 0 1
  simp only [one_smul, zero_smul, zero_add] at hv
  rw [polar_self, hv] at h
  have h2 : (2 : ℂ) • (gR D a (tubeV D a τ) * gR D a (tubeV D a τ)) =
      (2 : ℂ) • ((lam D a τ : ℂ) • (1 : CC)) := by
    rw [two_smul, h, smul_smul]; push_cast; ring_nf
  exact smul_right_injective _ two_ne_zero h2

theorem gRvu (τ : TubeSpace D) :
    gR D a (tubeV D a τ) * gR D a (tubeU D a τ) = -uvC D a τ := by
  have h := gR_anticomm D a (tubeU D a τ) (tubeV D a τ)
  rw [polar_tubeUV] at h
  rw [uvC, eq_neg_iff_add_eq_zero, add_comm, h]
  simp

theorem Phi_mul_PhiBar (τ : TubeSpace D) :
    Phi D a τ * PhiBar D a τ =
      (2 * lam D a τ : ℂ) • (1 : CC) - (2 * Complex.I) • uvC D a τ := by
  have hu := gRu_sq D a τ
  have hv := gRv_sq D a τ
  have hvu := gRvu D a τ
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [Phi, gC, PhiBar, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    hu, hv, hvu, hI, uvC]
  match_scalars <;> first | ring1 | linear_combination (-(lam D a τ : ℂ)) * Complex.I_sq

theorem PhiBar_mul_Phi (τ : TubeSpace D) :
    PhiBar D a τ * Phi D a τ =
      (2 * lam D a τ : ℂ) • (1 : CC) + (2 * Complex.I) • uvC D a τ := by
  have hu := gRu_sq D a τ
  have hv := gRv_sq D a τ
  have hvu := gRvu D a τ
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [Phi, gC, PhiBar, sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    hu, hv, hvu, hI, uvC]
  match_scalars <;> first | ring1 | linear_combination (-(lam D a τ : ℂ)) * Complex.I_sq

theorem Phi_anticomm_PhiBar (τ : TubeSpace D) :
    Phi D a τ * PhiBar D a τ + PhiBar D a τ * Phi D a τ = (4 * lam D a τ : ℂ) • (1 : CC) := by
  rw [Phi_mul_PhiBar, PhiBar_mul_Phi]
  module

theorem JR_tube (τ : tubeSet D a) :
    JR D a (R := ℂ) (tubeToDomain D a τ) = ((lam D a τ.1 : ℂ))⁻¹ • uvC D a τ.1 := by
  have hl : 0 < lam D a τ.1 := τ.2
  have hu := realFormMtilde_tube_combo D a τ.1 1 0
  have hv := realFormMtilde_tube_combo D a τ.1 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add, one_pow, zero_pow two_ne_zero,
    one_mul] at hu hv
  have hgram : gram (realFormMtilde D a) (tubeU D a τ.1) (tubeV D a τ.1) = lam D a τ.1 ^ 2 := by
    rw [gram, polar_tubeUV, hu, hv]; ring
  have hw : wedge (realFormMtilde D a) (tubeU D a τ.1) (tubeV D a τ.1) =
      ι _ (tubeU D a τ.1) * ι _ (tubeV D a τ.1) := by
    rw [wedge_eq, polar_tubeUV]; simp
  rw [JR, tubeToDomain, planeJ_mk]
  change gammaR D a (frameJ _ (tubeU D a τ.1, tubeV D a τ.1)) = _
  rw [frameJ, hgram, Real.sqrt_sq hl.le, hw, map_smul, map_mul, ← algebraMap_smul ℂ]
  simp [uvC, gR]

/-! ### The idempotents -/

theorem ePlus_C (τ : tubeSet D a) :
    ePlus D a (E := ℂ) (tubeToDomain D a τ) =
      ((4 * lam D a τ.1 : ℂ))⁻¹ • (Phi D a τ.1 * PhiBar D a τ.1) := by
  have hl : (lam D a τ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt τ.2)
  have h2 : (hE : ℂ) = 1 / 2 := by simp [hE]
  rw [Phi_mul_PhiBar, ePlus, Polynomial.aeval_mul, Polynomial.aeval_C, map_sub, map_one,
    Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X, JR_tube, h2,
    show (iE : ℂ) = Complex.I from rfl, Algebra.algebraMap_eq_smul_one (1 / 2 : ℂ),
    Algebra.algebraMap_eq_smul_one Complex.I]
  simp only [smul_mul_assoc, one_mul, mul_sub, mul_one, smul_sub, smul_smul, mul_smul_comm]
  match_scalars <;> field_simp <;> ring

theorem eMinus_C (τ : tubeSet D a) :
    eMinus D a (E := ℂ) (tubeToDomain D a τ) =
      ((4 * lam D a τ.1 : ℂ))⁻¹ • (PhiBar D a τ.1 * Phi D a τ.1) := by
  have hl : (lam D a τ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt τ.2)
  have h2 : (hE : ℂ) = 1 / 2 := by simp [hE]
  rw [PhiBar_mul_Phi, eMinus, Polynomial.aeval_mul, Polynomial.aeval_C, map_add, map_one,
    Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X, JR_tube, h2,
    show (iE : ℂ) = Complex.I from rfl, Algebra.algebraMap_eq_smul_one (1 / 2 : ℂ),
    Algebra.algebraMap_eq_smul_one Complex.I]
  simp only [smul_mul_assoc, one_mul, mul_add, mul_one, smul_add, smul_smul, mul_smul_comm]
  match_scalars <;> field_simp <;> ring

/-- `ℂ → E₂` over `ℚ`. -/
abbrev iotaQ : ℂ →ₐ[ℚ] E2 := iota.restrictScalars ℚ

theorem tmap_gammaR (z : CliffordAlgebra (realFormMtilde D a)) :
    tmap (formMtilde D a) iotaQ (gammaR D a (R := ℂ) z) = gammaR D a (R := E2) z := by
  rw [gammaR, gammaR, AlgHom.comp_apply, AlgHom.comp_apply]
  exact tmap_toR D a iota _

theorem tmap_JR (x : RealDomain D a) :
    tmap (formMtilde D a) iotaQ (JR D a (R := ℂ) x) = JR D a (R := E2) x :=
  tmap_gammaR D a _

theorem tmap_ePlus (x : RealDomain D a) :
    tmap (formMtilde D a) iotaQ (ePlus D a (E := ℂ) x) = ePlus D a (E := E2) x := by
  simp only [ePlus, Polynomial.aeval_mul, Polynomial.aeval_C, map_sub, map_one,
    Polynomial.aeval_X, map_mul, tmap_JR]
  simp [hE, iE, Algebra.TensorProduct.algebraMap_apply]

theorem tmap_eMinus (x : RealDomain D a) :
    tmap (formMtilde D a) iotaQ (eMinus D a (E := ℂ) x) = eMinus D a (E := E2) x := by
  simp only [eMinus, Polynomial.aeval_mul, Polynomial.aeval_C, map_add, map_one,
    Polynomial.aeval_X, map_mul, tmap_JR]
  simp [hE, iE, Algebra.TensorProduct.algebraMap_apply]

/-! ### Coefficients -/

theorem X2_mul_iota_mem (m : ℤ × ℤ) (hm : m.1 ≤ 0) (c : ℂ) : X2 m * iota c ∈ negSubalg := by
  intro m' hm'
  have : X2 m * iota c = MonoidAlgebra.single (Multiplicative.ofAdd m) c := by
    rw [X2, show iota c = MonoidAlgebra.single 1 c from rfl, MonoidAlgebra.single_mul_single,
      mul_one, one_mul]
  rw [this, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  intro h
  have : m' = m := by simpa using h
  subst this
  omega

theorem coords_X2_smul_mem (m : ℤ × ℤ) (hm : m.1 ≤ 0) (c : CC) (i : Idx (formMtilde D a)) :
    coords (formMtilde D a) E2 (X2 m • tmap (formMtilde D a) iotaQ c) i ∈ negSubalg := by
  rw [map_smul, Pi.smul_apply, coords_tmap, smul_eq_mul]
  exact X2_mul_iota_mem m hm _

end RealLocus.ChartHol
