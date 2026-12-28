import ChartHolomorphicClifford
import ShimuraDatum
import DomainComplex

/-!
# The isotropic vectors `Φ(τ)` in `ℂ ⊗[ℚ] C(Q̃_a)` (gap (H), tube layer)

For `τ ∈ W_ℂ` put `Φ(τ) = γ(ι u_τ) + i γ(ι v_τ) ∈ ℂ ⊗[ℚ] C(Q̃_a)`, where `u_τ = tubeU τ`,
`v_τ = tubeV τ` and `γ = gammaR`. Then

* `Phi_mul_self`: `Φ(τ)² = 0`;
* `Phi_translate`: with `Z = γ(ι (0,1,0))` and `B(b) = γ(ι (0,0,Re b)) + i γ(ι (0,0,Im b))`,
  `Φ(τ + b) (1 - Z B(b)) = (1 - Z B(b)) Φ(τ)`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open TensorProduct CliffordAlgebra RealLocus.GSpinScheme RealLocus.Concrete

noncomputable section

namespace RealLocus.ChartHol

/-! ### An abstract translation identity -/

section Abstract

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R]

/-- **Translation by an Eichler element.** -/
theorem eichler_translate {Z B Φ : R} {β q s : k} (hZZ : Z * Z = 0) (hZB : Z * B + B * Z = 0)
    (hZΦ : Z * Φ + Φ * Z = 1) (hBΦ : B * Φ + Φ * B = β • (1 : R)) (hBB : B * B = q • (1 : R))
    (hΦ : Φ * Φ = 0) (hΦ' : (Φ + B + s • Z) * (Φ + B + s • Z) = 0) :
    (Φ + B + s • Z) * (1 - Z * B) = (1 - Z * B) * Φ := by
  have E6' : (q + β + s) • (1 : R) = 0 := by
    linear_combination (norm := skip) hΦ' - hΦ - hBB - (s ^ 2) • hZZ - hBΦ - s • hZΦ - s • hZB
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_one,
      one_mul, add_smul]
    module
  have E6 : (q + β + s) • (1 : R) * Z = 0 * Z := by rw [E6']
  have E1 : Z * (B * Φ + Φ * B) = Z * (β • (1 : R)) := by rw [hBΦ]
  have E2 : (Z * Φ + Φ * Z) * B = 1 * B := by rw [hZΦ]
  have E3 : (Z * B + B * Z) * B = 0 * B := by rw [hZB]
  have E4 : Z * (B * B) = Z * (q • (1 : R)) := by rw [hBB]
  have E5 : (Z * Z) * B = 0 * B := by rw [hZZ]
  linear_combination (norm := skip) E1 - E2 - E3 + E4 - s • E5 + E6
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc,
    mul_one, one_mul, zero_mul, mul_zero, smul_add, smul_sub, smul_zero]
  module

end Abstract

variable (D : Datum) (a : ℚ)

local notation "Cl" => CliffordAlgebra (formMtilde D a)
local notation "CC" => ℂ ⊗[ℚ] CliffordAlgebra (formMtilde D a)

/-! ### Complex vectors -/

/-- `γ(ι m) ∈ ℂ ⊗[ℚ] C(Q̃_a)`. -/
abbrev gR (m : RealMtilde D) : CC := gammaR D a (R := ℂ) (ι _ m)

/-- `γ(ι m) + i γ(ι m')`. -/
abbrev gC (m m' : RealMtilde D) : CC := gR D a m + Complex.I • gR D a m'

theorem gR_add (m m' : RealMtilde D) : gR D a (m + m') = gR D a m + gR D a m' := by
  simp [gR]

theorem gR_smul (r : ℝ) (m : RealMtilde D) : gR D a (r • m) = (r : ℂ) • gR D a m := by
  rw [gR, map_smul, map_smul, ← algebraMap_smul ℂ r]
  rfl

theorem gR_mem (m : RealMtilde D) : gR D a m ∈ tensorVectors (formMtilde D a) ℂ :=
  gammaR_ι_mem D a m

theorem gC_mem (m m' : RealMtilde D) : gC D a m m' ∈ tensorVectors (formMtilde D a) ℂ := by
  refine add_mem (gR_mem D a m) ?_
  rw [Algebra.smul_def]
  exact algebraMap_mul_mem_tensorVectors _ (gR_mem D a m')

theorem gR_anticomm (m m' : RealMtilde D) :
    gR D a m * gR D a m' + gR D a m' * gR D a m =
      ((QuadraticMap.polar (realFormMtilde D a) m m' : ℝ) : ℂ) • (1 : CC) := by
  rw [gR, gR, ← map_mul (gammaR D a (R := ℂ)), ← map_mul (gammaR D a (R := ℂ)),
    ← map_add (gammaR D a (R := ℂ)), ι_mul_ι_add_swap, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ]
  rfl

/-- The complex polar form of pairs. -/
def polarC (m₁ m₂ n₁ n₂ : RealMtilde D) : ℂ :=
  ((QuadraticMap.polar (realFormMtilde D a) m₁ n₁ : ℝ) : ℂ) -
    ((QuadraticMap.polar (realFormMtilde D a) m₂ n₂ : ℝ) : ℂ) +
    Complex.I * (((QuadraticMap.polar (realFormMtilde D a) m₁ n₂ : ℝ) : ℂ) +
      ((QuadraticMap.polar (realFormMtilde D a) m₂ n₁ : ℝ) : ℂ))

theorem gC_anticomm (m₁ m₂ n₁ n₂ : RealMtilde D) :
    gC D a m₁ m₂ * gC D a n₁ n₂ + gC D a n₁ n₂ * gC D a m₁ m₂ =
      polarC D a m₁ m₂ n₁ n₂ • (1 : CC) := by
  have h11 := gR_anticomm D a m₁ n₁
  have h12 := gR_anticomm D a m₁ n₂
  have h21 := gR_anticomm D a m₂ n₁
  have h22 := gR_anticomm D a m₂ n₂
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [polarC]
  linear_combination (norm := skip) h11 + Complex.I • h12 + Complex.I • h21 - h22
  simp only [gC, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hI, add_smul,
    sub_smul, smul_add, mul_add]
  module

/-! ### `Φ(τ)` -/

/-- `Φ(τ) = γ(ι u_τ) + i γ(ι v_τ)`. -/
abbrev Phi (τ : TubeSpace D) : CC := gC D a (tubeU D a τ) (tubeV D a τ)

/-- `Z = γ(ι (0, 1, 0))`. -/
abbrev Zc : CC := gC D a (mkPt D 0 1 0) 0

/-- `B(b) = γ(ι (0, 0, Re b)) + i γ(ι (0, 0, Im b))`. -/
abbrev Bc (b : TubeSpace D) : CC := gC D a (mkPt D 0 0 (reT D b)) (mkPt D 0 0 (imT D b))

theorem polar_self (m : RealMtilde D) :
    QuadraticMap.polar (realFormMtilde D a) m m = 2 * realFormMtilde D a m := by
  rw [QuadraticMap.polar_self]; ring

theorem polar_tubeUV (τ : TubeSpace D) :
    QuadraticMap.polar (realFormMtilde D a) (tubeU D a τ) (tubeV D a τ) = 0 := by
  have h := realFormMtilde_tube_combo D a τ 1 1
  have hu := realFormMtilde_tube_combo D a τ 1 0
  have hv := realFormMtilde_tube_combo D a τ 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at h hu hv
  rw [QuadraticMap.polar, h, hu, hv]; ring

theorem polar_tubeVU (τ : TubeSpace D) :
    QuadraticMap.polar (realFormMtilde D a) (tubeV D a τ) (tubeU D a τ) = 0 := by
  rw [QuadraticMap.polar_comm, polar_tubeUV]

theorem Phi_mul_self (τ : TubeSpace D) : Phi D a τ * Phi D a τ = 0 := by
  have h := gC_anticomm D a (tubeU D a τ) (tubeV D a τ) (tubeU D a τ) (tubeV D a τ)
  have hu := realFormMtilde_tube_combo D a τ 1 0
  have hv := realFormMtilde_tube_combo D a τ 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at hu hv
  rw [polarC, polar_tubeUV, polar_tubeVU, polar_self, polar_self, hu, hv] at h
  have h2 : (2 : ℂ) • (Phi D a τ * Phi D a τ) = 0 := by
    rw [two_smul, h]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem Zc_mul_self : Zc D a * Zc D a = 0 := by
  have h := gC_anticomm D a (mkPt D 0 1 0) 0 (mkPt D 0 1 0) 0
  rw [polarC, polar_mkPt] at h
  have h2 : (2 : ℂ) • (Zc D a * Zc D a) = 0 := by
    rw [two_smul, h]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem Zc_Bc (b : TubeSpace D) : Zc D a * Bc D a b + Bc D a b * Zc D a = 0 := by
  rw [gC_anticomm, polarC, polar_mkPt, polar_mkPt]
  simp

theorem Zc_Phi (τ : TubeSpace D) : Zc D a * Phi D a τ + Phi D a τ * Zc D a = 1 := by
  rw [gC_anticomm, polarC, tubeU, tubeV, polar_mkPt, polar_mkPt]
  simp

theorem reT_add (τ b : TubeSpace D) : reT D (τ + b) = reT D τ + reT D b := by
  simp only [reT]; rfl

theorem imT_add (τ b : TubeSpace D) : imT D (τ + b) = imT D τ + imT D b := by
  simp only [imT]; rfl

/-- `Φ(τ + b) = Φ(τ) + B(b) + s Z`. -/
theorem exists_Phi_add (τ b : TubeSpace D) :
    ∃ s : ℂ, Phi D a (τ + b) = Phi D a τ + Bc D a b + s • Zc D a := by
  set r₁ := (lorentzForm D a (imT D (τ + b)) - lorentzForm D a (reT D (τ + b))) -
    (lorentzForm D a (imT D τ) - lorentzForm D a (reT D τ))
  set r₂ := -QuadraticMap.polar (lorentzForm D a) (reT D (τ + b)) (imT D (τ + b)) +
    QuadraticMap.polar (lorentzForm D a) (reT D τ) (imT D τ)
  have hu : tubeU D a (τ + b) = tubeU D a τ + mkPt D 0 0 (reT D b) + r₁ • mkPt D 0 1 0 := by
    simp only [tubeU, mkPt_combo, reT_add, r₁]
    simp only [mkPt, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero, smul_eq_mul, mul_one,
      mul_zero, Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add]
    congr 3 <;> ring
  have hv : tubeV D a (τ + b) = tubeV D a τ + mkPt D 0 0 (imT D b) + r₂ • mkPt D 0 1 0 := by
    simp only [tubeV, imT_add, r₂]
    simp only [mkPt, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero, smul_eq_mul, mul_one,
      mul_zero, Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add]
    congr 3 <;> ring
  refine ⟨(r₁ : ℂ) + Complex.I * r₂, ?_⟩
  rw [Phi, hu, hv]
  simp only [gC, gR_add, gR_smul, smul_add, smul_smul, add_smul]
  have h0 : gR D a 0 = 0 := by simp [gR]
  rw [h0, smul_zero, add_zero]
  module

/-- **`Φ(τ + b) (1 - Z B(b)) = (1 - Z B(b)) Φ(τ)`.** -/
theorem Phi_translate (τ b : TubeSpace D) :
    Phi D a (τ + b) * (1 - Zc D a * Bc D a b) = (1 - Zc D a * Bc D a b) * Phi D a τ := by
  obtain ⟨s, hs⟩ := exists_Phi_add D a τ b
  have hΦ' := Phi_mul_self D a (τ + b)
  rw [hs] at hΦ' ⊢
  have hBB := gC_anticomm D a (mkPt D 0 0 (reT D b)) (mkPt D 0 0 (imT D b))
    (mkPt D 0 0 (reT D b)) (mkPt D 0 0 (imT D b))
  have hBB' : Bc D a b * Bc D a b =
      ((1 / 2 : ℂ) * polarC D a (mkPt D 0 0 (reT D b)) (mkPt D 0 0 (imT D b))
        (mkPt D 0 0 (reT D b)) (mkPt D 0 0 (imT D b))) • (1 : CC) := by
    rw [mul_smul, ← hBB, ← two_smul ℂ, smul_smul]; norm_num
  exact eichler_translate (Zc_mul_self D a) (Zc_Bc D a b) (Zc_Phi D a τ)
    (gC_anticomm D a _ _ _ _) hBB' (Phi_mul_self D a τ) hΦ'

end RealLocus.ChartHol
