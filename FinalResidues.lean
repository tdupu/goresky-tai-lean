import GTHopf
import Residues

/-!
# Two residues: `κ ∘ Ad(e) = τ ∘ κ` on all points (Thm 1.4(1)), and `SO°` (Thm 1.3(1))

## 1. `κ ∘ Ad(e) = τ_GT ∘ κ` on `A`-points, for every commutative `ℚ`-algebra `A`

`GTComparison.kappaG_conjE` proves `κ(e g e⁻¹) J = J κ(g)` on `G(ℚ)` only. Here the same
identity is proved on `G(A)` for every commutative `ℚ`-algebra `A`, with `κ_A = GTHopf.kappaPoints A`
and `Ad(e)_A = ShimuraComplex.adEPointsG` (`adEPoints`: conjugation by `1 ⊗ e` in `A ⊗ C(M̃_a)`, the points map of
`ShimuraComplex.adEHopf`). The proof is the `ℚ`-proof base-changed, not a density argument:

* `adE_eq_omega`: `e x e⁻¹ = ω x (ω/d)` on `C(M̃_a)` (Lemma 7.1, `GTComparison.omega_conj`);
* `tensorAdE_eq`: hence `(1 ⊗ e) z (1 ⊗ e)⁻¹ = (1 ⊗ ω) z (1 ⊗ ω/d)` on `A ⊗ C(M̃_a)`;
* `evenUnitA_adEPoints`: the same in `A ⊗ C̄⁺`; applying `muF` (an algebra map) and
  `muF(1 ⊗ ω) = J_A`, the image of `κ(ω) = J` (`muF_one_tmul_omegaE`), gives

  **`kappaPoints_adEPoints_mul_J`**: `κ_A(Ad(e)_A g) · J_A = J_A · κ_A(g)`, and
  **`kappaPoints_adEPoints`**: `κ_A(Ad(e)_A g) = J_A · κ_A(g) · J_A⁻¹`,

  where `J_A` (`JA d A`) is the matrix of `J = √d` in the symplectic coordinates `coord`,
  reindexed to `Fin 4` and mapped to `A` (on `ℚ`-points it is the `J` of `kappaG_conjE`).
* **`multiplier_kappaPoints_adEPoints`**: `ν(κ_A(Ad(e)_A g)) = ν(κ_A(g))`, since the reversal
  commutes with `Ad(e)` (`reverse_adE`) and `Ad(e)` fixes scalars.

Together these say `κ ∘ Ad(e) = τ_GT ∘ κ` on `A`-points, `τ_GT(h, r) = (J h J⁻¹, r)`
(`kappa_comp_adE_eq_tau_comp_kappa`).

## 2. `SO°` (Theorem 1.3(1))

gt-short Theorem 1.3(1) says "`Γ = Spin_M(ℚ) ∩ K` acting through `SO_M(ℝ)`"; this is
`Residues.gammaSpin_acts_through_SO` (determinant `1`). The manuscript's §1.1 lets
`SO_M(ℝ)°` act on the sheet `ℋ_M`. Here `SOPlus D := SO(M_ℝ, Q) ⊓ sheetOrthogonalGroup D`
(`sheetOrthogonalGroup` is the subgroup of isometries preserving the sheet, i.e. `O⁺`), and
`rhoSOPlus : G(ℚ)₊^e →* SO ∩ O⁺`, `gammaSpin_acts_through_SOPlus`: `Γ` acts on `ℋ_M` through
`SO ∩ O⁺`. For a form of signature `(1, n+1)` (as `M_ℝ` is), `SO ∩ O⁺` is the identity
component `SO_M(ℝ)°`; that classical fact is not formalized here (Mathlib has no
identity-component API for orthogonal groups), so the statement is `∈ SO ∩ O⁺`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

noncomputable section

open CategoryTheory TensorProduct CliffordAlgebra RealLocus.GSpinScheme RealLocus.Concrete

namespace RealLocus.FinalResidues

open RealLocus.GT RealLocus.GT.Hopf

/-! ## 1. `κ ∘ Ad(e) = τ ∘ κ` on `A`-points -/

section Kappa

variable {d : ℤ} {hd : d < 0} {γ : Kd d} {a : ℚ}

/-- `J_A`: the matrix of `J = √d` in the symplectic coordinates, in Tau Ceti's `Fin 4`
indexing, with entries mapped to `A`. -/
def JA (d : ℤ) (A : Type) [CommRing A] [Algebra ℚ A] :
    Matrix (Fin (2 + 2)) (Fin (2 + 2)) A :=
  (Matrix.reindex eIx eIx (coordMat d (GT.J d))).map (algebraMap ℚ A)

variable (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
variable (A : Type) [CommRing A] [Algebra ℚ A]

local notation "Qt" => formMtilde (D0 d hd) a
local notation "Cl" => CliffordAlgebra (formMtilde (D0 d hd) a)
local notation "Ev" => (even (formMtilde (D0 d hd) a))

/-! `formMtilde D a` is by definition `Grading.Qt (formM D) a`. `GTHopf` states its lemmas with
the first spelling and `ShimuraComplex.adEPoints` with the second, and `rw` does not see through
the definition, so `Ad(e)` is restated here with the first (`adEF`, `tAdE`;
`ShimuraComplex.adEPointsG` is `adEPoints` on `pointsGroup (formMtilde D a) A`). -/

/-- `Ad(e)` on `C(M̃_a)`. -/
abbrev adEF : Cl →ₐ[ℚ] Cl := ShimuraComplex.adEAlgHom (formM (D0 d hd)) ha0

/-- `Ad(e)_A = id ⊗ Ad(e)` on `A ⊗ C(M̃_a)`, i.e. conjugation by `1 ⊗ e`. -/
abbrev tAdE : A ⊗[ℚ] Cl →ₐ[ℚ] A ⊗[ℚ] Cl :=
  Algebra.TensorProduct.map (AlgHom.id ℚ A) (adEF ha0)

theorem tAdE_tmul (r : A) (c : Cl) : tAdE ha0 A (r ⊗ₜ[ℚ] c) = r ⊗ₜ[ℚ] adEF ha0 c :=
  Algebra.TensorProduct.map_tmul _ _ _ _

variable {A} in
theorem coe_adEPointsG (g : pointsGroup Qt A) :
    ((ShimuraComplex.adEPointsG (D0 d hd) ha0 A g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) =
      tAdE ha0 A ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) := rfl

/-- `Ad(e) = Ad(ω)` on `C(M̃_a)`: `e x e⁻¹ = ω x (ω / d)` (Lemma 7.1). -/
theorem adE_eq_omega (x : Cl) :
    adEF ha0 x =
      (omegaE (hd := hd) a : Cl) * x * (((d : ℚ)⁻¹ • omegaE (hd := hd) a : Ev) : Cl) := by
  have key : ∀ y : CliffordAlgebra (Grading.Qt (formM (D0 d hd)) a),
      Grading.j (formM (D0 d hd)) a (omegaM d hd) * y *
        ((d : ℚ)⁻¹ • Grading.j (formM (D0 d hd)) a (omegaM d hd)) =
        Grading.adE (formM (D0 d hd)) ha0 y := by
    intro y
    rw [← omega_conj ha0, cliffordAdjoint, coe_omegaTU, coe_omegaTU_inv]
  have h := key x
  rw [← coe_omegaE] at h
  exact h.symm

/-- `(1 ⊗ e) z (1 ⊗ e)⁻¹ = (1 ⊗ ω) z (1 ⊗ ω/d)` on `A ⊗ C(M̃_a)`. -/
theorem tensorAdE_eq (z : A ⊗[ℚ] Cl) :
    tAdE ha0 A z =
      ((1 : A) ⊗ₜ[ℚ] (omegaE (hd := hd) a : Cl)) * z *
        ((1 : A) ⊗ₜ[ℚ] (((d : ℚ)⁻¹ • omegaE (hd := hd) a : Ev) : Cl)) := by
  induction z with
  | tmul r c =>
    rw [tAdE_tmul, adE_eq_omega ha0, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  | add x y hx hy => rw [map_add, hx, hy, mul_add, add_mul]

variable {A}

/-- `Ad(e)_A` on even parts: `ev(e g e⁻¹) = (1 ⊗ ω) ev(g) (1 ⊗ ω/d)` in `A ⊗ C̄⁺`. -/
theorem evenUnitA_adEPoints (g : pointsGroup Qt A) :
    ((evenUnitA (ShimuraComplex.adEPointsG (D0 d hd) ha0 A g) : (A ⊗[ℚ] Ev)ˣ) : A ⊗[ℚ] Ev) =
      ((1 : A) ⊗ₜ[ℚ] omegaE (hd := hd) a) * ((evenUnitA g : (A ⊗[ℚ] Ev)ˣ) : A ⊗[ℚ] Ev) *
        ((1 : A) ⊗ₜ[ℚ] ((d : ℚ)⁻¹ • omegaE (hd := hd) a)) := by
  apply iotaE_injective
  rw [map_mul, map_mul, iotaE_evenUnitA, iotaE_evenUnitA, coe_adEPointsG, tensorAdE_eq ha0 A]
  rfl

/-- `(ω/d) ω = 1` in `C̄⁺`. -/
theorem omegaE_inv_mul : ((d : ℚ)⁻¹ • omegaE (hd := hd) a) * omegaE (hd := hd) a = 1 := by
  have h := (omegaTU (hd := hd) a).inv_mul
  rw [coe_omegaTU_inv, coe_omegaTU, ← coe_omegaE] at h
  exact Subtype.ext h

/-- `ω (ω/d) = 1` in `C̄⁺`. -/
theorem omegaE_mul_inv : omegaE (hd := hd) a * ((d : ℚ)⁻¹ • omegaE (hd := hd) a) = 1 := by
  have h := (omegaTU (hd := hd) a).mul_inv
  rw [coe_omegaTU_inv, coe_omegaTU, ← coe_omegaE] at h
  exact Subtype.ext h

variable (A) in
/-- `muF(1 ⊗ ω) = J_A`, the base change of `κ(ω) = J`. -/
theorem muF_one_tmul_omegaE :
    muF (hd := hd) ha ha0 A ((1 : A) ⊗ₜ[ℚ] omegaE (hd := hd) a) = JA d A := by
  rw [muF_tmul, one_smul, kapF_apply, kapQ_apply, kappa_omegaE]
  rfl

variable (A) in
/-- `J_A` is invertible, with inverse `muF(1 ⊗ ω/d)`. -/
theorem JA_inv :
    (JA d A)⁻¹ = muF (hd := hd) ha ha0 A ((1 : A) ⊗ₜ[ℚ] ((d : ℚ)⁻¹ • omegaE (hd := hd) a)) := by
  apply Matrix.inv_eq_left_inv
  rw [← muF_one_tmul_omegaE (hd := hd) ha ha0 A, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, omegaE_inv_mul (hd := hd), ← Algebra.TensorProduct.one_def, map_one]

/-- **`κ ∘ Ad(e) = Ad(J) ∘ κ` on `A`-points**, in the form of `GTComparison.kappaG_conjE`:
`κ_A(e g e⁻¹) J_A = J_A κ_A(g)` for every commutative `ℚ`-algebra `A` and every `g ∈ G(A)`. -/
theorem kappaPoints_adEPoints_mul_J (g : pointsGroup Qt A) :
    (((kappaPoints ha ha0 A (ShimuraComplex.adEPointsG (D0 d hd) ha0 A g) :
        TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 A) : GL (Fin (2 + 2)) A × Aˣ).1 :
        Matrix (Fin (2 + 2)) (Fin (2 + 2)) A) * JA d A =
      JA d A * (((kappaPoints ha ha0 A g : TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 A) :
        GL (Fin (2 + 2)) A × Aˣ).1 : Matrix (Fin (2 + 2)) (Fin (2 + 2)) A) := by
  rw [coe_kappaPoints_fst, coe_kappaPoints_fst, evenUnitA_adEPoints ha0,
    ← muF_one_tmul_omegaE (hd := hd) ha ha0 A, ← map_mul, ← map_mul,
    mul_assoc (_ * _) ((1 : A) ⊗ₜ[ℚ] ((d : ℚ)⁻¹ • omegaE (hd := hd) a)),
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, omegaE_inv_mul (hd := hd),
    ← Algebra.TensorProduct.one_def, mul_one]

/-- **`κ_A(e g e⁻¹) = J_A κ_A(g) J_A⁻¹`** for every commutative `ℚ`-algebra `A`. -/
theorem kappaPoints_adEPoints (g : pointsGroup Qt A) :
    (((kappaPoints ha ha0 A (ShimuraComplex.adEPointsG (D0 d hd) ha0 A g) :
        TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 A) : GL (Fin (2 + 2)) A × Aˣ).1 :
        Matrix (Fin (2 + 2)) (Fin (2 + 2)) A) =
      JA d A * (((kappaPoints ha ha0 A g : TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 A) :
        GL (Fin (2 + 2)) A × Aˣ).1 : Matrix (Fin (2 + 2)) (Fin (2 + 2)) A) * (JA d A)⁻¹ := by
  rw [coe_kappaPoints_fst, coe_kappaPoints_fst, evenUnitA_adEPoints ha0,
    JA_inv (hd := hd) ha ha0 A, ← muF_one_tmul_omegaE (hd := hd) ha ha0 A, ← map_mul, ← map_mul]

/-- The reversal commutes with `Ad(e)` on `C(M̃)` (`e` is a vector). -/
theorem reverse_adE (x : CliffordAlgebra (Grading.Qt (formM (D0 d hd)) a)) :
    reverse (Grading.adE (formM (D0 d hd)) ha0 x) =
      Grading.adE (formM (D0 d hd)) ha0 (reverse x) := by
  simp only [Grading.adE, cliffordAdjoint, Grading.coe_eU, Grading.coe_eU_inv, reverse.map_mul,
    map_smul, Grading.reverse_eC, mul_assoc, mul_smul_comm]

variable (A) in
theorem tRev_tAdE (z : A ⊗[ℚ] Cl) : tRev (tAdE ha0 A z) = tAdE ha0 A (tRev z) := by
  induction z with
  | tmul r c =>
    rw [tAdE_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, tAdE_tmul]
    exact congrArg (r ⊗ₜ[ℚ] ·) (reverse_adE ha0 c)
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tAdE_algebraMap (r : A) :
    tAdE ha0 A (algebraMap A (A ⊗[ℚ] Cl) r) = algebraMap A (A ⊗[ℚ] Cl) r := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    tAdE_tmul, map_one]

/-- `ν(e g e⁻¹) = ν(g)` on `G(A)`. -/
theorem nrm_adEPoints (g : pointsGroup Qt A) :
    nrm ha ha0 (ShimuraComplex.adEPointsG (D0 d hd) ha0 A g) = nrm ha ha0 g := by
  refine algebraMap_cl_injective (hd := hd) ha ha0 (A := A) ?_
  rw [← mul_rev_eq ha ha0, ← mul_rev_eq ha ha0, coe_adEPointsG, tRev_tAdE, ← map_mul,
    mul_rev_eq ha ha0, tAdE_algebraMap]

/-- **`ν ∘ κ ∘ Ad(e) = ν ∘ κ`** on `A`-points: `τ_GT` preserves the multiplier. -/
theorem multiplier_kappaPoints_adEPoints (g : pointsGroup Qt A) :
    ((TauCeti.SymplecticSimilitude.multiplierPoints ℚ 2 A
        (kappaPoints ha ha0 A (ShimuraComplex.adEPointsG (D0 d hd) ha0 A g)) : Aˣ) : A) =
      ((TauCeti.SymplecticSimilitude.multiplierPoints ℚ 2 A (kappaPoints ha ha0 A g) : Aˣ) : A) :=
  nrm_adEPoints ha ha0 g

/-- **gt-short Theorem 1.4(1), `κ ∘ Ad(e) = τ_GT ∘ κ` on all points**: for every commutative
`ℚ`-algebra `A` and `g ∈ G(A)`, `κ_A(Ad(e)_A g) = (J_A κ_A(g) J_A⁻¹, ν(κ_A(g)))`: the matrix
part is conjugated by `J_A` and the multiplier is unchanged. -/
theorem kappa_comp_adE_eq_tau_comp_kappa (g : pointsGroup Qt A) :
    (((kappaPoints ha ha0 A (ShimuraComplex.adEPointsG (D0 d hd) ha0 A g) :
        TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 A) : GL (Fin (2 + 2)) A × Aˣ).1 :
        Matrix (Fin (2 + 2)) (Fin (2 + 2)) A) =
      JA d A * (((kappaPoints ha ha0 A g : TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 A) :
        GL (Fin (2 + 2)) A × Aˣ).1 : Matrix (Fin (2 + 2)) (Fin (2 + 2)) A) * (JA d A)⁻¹ ∧
    ((TauCeti.SymplecticSimilitude.multiplierPoints ℚ 2 A
        (kappaPoints ha ha0 A (ShimuraComplex.adEPointsG (D0 d hd) ha0 A g)) : Aˣ) : A) =
      ((TauCeti.SymplecticSimilitude.multiplierPoints ℚ 2 A (kappaPoints ha ha0 A g) : Aˣ) : A) :=
  ⟨kappaPoints_adEPoints ha ha0 g, multiplier_kappaPoints_adEPoints ha ha0 g⟩

end Kappa

/-! ## 2. `Γ` acts through `SO ∩ O⁺` -/

section SO

open RealLocus.ShimuraComplex RealLocus.MainTheorem RealLocus.Residues

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- `SO(M_ℝ, Q) ∩ O⁺`: determinant-one isometries of `M_ℝ` preserving the sheet `ℋ_M`. For
signature `(1, n+1)` this is the identity component `SO_M(ℝ)°` (classical; not formalized). -/
def SOPlus (D : Datum) : Subgroup (RealM D ≃ₗ[ℝ] RealM D) :=
  TauCeti.QuadraticMap.specialOrthogonalGroup (realFormM D) ⊓ sheetOrthogonalGroup D

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

theorem rhoSheet_mem_SOPlus (γ : GPlusE D a) :
    ((rhoSheet D a γ : sheetOrthogonalGroup D) : RealM D ≃ₗ[ℝ] RealM D) ∈ SOPlus D :=
  Subgroup.mem_inf.mpr ⟨rhoSheet_mem_specialOrthogonalGroup D a γ, (rhoSheet D a γ).2⟩

/-- **`Ad : G(ℚ)₊^e →* SO(M_ℝ) ∩ O⁺`**, `γ ↦ Ad(γ)|_{M_ℝ}`. -/
def rhoSOPlus : GPlusE D a →* SOPlus D :=
  ((sheetOrthogonalGroup D).subtype.comp (rhoSheet D a)).codRestrict _ (rhoSheet_mem_SOPlus D a)

theorem coe_rhoSOPlus (γ : GPlusE D a) :
    ((rhoSOPlus D a γ : SOPlus D) : RealM D ≃ₗ[ℝ] RealM D) =
      (rhoSheet D a γ : sheetOrthogonalGroup D) := rfl

variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (K : Subgroup (GAf D a R))

/-- **Theorem 1.3(1), `SO ∩ O⁺`**: `Γ = Spin_M(ℚ) ∩ K` acts on `ℋ_M` through determinant-one,
sheet-preserving isometries of `M_ℝ` (the identity component `SO_M(ℝ)°` for signature
`(1, n+1)`). -/
theorem gammaSpin_acts_through_SOPlus (γ : GammaSpin D a R K) :
    ∃ s ∈ SOPlus D, ∀ w : UpperHyperboloid D, (γ • w).1 = s w.1 :=
  ⟨_, rhoSheet_mem_SOPlus D a (gammaSpinToGPlusE D a R K γ), fun _ => rfl⟩

end SO

end RealLocus.FinalResidues

#print axioms RealLocus.FinalResidues.kappaPoints_adEPoints_mul_J
#print axioms RealLocus.FinalResidues.kappaPoints_adEPoints
#print axioms RealLocus.FinalResidues.multiplier_kappaPoints_adEPoints
#print axioms RealLocus.FinalResidues.kappa_comp_adE_eq_tau_comp_kappa
#print axioms RealLocus.FinalResidues.rhoSOPlus
#print axioms RealLocus.FinalResidues.gammaSpin_acts_through_SOPlus
