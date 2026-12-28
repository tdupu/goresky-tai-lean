import ChartHolomorphicHodge
import ChartHolomorphicPoints
import PartOne

/-!
# Gap (H): the tube-domain chart is holomorphic

`chartHolomorphic : ChartHolomorphic D a hdim` (any `hdim : 4 ≤ dim M̃_a`; it always holds,
`four_le_finrank_Mtilde`, so this covers `dim M̃_a = 4`). Near a point `τ₀` of the tube, the family of
Deligne homomorphisms `h_τ` is moved to `h_{τ₀}` by group elements of `G(ℂ)`:

* the Eichler element `u(τ) = 1 - Z B(τ - τ₀)`, analytic in `τ`, carries the Hodge filtration
  at `τ₀` to the one at `τ` (`hodgeFiltration_eq_map`);
* `c(τ) = u(τ) n(τ)`, continuous in `τ`, conjugates `h_{τ₀}` into `h_τ` and carries the Hodge
  decomposition at `τ₀` to the one at `τ` (`hodgeComponentAt_eq_map`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory TensorProduct CliffordAlgebra TauCeti TauCeti.Shimura WithConv Filter Topology
open RealLocus.GSpinScheme RealLocus.Concrete RealLocus.PartOne

noncomputable section

namespace RealLocus.ChartHol

variable (D : Datum) (a : ℚ)

local notation "Cl" => CliffordAlgebra (formMtilde D a)

/-- `E ⊗[ℚ] C(Q̃_a)`, with the `ℚ`-module structure of the `ℚ`-algebra `E`. -/
abbrev TT (E : Type) [CommRing E] [Algebra ℚ E] : Type := E ⊗[ℚ] CliffordAlgebra (formMtilde D a)

local notation "T2" => TT D a E2

/-! ### The universal point along the chart -/

theorem pointUnit_deligneComp' {A : Type} [CommRing A] [Algebra ℝ A] [inst : Algebra ℚ A]
    [IsScalarTower ℚ ℝ A] (x : RealDomain D a) (s : WithConv (DeligneTorus.S →ₐ[ℝ] A)) :
    (pointUnit D a (deligneComp D a x (CommAlgCat.of ℝ A) s) : A ⊗[ℚ] Cl) =
      psiR D a x (DeligneTorus.pointsMulEquiv A s : ℂ ⊗[ℝ] A) := by
  obtain rfl : inst = ratAlgebra A := Subsingleton.elim _ _
  exact pointUnit_deligneComp D a x (CommAlgCat.of ℝ A) s

/-- `h_x(z₁, z₂) = z₂ e₊ + z₁ e₋` at the universal point `(z₁, z₂) = (X^{(1,0)}, X^{(0,1)})`. -/
def Hx (x : RealDomain D a) : T2 :=
  algebraMap E2 (T2) (X2 (0, 1)) * ePlus D a (E := E2) x +
    algebraMap E2 (T2) (X2 (1, 0)) * eMinus D a (E := E2) x

theorem pointUnit_deligneComp_splitting (x : RealDomain D a) :
    (pointUnit D a (deligneComp D a x (CommAlgCat.of ℝ E2) DeligneTorus.splittingPoint) :
      T2) = Hx D a x := by
  rw [pointUnit_deligneComp', psiR_eq_split,
    DeligneTorus.complexTensorProductEquivProd_pointsMulEquiv_splittingPoint, Hx]

variable [Fact (0 < a)] (hdim : 4 ≤ Module.finrank ℚ (Mtilde D))

theorem univPt_chartFamily (τ : TubeSpace D) :
    toConv (univPt (gspin D a hdim) (chartFamily D a hdim τ)) =
      deligneComp D a ((domainChartHomeomorph D a).symm τ) (CommAlgCat.of ℝ E2)
        DeligneTorus.splittingPoint := by
  rw [← deligneHom_points]
  rfl

theorem domainChartHomeomorph_symm (τ : tubeSet D a) :
    (domainChartHomeomorph D a).symm τ.1 = tubeToDomain D a τ := by
  have h : domainChartHomeomorph D a (tubeToDomain D a τ) = τ.1 :=
    domainChart_tubeToDomain D a τ
  rw [← h]
  exact (domainChartHomeomorph D a).left_inv (by simp [domainChartHomeomorph_source])

theorem pointUnit_univPt (τ : tubeSet D a) :
    (pointUnit D a (toConv (univPt (gspin D a hdim) (chartFamily D a hdim τ.1))) :
      T2) = Hx D a (tubeToDomain D a τ) := by
  have h := univPt_chartFamily D a hdim τ.1
  rw [domainChartHomeomorph_symm] at h
  exact (congrArg (fun p : WithConv (HR D a →ₐ[ℝ] E2) => (pointUnit D a p : T2)) h).trans
    (pointUnit_deligneComp_splitting D a _)


/-! ### Algebra over `E₂` -/

local notation "CC" => ℂ ⊗[ℚ] CliffordAlgebra (formMtilde D a)
local notation "TC" => tmap (formMtilde D a) iotaQ

theorem X2_mul_X2 (m m' : ℤ × ℤ) : X2 m * X2 m' = X2 (m + m') := by
  rw [X2, X2, MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add]

theorem X2_zero : X2 (0, 0) = 1 := by
  rw [X2, MonoidAlgebra.one_def]; rfl

/-- `h_x(z₁, z₂)⁻¹`. -/
def Hinv (x : RealDomain D a) : T2 :=
  algebraMap E2 (T2) (X2 (0, -1)) * ePlus D a (E := E2) x +
    algebraMap E2 (T2) (X2 (-1, 0)) * eMinus D a (E := E2) x

/-- **Expanding a product with two central splittings.** -/
theorem expand_generic {k T : Type*} [CommRing k] [Ring T] [Algebra k T] (α β γ δ : k)
    (L R S P M P' M' : T) :
    L * (algebraMap k T α * P + algebraMap k T β * M) * R *
        (algebraMap k T γ * P' + algebraMap k T δ * M') * S =
      algebraMap k T (α * γ) * (L * P * R * P' * S) + algebraMap k T (α * δ) * (L * P * R * M' * S) +
        algebraMap k T (β * γ) * (L * M * R * P' * S) +
          algebraMap k T (β * δ) * (L * M * R * M' * S) := by
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_add, add_mul,
    mul_smul_comm, smul_smul, smul_add, mul_assoc]
  module

theorem X2_sums : X2 (0, 1) * X2 (0, -1) = 1 ∧ X2 (0, 1) * X2 (-1, 0) = X2 (-1, 1) ∧
    X2 (1, 0) * X2 (0, -1) = X2 (1, -1) ∧ X2 (1, 0) * X2 (-1, 0) = 1 ∧
    X2 (0, -1) * X2 (0, 1) = 1 ∧ X2 (0, -1) * X2 (1, 0) = X2 (1, -1) ∧
    X2 (-1, 0) * X2 (0, 1) = X2 (-1, 1) ∧ X2 (-1, 0) * X2 (1, 0) = 1 := by
  simp only [X2_mul_X2, Prod.mk_add_mk]
  norm_num [X2_zero]

theorem Hx_mul_Hinv (x : RealDomain D a) : Hx D a x * Hinv D a x = 1 := by
  have h := expand_generic (X2 (0, 1)) (X2 (1, 0)) (X2 (0, -1)) (X2 (-1, 0)) (1 : T2) 1 1
    (ePlus D a (E := E2) x) (eMinus D a (E := E2) x) (ePlus D a (E := E2) x)
    (eMinus D a (E := E2) x)
  simp only [one_mul, mul_one] at h
  obtain ⟨h1, h2, h3, h4, -⟩ := X2_sums
  rw [Hx, Hinv, h, h1, h4, ePlus_mul_self, eMinus_mul_self, ePlus_mul_eMinus, eMinus_mul_ePlus,
    mul_zero, mul_zero, add_zero, add_zero, map_one, one_mul, one_mul, ePlus_add_eMinus]

/-- **The product expansion over `E₂`.** -/
theorem expand (α β γ δ : E2) (L R S P M P' M' : CC) :
    TC L * (algebraMap E2 (T2) α * TC P + algebraMap E2 (T2) β * TC M) * TC R *
        (algebraMap E2 (T2) γ * TC P' + algebraMap E2 (T2) δ * TC M') * TC S =
      algebraMap E2 (T2) (α * γ) * TC (L * P * R * P' * S) +
        algebraMap E2 (T2) (α * δ) * TC (L * P * R * M' * S) +
        algebraMap E2 (T2) (β * γ) * TC (L * M * R * P' * S) +
        algebraMap E2 (T2) (β * δ) * TC (L * M * R * M' * S) := by
  rw [expand_generic]
  simp only [map_mul (tmap (formMtilde D a) iotaQ)]

theorem coords_algebraMap_X2_mem (m : ℤ × ℤ) (hm : m.1 ≤ 0) (c : CC) (i : Idx (formMtilde D a)) :
    coords (formMtilde D a) E2 (algebraMap E2 (T2) (X2 m) * TC c) i ∈ negSubalg := by
  rw [← Algebra.smul_def]
  exact coords_X2_smul_mem D a m hm c i

theorem coords_expand_mem (c₀ c₁ c₃ : CC) (i : Idx (formMtilde D a)) :
    coords (formMtilde D a) E2 (algebraMap E2 (T2) 1 * TC c₀ +
      algebraMap E2 (T2) (X2 (-1, 1)) * TC c₁ +
      algebraMap E2 (T2) (X2 (1, -1)) * TC 0 +
      algebraMap E2 (T2) 1 * TC c₃) i ∈ negSubalg := by
  rw [map_zero, mul_zero, add_zero, map_add, map_add, Pi.add_apply, Pi.add_apply, ← X2_zero]
  exact add_mem (add_mem (coords_algebraMap_X2_mem D a _ (by norm_num) _ _)
    (coords_algebraMap_X2_mem D a _ (by norm_num) _ _))
    (coords_algebraMap_X2_mem D a _ (by norm_num) _ _)

theorem tmap_ePlus_tube (τ : tubeSet D a) :
    ePlus D a (E := E2) (tubeToDomain D a τ) =
      TC (((4 * lam D a τ.1 : ℂ))⁻¹ • (Phi D a τ.1 * PhiBar D a τ.1)) := by
  rw [← ePlus_C, tmap_ePlus]

theorem tmap_eMinus_tube (τ : tubeSet D a) :
    eMinus D a (E := E2) (tubeToDomain D a τ) =
      TC (((4 * lam D a τ.1 : ℂ))⁻¹ • (PhiBar D a τ.1 * Phi D a τ.1)) := by
  rw [← eMinus_C, tmap_eMinus]


/-! ### The Eichler translation `u(τ)` -/

/-- `u = 1 - Z B(b)`. -/
abbrev Uc (b : TubeSpace D) : CC := 1 - Zc D a * Bc D a b
/-- `u⁻¹ = 1 + Z B(b)`. -/
abbrev Uc' (b : TubeSpace D) : CC := 1 + Zc D a * Bc D a b

theorem Uc_mul_Uc' (b : TubeSpace D) : Uc D a b * Uc' D a b = 1 :=
  (eichlerUnit _ _ (Zc_mul_self D a) (Zc_Bc D a b)).val_inv

theorem Uc'_mul_Uc (b : TubeSpace D) : Uc' D a b * Uc D a b = 1 :=
  (eichlerUnit _ _ (Zc_mul_self D a) (Zc_Bc D a b)).inv_val

theorem Phi_Uc (w τ : TubeSpace D) :
    Phi D a τ * Uc D a (τ - w) = Uc D a (τ - w) * Phi D a w := by
  have h := Phi_translate D a w (τ - w)
  rwa [add_sub_cancel] at h

theorem Uc'_Phi (w τ : TubeSpace D) :
    Uc' D a (τ - w) * Phi D a τ = Phi D a w * Uc' D a (τ - w) := by
  calc Uc' D a (τ - w) * Phi D a τ
      = Uc' D a (τ - w) * (Phi D a τ * Uc D a (τ - w)) * Uc' D a (τ - w) := by
        rw [mul_assoc, mul_assoc, Uc_mul_Uc', mul_one]
    _ = Uc' D a (τ - w) * Uc D a (τ - w) * Phi D a w * Uc' D a (τ - w) := by
        rw [Phi_Uc]; simp only [mul_assoc]
    _ = Phi D a w * Uc' D a (τ - w) := by rw [Uc'_mul_Uc, one_mul]

theorem vanish_filtration (w τ : TubeSpace D) (r s : ℂ) :
    Uc' D a (τ - w) * (r • (PhiBar D a τ * Phi D a τ)) * Uc D a (τ - w) *
      (s • (Phi D a w * PhiBar D a w)) * 1 = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_one]
  have : Uc' D a (τ - w) * (PhiBar D a τ * Phi D a τ) * Uc D a (τ - w) *
      (Phi D a w * PhiBar D a w) = 0 := by
    calc _ = Uc' D a (τ - w) * PhiBar D a τ * (Phi D a τ * Uc D a (τ - w)) * Phi D a w *
          PhiBar D a w := by simp only [mul_assoc]
      _ = Uc' D a (τ - w) * PhiBar D a τ * Uc D a (τ - w) * (Phi D a w * Phi D a w) *
          PhiBar D a w := by rw [Phi_Uc]; simp only [mul_assoc]
      _ = 0 := by rw [Phi_mul_self]; simp
  rw [this, smul_zero, smul_zero]

theorem vanish_filtration_inv (w τ : TubeSpace D) (r s : ℂ) :
    1 * (r • (PhiBar D a w * Phi D a w)) * Uc' D a (τ - w) *
      (s • (Phi D a τ * PhiBar D a τ)) * Uc D a (τ - w) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, one_mul]
  have : PhiBar D a w * Phi D a w * Uc' D a (τ - w) * (Phi D a τ * PhiBar D a τ) *
      Uc D a (τ - w) = 0 := by
    calc _ = PhiBar D a w * Phi D a w * (Uc' D a (τ - w) * Phi D a τ) * PhiBar D a τ *
          Uc D a (τ - w) := by simp only [mul_assoc]
      _ = PhiBar D a w * (Phi D a w * Phi D a w) * Uc' D a (τ - w) * PhiBar D a τ *
          Uc D a (τ - w) := by rw [Uc'_Phi]; simp only [mul_assoc]
      _ = 0 := by rw [Phi_mul_self]; simp
  rw [this, smul_zero, smul_zero]

/-- The complex point `u(τ) = 1 - Z B(τ - w)` of `G`. -/
def gHol (w τ : TubeSpace D) : WithConv (HR D a →ₐ[ℝ] ℂ) :=
  (pointsOf D a).symm (eichlerPoint (gC_mem D a _ _) (gC_mem D a _ _) (Zc_mul_self D a)
    (Zc_Bc D a (τ - w)))

theorem pointUnit_gHol (w τ : TubeSpace D) :
    (pointUnit D a (gHol D a w τ) : CC) = Uc D a (τ - w) := by
  rw [← coe_pointsOf, gHol, MulEquiv.apply_symm_apply]; rfl

theorem pointUnit_gHol_inv (w τ : TubeSpace D) :
    (pointUnit D a (gHol D a w τ)⁻¹ : CC) = Uc' D a (τ - w) := by
  rw [← coe_pointsOf, pointsOf_inv, gHol, MulEquiv.apply_symm_apply]; rfl

/-! ### Analyticity of `u` -/

theorem mkPt00_add (w w' : LorentzCoords D) :
    mkPt D 0 0 (w + w') = mkPt D 0 0 w + mkPt D 0 0 w' := by
  simp [mkPt]

theorem mkPt00_smul (r : ℝ) (w : LorentzCoords D) : mkPt D 0 0 (r • w) = r • mkPt D 0 0 w := by
  simp [mkPt]

theorem Bc_add (b b' : TubeSpace D) : Bc D a (b + b') = Bc D a b + Bc D a b' := by
  simp only [Bc, gC, reT_add, imT_add, mkPt00_add, gR_add, smul_add]
  abel

theorem Bc_smul (ζ : ℂ) (b : TubeSpace D) : Bc D a (ζ • b) = ζ • Bc D a b := by
  simp only [Bc, gC, reT_smul, imT_smul, mkPt00_add, mkPt00_smul, gR_add, gR_smul, smul_add,
    smul_smul]
  match_scalars <;> apply Complex.ext <;> simp

/-- `B` is `ℂ`-linear. -/
def BcL : TubeSpace D →ₗ[ℂ] CC where
  toFun := Bc D a
  map_add' := Bc_add D a
  map_smul' := Bc_smul D a

theorem analyticAt_coords_eichler (w : TubeSpace D) (σ : ℂ) (i : Idx (formMtilde D a)) :
    AnalyticAt ℂ (fun τ => coords (formMtilde D a) ℂ
      (1 + σ • (Zc D a * Bc D a (τ - w))) i) w := by
  let L : TubeSpace D →ₗ[ℂ] ℂ := (LinearMap.proj i).comp
    ((coords (formMtilde D a) ℂ).toLinearMap.comp ((LinearMap.mulLeft ℂ (Zc D a)).comp (BcL D a)))
  have hL : AnalyticAt ℂ (fun τ => L (τ - w)) w :=
    ((LinearMap.toContinuousLinearMap L).analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have e : (fun τ => coords (formMtilde D a) ℂ (1 + σ • (Zc D a * Bc D a (τ - w))) i) =
      fun τ => coords (formMtilde D a) ℂ 1 i + σ * L (τ - w) := by
    funext τ
    rw [map_add, map_smul]
    rfl
  rw [e]
  exact analyticAt_const.add (analyticAt_const.mul hL)

theorem analyticAt_gHol (w : TubeSpace D) (f : HR D a) :
    AnalyticAt ℂ (fun τ => (gHol D a w τ).ofConv f) w := by
  refine family_mem D a ((analyticSubalg w).restrictScalars ℝ) (gHol D a w) (fun i => ?_)
    (fun i => ?_) f
  · simp only [pointUnit_gHol]
    have h := analyticAt_coords_eichler D a w (-1) i
    simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
    exact h
  · simp only [pointUnit_gHol_inv]
    have h := analyticAt_coords_eichler D a w 1 i
    simp only [one_smul] at h
    exact h


/-! ### The Hodge filtration moves by `u(τ)` -/

/-- The Hopf algebra of `G_ℝ`, as the datum `gspin` presents it. -/
abbrev HDg : Type := CommHopfAlgCat.baseChange (K := ℝ) (gspin D a hdim).G.obj.obj

/-- The universal point at `τ`, as a point of `GSpin(E₂)`. -/
abbrev Pt (τ : TubeSpace D) : pointsGroup (formMtilde D a) E2 :=
  pointsOf D a (toConv (univPt (gspin D a hdim) (chartFamily D a hdim τ)) :
    WithConv (HR D a →ₐ[ℝ] E2))

theorem coe_Pt (τ : tubeSet D a) :
    ((Pt D a hdim τ.1 : T2ˣ) : T2) = Hx D a (tubeToDomain D a τ) :=
  pointUnit_univPt D a hdim τ

theorem coe_Pt_inv (τ : tubeSet D a) :
    ((((Pt D a hdim τ.1)⁻¹ : pointsGroup (formMtilde D a) E2) : T2ˣ) : T2) =
      Hinv D a (tubeToDomain D a τ) := by
  rw [Subgroup.coe_inv]
  apply Units.inv_eq_of_mul_eq_one_right
  rw [coe_Pt]
  exact Hx_mul_Hinv D a _

/-- `ι(g)` for a complex point `g`. -/
abbrev Ai (g : WithConv (HR D a →ₐ[ℝ] ℂ)) : pointsGroup (formMtilde D a) E2 :=
  pointsOf D a (AlgHom.mapValue iota g)

theorem coe_Ai (g : WithConv (HR D a →ₐ[ℝ] ℂ)) :
    ((Ai D a g : T2ˣ) : T2) = TC (pointUnit D a g : CC) := by
  rw [coe_pointsOf, coe_pointUnit_mapValue]

theorem coe_Ai_inv (g : WithConv (HR D a →ₐ[ℝ] ℂ)) :
    ((((Ai D a g)⁻¹ : pointsGroup (formMtilde D a) E2) : T2ˣ) : T2) =
      TC (pointUnit D a g⁻¹ : CC) := by
  rw [Ai, ← pointsOf_inv, ← mapValue_inv, coe_pointsOf, coe_pointUnit_mapValue]

theorem coords_neg_of_eq {Z : pointsGroup (formMtilde D a) E2} {c₀ c₁ c₃ : CC}
    (h : ((Z : T2ˣ) : T2) = algebraMap E2 T2 1 * TC c₀ + algebraMap E2 T2 (X2 (-1, 1)) * TC c₁ +
      algebraMap E2 T2 (X2 (1, -1)) * TC 0 + algebraMap E2 T2 1 * TC c₃)
    (i : Idx (formMtilde D a)) :
    coords (formMtilde D a) E2 ((Z : T2ˣ) : T2) i ∈ negSubalg := by
  rw [h]
  exact coords_expand_mem D a c₀ c₁ c₃ i

theorem Hx_tube (τ : tubeSet D a) :
    Hx D a (tubeToDomain D a τ) =
      algebraMap E2 T2 (X2 (0, 1)) * TC (((4 * lam D a τ.1 : ℂ))⁻¹ • (Phi D a τ.1 * PhiBar D a τ.1)) +
        algebraMap E2 T2 (X2 (1, 0)) *
          TC (((4 * lam D a τ.1 : ℂ))⁻¹ • (PhiBar D a τ.1 * Phi D a τ.1)) := by
  rw [Hx, tmap_ePlus_tube, tmap_eMinus_tube]

theorem Hinv_tube (τ : tubeSet D a) :
    Hinv D a (tubeToDomain D a τ) =
      algebraMap E2 T2 (X2 (0, -1)) *
          TC (((4 * lam D a τ.1 : ℂ))⁻¹ • (Phi D a τ.1 * PhiBar D a τ.1)) +
        algebraMap E2 T2 (X2 (-1, 0)) *
          TC (((4 * lam D a τ.1 : ℂ))⁻¹ • (PhiBar D a τ.1 * Phi D a τ.1)) := by
  rw [Hinv, tmap_ePlus_tube, tmap_eMinus_tube]

/-- **The point `u(τ)⁻¹ h_τ u(τ) h_w⁻¹` is `negSubalg`-valued.** -/
theorem exists_negPoint (w τ : tubeSet D a) :
    ∃ A : WithConv (HR D a →ₐ[ℝ] negSubalg),
      (toConv (univPt (gspin D a hdim) (chartFamily D a hdim τ.1)) :
          WithConv (HR D a →ₐ[ℝ] E2)) * AlgHom.mapValue iota (gHol D a w.1 τ.1) =
        AlgHom.mapValue iota (gHol D a w.1 τ.1) * AlgHom.mapValue negSubalg.val A *
          (toConv (univPt (gspin D a hdim) (chartFamily D a hdim w.1)) :
            WithConv (HR D a →ₐ[ℝ] E2)) := by
  set ai := Ai D a (gHol D a w.1 τ.1)
  set y := Pt D a hdim τ.1
  set x := Pt D a hdim w.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := X2_sums
  have hZ : ((((ai⁻¹ * y * ai * x⁻¹ : pointsGroup (formMtilde D a) E2)) : T2ˣ) : T2) =
      TC (Uc' D a (τ.1 - w.1)) * Hx D a (tubeToDomain D a τ) * TC (Uc D a (τ.1 - w.1)) *
        Hinv D a (tubeToDomain D a w) * TC 1 := by
    rw [map_one, mul_one, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul,
      Units.val_mul, Units.val_mul, coe_Ai_inv, coe_Ai, coe_Pt, coe_Pt_inv, pointUnit_gHol,
      pointUnit_gHol_inv]
  have hZ' : (((((ai⁻¹ * y * ai * x⁻¹)⁻¹ : pointsGroup (formMtilde D a) E2)) : T2ˣ) : T2) =
      TC 1 * Hx D a (tubeToDomain D a w) * TC (Uc' D a (τ.1 - w.1)) *
        Hinv D a (tubeToDomain D a τ) * TC (Uc D a (τ.1 - w.1)) := by
    have e : (ai⁻¹ * y * ai * x⁻¹)⁻¹ = x * ai⁻¹ * y⁻¹ * ai := by group
    rw [e, map_one, one_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul,
      Units.val_mul, Units.val_mul, coe_Ai_inv, coe_Ai, coe_Pt, coe_Pt_inv, pointUnit_gHol,
      pointUnit_gHol_inv]
  rw [Hx_tube, Hinv_tube, expand, h1, h2, h3, h4, vanish_filtration] at hZ
  rw [Hx_tube, Hinv_tube, expand, h1, h2, h3, h4, vanish_filtration_inv] at hZ'
  obtain ⟨A, hA⟩ := exists_mapValue_eq D a negSubalg ((pointsOf D a).symm (ai⁻¹ * y * ai * x⁻¹))
    (fun i => by
      rw [← coe_pointsOf, MulEquiv.apply_symm_apply]
      exact coords_neg_of_eq D a hZ i)
    (fun i => by
      rw [← coe_pointsOf, pointsOf_inv, MulEquiv.apply_symm_apply]
      exact coords_neg_of_eq D a hZ' i)
  refine ⟨A, (pointsOf D a).injective ?_⟩
  rw [map_mul, map_mul, map_mul, hA, MulEquiv.apply_symm_apply]
  change y * ai = ai * (ai⁻¹ * y * ai * x⁻¹) * x
  group

/-- **Gap (H), filtration half: `F^p` varies holomorphically along the chart.** -/
theorem hasAnalyticFrameAt_hodgeFiltration (x : RealDomain D a) (V : Type) [AddCommGroup V]
    [Module ℝ V] [Module.Finite ℝ V]
    [Comodule ℝ (CommHopfAlgCat.baseChange (K := ℝ) (gspin D a hdim).G.obj.obj) V] (p : ℤ) :
    HasAnalyticFrameAt (fun z => (gspin D a hdim).hodgeFiltration V (chartFamily D a hdim z) p)
      (domainChartHomeomorph D a x) := by
  set w := domainChartHomeomorph D a x
  have hw : w ∈ tubeSet D a := domainChart_mem D a x
  refine hasAnalyticFrameAt_of_map (H := HDg D a hdim)
    (fun τ => (show WithConv (HDg D a hdim →ₐ[ℝ] ℂ) from gHol D a w τ)) (fun f => analyticAt_gHol D a w f)
    ((gspin D a hdim).hodgeFiltration V (chartFamily D a hdim w) p) ?_
  filter_upwards [(isOpen_tubeSet D a).mem_nhds hw] with τ hτ
  obtain ⟨A, hA⟩ := exists_negPoint D a hdim ⟨w, hw⟩ ⟨τ, hτ⟩
  exact hodgeFiltration_eq_map (gspin D a hdim) V (x := chartFamily D a hdim w)
    (y := chartFamily D a hdim τ) (show WithConv (HDg D a hdim →ₐ[ℝ] ℂ) from gHol D a w τ)
    (show WithConv (HDg D a hdim →ₐ[ℝ] negSubalg) from A) hA p


/-! ### The continuous family `c(τ) = u(τ) n(τ)` -/

section NAbstract

variable {k T : Type*} [Field k] [Ring T] [Algebra k T]

theorem nmat_comm_Phi {Φ Ψ₁ Ψ₂ : T} {P : k} (hΦ : Φ * Φ = 0)
    (hΦ1 : Φ * Ψ₁ + Ψ₁ * Φ = P • 1) (hΦ2 : Φ * Ψ₂ + Ψ₂ * Φ = P • 1) :
    (1 + P⁻¹ • (Φ * (Ψ₁ - Ψ₂))) * Φ = Φ * (1 + P⁻¹ • (Φ * (Ψ₁ - Ψ₂))) := by
  have E1 : Φ * (Φ * Ψ₁ + Ψ₁ * Φ) = Φ * (P • 1) := by rw [hΦ1]
  have E2 : Φ * (Φ * Ψ₂ + Ψ₂ * Φ) = Φ * (P • 1) := by rw [hΦ2]
  have E3 : Φ * Φ * Ψ₁ = 0 * Ψ₁ := by rw [hΦ]
  have E4 : Φ * Φ * Ψ₂ = 0 * Ψ₂ := by rw [hΦ]
  linear_combination (norm := skip) P⁻¹ • E1 - P⁻¹ • E2 - (2 * P⁻¹) • E3 + (2 * P⁻¹) • E4
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc,
    mul_one, one_mul, zero_mul, smul_add, smul_sub, smul_zero]
  module

theorem nmat_conj {Φ Ψ₁ Ψ₂ : T} {P : k} (hP : P ≠ 0) (h1 : Ψ₁ * Ψ₁ = 0) (h2 : Ψ₂ * Ψ₂ = 0)
    (hΦ2 : Φ * Ψ₂ + Ψ₂ * Φ = P • 1) :
    (1 + P⁻¹ • (Φ * (Ψ₁ - Ψ₂))) * Ψ₁ = Ψ₂ * (1 + P⁻¹ • (Φ * (Ψ₁ - Ψ₂))) := by
  have F1 : Φ * (Ψ₁ * Ψ₁) = Φ * 0 := by rw [h1]
  have F2 : Ψ₂ * (Φ * Ψ₂ + Ψ₂ * Φ) = Ψ₂ * (P • 1) := by rw [hΦ2]
  have F3 : Ψ₂ * Ψ₂ * Φ = 0 * Φ := by rw [h2]
  have F4 : (Φ * Ψ₂ + Ψ₂ * Φ) * Ψ₁ = (P • 1) * Ψ₁ := by rw [hΦ2]
  linear_combination (norm := skip) P⁻¹ • F1 + P⁻¹ • F2 - P⁻¹ • F3 - P⁻¹ • F4
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc,
    mul_one, one_mul, zero_mul, mul_zero, smul_add, smul_sub, smul_zero]
  match_scalars <;> field_simp <;> ring

end NAbstract

theorem smul_mem_tensorVectors (r : ℂ) {v : CC} (hv : v ∈ tensorVectors (formMtilde D a) ℂ) :
    r • v ∈ tensorVectors (formMtilde D a) ℂ := by
  rw [Algebra.smul_def]; exact algebraMap_mul_mem_tensorVectors r hv

/-- `κ = λ_w / λ_τ`. -/
abbrev kap (w τ : TubeSpace D) : ℂ := (lam D a w : ℂ) / (lam D a τ : ℂ)

/-- `Ψ(τ) = Φ(τ̄ - (τ - w)) = u⁻¹ Φ̄(τ) u`. -/
abbrev Psi (w τ : TubeSpace D) : CC := Phi D a (star τ - (τ - w))

/-- `B_n = -(4 λ_w)⁻¹ (Φ̄(w) - κ Ψ)`. -/
abbrev Bn (w τ : TubeSpace D) : CC :=
  (-(4 * lam D a w : ℂ)⁻¹) • (PhiBar D a w - kap D a w τ • Psi D a w τ)

theorem Uc_Psi (w τ : TubeSpace D) :
    PhiBar D a τ * Uc D a (τ - w) = Uc D a (τ - w) * Psi D a w τ := by
  have h := Phi_translate D a (star τ - (τ - w)) (τ - w)
  rwa [sub_add_cancel, Phi_star] at h

theorem Phi_eq_conj (w τ : TubeSpace D) :
    Phi D a w = Uc' D a (τ - w) * Phi D a τ * Uc D a (τ - w) := by
  rw [mul_assoc, Phi_Uc, ← mul_assoc, Uc'_mul_Uc, one_mul]

theorem Psi_eq_conj (w τ : TubeSpace D) :
    Psi D a w τ = Uc' D a (τ - w) * PhiBar D a τ * Uc D a (τ - w) := by
  rw [mul_assoc, Uc_Psi, ← mul_assoc, Uc'_mul_Uc, one_mul]

theorem Phi_anticomm_Psi (w τ : TubeSpace D) :
    Phi D a w * Psi D a w τ + Psi D a w τ * Phi D a w = (4 * lam D a τ : ℂ) • (1 : CC) := by
  have e : ∀ X Y : CC, (Uc' D a (τ - w) * X * Uc D a (τ - w)) * (Uc' D a (τ - w) * Y *
      Uc D a (τ - w)) = Uc' D a (τ - w) * (X * Y) * Uc D a (τ - w) := by
    intro X Y
    calc _ = Uc' D a (τ - w) * X * (Uc D a (τ - w) * Uc' D a (τ - w)) * Y * Uc D a (τ - w) := by
          simp only [mul_assoc]
      _ = _ := by rw [Uc_mul_Uc', mul_one]; simp only [mul_assoc]
  rw [Phi_eq_conj D a w τ, Psi_eq_conj, e, e, ← add_mul, ← mul_add, Phi_anticomm_PhiBar,
    mul_smul_comm, mul_one, smul_mul_assoc, Uc'_mul_Uc]

theorem lam_ne_zero (τ : tubeSet D a) : (lam D a τ.1 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt τ.2)

theorem Phi_Bn (w τ : tubeSet D a) :
    Phi D a w.1 * Bn D a w.1 τ.1 + Bn D a w.1 τ.1 * Phi D a w.1 = 0 := by
  have h1 := Phi_anticomm_PhiBar D a w.1
  have h2 := Phi_anticomm_Psi D a w.1 τ.1
  have hτ := lam_ne_zero D a τ
  have hw := lam_ne_zero D a w
  rw [Bn]
  generalize Phi D a w.1 = F at h1 h2 ⊢
  generalize PhiBar D a w.1 = Fb at h1 ⊢
  generalize Psi D a w.1 τ.1 = Ps at h2 ⊢
  have e : F * ((-(4 * lam D a w.1 : ℂ)⁻¹) • (Fb - kap D a w.1 τ.1 • Ps)) +
      (-(4 * lam D a w.1 : ℂ)⁻¹) • (Fb - kap D a w.1 τ.1 • Ps) * F =
      (-(4 * lam D a w.1 : ℂ)⁻¹) • ((F * Fb + Fb * F) - kap D a w.1 τ.1 • (F * Ps + Ps * F)) := by
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub, smul_add]
    module
  rw [e, h1, h2, smul_smul, kap,
    show (lam D a w.1 : ℂ) / (lam D a τ.1) * (4 * lam D a τ.1) = 4 * lam D a w.1 by
      field_simp, sub_self, smul_zero]

theorem PhiBar_mem (τ : TubeSpace D) : PhiBar D a τ ∈ tensorVectors (formMtilde D a) ℂ := by
  rw [← Phi_star]; exact gC_mem D a _ _

theorem Bn_mem (w τ : TubeSpace D) : Bn D a w τ ∈ tensorVectors (formMtilde D a) ℂ :=
  smul_mem_tensorVectors D a _ (sub_mem (PhiBar_mem D a w)
    (smul_mem_tensorVectors D a _ (gC_mem D a _ _)))

/-- `n(τ) = 1 - Φ(w) B_n`. -/
def gN (w τ : tubeSet D a) : WithConv (HR D a →ₐ[ℝ] ℂ) :=
  (pointsOf D a).symm (eichlerPoint (Z := Phi D a w.1) (B := Bn D a w.1 τ.1) (gC_mem D a _ _)
    (Bn_mem D a w.1 τ.1) (Phi_mul_self D a w.1) (Phi_Bn D a w τ))


theorem pointUnit_gN (w τ : tubeSet D a) :
    (pointUnit D a (gN D a w τ) : CC) = 1 - Phi D a w.1 * Bn D a w.1 τ.1 := by
  rw [← coe_pointsOf, gN, MulEquiv.apply_symm_apply]; rfl

theorem pointUnit_gN_inv (w τ : tubeSet D a) :
    (pointUnit D a (gN D a w τ)⁻¹ : CC) = 1 + Phi D a w.1 * Bn D a w.1 τ.1 := by
  rw [← coe_pointsOf, pointsOf_inv, gN, MulEquiv.apply_symm_apply]; rfl

/-- `c(τ) = u(τ) n(τ)` conjugates `Φ(w)` to `Φ(τ)` and `Φ̄(w)` to `κ Φ̄(τ)`. -/
theorem c_Phi (w τ : tubeSet D a) :
    (Uc D a (τ.1 - w.1) * (1 - Phi D a w.1 * Bn D a w.1 τ.1)) * Phi D a w.1 =
      Phi D a τ.1 * (Uc D a (τ.1 - w.1) * (1 - Phi D a w.1 * Bn D a w.1 τ.1)) ∧
    (Uc D a (τ.1 - w.1) * (1 - Phi D a w.1 * Bn D a w.1 τ.1)) * PhiBar D a w.1 =
      kap D a w.1 τ.1 • (PhiBar D a τ.1 * (Uc D a (τ.1 - w.1) *
        (1 - Phi D a w.1 * Bn D a w.1 τ.1))) := by
  have hw := lam_ne_zero D a w
  have hτ := lam_ne_zero D a τ
  have hN : 1 - Phi D a w.1 * Bn D a w.1 τ.1 = 1 + ((4 * lam D a w.1 : ℂ))⁻¹ •
      (Phi D a w.1 * (PhiBar D a w.1 - kap D a w.1 τ.1 • Psi D a w.1 τ.1)) := by
    rw [Bn, mul_smul_comm, neg_smul, sub_neg_eq_add]
  have hΦ2 : Phi D a w.1 * (kap D a w.1 τ.1 • Psi D a w.1 τ.1) +
      kap D a w.1 τ.1 • Psi D a w.1 τ.1 * Phi D a w.1 = (4 * lam D a w.1 : ℂ) • (1 : CC) := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, Phi_anticomm_Psi, smul_smul, kap]
    congr 1; field_simp
  have h1 : PhiBar D a w.1 * PhiBar D a w.1 = 0 := by rw [← Phi_star]; exact Phi_mul_self D a _
  have h2 : kap D a w.1 τ.1 • Psi D a w.1 τ.1 * (kap D a w.1 τ.1 • Psi D a w.1 τ.1) = 0 := by
    rw [smul_mul_smul_comm, Phi_mul_self, smul_zero]
  have nΦ := nmat_comm_Phi (Phi_mul_self D a w.1) (Phi_anticomm_PhiBar D a w.1) hΦ2
  have nΨ := nmat_conj (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hw) h1 h2 hΦ2
  rw [← hN] at nΦ nΨ
  constructor
  · rw [mul_assoc, nΦ, ← mul_assoc, ← mul_assoc, ← Phi_Uc]
  · rw [mul_assoc, nΨ, ← mul_assoc, mul_smul_comm, smul_mul_assoc, ← Uc_Psi, mul_assoc]

theorem c_ePlus (w τ : tubeSet D a) :
    (Uc D a (τ.1 - w.1) * (1 - Phi D a w.1 * Bn D a w.1 τ.1)) *
        (((4 * lam D a w.1 : ℂ))⁻¹ • (Phi D a w.1 * PhiBar D a w.1)) =
      (((4 * lam D a τ.1 : ℂ))⁻¹ • (Phi D a τ.1 * PhiBar D a τ.1)) *
        (Uc D a (τ.1 - w.1) * (1 - Phi D a w.1 * Bn D a w.1 τ.1)) := by
  obtain ⟨hΦ, hΦb⟩ := c_Phi D a w τ
  have hw := lam_ne_zero D a w
  have hτ := lam_ne_zero D a τ
  rw [mul_smul_comm, ← mul_assoc, hΦ, mul_assoc, hΦb, mul_smul_comm, smul_smul, smul_mul_assoc,
    ← mul_assoc, kap]
  congr 1; field_simp

theorem c_eMinus (w τ : tubeSet D a) :
    (Uc D a (τ.1 - w.1) * (1 - Phi D a w.1 * Bn D a w.1 τ.1)) *
        (((4 * lam D a w.1 : ℂ))⁻¹ • (PhiBar D a w.1 * Phi D a w.1)) =
      (((4 * lam D a τ.1 : ℂ))⁻¹ • (PhiBar D a τ.1 * Phi D a τ.1)) *
        (Uc D a (τ.1 - w.1) * (1 - Phi D a w.1 * Bn D a w.1 τ.1)) := by
  obtain ⟨hΦ, hΦb⟩ := c_Phi D a w τ
  have hw := lam_ne_zero D a w
  have hτ := lam_ne_zero D a τ
  rw [mul_smul_comm, ← mul_assoc, hΦb, smul_mul_assoc, mul_assoc, hΦ, smul_smul, smul_mul_assoc,
    ← mul_assoc, kap]
  congr 1; field_simp

theorem Hx_comm (w τ : tubeSet D a) (c : CC)
    (hP : c * (((4 * lam D a w.1 : ℂ))⁻¹ • (Phi D a w.1 * PhiBar D a w.1)) =
      (((4 * lam D a τ.1 : ℂ))⁻¹ • (Phi D a τ.1 * PhiBar D a τ.1)) * c)
    (hM : c * (((4 * lam D a w.1 : ℂ))⁻¹ • (PhiBar D a w.1 * Phi D a w.1)) =
      (((4 * lam D a τ.1 : ℂ))⁻¹ • (PhiBar D a τ.1 * Phi D a τ.1)) * c) :
    Hx D a (tubeToDomain D a τ) * TC c = TC c * Hx D a (tubeToDomain D a w) := by
  have e : ∀ (X : E2) (eτ ew : CC), c * ew = eτ * c →
      algebraMap E2 T2 X * TC eτ * TC c = TC c * (algebraMap E2 T2 X * TC ew) := by
    intro X eτ ew h
    rw [mul_assoc, ← map_mul, ← h, map_mul, ← mul_assoc, Algebra.commutes, mul_assoc]
  rw [Hx_tube, Hx_tube, add_mul (algebraMap E2 T2 (X2 (0, 1)) * TC _), mul_add (TC c),
    e _ _ _ hP, e _ _ _ hM]


/-! ### Continuity of `c(τ)` -/

open Classical in
/-- `n(τ)`, extended by `1` off the tube. -/
def gN' (w : tubeSet D a) (τ : TubeSpace D) : WithConv (HR D a →ₐ[ℝ] ℂ) :=
  if h : τ ∈ tubeSet D a then gN D a w ⟨τ, h⟩ else 1

theorem continuousAt_coords_n (w : tubeSet D a) (σ : ℂ) (i : Idx (formMtilde D a)) :
    ContinuousAt (fun τ => coords (formMtilde D a) ℂ
      (1 + σ • (Phi D a w.1 * Bn D a w.1 τ)) i) w.1 := by
  let ℓ : RealMtilde D →ₗ[ℝ] ℂ := (LinearMap.proj (R := ℝ) (φ := fun _ : Idx (formMtilde D a) => ℂ) i).comp
    (((coords (formMtilde D a) ℂ).toLinearMap.restrictScalars ℝ).comp
      ((LinearMap.mulLeft ℝ (Phi D a w.1)).comp
        ((gammaR D a (R := ℂ)).toLinearMap.comp (ι (realFormMtilde D a)))))
  have hℓ : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  have hpsi : ∀ t : TubeSpace D, coords (formMtilde D a) ℂ (Phi D a w.1 * Phi D a t) i =
      ℓ (tubeU D a t) + Complex.I * ℓ (tubeV D a t) := by
    intro t
    show coords (formMtilde D a) ℂ (Phi D a w.1 * (gR D a (tubeU D a t) +
      Complex.I • gR D a (tubeV D a t))) i = _
    rw [mul_add, mul_smul_comm, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have e : (fun τ => coords (formMtilde D a) ℂ (1 + σ • (Phi D a w.1 * Bn D a w.1 τ)) i) =
      fun τ => coords (formMtilde D a) ℂ 1 i + σ * ((-(4 * lam D a w.1 : ℂ)⁻¹) *
        (coords (formMtilde D a) ℂ (Phi D a w.1 * PhiBar D a w.1) i -
          kap D a w.1 τ * (ℓ (tubeU D a (star τ - (τ - w.1))) +
            Complex.I * ℓ (tubeV D a (star τ - (τ - w.1)))))) := by
    funext τ
    rw [← hpsi, Bn, mul_smul_comm, mul_sub, mul_smul_comm, map_add, map_smul, map_smul, map_sub,
      map_smul]
    rfl
  rw [e]
  have hlam : ContinuousAt (fun τ : TubeSpace D => (lam D a τ : ℂ)) w.1 :=
    (Complex.continuous_ofReal.comp ((continuous_lorentzForm D a).comp
      (continuous_imT D))).continuousAt
  have hκ : ContinuousAt (fun τ => kap D a w.1 τ) w.1 :=
    continuousAt_const.div hlam (lam_ne_zero D a w)
  have ht : Continuous fun τ : TubeSpace D => star τ - (τ - w.1) :=
    continuous_star.sub (continuous_id.sub continuous_const)
  have hΨ : ContinuousAt (fun τ : TubeSpace D => ℓ (tubeU D a (star τ - (τ - w.1))) +
      Complex.I * ℓ (tubeV D a (star τ - (τ - w.1)))) w.1 :=
    ((hℓ.comp ((continuous_tubeU D a).comp ht)).add
      (continuous_const.mul (hℓ.comp ((continuous_tubeV D a).comp ht)))).continuousAt
  exact continuousAt_const.add (continuousAt_const.mul (continuousAt_const.mul
    (continuousAt_const.sub (hκ.mul hΨ))))

theorem continuousAt_gN' (w : tubeSet D a) (f : HR D a) :
    ContinuousAt (fun τ => (gN' D a w τ).ofConv f) w.1 := by
  refine family_mem D a ((continuousSubalg w.1).restrictScalars ℝ) (gN' D a w) (fun i => ?_)
    (fun i => ?_) f
  · show ContinuousAt (fun z : TubeSpace D =>
      coords (formMtilde D a) ℂ (pointUnit D a (gN' D a w z) : CC) i) w.1
    refine (continuousAt_coords_n D a w (-1) i).congr ?_
    filter_upwards [(isOpen_tubeSet D a).mem_nhds w.2] with τ hτ
    rw [gN', dif_pos hτ, pointUnit_gN, neg_one_smul, ← sub_eq_add_neg]
  · show ContinuousAt (fun z : TubeSpace D =>
      coords (formMtilde D a) ℂ (pointUnit D a (gN' D a w z)⁻¹ : CC) i) w.1
    refine (continuousAt_coords_n D a w 1 i).congr ?_
    filter_upwards [(isOpen_tubeSet D a).mem_nhds w.2] with τ hτ
    rw [gN', dif_pos hτ, pointUnit_gN_inv, one_smul]

theorem family_mul_mem {P H : Type*} [CommRing H] [Bialgebra ℝ H] (S : Subalgebra ℝ (P → ℂ))
    (c₁ c₂ : P → WithConv (H →ₐ[ℝ] ℂ)) (h₁ : ∀ f, (fun z => (c₁ z).ofConv f) ∈ S)
    (h₂ : ∀ f, (fun z => (c₂ z).ofConv f) ∈ S) (f : H) :
    (fun z => (c₁ z * c₂ z).ofConv f) ∈ S := by
  have key : ∀ t : H ⊗[ℝ] H, (fun z => Algebra.TensorProduct.lift (c₁ z).ofConv (c₂ z).ofConv
      (fun _ _ => .all _ _) t) ∈ S := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => convert S.zero_mem using 1; funext z; simp
    | tmul x y =>
      convert S.mul_mem (h₁ x) (h₂ y) using 1; funext z; simp [Algebra.TensorProduct.lift_tmul]
    | add x y hx hy => convert S.add_mem hx hy using 1; funext z; simp
  convert key (Coalgebra.comul f) using 1
  funext z
  exact AlgHom.convMul_apply _ _ f

theorem continuousAt_gCont (w : tubeSet D a) (f : HR D a) :
    ContinuousAt (fun τ => (gHol D a w.1 τ * gN' D a w τ).ofConv f) w.1 :=
  family_mul_mem ((continuousSubalg w.1).restrictScalars ℝ) (gHol D a w.1) (gN' D a w)
    (fun f => (analyticAt_gHol D a w.1 f).continuousAt) (continuousAt_gN' D a w) f

theorem coe_Ai_gCont (w τ : tubeSet D a) :
    ((Ai D a (gHol D a w.1 τ.1 * gN' D a w τ.1) : T2ˣ) : T2) =
      TC (Uc D a (τ.1 - w.1) * (1 - Phi D a w.1 * Bn D a w.1 τ.1)) := by
  rw [coe_Ai, map_mul (pointUnit D a), Units.val_mul, pointUnit_gHol, gN', dif_pos τ.2,
    pointUnit_gN]

theorem hrel_cont (w τ : tubeSet D a) :
    (toConv (univPt (gspin D a hdim) (chartFamily D a hdim τ.1)) :
        WithConv (HR D a →ₐ[ℝ] E2)) * AlgHom.mapValue iota (gHol D a w.1 τ.1 * gN' D a w τ.1) =
      AlgHom.mapValue iota (gHol D a w.1 τ.1 * gN' D a w τ.1) *
        (toConv (univPt (gspin D a hdim) (chartFamily D a hdim w.1)) :
          WithConv (HR D a →ₐ[ℝ] E2)) := by
  set ai := Ai D a (gHol D a w.1 τ.1 * gN' D a w τ.1) with hai
  set y := Pt D a hdim τ.1 with hy
  set x := Pt D a hdim w.1 with hx
  have h : y * ai = ai * x := by
    apply Subtype.ext
    apply Units.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, hai, hy, hx,
      coe_Ai_gCont, coe_Pt, coe_Pt]
    exact Hx_comm D a w τ _ (c_ePlus D a w τ) (c_eMinus D a w τ)
  apply (pointsOf D a).injective
  rw [map_mul (pointsOf D a), map_mul (pointsOf D a)]
  change y * ai = ai * x
  exact h

/-- **Gap (H), decomposition half: `V^{p,q}` varies continuously along the chart.** -/
theorem hasContinuousFrameAt_hodgeComponent (x : RealDomain D a) (V : Type) [AddCommGroup V]
    [Module ℝ V] [Module.Finite ℝ V]
    [Comodule ℝ (CommHopfAlgCat.baseChange (K := ℝ) (gspin D a hdim).G.obj.obj) V] (p q : ℤ) :
    HasContinuousFrameAt
      (fun z => (gspin D a hdim).hodgeComponentAt V (chartFamily D a hdim z) p q)
      (domainChartHomeomorph D a x) := by
  set w := domainChartHomeomorph D a x
  have hw : w ∈ tubeSet D a := domainChart_mem D a x
  refine hasContinuousFrameAt_of_map (H := HDg D a hdim)
    (fun τ => (show WithConv (HDg D a hdim →ₐ[ℝ] ℂ) from gHol D a w τ * gN' D a ⟨w, hw⟩ τ))
    (fun f => continuousAt_gCont D a ⟨w, hw⟩ f)
    ((gspin D a hdim).hodgeComponentAt V (chartFamily D a hdim w) p q) ?_
  filter_upwards [(isOpen_tubeSet D a).mem_nhds hw] with τ hτ
  exact hodgeComponentAt_eq_map (gspin D a hdim) V (x := chartFamily D a hdim w)
    (y := chartFamily D a hdim τ)
    (show WithConv (HDg D a hdim →ₐ[ℝ] ℂ) from gHol D a w τ * gN' D a ⟨w, hw⟩ τ)
    (hrel_cont D a hdim ⟨w, hw⟩ ⟨τ, hτ⟩) p q

/-- **Gap (H): the tube-domain chart is holomorphic for Milne's complex structure on `X`.** -/
theorem chartHolomorphic : ChartHolomorphic D a hdim := fun x V _ _ _ _ =>
  ⟨fun p q => hasContinuousFrameAt_hodgeComponent D a hdim x V p q,
    fun p => hasAnalyticFrameAt_hodgeFiltration D a hdim x V p⟩

end RealLocus.ChartHol
