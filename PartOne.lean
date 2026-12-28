import ShIdentification
import Twist
import StatementOne
import BlackBox.CanonicalModelExists
import BlackBox.CanonicalModelFunctoriality
import BlackBox.ComplexConjugation
import ReflexField
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange

/-!
# `gt-short` Theorem 1.1(1) for the GSpin datum, modulo boxes

`StatementOne.ThmMainPartOne` (gt-short Theorem 1.1(1)) is proved for the GSpin datum
`gspinDatumGe4` (`dim M̃_a ≥ 4`, `ShimuraDatumDim4.lean`; this is `gspinDatum` when
`dim M̃_a ≥ 5`) following gt-short §5, first paragraph, from

* the approved boxes B3′ (`PureDatum.exists_canonicalModel`), B4′ (`complexConjugationFormula`),
  P4b′ (`PureDatum.existsUnique_endomorphism_canonicalModel`);
* the twisting theorem `TwistingTheorem` (Twist.lean's `TwistTarget` plus holomorphy of
  `X'(ℂ) ≃ₜ X(ℂ)`), proved here as `twistingTheorem` from Twist.lean's `exists_twistDatum` and
  `twistTargetAnalytic_of_twistDatum` (`TwistTarget` alone does not suffice: its homeomorphism
  carries no holomorphy);
* two theorem statements taken here as hypotheses of `thmMainPartOne_of` (not boxes; both are
  now PROVED elsewhere, and the hypothesis-free assembly is `PartOneFinal.thmMainPartOne`):
  - (H) `ChartHolomorphic`: the tube-domain chart family `τ ↦ h_{ψ⁻¹τ}` is holomorphic in the
    sense of `PureDatum.IsHolomorphicAt` (Milne SVI Prop. 5.9 for the GSpin datum); proved as
    `ChartHol.chartHolomorphic` (ChartHolomorphic.lean and ChartHolomorphic*.lean);
  - (C) `ModelContinuous`: the bijection `X(ℂ) → Sh_K(ℂ)` of an analytic canonical model is
    continuous. `IsAnalyticModel` with (H) gives continuity of the inverse
    (proved in `thmMainPartOne_of`); the forward direction is proved by invariance of domain
    and Baire as `ModelContinuousProof.modelContinuous` (ModelContinuity.lean,
    ModelContinuousProof.lean), from (H).

## Steps (gt-short §5)

* (a) `alphaE`: `Int(e)` is an endomorphism of the datum; `alphaE_mapPoint`: it maps `h_x` to
  `h_{r_e x}` (`baseChangeMap_adE_comp_deligneHom`, from `J_{r_e x} = e J_x e⁻¹`); on `G(𝔸_f)` it
  is `adEAdelic` (`alphaE_adelic`).
* (b) `E(G,X) = ℚ` (`reflexField_deligneClass`); `pointsRestrict`, `smooth_fQ`,
  `isQuasiProjectiveOver_fQ` move a model over `Spec E` to `Spec ℚ`.
* (c) P4b′ gives `g : X → X` realizing `τ_e`; uniqueness for `𝟙` gives `g ≫ g = 𝟙`.
* (d) B4′ and `shEquiv_conjSh`: complex conjugation of `X(ℂ)` is `c` on `Sh_K(ℂ)`.
* (e) the twist by `g`; `σ = c ∘ τ_e` (`sigmaSh_eq_conjSh_tauSh`).
* (f) holomorphy from `IsAnalyticModel` and (H); continuity of `φ⁻¹` from (H); continuity of
  `φ` is (C).

The parameter `hdim : 4 ≤ dim M̃_a` of this file always holds (`four_le_finrank_Mtilde`;
`dim M̃_a = D.rank + 4`, i.e. `n + 3` with `n ≥ 1` in gt-short), and `PartOneFinal` discharges
it, so the final Theorem 1.1(1) carries no dimension hypothesis.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.Shimura CliffordAlgebra TensorProduct
open TauCeti.SchemePointTopology RealLocus.StatementOne
open RealLocus.Concrete RealLocus.ShimuraComplex RealLocus.GSpinScheme RealLocus.OrientedPositivePlanes

noncomputable section

namespace RealLocus.PartOne

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (D : Datum) {a : ℚ}

local notation "adjE" ha => RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha)

theorem adjE_one (ha : a ≠ 0) : RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) 1 = 1 := by
  simp [RealLocus.cliffordAdjoint]

theorem adjE_smul (ha : a ≠ 0) (c : ℝ) (x : CliffordAlgebra (realFormMtilde D a)) :
    RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) (c • x) =
      c • RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) x := by
  simp [RealLocus.cliffordAdjoint]

theorem adjE_add (ha : a ≠ 0) (x y : CliffordAlgebra (realFormMtilde D a)) :
    RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) (x + y) =
      RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) x +
        RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) y := by
  simp [RealLocus.cliffordAdjoint, mul_add, add_mul]

theorem adjE_sub (ha : a ≠ 0) (x y : CliffordAlgebra (realFormMtilde D a)) :
    RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) (x - y) =
      RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) x -
        RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) y := by
  simp [RealLocus.cliffordAdjoint, mul_sub, sub_mul]

theorem adjE_wedge (ha : a ≠ 0) (u v : RealMtilde D) :
    RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) (wedge _ u v) =
      wedge _ (realReflectE D u) (realReflectE D v) := by
  rw [wedge, wedge, adjE_smul, adjE_sub, cliffordAdjoint_mul_arg, cliffordAdjoint_mul_arg,
    cliffordAdjoint_eUR_ι, cliffordAdjoint_eUR_ι, neg_mul_neg, neg_mul_neg]

/-- `J_{r_e x} = e J_x e⁻¹`. -/
theorem planeJ_reflectionE_smul (ha : a ≠ 0) (x : RealDomain D a) :
    planeJ _ (reflectionE D a • x) =
      RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) (planeJ _ x) := by
  induction x using Quotient.inductionOn with
  | h p =>
    rw [smul_mk, planeJ_mk, planeJ_mk]
    change frameJ _ (realReflectE D p.1.1, realReflectE D p.1.2) = _
    rw [frameJ, frameJ, adjE_smul, adjE_wedge]
    dsimp only
    rw [gram_map (realReflectE D) (realReflectE_form D a)]

theorem planeCplx_reflectionE_smul (ha : a ≠ 0) (x : RealDomain D a) (z : ℂ) :
    planeCplx _ (reflectionE D a • x) z =
      RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) (planeCplx _ x z) := by
  rw [planeCplx_apply, planeCplx_apply, adjE_add, adjE_smul, adjE_smul, adjE_one,
    planeJ_reflectionE_smul D ha]

section Points

variable {R : Type} [CommRing R] [Algebra ℝ R] [Algebra ℚ R] [IsScalarTower ℚ ℝ R]

theorem gammaR_cliffToReal (c : CliffordAlgebra (formMtilde D a)) :
    gammaR D a (R := R) (cliffToReal D a c) = 1 ⊗ₜ c := by
  have h : ((gammaR D a (R := R)).restrictScalars ℚ).comp (cliffToReal D a) =
      Algebra.TensorProduct.includeRight :=
    CliffordAlgebra.hom_ext (LinearMap.ext fun m => by
      simp [cliffToReal_ι, gammaR_ι_MtildeToReal])
  exact DFunLike.congr_fun h c

variable (R) in
/-- `id ⊗ Ad(e)` on `R ⊗[ℚ] C(M̃_a)`, with the concrete type. -/
abbrev tAdE (ha : a ≠ 0) :
    R ⊗[ℚ] CliffordAlgebra (formMtilde D a) →ₐ[ℚ] R ⊗[ℚ] CliffordAlgebra (formMtilde D a) :=
  tensorAdE (formM D) ha R

omit [Algebra ℝ R] [IsScalarTower ℚ ℝ R] in
theorem tAdE_eq_mul (ha : a ≠ 0) (z : R ⊗[ℚ] CliffordAlgebra (formMtilde D a)) :
    tAdE D R ha z =
      (1 ⊗ₜ ((eUQ D ha : (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a))) * z *
        (1 ⊗ₜ (((eUQ D ha)⁻¹ : (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a))) := by
  induction z with
  | tmul r c =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl
  | add x y hx hy => rw [map_add, hx, hy, mul_add, add_mul]

theorem tAdE_gammaR (ha : a ≠ 0) (y : CliffordAlgebra (realFormMtilde D a)) :
    tAdE D R ha (gammaR D a y) =
      gammaR D a (RealLocus.cliffordAdjoint (realFormMtilde D a) (eUR D ha) y) := by
  rw [tAdE_eq_mul, RealLocus.cliffordAdjoint, map_mul, map_mul, ← units_map_eUQ D ha,
    ← map_inv, Units.coe_map, Units.coe_map]
  simp only [MonoidHom.coe_ofClass, gammaR_cliffToReal]

theorem tAdE_psiR (ha : a ≠ 0) (x : RealDomain D a) (t : ℂ ⊗[ℝ] R) :
    tAdE D R ha (psiR D a x t) = psiR D a (reflectionE D a • x) t := by
  induction t with
  | tmul z r =>
    rw [psiR_tmul, psiR_tmul, map_mul, tAdE_gammaR, planeCplx_reflectionE_smul D ha]
    congr 1
    rw [tAdE_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, mul_one, Units.mul_inv]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

theorem adEPointsG_deligneR (ha : a ≠ 0) (x : RealDomain D a) (u : (ℂ ⊗[ℝ] R)ˣ) :
    adEPointsG D ha R (deligneR D a x u) = deligneR D a (reflectionE D a • x) u := by
  apply Subtype.ext
  apply Units.ext
  exact tAdE_psiR D ha x (u : ℂ ⊗[ℝ] R)

end Points


/-! ### `Int(e) ∘ h_x = h_{r_e x}` at the Hopf level -/

local notation "S₀" => CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Gℝ" => TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a)

theorem deligneComp_reflectionE (ha : a ≠ 0) (x : RealDomain D a) (A : CommAlgCat.{0} ℝ)
    (p : WithConv (DeligneTorus.S →ₐ[ℝ] A)) :
    BialgHom.mapDomain (CommHopfAlgCat.baseChangeMap (K := ℝ) (adEHopfG D ha)).hom
        (deligneComp D a x A p) = deligneComp D a (reflectionE D a • x) A p := by
  let := ratAlgebra A
  have := ratAlgebra_isScalarTower A
  simp only [deligneComp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    CommHopfAlgCat.hom_baseChangeMap]
  rw [← BialgHom.baseChangePointsMulEquiv_mapDomain]
  congr 1
  rw [MulEquiv.eq_symm_apply, pointsMulEquiv_adEHopfG, MulEquiv.apply_symm_apply,
    adEPointsG_deligneR]

/-- **`Int(e) ∘ h_x = h_{r_e x}`**: composing the Deligne homomorphism of `x` with the base change
of `Ad(e)` gives the Deligne homomorphism of `r_e x`. -/
theorem baseChangeMap_adE_comp_deligneHom (ha : a ≠ 0) (x : RealDomain D a) :
    CommHopfAlgCat.baseChangeMap (K := ℝ) (adEHopfG D ha) ≫ deligneHom D a x =
      deligneHom D a (reflectionE D a • x) := by
  rw [← CommHopfAlgCat.homOfPointsMap_mapPointsFunctor
    (CommHopfAlgCat.baseChangeMap (K := ℝ) (adEHopfG D ha) ≫ deligneHom D a x)]
  conv_rhs => rw [deligneHom]
  congr 1
  ext A p
  change _ = deligneComp D a (reflectionE D a • x) A p
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_comp, NatTrans.comp_app]
  change (CommHopfAlgCat.Hom.mapPointsFunctor _).app A
    ((CommHopfAlgCat.Hom.mapPointsFunctor (deligneHom D a x)).app A p) = _
  rw [deligneHom_points]
  exact deligneComp_reflectionE D ha x A p

section Datum

noncomputable local instance {A : _root_.CommHopfAlgCat.{0} ℚ} {B : _root_.CommHopfAlgCat ℝ} :
    MulAction (HopfAlgebra.points (R := ℝ) (H := ℝ ⊗[ℚ] A) (CommAlgCat.of ℝ ℝ))
      (CommHopfAlgCat.baseChange (K := ℝ) A ⟶ B) :=
  CommHopfAlgCat.instMulActionHom (H := CommHopfAlgCat.baseChange (K := ℝ) A) (L := B)

variable {D} (ha : 0 < a) (hdim : 4 ≤ Module.finrank ℚ (Mtilde D)) (x₀ : RealDomain D a)

/-- **`Int(e)` as an endomorphism of the GSpin pure Shimura datum.** -/
def alphaE : gspinDatumGe4 ha hdim x₀ ⟶ gspinDatumGe4 ha hdim x₀ where
  comap := adEHopfG D ha.ne'
  map_X := by
    refine (ShimuraData.ConjugacyClass.map_eq_iff_mem_orbit _
      (ShIdentification.domainEquivPoint ha hdim x₀ x₀)).mpr ?_
    change CommHopfAlgCat.baseChangeMap (K := ℝ) (adEHopfG D ha.ne') ≫ deligneHom D a x₀ ∈
      (deligneClass D a x₀).orbit
    rw [baseChangeMap_adE_comp_deligneHom]
    exact deligneHom_mem_orbit_deligneClass D a ha.ne' x₀ _

theorem alphaE_mapPoint (x : RealDomain D a) :
    (alphaE ha hdim x₀).mapPoint (ShIdentification.domainEquivPoint ha hdim x₀ x) =
      ShIdentification.domainEquivPoint ha hdim x₀ (reflectionE D a • x) :=
  Subtype.ext (baseChangeMap_adE_comp_deligneHom D ha.ne' x)

theorem alphaE_adelic (g : GAf D a (NumberField.RingOfIntegers ℚ)) :
    WithConv.toConv ((WithConv.ofConv g).comp
      ((alphaE ha hdim x₀).comap.hom : (gspinDatumGe4 ha hdim x₀).G.obj.obj →ₐ[ℚ]
        (gspinDatumGe4 ha hdim x₀).G.obj.obj)) = adEAdelic D a _ ha.ne' g :=
  rfl

end Datum

section BaseTransport

variable {E : IntermediateField ℚ ℂ}

theorem bijective_algebraMap_of_eq_bot (hE : E = ⊥) : Function.Bijective (algebraMap ℚ E) := by
  refine ⟨(algebraMap ℚ E).injective, fun z => ?_⟩
  have hz : (z : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := hE ▸ z.2
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hz
  exact ⟨q, Subtype.ext hq⟩

/-- `ℚ ≃+* E` for `E = ⊥`. -/
def ratEquivOfEqBot (hE : E = ⊥) : ℚ ≃+* E :=
  RingEquiv.ofBijective (algebraMap ℚ E) (bijective_algebraMap_of_eq_bot hE)

theorem isIso_specAlgebraMap (hE : E = ⊥) : IsIso (Spec.algebraMap ℚ E) := by
  change IsIso (Spec.map (ratEquivOfEqBot hE).toCommRingCatIso.hom)
  infer_instance

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of E))

/-- `X` over `ℚ` through `Spec E ⟶ Spec ℚ`. -/
abbrev fQ : X ⟶ Spec (.of ℚ) := f ≫ Spec.algebraMap ℚ E

theorem restrictBase_surjective (hE : E = ⊥) :
    Function.Surjective (restrictBase (k := ℚ) (R := ℂ) f) := by
  have := isIso_specAlgebraMap hE
  intro y
  refine ⟨⟨y.val, ?_⟩, rfl⟩
  rw [← cancel_mono (Spec.algebraMap ℚ E), Category.assoc, Spec.algebraMap_comp_algebraMap]
  exact y.property

/-- `X(ℂ)` over `E = ℚ` is `X(ℂ)` over `ℚ`. -/
def pointsRestrict (hE : E = ⊥) : Points (R := ℂ) f ≃ₜ ComplexPoints (fQ f) :=
  (isEmbedding_restrictBase (k := ℚ) (R := ℂ) f).toHomeomorphOfSurjective
    (restrictBase_surjective f hE)

@[simp]
theorem pointsRestrict_val (hE : E = ⊥) (z : Points (R := ℂ) f) :
    (pointsRestrict f hE z).val = z.val := rfl

theorem smooth_fQ (hE : E = ⊥) [Smooth f] : Smooth (fQ f) := by
  have := isIso_specAlgebraMap hE
  infer_instance

theorem isQuasiProjectiveOver_fQ (hE : E = ⊥) (hf : IsQuasiProjectiveOver f) :
    IsQuasiProjectiveOver (fQ f) := by
  obtain ⟨Y, fY, j, hj, hjf, hY⟩ := hf
  refine ⟨Y, fY ≫ Spec.algebraMap ℚ E, j, hj, by rw [← Category.assoc, hjf], ?_⟩
  let e := ratEquivOfEqBot hE
  let _ : Algebra E ℚ := e.symm.toRingHom.toAlgebra
  let _ : Y.Over (Spec (.of E)) := OverClass.ofHom fY
  let _ : Y.Over (Spec (.of ℚ)) := OverClass.ofHom (fY ≫ Spec.algebraMap ℚ E)
  have hiso : IsIso (Spec.map (CommRingCat.ofHom (algebraMap E ℚ))) := by
    change IsIso (Spec.map e.symm.toCommRingCatIso.hom)
    infer_instance
  have hcomp : (algebraMap ℚ E).comp (algebraMap E ℚ) = RingHom.id E :=
    RingHom.ext fun z => e.apply_symm_apply z
  have hsq : IsPullback (𝟙 Y) (Y ↘ Spec (.of ℚ)) (Y ↘ Spec (.of E))
      (Spec.map (CommRingCat.ofHom (algebraMap E ℚ))) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    change 𝟙 Y ≫ fY = (fY ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ E))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap E ℚ))
    rw [Category.id_comp, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp]
    simp
  have : Y.IsProjectiveOver E := hY
  exact Scheme.IsProjectiveOver.of_isPullback hsq

theorem restrictBase_galoisPoints (hE' : ∀ z ∈ E, starRingEnd ℂ z = z) (z : Points (R := ℂ) f) :
    restrictBase (k := ℚ) f (galoisPoints f (conjAlgHomOfReal E hE') z) =
      conjPoints (fQ f) (restrictBase (k := ℚ) f z) :=
  rfl

theorem restrictBase_map (g : X ⟶ X) (hg : g ≫ f = f) (z : Points (R := ℂ) f) :
    restrictBase (k := ℚ) f (map g hg z) =
      map g (show g ≫ f ≫ _ = f ≫ _ by rw [← Category.assoc, hg]) (restrictBase (k := ℚ) f z) :=
  rfl

end BaseTransport


/-! ### Twists that preserve holomorphic families -/

section TwistAnalytic

open RealLocus.Twist

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℚ)) (τ : X ⟶ X) (hτ : τ ≫ f = f)

/-- **The twisting theorem, with holomorphy.** Twist.lean's `TwistTarget`, together with: the
identification `h : X'(ℂ) ≃ₜ X(ℂ)` carries holomorphic families of points of `X` to holomorphic
families of points of `X'` (through `h⁻¹`). The extra clause is needed to transport the
holomorphy of Theorem 1.1(1) to the twist; it holds for the identification of a `TwistDatum`
(`twistTargetAnalytic_of_twistDatum`). -/
def TwistTargetAnalytic : Prop :=
  ∃ (X' : Scheme.{0}) (f' : X' ⟶ Spec (.of ℚ)) (h : ComplexPoints f' ≃ₜ ComplexPoints f),
    Smooth f' ∧ IsQuasiProjectiveOver f' ∧
      (∀ z, h (conjPoints f' z) = map τ hτ (conjPoints f (h z))) ∧
      ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] (u : P → ComplexPoints f) (w : P),
        IsAnalyticFamilyAt u w → IsAnalyticFamilyAt (fun z => h.symm (u z)) w

theorem twistTarget_of_twistTargetAnalytic (H : TwistTargetAnalytic f τ hτ) :
    TwistTarget f τ hτ := by
  obtain ⟨X', f', h, h₁, h₂, h₃, -⟩ := H
  exact ⟨X', f', h, h₁, h₂, h₃⟩

variable {f τ hτ} {F : Type} [Field F] [Algebra ℚ F] [Algebra F ℂ] [IsScalarTower ℚ F ℂ]
  {σ : F →ₐ[ℚ] F}

/-- The identification `X'(ℂ) ≃ₜ X(ℂ)` of a twist datum carries holomorphic families of `X` to
holomorphic families of `X'`: it is built from base-change identifications and an isomorphism of
schemes. -/
theorem isAnalyticFamilyAt_pointsHomeomorph_symm (Dt : TwistDatum F f τ hτ σ)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {u : P → ComplexPoints f} {w : P}
    (hu : IsAnalyticFamilyAt u w) :
    IsAnalyticFamilyAt (fun z => Dt.pointsHomeomorph.symm (u z)) w := by
  have h₁ := (isAnalyticFamilyAt_pointsBaseChangeEquiv_symm_iff Dt.B.isPullback).mpr hu
  have h₂ := h₁.map (fY := Dt.B'.π) Dt.φ.inv (by rw [← Dt.hφ, Iso.inv_hom_id_assoc])
  exact h₂.pointsBaseChangeEquiv Dt.B'.isPullback

/-- A twist datum with quasi-projective twist gives `TwistTargetAnalytic`. -/
theorem twistTargetAnalytic_of_twistDatum (Dt : TwistDatum F f τ hτ σ) [Smooth f]
    (hσ : (conjQ.comp (IsScalarTower.toAlgHom ℚ F ℂ)).comp σ = IsScalarTower.toAlgHom ℚ F ℂ)
    (hqp : IsQuasiProjectiveOver Dt.f') : TwistTargetAnalytic f τ hτ :=
  ⟨Dt.X', Dt.f', Dt.pointsHomeomorph, Dt.smooth, hqp, Dt.pointsHomeomorph_conjPoints hσ,
    fun _ _ _ _ _ hu => isAnalyticFamilyAt_pointsHomeomorph_symm Dt hu⟩

end TwistAnalytic

/-! ### Assembly: Theorem 1.1(1) for the GSpin datum -/

section Assembly

open RealLocus.ShIdentification NumberField Filter Topology

variable (D : Datum) (a : ℚ) [Fact (0 < a)] (hdim : 4 ≤ Module.finrank ℚ (Mtilde D))

/-- The GSpin pure Shimura datum, marked at the base point of `𝒟`. -/
abbrev gspin : PureDatum :=
  gspinDatumGe4 (Fact.out : 0 < a) hdim (domainBasepoint D a Fact.out)

/-- The family `τ ↦ h_{ψ⁻¹ τ}` of points of the datum along the tube-domain chart `ψ`. -/
def chartFamily (τ : TubeSpace D) : (gspin D a hdim).Point :=
  domainEquivPoint Fact.out hdim (domainBasepoint D a Fact.out)
    ((domainChartHomeomorph D a).symm τ)

/-- **Gap (H): the tube-domain chart is holomorphic for Milne's complex structure on `X`.** For
every `x ∈ 𝒟`, the family `τ ↦ h_{ψ⁻¹ τ}` is holomorphic at `ψ x` in the sense of
`PureDatum.IsHolomorphicAt` (Milne SVI Prop. 5.9: for every real representation of `G_ℝ` the
Hodge components vary continuously and the Hodge filtrations holomorphically). A theorem
statement; proved as `ChartHol.chartHolomorphic` (ChartHolomorphic.lean). -/
def ChartHolomorphic : Prop :=
  ∀ x : RealDomain D a,
    (gspin D a hdim).IsHolomorphicAt (chartFamily D a hdim) (domainChartHomeomorph D a x)

/-- **Gap (C): continuity of an analytic model.** For a smooth quasi-projective canonical model
`(X, φ)` with `IsAnalyticModel`, the bijection `X(ℂ) → Sh_K(ℂ)` is continuous. (Its inverse is
continuous by `IsAnalyticModel` and `ChartHolomorphic`, see `thmMainPartOne_of`.) A theorem
statement; proved from (H) by invariance of domain as `ModelContinuousProof.modelContinuous`. -/
def ModelContinuous (K : Subgroup (GAf D a (𝓞 ℚ))) : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of (gspin D a hdim).reflexField))
    (φ : Points (R := ℂ) f ≃ (gspin D a hdim).ShPoints K),
    Smooth f → IsQuasiProjectiveOver f → IsAnalyticModel (gspin D a hdim) K f φ →
      IsCanonicalModel (gspin D a hdim) K f φ →
        Continuous fun z => (shEquiv Fact.out hdim (domainBasepoint D a Fact.out) K).symm (φ z)

/-- **Gap (T): the twisting theorem** (Twist.lean gaps G1, G2, with holomorphy): every smooth
quasi-projective `X` over `ℚ` with an involution `τ` over `ℚ` has a twist as in
`TwistTargetAnalytic`. Proved in `twistingTheorem`. -/
def TwistingTheorem : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of ℚ)) (τ : X ⟶ X) (hτ : τ ≫ f = f),
    Smooth f → IsQuasiProjectiveOver f → τ ≫ τ = 𝟙 X → TwistTargetAnalytic f τ hτ

/-- The twisting theorem (T) holds: twist along `ℚ(i)/ℚ` (Twist.lean `exists_twistDatum`), with
holomorphy from `twistTargetAnalytic_of_twistDatum`. -/
theorem twistingTheorem : TwistingTheorem := by
  intro X f τ hτ hsm hqp hττ
  have := hsm
  let : Algebra RealLocus.Twist.QI ℂ := RealLocus.Twist.embQI.toRingHom.toAlgebra
  have : IsScalarTower ℚ RealLocus.Twist.QI ℂ :=
    IsScalarTower.of_algebraMap_eq fun r => (RealLocus.Twist.embQI.commutes r).symm
  obtain ⟨Dt, hDt⟩ := RealLocus.Twist.exists_twistDatum RealLocus.Twist.finrank_QI
    RealLocus.Twist.conjQI RealLocus.Twist.conjQI_comp_conjQI RealLocus.Twist.conjQI_root_ne
    hτ hττ hqp
  refine twistTargetAnalytic_of_twistDatum Dt ?_ hDt
  refine AdjoinRoot.algHom_ext ?_
  change conjQ (RealLocus.Twist.embQI (RealLocus.Twist.conjQI _)) = RealLocus.Twist.embQI _
  simp [RealLocus.Twist.conjQI_root, RealLocus.Twist.embQI_root]

omit [Fact (0 < a)] in
theorem conj_eq_of_mem_bot {E : IntermediateField ℚ ℂ} (hE : E = ⊥) :
    ∀ z ∈ E, starRingEnd ℂ z = z := by
  intro z hz
  rw [hE] at hz
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
  rw [eq_ratCast (algebraMap ℚ ℂ) q, map_ratCast]

/-- **`gt-short` Theorem 1.1(1) for the GSpin datum**, modulo the approved boxes B3′, B4′, P4b′
and the gaps (H) `ChartHolomorphic`, (C) `ModelContinuous`. -/
theorem thmMainPartOne_of (K : Subgroup (GAf D a (𝓞 ℚ))) (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ))))
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) (hK : LevelN.IsPinkNeat K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (Fact.out : 0 < a).ne' k ∈ K)
    (hch : ChartHolomorphic D a hdim) (hcont : ModelContinuous D a hdim K) :
    ThmMainPartOne D a K hKe := by
  have ha : 0 < a := Fact.out
  set x₀ := domainBasepoint D a ha with hx₀
  set Dm := gspin D a hdim with hDm
  have hE : Dm.reflexField = ⊥ := reflexField_deligneClass D a ha x₀
  have hE' : ∀ z ∈ Dm.reflexField, starRingEnd ℂ z = z := conj_eq_of_mem_bot hE
  -- (b) B3′: the canonical model over `E(G,X) = ℚ`
  obtain ⟨X, f, φ, hsm, hqp, han, hcan⟩ := PureDatum.exists_canonicalModel Dm K hKo hKc hK
  -- (a), (c) P4b′: `τ_e` is induced by a unique `ℚ`-morphism `g`
  have hαK : ∀ k ∈ K, WithConv.toConv ((WithConv.ofConv k).comp
      ((alphaE ha hdim x₀).comap.hom : Dm.G.obj.obj →ₐ[ℚ] Dm.G.obj.obj)) ∈ K :=
    fun k hk => hKe k hk
  obtain ⟨g, ⟨hg, hgpt⟩, -⟩ := PureDatum.existsUnique_endomorphism_canonicalModel Dm
    (alphaE ha hdim x₀) K hKo hKc hK hαK f φ hsm hqp han hcan
  have hgg : g ≫ g = 𝟙 X := by
    obtain ⟨g₁, -, huniq⟩ := PureDatum.existsUnique_endomorphism_canonicalModel Dm (𝟙 Dm) K hKo
      hKc hK (fun k hk => hk) f φ hsm hqp han hcan
    have hid : ∀ (x : Dm.Point) (b : Dm.FinAdelicPoints),
        (PureDatum.ShPoints.mk Dm ((𝟙 Dm : Dm ⟶ Dm).mapPoint x)
          (WithConv.toConv ((WithConv.ofConv b).comp
            ((𝟙 Dm : Dm ⟶ Dm).comap.hom : Dm.G.obj.obj →ₐ[ℚ] Dm.G.obj.obj))) : Dm.ShPoints K) =
          PureDatum.ShPoints.mk Dm x b := by
      intro x b
      rw [PureDatum.id_mapPoint]
      rfl
    have e₁ := huniq (g ≫ g) ⟨by rw [Category.assoc, hg, hg], fun x b => by
      rw [hid, ← SchemePointTopology.map_map g g hg hg]
      obtain ⟨y, rfl⟩ := (domainEquivPoint ha hdim x₀).surjective x
      rw [hgpt, alphaE_mapPoint, hgpt, alphaE_mapPoint, smul_smul, reflectionE_mul_self, one_smul]
      exact congrArg (fun c => φ.symm (PureDatum.ShPoints.mk Dm (domainEquivPoint ha hdim x₀ y) c))
        (adEAdelic_adEAdelic D a _ ha.ne' b)⟩
    have e₂ := huniq (𝟙 X) ⟨Category.id_comp f, fun x b => by rw [hid, SchemePointTopology.map_id]⟩
    exact e₁.trans e₂.symm
  -- base change of everything to `ℚ`
  have : Smooth f := hsm
  set ρ := pointsRestrict f hE with hρ
  have hgq : g ≫ fQ f = fQ f := by
    change g ≫ f ≫ _ = f ≫ _
    rw [← Category.assoc, hg]
  let ψ : ComplexPoints (fQ f) ≃ Sh D a (𝓞 ℚ) ha K :=
    ρ.symm.toEquiv.trans (φ.trans (shEquiv ha hdim x₀ K).symm)
  have hψsymm : ∀ (x : RealDomain D a) (b : GAf D a (𝓞 ℚ)),
      ψ.symm (Sh.mk D a (𝓞 ℚ) ha K x b) =
        ρ (φ.symm (PureDatum.ShPoints.mk Dm (domainEquivPoint ha hdim x₀ x) b)) :=
    fun _ _ => rfl
  -- (d) B4′: complex conjugation is `c`
  have hψconj : ∀ y, ψ (conjPoints (fQ f) y) = conjSh ha (𝓞 ℚ) K (ψ y) := by
    intro y
    obtain ⟨y₀, rfl⟩ := ρ.surjective y
    have hc := complexConjugationFormula Dm (isConjStable_gspinDatum ha hdim x₀) hE' K hKo hKc
      f φ ⟨hK, hsm, hqp, han⟩ hcan y₀
    have h₁ : conjPoints (fQ f) (ρ y₀) = ρ (galoisPoints f (conjAlgHomOfReal _ hE') y₀) :=
      (restrictBase_galoisPoints f hE' y₀).symm
    change (shEquiv ha hdim x₀ K).symm (φ (ρ.symm (conjPoints (fQ f) (ρ y₀)))) =
      conjSh ha (𝓞 ℚ) K ((shEquiv ha hdim x₀ K).symm (φ (ρ.symm (ρ y₀))))
    rw [h₁, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, hc, Equiv.symm_apply_eq,
      shEquiv_conjSh, Equiv.apply_symm_apply]
  -- `g` is `τ_e`
  have hψtau : ∀ y, ψ (map g hgq y) = tauSh ha (𝓞 ℚ) K hKe (ψ y) := by
    intro y
    obtain ⟨x, b, hxb⟩ := Sh.mk_surjective D a (𝓞 ℚ) ha K (ψ y)
    obtain rfl : y = ψ.symm (Sh.mk D a (𝓞 ℚ) ha K x b) := by rw [hxb, Equiv.symm_apply_apply]
    rw [Equiv.apply_symm_apply, tauSh_mk, ← Equiv.eq_symm_apply, hψsymm, hψsymm]
    have hm : ∀ z, map g hgq (ρ z) = ρ (map g hg z) := fun z => rfl
    rw [hm]
    refine congrArg ρ ((hgpt _ _).trans ?_)
    rw [alphaE_mapPoint]
    rfl
  have hψsigma : ∀ y, ψ (map g hgq (conjPoints (fQ f) y)) =
      sigmaSh D a (𝓞 ℚ) ha K hKe (ψ y) := by
    intro y
    rw [hψtau, hψconj, ← conjSh_tauSh, ← sigmaSh_eq_conjSh_tauSh]
  -- (f) holomorphy of `x ↦ ψ⁻¹[x, b]` along the chart, from `IsAnalyticModel` and (H)
  have hanQ : ∀ (b : GAf D a (𝓞 ℚ)) (x : RealDomain D a),
      IsAnalyticFamilyAt (fun τ : TubeSpace D =>
        ψ.symm (Sh.mk D a (𝓞 ℚ) ha K ((domainChartHomeomorph D a).symm τ) b))
        (domainChartHomeomorph D a x) := by
    intro b x
    have h₁ := han b (TubeSpace D) (chartFamily D a hdim) _ (hch x)
    exact (isAnalyticFamilyAt_restrictBase_iff (k := ℚ)).mpr h₁
  -- continuity of `ψ⁻¹`
  have hcontsymm : Continuous ψ.symm := by
    refine (isQuotientMap_quotient_mk' (s := shSetoid D a (𝓞 ℚ) ha K)).continuous_iff.mpr ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨x, b⟩
    have hsrc : ∀ x' : RealDomain D a, x' ∈ (domainChartHomeomorph D a).source := fun x' => by
      rw [domainChartHomeomorph_source]; trivial
    have hFb : ContinuousAt (fun x' => ψ.symm (Sh.mk D a (𝓞 ℚ) ha K x' b)) x := by
      have h₁ := ((hanQ b x).continuousAt).comp ((domainChartHomeomorph D a).continuousAt (hsrc x))
      refine h₁.congr (Eventually.of_forall fun x' => ?_)
      simp only [Function.comp_apply, (domainChartHomeomorph D a).left_inv (hsrc x')]
    have hnhds : {p : RealDomain D a × GAf D a (𝓞 ℚ) | b⁻¹ * p.2 ∈ K} ∈ 𝓝 (x, b) := by
      refine IsOpen.mem_nhds (hKo.preimage (continuous_const.mul continuous_snd)) ?_
      simp [K.one_mem]
    refine (hFb.comp continuousAt_fst).congr (Filter.mem_of_superset hnhds fun p hp => ?_)
    change ψ.symm (Sh.mk D a (𝓞 ℚ) ha K p.1 b) = ψ.symm (Sh.mk D a (𝓞 ℚ) ha K p.1 p.2)
    congr 1
    refine (Sh.mk_eq_mk_iff D a (𝓞 ℚ) ha K).mpr ⟨1, b⁻¹ * p.2, hp, by simp, ?_⟩
    simp
  -- (C) continuity of `ψ`
  have hcontψ : Continuous ψ :=
    (hcont X f φ hsm hqp han hcan).comp ρ.symm.continuous
  let Ψ : ComplexPoints (fQ f) ≃ₜ Sh D a (𝓞 ℚ) ha K :=
    { toEquiv := ψ, continuous_toFun := hcontψ, continuous_invFun := hcontsymm }
  -- (e) the twist by `g`
  obtain ⟨X', f', h, hsm', hqp', hconj', han'⟩ :=
    twistingTheorem X (fQ f) g hgq (smooth_fQ f hE) (isQuasiProjectiveOver_fQ f hE hqp) hgg
  refine ⟨X', f', hsm', hqp', h.trans Ψ, fun b x => ?_, fun z => ?_⟩
  · exact han' (TubeSpace D) _ _ (hanQ b x)
  · change ψ (h (conjPoints f' z)) = sigmaSh D a (𝓞 ℚ) ha K hKe (ψ (h z))
    rw [hconj']
    exact hψsigma (h z)

/-- **`gt-short` Theorem 1.1(1)** (`ThmMainPartOneStatement`) for the GSpin datum with
`dim M̃_a ≥ 5`, modulo the approved boxes and the gaps (H), (C). -/
theorem thmMainPartOneStatement_of (hch : ChartHolomorphic D a hdim)
    (hcont : ∀ K, ModelContinuous D a hdim K) : ThmMainPartOneStatement D a :=
  fun K hKo hKc hK hKe => thmMainPartOne_of D a hdim K hKo hKc hK hKe hch (hcont K)

end Assembly

end RealLocus.PartOne

#print axioms RealLocus.PartOne.planeJ_reflectionE_smul
#print axioms RealLocus.PartOne.baseChangeMap_adE_comp_deligneHom
#print axioms RealLocus.PartOne.alphaE
#print axioms RealLocus.PartOne.alphaE_mapPoint
#print axioms RealLocus.PartOne.pointsRestrict
#print axioms RealLocus.PartOne.isQuasiProjectiveOver_fQ
#print axioms RealLocus.PartOne.twistTargetAnalytic_of_twistDatum
#print axioms RealLocus.PartOne.twistingTheorem
#print axioms RealLocus.PartOne.thmMainPartOne_of
#print axioms RealLocus.PartOne.thmMainPartOneStatement_of
