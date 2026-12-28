import CanonicalModel
import ShimuraComplex
import ShimuraDatumDim4

/-!
# `Sh_K(G,X)(ℂ)` of the GSpin datum is the project's `Sh_K(ℂ)`

For the GSpin pure Shimura datum `𝒫 = gspinDatumGe4 ha hdim x₀` (`ShimuraDatumDim4.lean`,
`dim M̃_a ≥ 4` of either parity, `a > 0`; for `dim ≥ 5` it is `gspinDatum` by
`gspinDatum_eq_gspinDatumGe4`, and `hdim` always holds by `four_le_finrank_Mtilde`):

1. **`x ↦ h_x` is injective at the Hopf level** (`deligneHom_injective`): from
   `deligneHom x = deligneHom y` the `ℝ`-points give `J_x = J_y` in `ℝ ⊗[ℚ] C(Q̃_a)`
   (evaluate `h_x` at `i`), `ℝ ⊗[ℚ] C(Q̃_a) ← C(Q̃_{a,ℝ})` is injective, and `x ↦ J_x` is
   injective (`planeJ_injective`). Hence `domainEquivPoint : 𝒟 ≃ X`, `x ↦ h_x`, a bijection onto
   the points of the datum, `G(ℝ)`-equivariant through `hopfRealPointsMulEquiv : G_ℝ(ℝ) ≃* G(ℝ)`
   (`domainEquivPoint_smul`), and equivariant for `G(ℚ)` acting through `ratIso`
   (`ratSmul_domainEquivPoint`; `hopfRealPointsMulEquiv_ratToReal` identifies Tau Ceti's
   `G(ℚ) → G(ℝ)` with the project's `toReal`).
2. **`shEquiv : Sh D a (𝓞 ℚ) ha K ≃ 𝒫.ShPoints K`** with `[x, g] ↦ [h_x, g]_K`
   (`shEquiv_mk`). Both sides use the same `G(𝔸_f) = FiniteAdelicPoints (𝓞 ℚ) ℚ (gspinHopf D a)`
   (definitionally `𝒫.FinAdelicPoints`) and the same diagonal (`finiteDiagonal_eq_diagQ`).
   It is only a bijection: `PureDatum.ShPoints` carries no topology.
3. **Complex conjugation and `σ = c ∘ τ_e`.** `conjSh [x, g] = [x̄, g]` and
   `tauSh [x, g] = [r_e x, e g e⁻¹]` on `Sh` (any Dedekind `R`); `sigmaSh = conjSh ∘ tauSh`
   (`sigmaSh_eq_conjSh_tauSh`, gt-short §5) and `conjSh`, `tauSh` commute. Under `shEquiv`,
   `conjSh` is Tau Ceti-side `PureDatum.ShPoints.conj` (`[h, a] ↦ [h ∘ c, a]`, with
   `IsConjStable` from `conjClass_deligneClass`): `shEquiv_conjSh`, `shEquiv_sigmaSh`.

No `sorry`, no axioms, no black boxes.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All definitions and proofs are AI-generated and kernel-checked; not reviewed by a
human.
-/

open CategoryTheory TensorProduct NumberField TauCeti TauCeti.Shimura TauCeti.AdelicPoints

namespace RealLocus.ShIdentification

open RealLocus.GSpinScheme RealLocus.OrientedPositivePlanes RealLocus.Concrete
  RealLocus.ShimuraComplex

noncomputable section

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

/-- The conjugation action of `G_ℝ(ℝ)` on homomorphisms into a real scalar extension (as in
`CanonicalModel.lean`). -/
noncomputable local instance {A : _root_.CommHopfAlgCat.{0} ℚ} {B : _root_.CommHopfAlgCat ℝ} :
    MulAction (HopfAlgebra.points (R := ℝ) (H := ℝ ⊗[ℚ] A) (CommAlgCat.of ℝ ℝ))
      (CommHopfAlgCat.baseChange (K := ℝ) A ⟶ B) :=
  CommHopfAlgCat.instMulActionHom (H := CommHopfAlgCat.baseChange (K := ℝ) A) (L := B)

variable (D : Datum) (a : ℚ)

/-! ### 1. `x ↦ h_x` is injective at the Hopf level -/

/-- `C(Q̃_{a,ℝ}) → A ⊗[ℚ] C(Q̃_a)` is injective when `ℝ → A` is (here `A = ℝ`): `ℚ ⊗`-flatness
of `C(Q̃_a)` and `cliffBridgeEquiv`. -/
theorem gammaR_injective {A : Type} [CommRing A] [Algebra ℝ A] [Algebra ℚ A]
    [IsScalarTower ℚ ℝ A] (hA : Function.Injective (algebraMap ℝ A)) :
    Function.Injective (gammaR D a (R := A)) := by
  have heq : ∀ z, toR D a (R := A) z = LinearMap.rTensor (CliffordAlgebra (formMtilde D a))
      ((Algebra.ofId ℝ A).toLinearMap.restrictScalars ℚ) z := by
    intro z
    induction z with
    | tmul r c => simp [Algebra.TensorProduct.map_tmul]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hR : Function.Injective (toR D a (R := A)) := by
    intro z₁ z₂ hz
    rw [heq, heq] at hz
    exact Module.Flat.rTensor_preserves_injective_linearMap
      ((Algebra.ofId ℝ A).toLinearMap.restrictScalars ℚ) hA hz
  intro z₁ z₂ hz
  simp only [gammaR, AlgHom.comp_apply] at hz
  have h := hR hz
  rw [← cliffBridgeEquiv_apply, ← cliffBridgeEquiv_apply] at h
  exact (cliffBridgeEquiv D a).injective h

/-- **`x ↦ h_x` is injective as a map `𝒟 → Hom(𝕊, G_ℝ)`** (Hopf level). On `ℝ`-points,
`h_x(i) = -J_x`, and `x ↦ J_x` is injective. -/
theorem deligneHom_injective : Function.Injective (deligneHom D a) := by
  intro x y h
  apply planeJ_injective
  let A : CommAlgCat.{0} ℝ := CommAlgCat.of ℝ ℝ
  let := ratAlgebra A
  have := ratAlgebra_isScalarTower A
  have hR : ∀ u, deligneR D a y (R := A) u = deligneR D a x u := by
    intro u
    have hc := deligneHom_points D a x A ((DeligneTorus.pointsMulEquiv A).symm u)
    rw [h, deligneHom_points] at hc
    simp only [deligneComp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      MulEquiv.apply_symm_apply] at hc
    exact (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ A)).symm.injective
      ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := A)).injective
        hc)
  let u : (ℂ ⊗[ℝ] A)ˣ := Units.map (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] A)
    (Units.mk0 Complex.I Complex.I_ne_zero)
  have hJ : JR D a (R := A) y = JR D a x := by
    have hu := congrArg (fun g : pointsGroup (formMtilde D a) A =>
      ((g : (A ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
        A ⊗[ℚ] CliffordAlgebra (formMtilde D a))) (hR u)
    simp only [coe_deligneR] at hu
    have e : ((u : (ℂ ⊗[ℝ] A)ˣ) : ℂ ⊗[ℝ] A) = Complex.I ⊗ₜ 1 := rfl
    rw [e, psiR_tmul, psiR_tmul, gammaR_planeCplx, gammaR_planeCplx] at hu
    simpa [← Algebra.TensorProduct.one_def] using hu
  exact (gammaR_injective D a (A := A) (algebraMap ℝ ℝ).injective hJ).symm

/-! ### The datum and `𝒟 ≃ X` -/

variable {D a} (ha : 0 < a) (hdim : 4 ≤ Module.finrank ℚ (Mtilde D)) (x₀ : RealDomain D a)

/-- **`𝒟 ≃ X`**: `x ↦ h_x` is a bijection from the oriented positive planes onto the points
(the class `X`) of the GSpin datum. -/
def domainEquivPoint : RealDomain D a ≃ (gspinDatumGe4 ha hdim x₀).Point :=
  Equiv.ofBijective (deligneClassPoint D a ha.ne' x₀)
    ⟨fun _ _ hxy => deligneHom_injective D a (congrArg Subtype.val hxy),
      deligneClassPoint_surjective D a ha.ne' x₀⟩

@[simp]
theorem coe_domainEquivPoint (x : RealDomain D a) :
    (domainEquivPoint ha hdim x₀ x).val = deligneHom D a x := rfl

/-- **`𝒟 ≃ X` is `G(ℝ)`-equivariant**: `h_{g x} = g h_x g⁻¹`, with `G(ℝ) = GSpin(Q̃_{a,ℝ})`
acting on `𝒟` by `adIso` and on `X` through `G_ℝ(ℝ) ≃* G(ℝ)`. -/
theorem domainEquivPoint_smul (g : RealG D a) (x : RealDomain D a) :
    domainEquivPoint ha hdim x₀ (adIso (realFormMtilde D a) g • x) =
      (show (gspinDatumGe4 ha hdim x₀).RealPoints from (hopfRealPointsMulEquiv D a).symm g) •
        domainEquivPoint ha hdim x₀ x :=
  Subtype.ext (smul_deligneHom D a g x).symm

/-- **Tau Ceti's `G(ℚ) → G(ℝ)` is the project's `toReal`** under the identifications of rational
and real points. -/
theorem hopfRealPointsMulEquiv_baseChange (ha : a ≠ 0) (q : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :
    hopfRealPointsMulEquiv D a
        (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℝ)
          (AlgHom.mapValue (Algebra.ofId ℚ ℝ) q)) =
      toReal D a ha (gspinHopfRationalPointsMulEquiv D a q) := by
  have hc : ∀ c, cliffBridgeEquiv D a (cliffToReal D a c) = (1 : ℝ) ⊗ₜ[ℚ] c := by
    have hh : ((cliffBridgeEquiv D a).toAlgHom.restrictScalars ℚ).comp (cliffToReal D a) =
        Algebra.TensorProduct.includeRight := by
      refine CliffordAlgebra.hom_ext (LinearMap.ext fun m => ?_)
      simp [cliffBridgeEquiv_apply, cliffBridge_ι_MtildeToReal]
    intro c
    exact DFunLike.congr_fun hh c
  have key : ∀ z : ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a),
      tmap (formMtilde D a) (Algebra.ofId ℚ ℝ) z =
        cliffBridgeEquiv D a (cliffToReal D a (Algebra.TensorProduct.lid ℚ _ z)) := by
    intro z
    induction z with
    | tmul r c =>
      rw [Algebra.TensorProduct.lid_tmul, map_smul, ← algebraMap_smul (A := ℝ) r, map_smul, hc,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one, Algebra.ofId_apply]
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  apply Subtype.ext
  apply Units.ext
  rw [coe_toReal, hopfRealPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply, coe_realPointsMulEquiv]
  have hm := map_pointsMulEquiv (Q := formMtilde D a) (A := CommAlgCat.of ℚ ℚ)
    (B := CommAlgCat.of ℚ ℝ) (CommAlgCat.ofHom (Algebra.ofId ℚ ℝ)) q
  rw [CommAlgCat.hom_ofHom] at hm
  rw [← hm, coe_pointsMap, AlgEquiv.symm_apply_eq, key]
  rfl

/-- The same, for `ratToReal` of the GSpin datum. -/
theorem hopfRealPointsMulEquiv_ratToReal (q : (gspinDatumGe4 ha hdim x₀).RatPoints) :
    hopfRealPointsMulEquiv D a ((gspinDatumGe4 ha hdim x₀).ratToReal q) =
      toReal D a ha.ne' (gspinHopfRationalPointsMulEquiv D a q) :=
  hopfRealPointsMulEquiv_baseChange ha.ne' q

/-- `G(ℚ)` acts on `X` through `ratIso` on `𝒟`. -/
theorem ratSmul_domainEquivPoint (q : (gspinDatumGe4 ha hdim x₀).RatPoints)
    (x : RealDomain D a) :
    q • domainEquivPoint ha hdim x₀ x = domainEquivPoint ha hdim x₀
      (ratIso D a ha.ne' (gspinHopfRationalPointsMulEquiv D a q) • x) := by
  have hq : (gspinDatumGe4 ha hdim x₀).ratToReal q = (hopfRealPointsMulEquiv D a).symm
      (toReal D a ha.ne' (gspinHopfRationalPointsMulEquiv D a q)) := by
    exact (MulEquiv.eq_symm_apply (hopfRealPointsMulEquiv D a)).mpr
      (hopfRealPointsMulEquiv_ratToReal ha hdim x₀ q)
  show (gspinDatumGe4 ha hdim x₀).ratToReal q • domainEquivPoint ha hdim x₀ x = _
  rw [hq]
  exact (domainEquivPoint_smul ha hdim x₀ _ x).symm

/-! ### 2. `Sh_K(G,X)(ℂ) ≃ Sh_K(ℂ)` -/

variable (K : Subgroup (GAf D a (𝓞 ℚ)))

/-- `[x, g] ↦ [h_x, g]_K`. -/
def toShPoints : Sh D a (𝓞 ℚ) ha K → (gspinDatumGe4 ha hdim x₀).ShPoints K :=
  Quotient.lift (fun p => PureDatum.ShPoints.mk _ (domainEquivPoint ha hdim x₀ p.1) p.2) (by
    rintro ⟨x, g⟩ ⟨y, h⟩ ⟨γ, k, hk, h1, h2⟩
    dsimp only at h1 h2 ⊢
    subst h1 h2
    refine (PureDatum.ShPoints.mk_eq_mk_iff _ _ _ _ _).mpr
      ⟨(gspinHopfRationalPointsMulEquiv D a).symm γ, ?_, ?_⟩
    · refine (ratSmul_domainEquivPoint ha hdim x₀ _ x).trans ?_
      rw [MulEquiv.apply_symm_apply]
    · show ((finiteDiagonal (𝓞 ℚ) ℚ (gspinHopf D a)
          ((gspinHopfRationalPointsMulEquiv D a).symm γ) * g : GAf D a (𝓞 ℚ)) : _ ⧸ K) = _
      rw [← diagQ_apply]
      exact (QuotientGroup.mk_mul_of_mem _ hk).symm)

@[simp]
theorem toShPoints_mk (x : RealDomain D a) (g : GAf D a (𝓞 ℚ)) :
    toShPoints ha hdim x₀ K (Sh.mk D a (𝓞 ℚ) ha K x g) =
      PureDatum.ShPoints.mk _ (domainEquivPoint ha hdim x₀ x) g := rfl

theorem toShPoints_bijective : Function.Bijective (toShPoints ha hdim x₀ K) := by
  constructor
  · intro z w hzw
    obtain ⟨x, g, rfl⟩ := Sh.mk_surjective D a (𝓞 ℚ) ha K z
    obtain ⟨y, h, rfl⟩ := Sh.mk_surjective D a (𝓞 ℚ) ha K w
    obtain ⟨q, h1, h2⟩ := (PureDatum.ShPoints.mk_eq_mk_iff _ _ _ _ _).mp hzw
    rw [ratSmul_domainEquivPoint] at h1
    have h2' : ((finiteDiagonal (𝓞 ℚ) ℚ (gspinHopf D a) q * g : GAf D a (𝓞 ℚ)) : _ ⧸ K) =
        (h : _ ⧸ K) := h2
    rw [QuotientGroup.eq] at h2'
    refine (Sh.mk_eq_mk_iff D a (𝓞 ℚ) ha K).mpr
      ⟨gspinHopfRationalPointsMulEquiv D a q, _, h2', ((domainEquivPoint _ _ _).injective h1).symm,
        ?_⟩
    show h = finiteDiagonal (𝓞 ℚ) ℚ (gspinHopf D a)
      ((gspinHopfRationalPointsMulEquiv D a).symm (gspinHopfRationalPointsMulEquiv D a q)) * g *
        ((finiteDiagonal (𝓞 ℚ) ℚ (gspinHopf D a) q * g)⁻¹ * h)
    have e : finiteDiagonal (𝓞 ℚ) ℚ (gspinHopf D a)
        ((gspinHopfRationalPointsMulEquiv D a).symm (gspinHopfRationalPointsMulEquiv D a q)) =
        finiteDiagonal (𝓞 ℚ) ℚ (gspinHopf D a) q :=
      congrArg _ (MulEquiv.symm_apply_apply _ _)
    rw [e]
    group
  · intro z
    induction z using Quotient.inductionOn with
    | h p =>
      obtain ⟨hx, c⟩ := p
      obtain ⟨x, rfl⟩ := (domainEquivPoint ha hdim x₀).surjective hx
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
      exact ⟨Sh.mk D a (𝓞 ℚ) ha K x g, rfl⟩

/-- **`Sh_K(ℂ) ≃ Sh_K(G,X)(ℂ)`** for the GSpin datum: `[x, g] ↦ [h_x, g]_K`. -/
def shEquiv : Sh D a (𝓞 ℚ) ha K ≃ (gspinDatumGe4 ha hdim x₀).ShPoints K :=
  Equiv.ofBijective _ (toShPoints_bijective ha hdim x₀ K)

@[simp]
theorem shEquiv_mk (x : RealDomain D a) (g : GAf D a (𝓞 ℚ)) :
    shEquiv ha hdim x₀ K (Sh.mk D a (𝓞 ℚ) ha K x g) =
      PureDatum.ShPoints.mk _ (domainEquivPoint ha hdim x₀ x) g := rfl

/-! ### 3. Complex conjugation and `σ = c ∘ τ_e` -/

section Involutions

variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (K' : Subgroup (GAf D a R))

/-- **Complex conjugation on `Sh_K(ℂ)`**: `c[x, g] = [x̄, g]`. -/
def conjSh : Sh D a R ha K' → Sh D a R ha K' :=
  Quotient.map' (fun p => (conj _ p.1, p.2)) (by
    rintro ⟨x, g⟩ ⟨y, h⟩ ⟨γ, k, hk, h1, h2⟩
    exact ⟨γ, k, hk, by simp only at h1 ⊢; rw [h1, conj_smul], h2⟩)

@[simp]
theorem conjSh_mk (x : RealDomain D a) (g : GAf D a R) :
    conjSh ha R K' (Sh.mk D a R ha K' x g) = Sh.mk D a R ha K' (conj _ x) g := rfl

/-- `τ_e(x, g) = (r_e x, e g e⁻¹)`. -/
def tauPair (p : RealDomain D a × GAf D a R) : RealDomain D a × GAf D a R :=
  (reflectionE D a • p.1, adEAdelic D a R ha.ne' p.2)

/-- **`τ_e[x, g] = [r_e x, e g e⁻¹]`** on `Sh_K(ℂ)`, for `eKe⁻¹ ⊆ K`. -/
def tauSh (hK : ∀ k ∈ K', adEAdelic D a R ha.ne' k ∈ K') : Sh D a R ha K' → Sh D a R ha K' :=
  Quotient.map' (tauPair ha R) (by
    rintro ⟨x, g⟩ ⟨y, h⟩ ⟨γ, k, hk, h1, h2⟩
    refine ⟨conjEG D ha.ne' γ, adEAdelic D a R ha.ne' k, hK k hk, ?_, ?_⟩
    · simp only [tauPair] at h1 ⊢
      rw [h1]
      simp only [smul_smul, ratIso_conjEG, mul_assoc, reflectionE_mul_self, mul_one]
    · simp only [tauPair] at h2 ⊢
      rw [h2, map_mul, map_mul, adEAdelic_diagQ])

@[simp]
theorem tauSh_mk (hK : ∀ k ∈ K', adEAdelic D a R ha.ne' k ∈ K') (x : RealDomain D a)
    (g : GAf D a R) :
    tauSh ha R K' hK (Sh.mk D a R ha K' x g) =
      Sh.mk D a R ha K' (reflectionE D a • x) (adEAdelic D a R ha.ne' g) := rfl

/-- **`σ = c ∘ τ_e`** (gt-short §5): `σ[x, g] = [r_e x̄, e g e⁻¹] = c[r_e x, e g e⁻¹]`. -/
theorem sigmaSh_eq_conjSh_tauSh (hK : ∀ k ∈ K', adEAdelic D a R ha.ne' k ∈ K')
    (z : Sh D a R ha K') :
    sigmaSh D a R ha K' hK z = conjSh ha R K' (tauSh ha R K' hK z) := by
  obtain ⟨x, g, rfl⟩ := Sh.mk_surjective D a R ha K' z
  rw [sigmaSh_mk, tauSh_mk, conjSh_mk, sigmaD, conj_smul]

/-- `c` and `τ_e` commute. -/
theorem conjSh_tauSh (hK : ∀ k ∈ K', adEAdelic D a R ha.ne' k ∈ K') (z : Sh D a R ha K') :
    conjSh ha R K' (tauSh ha R K' hK z) = tauSh ha R K' hK (conjSh ha R K' z) := by
  obtain ⟨x, g, rfl⟩ := Sh.mk_surjective D a R ha K' z
  rw [tauSh_mk, conjSh_mk, conjSh_mk, tauSh_mk, conj_smul]

theorem conjSh_conjSh (z : Sh D a R ha K') : conjSh ha R K' (conjSh ha R K' z) = z := by
  obtain ⟨x, g, rfl⟩ := Sh.mk_surjective D a R ha K' z
  rw [conjSh_mk, conjSh_mk, conj_conj]

end Involutions

/-- The GSpin datum is stable under `h ↦ h ∘ c`. -/
theorem isConjStable_gspinDatum : (gspinDatumGe4 ha hdim x₀).IsConjStable :=
  conjClass_deligneClass D a ha.ne' x₀

/-- Under `𝒟 ≃ X`, `x ↦ x̄` is `h ↦ h ∘ c`. -/
theorem pointConj_domainEquivPoint (x : RealDomain D a) :
    PureDatum.pointConj (isConjStable_gspinDatum ha hdim x₀)
        (domainEquivPoint ha hdim x₀ x) =
      domainEquivPoint ha hdim x₀ (conj _ x) :=
  Subtype.ext (deligneHom_conj D a x).symm

/-- **Under `Sh_K(ℂ) ≃ Sh_K(G,X)(ℂ)`, `c[x, g] = [x̄, g]` is Tau Ceti-side complex conjugation
`[h, g]_K ↦ [h ∘ c, g]_K`** (`PureDatum.ShPoints.conj`). -/
theorem shEquiv_conjSh (z : Sh D a (𝓞 ℚ) ha K) :
    shEquiv ha hdim x₀ K (conjSh ha (𝓞 ℚ) K z) =
      PureDatum.ShPoints.conj (isConjStable_gspinDatum ha hdim x₀) K
        (shEquiv ha hdim x₀ K z) := by
  obtain ⟨x, g, rfl⟩ := Sh.mk_surjective D a (𝓞 ℚ) ha K z
  exact congrArg (fun p => PureDatum.ShPoints.mk (gspinDatumGe4 ha hdim x₀) p g)
    (pointConj_domainEquivPoint ha hdim x₀ x).symm

/-- **The factorisation `σ = c ∘ τ_e` on the Tau Ceti side**: `shEquiv ∘ σ` is
`PureDatum.ShPoints.conj ∘ shEquiv ∘ τ_e`. -/
theorem shEquiv_sigmaSh (hK : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) ha.ne' k ∈ K)
    (z : Sh D a (𝓞 ℚ) ha K) :
    shEquiv ha hdim x₀ K (sigmaSh D a (𝓞 ℚ) ha K hK z) =
      PureDatum.ShPoints.conj (isConjStable_gspinDatum ha hdim x₀) K
        (shEquiv ha hdim x₀ K (tauSh ha (𝓞 ℚ) K hK z)) := by
  rw [sigmaSh_eq_conjSh_tauSh, shEquiv_conjSh]

end

end RealLocus.ShIdentification

#print axioms RealLocus.ShIdentification.deligneHom_injective
#print axioms RealLocus.ShIdentification.domainEquivPoint
#print axioms RealLocus.ShIdentification.domainEquivPoint_smul
#print axioms RealLocus.ShIdentification.hopfRealPointsMulEquiv_ratToReal
#print axioms RealLocus.ShIdentification.ratSmul_domainEquivPoint
#print axioms RealLocus.ShIdentification.shEquiv
#print axioms RealLocus.ShIdentification.shEquiv_mk
#print axioms RealLocus.ShIdentification.sigmaSh_eq_conjSh_tauSh
#print axioms RealLocus.ShIdentification.conjSh_tauSh
#print axioms RealLocus.ShIdentification.shEquiv_conjSh
#print axioms RealLocus.ShIdentification.shEquiv_sigmaSh
