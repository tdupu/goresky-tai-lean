import ShimuraDatum

/-!
# SV3 and the GSpin pure Shimura datum in dimension `4` (`gt-short.tex`, thm:main(1), `n = 1`)

`gt-short.tex` takes `n ≥ 1`, so `dim M̃_a = n + 3 ≥ 4`. The case `n = 1` (`D.rank = 0`) is
`C = ℚ`, `M = ℚ² ⊕ ℚ` with `Q(y, z, x) = yz - x²` of signature `(1, 2)`, and `M̃_a` of signature
`(2, 2)` (`realFormMtilde_signature`: positive index `2`). `ShimuraDatum.lean` built
`gspinDatum` only for `dim M̃_a ≥ 5`, because its SV3 argument used `SOScheme.GSpin_le_of_conj`,
whose hypothesis `dim ≥ 5` enters at one place: `SOScheme.exists_aniso_perp`, an anisotropic vector
orthogonal to two given vectors.

## The one lemma that changes

`exists_aniso_perp_of_four`: if `dim V ≥ 4` and `Q u ≠ 0`, some anisotropic `f` is orthogonal to
`u` and `w`. If `W = {u, w}^⊥` were totally isotropic, then `W ⊆ W^⊥` and `dim W ≥ dim V - 2`
force `dim V = 4` and `W = W^⊥`; but `u ∈ W^⊥ = W`, so `Q u = 0`. The rest of the SV3 argument is
unchanged: `GSpin_le_of_conj_of_four`, `augmentation_eq_bot_of_comp_deligneHom_eq_of_four` and
`isNontrivialOnRationalQuotients_deligneHom_of_four` repeat the proofs in `SOScheme.lean` and
`ShimuraDatum.lean` with `4 ≤ dim`.

Tau Ceti's SV3 (`PureDatum.sv3`, `IsNontrivialOnRationalQuotients`) quantifies over rational
quotients of `G^ad` and needs no decomposition of `G^ad` into `ℚ`-simple factors. The proof shows
that a rational quotient killing `h_x` kills every `ℂ`-point of `G`: the kernel on `ℂ`-points is a
normal subgroup containing `ℂˣ` and `J_x`, and these generate `GSpin(Q̃_ℂ)` also in dimension 4.
There `C⁺(Q̃_ℂ) ≅ M₂(ℂ) × M₂(ℂ)` and `J_x` is non-scalar in both factors.

## Main declarations

* `SOScheme.exists_aniso_perp_of_four`, `SOScheme.GSpin_le_of_conj_of_four`.
* `Concrete.augmentation_eq_bot_of_comp_deligneHom_eq_of_four`,
  `Concrete.isNontrivialOnRationalQuotients_deligneHom_of_four`: SV3 for `dim M̃_a ≥ 4`.
* `Concrete.gspinDatumGe4 ha hdim x₀` (`hdim : 4 ≤ dim M̃_a`), `gspinDatumGe4_G`, `gspinDatumGe4_X`,
  `gspinDatum_eq_gspinDatumGe4` (agrees with `gspinDatum` when `dim ≥ 5`).
* `Concrete.four_le_finrank_Mtilde`: `4 ≤ dim M̃_a` always (`dim M̃_a = D.rank + 4`), so the
  hypothesis `hdim` of `gspinDatumGe4` is always satisfied; `gspinDatumAll ha x₀` takes no
  dimension hypothesis.

No `sorry`, no axioms, no black boxes.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All statements and proofs are AI-generated and kernel-checked; not reviewed by a
human.
-/

open CategoryTheory TensorProduct CliffordAlgebra WithConv

noncomputable section

namespace RealLocus.SOScheme

open RealLocus.GSpinScheme RealLocus.GSpinStructure QuadraticMap Module

section SV3Four

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}
  [FiniteDimensional F V] [Invertible (2 : F)]

/-- **An anisotropic vector orthogonal to `u` and `w`** when `dim V ≥ 4` and `Q u ≠ 0`. If the
common orthogonal `W` were totally isotropic, then `W ≤ W^⊥` and `dim W ≥ dim V - 2` would give
`W = W^⊥ ∋ u`. -/
theorem exists_aniso_perp_of_four (hQ : Q.Nondegenerate) (hdim : 4 ≤ finrank F V) {u : V}
    (hu : Q u ≠ 0) (w : V) :
    ∃ f, Q f ≠ 0 ∧ polar Q u f = 0 ∧ polar Q w f = 0 := by
  let φ : V →ₗ[F] F × F := (polarBilin Q u).prod (polarBilin Q w)
  have hmem (f : V) : f ∈ LinearMap.ker φ ↔ polar Q u f = 0 ∧ polar Q w f = 0 := by
    simp [φ, polarBilin_apply_apply]
  have hW : finrank F V ≤ finrank F (LinearMap.ker φ) + 2 := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : finrank F (LinearMap.range φ) ≤ 2 := by
      calc _ ≤ finrank F (F × F) := Submodule.finrank_le _
        _ = 2 := by simp
    omega
  set W := LinearMap.ker φ
  by_contra hcon
  have hz : ∀ f ∈ W, Q f = 0 := by
    intro f hf
    by_contra hf0
    exact hcon ⟨f, hf0, ((hmem f).1 hf).1, ((hmem f).1 hf).2⟩
  have hle : W ≤ LinearMap.BilinForm.orthogonal (polarBilin Q) W := by
    intro g hg
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro f hf
    change polarBilin Q f g = 0
    rw [polarBilin_apply_apply, polar, hz _ (W.add_mem hf hg),
      hz f hf, hz g hg]
    simp
  have hB : (polarBilin Q).Nondegenerate := nondegenerate_polar_iff.2 hQ
  have h1 := LinearMap.BilinForm.finrank_orthogonal hB W
  have h2 := Submodule.finrank_mono hle
  have h3 : finrank F W ≤ finrank F V := Submodule.finrank_le W
  have heq : W = LinearMap.BilinForm.orthogonal (polarBilin Q) W :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have huW : u ∈ LinearMap.BilinForm.orthogonal (polarBilin Q) W := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro f hf
    change polarBilin Q f u = 0
    rw [polarBilin_apply_apply, polar_comm]
    exact ((hmem f).1 hf).1
  rw [← heq] at huW
  exact hu (hz u huW)

/-- **SV3 core (generation) in dimension `≥ 4`.** As `SOScheme.GSpin_le_of_conj`, with `4 ≤ dim V`
in place of `5 ≤ dim V` (via `exists_aniso_perp_of_four`). -/
theorem GSpin_le_of_conj_of_four (hQ : Q.Nondegenerate) (hdim : 4 ≤ finrank F V)
    (hsq : ∀ c : F, ∃ d, d * d = c) (N : Subgroup (CliffordAlgebra Q)ˣ)
    (hconj : ∀ g ∈ RealLocus.GSpin Q, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (hscal : ∀ c : Fˣ, Units.map (algebraMap F (CliffordAlgebra Q)).toMonoidHom c ∈ N)
    {f₁ f₂ : V} (h1 : Q f₁ = 1) (h2 : Q f₂ = 1) (h12 : polar Q f₁ f₂ = 0)
    {J : (CliffordAlgebra Q)ˣ} (hJ : (J : CliffordAlgebra Q) = ι Q f₁ * ι Q f₂) (hJN : J ∈ N) :
    RealLocus.GSpin Q ≤ N := by
  -- scalar multiples
  have hsc : ∀ (c : F), c ≠ 0 → ∀ x y : (CliffordAlgebra Q)ˣ,
      (x : CliffordAlgebra Q) = algebraMap F _ c * y → y ∈ N → x ∈ N := by
    intro c hc x y hxy hy
    have : x = Units.map (algebraMap F (CliffordAlgebra Q)).toMonoidHom (Units.mk0 c hc) * y :=
      Units.ext (by rw [hxy, Units.val_mul]; rfl)
    rw [this]
    exact N.mul_mem (hscal _) hy
  have hone : (1 : F) ≠ 0 := one_ne_zero
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  -- Step A: products of orthonormal pairs.
  have stepA : ∀ u f : V, Q u = 1 → Q f = 1 → polar Q u f = 0 →
      ∀ x : (CliffordAlgebra Q)ˣ, (x : CliffordAlgebra Q) = ι Q u * ι Q f → x ∈ N := by
    intro u f hu hf huf x hx
    obtain ⟨v₁, hv₁, hc₁, hz₁⟩ := exists_cv_eq h1 hu
    have hf₂' : Q (cv Q v₁ f₂) = 1 := by rw [cv_apply_self_eq hv₁, h2]
    have hpol : polar Q (cv Q v₁ f₁) (cv Q v₁ f₂) = 0 := by rw [polar_cv_cv hv₁, h12]
    have hu₂ : polar Q (cv Q v₁ f₂) u = 0 := by
      rcases hc₁ with h | h
      · rw [h] at hpol; rw [polar_comm, hpol]
      · rw [h, polar_neg_left, neg_eq_zero] at hpol; rw [polar_comm, hpol]
    obtain ⟨v₂, hv₂, hc₂, hz₂⟩ := exists_cv_eq hf₂' hf
    have hfu : polar Q f u = 0 := by rw [polar_comm, huf]
    have hcu : cv Q v₂ u = -u := hz₂ u hu₂ hfu
    obtain ⟨g, hgG, hg⟩ := RealLocus.GSpinStructure.exists_mem_GSpin_coe_eq_ι_mul_ι (Q := Q)
      (isUnit_iff_ne_zero.mpr hv₂) (isUnit_iff_ne_zero.mpr hv₁)
    have hy := hconj g hgG J hJN
    have hval := pair_conj_eq hv₁ hv₂ g hg f₁ f₂
    rw [← hJ] at hval
    -- `g J g⁻¹ = ± ι u ι f`
    have hpm : ∃ c : F, c ≠ 0 ∧
        ι Q (cv Q v₂ (cv Q v₁ f₁)) * ι Q (cv Q v₂ (cv Q v₁ f₂)) =
          algebraMap F (CliffordAlgebra Q) c * (ι Q u * ι Q f) := by
      rcases hc₁ with h | h <;> rcases hc₂ with h' | h' <;> rw [h, h'] <;>
        simp only [cv_neg, hcu, neg_neg, map_neg, neg_mul, mul_neg] <;>
        first
        | (refine ⟨1, hone, ?_⟩; simp; done)
        | (refine ⟨-1, hm1, ?_⟩; simp; done)
    obtain ⟨c, hc, hce⟩ := hpm
    refine hsc c⁻¹ (inv_ne_zero hc) x (g * J * g⁻¹) ?_ hy
    rw [Units.val_mul, Units.val_mul, hval, hce, hx, ← mul_assoc (algebraMap F _ c⁻¹),
      ← map_mul (algebraMap F (CliffordAlgebra Q)), inv_mul_cancel₀ hc, map_one, one_mul]
  have hunit : ∀ {z : V}, Q z ≠ 0 → IsUnit (Q z) := fun h => isUnit_iff_ne_zero.mpr h
  -- Step B: unit vectors (the only use of the dimension).
  have stepB : ∀ u w : V, Q u = 1 → Q w = 1 →
      ∀ x : (CliffordAlgebra Q)ˣ, (x : CliffordAlgebra Q) = ι Q u * ι Q w → x ∈ N := by
    intro u w hu hw x hx
    obtain ⟨f₀, hf₀, hu₀, hw₀⟩ :=
      exists_aniso_perp_of_four hQ hdim (by rw [hu]; exact one_ne_zero) w
    obtain ⟨d, hd⟩ := hsq (Q f₀)
    have hd0 : d ≠ 0 := by rintro rfl; rw [zero_mul] at hd; exact hf₀ hd.symm
    set f := d⁻¹ • f₀
    have hf : Q f = 1 := by
      rw [QuadraticMap.map_smul, smul_eq_mul, ← hd]; field_simp
    have huf : polar Q u f = 0 := by rw [polar_smul_right, hu₀, smul_zero]
    have hwf : polar Q w f = 0 := by rw [polar_smul_right, hw₀, smul_zero]
    obtain ⟨y, -, hy⟩ := RealLocus.GSpinStructure.exists_mem_GSpin_coe_eq_ι_mul_ι (Q := Q)
      (hunit (by rw [hu]; exact one_ne_zero)) (hunit (by rw [hf]; exact one_ne_zero))
    obtain ⟨z, -, hz⟩ := RealLocus.GSpinStructure.exists_mem_GSpin_coe_eq_ι_mul_ι (Q := Q)
      (hunit (by rw [hw]; exact one_ne_zero)) (hunit (by rw [hf]; exact one_ne_zero))
    have hyN := stepA u f hu hf huf y hy
    have hzN := stepA w f hw hf hwf z hz
    have hzinv : ((z⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q f * ι Q w := by
      apply Units.inv_eq_of_mul_eq_one_right
      rw [hz, mul_assoc, ← mul_assoc (ι Q f), ι_sq_scalar, hf, map_one, one_mul, ι_sq_scalar, hw,
        map_one]
    have : x = y * z⁻¹ := Units.ext (by
      rw [Units.val_mul, hzinv, hy, hx, mul_assoc, ← mul_assoc (ι Q f), ι_sq_scalar, hf, map_one,
        one_mul])
    rw [this]
    exact N.mul_mem hyN (N.inv_mem hzN)
  -- Step C: anisotropic vectors.
  refine GSpin_le_of_pair_mem hQ ⟨f₁, by rw [h1]; exact isUnit_one⟩ N ?_
  intro u w x hu hw hx
  obtain ⟨α, hα⟩ := hsq (Q u)
  obtain ⟨β, hβ⟩ := hsq (Q w)
  have hα0 : α ≠ 0 := by rintro rfl; rw [zero_mul] at hα; exact hu.ne_zero hα.symm
  have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_mul] at hβ; exact hw.ne_zero hβ.symm
  have hu' : Q (α⁻¹ • u) = 1 := by rw [QuadraticMap.map_smul, smul_eq_mul, ← hα]; field_simp
  have hw' : Q (β⁻¹ • w) = 1 := by rw [QuadraticMap.map_smul, smul_eq_mul, ← hβ]; field_simp
  obtain ⟨y, -, hy⟩ := RealLocus.GSpinStructure.exists_mem_GSpin_coe_eq_ι_mul_ι (Q := Q)
    (hunit (by rw [hu']; exact one_ne_zero)) (hunit (by rw [hw']; exact one_ne_zero))
  refine hsc (α * β) (mul_ne_zero hα0 hβ0) x y ?_ (stepB _ _ hu' hw' y hy)
  rw [hx, hy, map_smul, map_smul, smul_mul_smul_comm, Algebra.smul_def, ← mul_assoc,
    ← map_mul (algebraMap F (CliffordAlgebra Q)),
    show α * β * (α⁻¹ * β⁻¹) = 1 by field_simp, map_one, one_mul]

end SV3Four

end RealLocus.SOScheme

namespace RealLocus

open QuadraticMap OrientedPositivePlanes

namespace Concrete

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

variable (D : Datum) (a : ℚ)

section ShimuraSV3Four

open RealLocus.GSpinScheme RealLocus.GSpinStructure RealLocus.SOScheme TauCeti

variable {D a}

local notation "Cl" => CliffordAlgebra (formMtilde D a)
local notation "S₀" => _root_.CommHopfAlgCat.of ℝ DeligneTorus.S

/-- `dim M̃_a = D.rank + 4 ≥ 4` always. -/
theorem four_le_finrank_Mtilde (D : Datum) : 4 ≤ Module.finrank ℚ (Mtilde D) := by
  rw [finrank_Mtilde_eq]; omega

/-- **SV3 core for `G = GSpin(M̃_a)` in dimension `≥ 4`** (`a > 0`). The proof of
`augmentation_eq_bot_of_comp_deligneHom_eq` with `GSpin_le_of_conj_of_four`. -/
theorem augmentation_eq_bot_of_comp_deligneHom_eq_of_four (ha : 0 < a)
    (hdim : 4 ≤ Module.finrank ℚ (Mtilde D)) (x : RealDomain D a)
    (Q' : FiniteTypeCommHopfAlgCat.{0, 0} ℚ) (F : Q'.obj ⟶ gspinHopf D a)
    (hF : Function.Injective F.hom)
    (htriv : TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) F ≫ deligneHom D a x =
      _root_.CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom ℝ S₀).comp
        (Bialgebra.counitBialgHom ℝ (TauCeti.CommHopfAlgCat.baseChange (K := ℝ) Q'.obj)))) :
    HopfIdeal.augmentation ℚ Q'.obj = ⊥ := by
  set QC := (formMtilde D a).baseChange ℂ
  -- `ℂ`-points of `G` coming from `h_x` are killed by `F`.
  have hpt : ∀ s : HopfAlgebra.points (R := ℝ) (H := S₀) (CommAlgCat.of ℝ ℂ),
      BialgHom.mapDomain F.hom ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
        (A := gspinHopf D a) (R := ℂ)).symm (deligneComp D a x (CommAlgCat.of ℝ ℂ) s)) = 1 := by
    intro s
    have key : ∀ z, s.ofConv ((deligneHom D a x).hom z) =
        (deligneComp D a x (CommAlgCat.of ℝ ℂ) s).ofConv z := fun z => by
      rw [← deligneHom_points]
      exact (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply _ _ s z).symm
    apply WithConv.ext
    ext q
    have e1 := congrArg (fun φ : TauCeti.CommHopfAlgCat.baseChange (K := ℝ) Q'.obj ⟶ S₀ =>
      s.ofConv (φ.hom ((1 : ℝ) ⊗ₜ[ℚ] q))) htriv
    simp only [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom] at e1
    rw [BialgHom.comp_apply, key] at e1
    rw [BialgHom.mapDomain_apply_apply, AlgHom.baseChangePointsMulEquiv_symm_apply,
      AlgHom.convOne_apply]
    convert e1 using 1
    · simp
    · simp [AlgHom.commutes]
  -- the comparison `G(ℂ) ≃ GSpin(Q_ℂ)`
  let E : WithConv (gspinHopf D a →ₐ[ℚ] ℂ) →* (CliffordAlgebra QC)ˣ :=
    (RealLocus.GSpin QC).subtype.comp ((pointsGroupEquiv (formMtilde D a) ℂ).toMonoidHom.comp
      (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℂ)).toMonoidHom)
  have hEval (y : WithConv (gspinHopf D a →ₐ[ℚ] ℂ)) : ((E y : (CliffordAlgebra QC)ˣ) :
      CliffordAlgebra QC) = cliffEquiv (formMtilde D a) ℂ
        ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℂ) y : (ℂ ⊗[ℚ] Cl)ˣ) : ℂ ⊗[ℚ] Cl) :=
    coe_pointsGroupEquiv _
  have hEinj : Function.Injective E := by
    intro y z h
    apply (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℂ)).injective
    apply (pointsGroupEquiv (formMtilde D a) ℂ).injective
    exact Subtype.ext h
  have hEmem (y) : E y ∈ RealLocus.GSpin QC := (pointsGroupEquiv (formMtilde D a) ℂ _).2
  set K0 := (BialgHom.mapDomain (A := ℂ) F.hom).ker
  set N := K0.map E
  -- the `h_x`-points
  have hdel (u : (ℂ ⊗[ℝ] ℂ)ˣ) :
      ((E ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℂ)).symm
        (deligneComp D a x (CommAlgCat.of ℝ ℂ) ((DeligneTorus.pointsMulEquiv ℂ).symm u))) :
          (CliffordAlgebra QC)ˣ) : CliffordAlgebra QC) =
        cliffEquiv (formMtilde D a) ℂ (psiR D a x (u : ℂ ⊗[ℝ] ℂ)) := by
    rw [hEval, coe_pointsMulEquiv_symm_deligneComp, MulEquiv.apply_symm_apply]
  have hdelN (u : (ℂ ⊗[ℝ] ℂ)ˣ) :
      E ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℂ)).symm
        (deligneComp D a x (CommAlgCat.of ℝ ℂ) ((DeligneTorus.pointsMulEquiv ℂ).symm u))) ∈ N :=
    ⟨_, hpt _, rfl⟩
  obtain ⟨p, hx, h1, h2, h12⟩ := exists_orthonormal_mk x
  set φ := ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
  set y₁ := φ.toLinearMap.rTensor (Mtilde D) (realTensorIsometry D a p.1.1)
  set y₂ := φ.toLinearMap.rTensor (Mtilde D) (realTensorIsometry D a p.1.2)
  have hy₁ : QC y₁ = 1 := by
    rw [baseChange_rTensor, QuadraticMap.Isometry.map_app, h1, map_one]
  have hy₂ : QC y₂ = 1 := by
    rw [baseChange_rTensor, QuadraticMap.Isometry.map_app, h2, map_one]
  have hy₁₂ : polar QC y₁ y₂ = 0 := by
    rw [polar_baseChange_rTensor, polar_isometry_apply, h12, map_zero]
  have hGN : RealLocus.GSpin QC ≤ N := by
    refine GSpin_le_of_conj_of_four (F := ℂ) (Q := QC)
      (QuadraticForm.Nondegenerate.baseChange (formMtilde_nondegenerate D ha.ne'))
      (by rw [Module.finrank_baseChange]; exact hdim)
      (fun c => by obtain ⟨d, hd⟩ := IsAlgClosed.isSquare c; exact ⟨d, hd.symm⟩) N ?_ ?_
      hy₁ hy₂ hy₁₂ (J := E _) ?_
      (hdelN (Units.map (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toMonoidHom
        (Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero))))
    · rintro g hg n ⟨k, hk, rfl⟩
      obtain ⟨q, rfl⟩ : ∃ q, E q = g := ⟨(pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℂ)).symm
        ((pointsGroupEquiv (formMtilde D a) ℂ).symm ⟨g, hg⟩), by simp [E]⟩
      refine ⟨q * k * q⁻¹, (MonoidHom.normal_ker _).conj_mem k hk q, by simp [map_mul, map_inv]⟩
    · intro c
      have := hdelN (Units.map (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toMonoidHom c)
      convert this using 1
      apply Units.ext
      rw [hdel]
      simp [psiR_tmul, planeCplx_apply, gammaR]
      rfl
    · rw [hdel]
      change cliffEquiv (formMtilde D a) ℂ (psiR D a x ((-Complex.I) ⊗ₜ[ℝ] (1 : ℂ))) = _
      rw [psiR_tmul, Complex.star_def, map_neg, Complex.conj_I, neg_neg, planeCplx_I,
        ← Algebra.TensorProduct.one_def, mul_one, hx, planeJ_mk,
        frameJ_eq_of_orthonormal h1 h2 h12, map_mul, map_mul, cliffEquiv_gammaR_ι,
        cliffEquiv_gammaR_ι]
  -- every `ℂ`-point of `G` is killed by `F`
  have hall (y : WithConv (gspinHopf D a →ₐ[ℚ] ℂ)) : BialgHom.mapDomain F.hom y = 1 := by
    obtain ⟨k, hk, hkE⟩ := hGN (hEmem y)
    rw [← hEinj hkE]
    exact hk
  have hred : IsReduced (gspinHopf D a) := HopfAlgebra.isReduced_of_charZero ℚ _
  have hFq (q : Q'.obj) : F.hom q = algebraMap ℚ (gspinHopf D a) (Coalgebra.counit q) := by
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := ℚ) (K := ℂ)
    intro f
    have := congrArg (fun P => P.ofConv q) (hall (toConv f))
    simpa [AlgHom.convOne_apply] using this
  rw [eq_bot_iff]
  intro q hq
  rw [HopfIdeal.mem_augmentation] at hq
  have : q = 0 := hF (by rw [hFq, hq, map_zero, map_zero])
  rw [this]
  exact zero_mem _

/-- **SV3 for the GSpin datum in dimension `≥ 4`** (`a > 0`): the field `PureDatum.sv3`. -/
theorem isNontrivialOnRationalQuotients_deligneHom_of_four (ha : 0 < a)
    (hdim : 4 ≤ Module.finrank ℚ (Mtilde D)) (x : RealDomain D a) :
    Shimura.IsNontrivialOnRationalQuotients
      (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (hopfFT (formMtilde D a)).centerQuotientι ≫
        deligneHom D a x) :=
  isNontrivialOnRationalQuotients_centerQuotientι _
    fun Q' F hF hQ' htriv =>
      hQ' (augmentation_eq_bot_of_comp_deligneHom_eq_of_four ha hdim x Q' F hF htriv)

/-- **The GSpin pure Shimura datum for `dim M̃_a ≥ 4`** (`a > 0`, both parities; `dim 4` is
`n = 1` in `gt-short.tex`, signature `(2, 2)`). Same group, class, SV1 and SV2 as `gspinDatum`;
SV3 from `isNontrivialOnRationalQuotients_deligneHom_of_four`. -/
noncomputable def gspinDatumGe4 (ha : 0 < a) (hdim : 4 ≤ Module.finrank ℚ (Mtilde D))
    (x₀ : RealDomain D a) : Shimura.PureDatum :=
  Shimura.PureDatum.ofHom ⟨hopfFT (formMtilde D a), gspinHopf_reductive D ha.ne'⟩
    (deligneHom D a x₀) (hasShimuraAdjointHodgeTypes_deligneHom D a x₀)
    (isCartanInvolutionAtI_centerQuotientι_deligneHom ha x₀)
    (isNontrivialOnRationalQuotients_deligneHom_of_four ha hdim x₀)

/-- The group of `gspinDatumGe4` is `GSpin(M̃_a)`. -/
theorem gspinDatumGe4_G (ha : 0 < a) (hdim : 4 ≤ Module.finrank ℚ (Mtilde D))
    (x₀ : RealDomain D a) :
    (gspinDatumGe4 ha hdim x₀).G = ⟨hopfFT (formMtilde D a), gspinHopf_reductive D ha.ne'⟩ :=
  rfl

/-- The class of `gspinDatumGe4` is the real conjugacy class of `h_{x₀}`. -/
theorem gspinDatumGe4_X (ha : 0 < a) (hdim : 4 ≤ Module.finrank ℚ (Mtilde D))
    (x₀ : RealDomain D a) :
    (gspinDatumGe4 ha hdim x₀).X = deligneClass D a x₀ :=
  rfl

/-- For `dim M̃_a ≥ 5`, `gspinDatumGe4` is `gspinDatum` (the SV3 fields are propositions). -/
theorem gspinDatum_eq_gspinDatumGe4 (ha : 0 < a) (hdim : 5 ≤ Module.finrank ℚ (Mtilde D))
    (x₀ : RealDomain D a) :
    gspinDatum ha hdim x₀ = gspinDatumGe4 ha (by omega) x₀ :=
  rfl

/-- **The GSpin pure Shimura datum with no dimension hypothesis** (`dim M̃_a = D.rank + 4 ≥ 4`
always), e.g. `D.rank = 0` (`dim 4`), GT (`D.rank = 1`), Hurwitz (`D.rank = 2`). -/
noncomputable def gspinDatumAll (ha : 0 < a) (x₀ : RealDomain D a) : Shimura.PureDatum :=
  gspinDatumGe4 ha (four_le_finrank_Mtilde D) x₀

end ShimuraSV3Four

end Concrete

end RealLocus

#print axioms RealLocus.SOScheme.exists_aniso_perp_of_four
#print axioms RealLocus.SOScheme.GSpin_le_of_conj_of_four
#print axioms RealLocus.Concrete.augmentation_eq_bot_of_comp_deligneHom_eq_of_four
#print axioms RealLocus.Concrete.isNontrivialOnRationalQuotients_deligneHom_of_four
#print axioms RealLocus.Concrete.gspinDatumGe4
#print axioms RealLocus.Concrete.gspinDatum_eq_gspinDatumGe4
#print axioms RealLocus.Concrete.gspinDatumAll
