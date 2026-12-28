import ShimuraComplex
import BlackBox.Defs.Arithmetic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation

/-!
# The arithmetic groups `Γ_g` and the Hopf automorphism `θ`

Project glue for black-box candidate B1 (Borel–Serre 1964, Prop. 3.8(ii)), stated in the
project-free vocabulary of `BlackBox/Defs/Arithmetic.lean`. This file imports only `ShimuraComplex`, so
that `MainTheorem` can import it.

Over `R = 𝓞 ℚ`, transport `Γ_g = G(ℚ)₊ ∩ g K g⁻¹` (definitionally `MainTheorem.gammaG g`, and
`ShimuraComplex.Gamma j` for `g = g_j`) to the rational points
`WithConv (gspinHopf D a →ₐ[ℚ] ℚ)` of the Hopf algebra of `G = GSpin(M̃_a)` (`gammaPts`).

1. **Arithmeticity.** For compact open `K`, `gammaPts K g` is arithmetic
   (`isArithmetic_gammaPts`): it is `G(ℚ)₊ ∩ levelArithmetic g K` and `[G(ℚ) : G(ℚ)₊] = 2`
   (`index_GPlusQ`).
2. **`θ` by Hopf automorphisms.** `Ad(e)` is a Hopf *automorphism* (`adEAut`, using
   `adEHopfG ≫ adEHopfG = 𝟙`, `adEHopfG_comp_self`). For `q ∈ G(ℚ)` with `e q e⁻¹ q = 1`,
   `thetaAut q = Inn(q⁻¹) ∘ Ad(e) ∈ Aut (gspinHopf D a)` is an involution (`thetaAut_mul_self`)
   acting on `G(ℚ)` by `γ ↦ q⁻¹ (e γ e⁻¹) q` (`ratEquiv_pointsAction_thetaAut`). This gives
   `rhoTheta : ℤˣ →* Aut (gspinHopf D a)`. A subgroup `Γ ≤ G(ℚ)` stable under
   `γ ↦ q⁻¹ (e γ e⁻¹) q` becomes a `ℤˣ`-group (`stableAction`) on which `-1` acts by that map
   (`ratEquiv_neg_one_smul`). For a twist datum `T` (`MainTheorem.TwistDatum`), `Γ = Γ_g` and
   the stability is `T.theta_mem`, so `-1` acts by Rohlfs' `θ_g = T.theta`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel; they
have not been reviewed by a human.
-/

open CategoryTheory NumberField TauCeti.AdelicPoints WithConv

set_option linter.unusedSectionVars false

noncomputable section

namespace RealLocus.GammaArithmetic

open RealLocus.ShimuraComplex RealLocus.Concrete RealLocus.GSpinScheme

variable (D : Datum) {a : ℚ} (ha : 0 < a)

/-! ### `[G(ℚ) : G(ℚ)₊] = 2` -/

theorem index_GPlusQ : (GPlusQ D a ha.ne').index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨(gamma0 D a ha.ne')⁻¹, fun b => ?_⟩
  by_cases hb : b ∈ GPlusQ D a ha.ne'
  · have h : b * (gamma0 D a ha.ne')⁻¹ ∉ GPlusQ D a ha.ne' := fun h =>
      gamma0_not_mem D a ha (by
        have := mul_mem (inv_mem h) hb
        simpa using this)
    exact Or.inr ⟨hb, h⟩
  · exact Or.inl ⟨mul_inv_gamma0_mem D a ha hb, hb⟩

instance finiteIndex_GPlusQ : (GPlusQ D a ha.ne').FiniteIndex :=
  ⟨by rw [index_GPlusQ D ha]; norm_num⟩

/-! ### `Γ_g` on rational points of the Hopf algebra, and arithmeticity -/

variable (K : Subgroup (GAf D a (𝓞 ℚ)))

/-- `Γ_g = G(ℚ)₊ ∩ g K g⁻¹` as a subgroup of `WithConv (gspinHopf D a →ₐ[ℚ] ℚ)`. The subgroup of
`G D a` being transported is, definitionally, `MainTheorem.gammaG D a (𝓞 ℚ) K g` and, for
`g = compRep j`, `ShimuraComplex.Gamma D a (𝓞 ℚ) ha K j`. -/
def gammaPts (g : GAf D a (𝓞 ℚ)) : Subgroup (WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :=
  (GPlusQ D a ha.ne' ⊓
      K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp (diagQ D a (𝓞 ℚ)))).comap
    (gspinHopfRationalPointsMulEquiv D a).toMonoidHom

theorem gammaPts_compRep (j : CompIndex D a (𝓞 ℚ) ha K) :
    gammaPts D ha K (compRep D a (𝓞 ℚ) ha K j) =
      (Gamma D a (𝓞 ℚ) ha K j).comap (gspinHopfRationalPointsMulEquiv D a).toMonoidHom :=
  rfl

theorem gammaPts_eq (g : GAf D a (𝓞 ℚ)) :
    gammaPts D ha K g = (GPlusQ D a ha.ne').comap
      (gspinHopfRationalPointsMulEquiv D a).toMonoidHom ⊓ levelArithmetic g K := by
  ext x
  simp [gammaPts, mem_levelArithmetic_iff, diagQ_apply]

/-- **`Γ_g` is arithmetic** for a compact open level `K`. -/
theorem isArithmetic_gammaPts (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) (g : GAf D a (𝓞 ℚ)) :
    IsArithmetic (gammaPts D ha K g) := by
  have : ((GPlusQ D a ha.ne').comap
      (gspinHopfRationalPointsMulEquiv D a).toMonoidHom).FiniteIndex :=
    ⟨by
      rw [Subgroup.index_comap_of_surjective _ (gspinHopfRationalPointsMulEquiv D a).surjective,
        index_GPlusQ D ha]
      norm_num⟩
  rw [gammaPts_eq]
  exact (isArithmetic_levelArithmetic g hKc hKo).inf_of_finiteIndex _

/-! ### `Ad(e)` as a Hopf automorphism -/

/-- A Hopf endomorphism is determined by its action on the universal point. -/
theorem hom_ext_of_mapDomain {H : CommHopfAlgCat.{0} ℚ} {f g : H ⟶ H}
    (h : ∀ x : WithConv (H →ₐ[ℚ] H),
      BialgHom.mapDomain f.hom x = BialgHom.mapDomain g.hom x) : f = g := by
  apply CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  have := congrArg WithConv.ofConv (h (toConv (AlgHom.id ℚ H)))
  simpa using this

theorem mapDomain_comp_apply {H : CommHopfAlgCat.{0} ℚ} (f g : H ⟶ H) {A : Type} [CommRing A]
    [Algebra ℚ A] (x : WithConv (H →ₐ[ℚ] A)) :
    BialgHom.mapDomain (f ≫ g).hom x = BialgHom.mapDomain f.hom (BialgHom.mapDomain g.hom x) :=
  rfl

theorem mapDomain_id_apply {H : CommHopfAlgCat.{0} ℚ} {A : Type} [CommRing A]
    [Algebra ℚ A] (x : WithConv (H →ₐ[ℚ] A)) :
    BialgHom.mapDomain (𝟙 H : H ⟶ H).hom x = x :=
  rfl

variable {D}

theorem adEHopfG_comp_self (ha : a ≠ 0) : adEHopfG D ha ≫ adEHopfG D ha = 𝟙 _ := by
  apply hom_ext_of_mapDomain
  intro x
  apply (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (gspinHopf D a))).injective
  rw [mapDomain_comp_apply, mapDomain_id_apply,
    pointsMulEquiv_adEHopfG D ha (CommAlgCat.of ℚ (gspinHopf D a)),
    pointsMulEquiv_adEHopfG D ha (CommAlgCat.of ℚ (gspinHopf D a)), adEPointsG_adEPointsG]

variable (D) in
/-- `Ad(e)` as an automorphism of `gspinHopf D a` in `CommHopfAlgCat ℚ`. -/
def adEAut (ha : a ≠ 0) : Aut (gspinHopf D a) :=
  .of
    { hom := adEHopfG D ha
      inv := adEHopfG D ha
      hom_inv_id := adEHopfG_comp_self ha
      inv_hom_id := adEHopfG_comp_self ha }

theorem adEAut_mul_self (ha : a ≠ 0) : adEAut D ha * adEAut D ha = 1 := by
  ext1
  apply Iso.ext
  exact adEHopfG_comp_self ha

theorem pointsAction_adEAut (ha : a ≠ 0) (x : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :
    TauCeti.CommHopfAlgCat.pointsAction (MonoidHom.id _) ℚ (adEAut D ha) x =
      BialgHom.mapDomain (adEHopfG D ha).hom x := by
  rw [TauCeti.CommHopfAlgCat.pointsAction_apply]
  rfl

theorem mapValue_ofId_self (y : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :
    AlgHom.mapValue (Algebra.ofId ℚ ℚ) y = y := by
  apply WithConv.ofConv_injective
  ext h
  simp

theorem pointsAction_innerAut_rat (y x : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :
    TauCeti.CommHopfAlgCat.pointsAction (MonoidHom.id _) ℚ ((gspinHopf D a).innerAut y) x =
      y * x * y⁻¹ := by
  have h := TauCeti.CommHopfAlgCat.pointsAction_innerAut (H := gspinHopf D a) ℚ y x
  rw [mapValue_ofId_self] at h
  exact h

/-! ### `θ = Inn(q⁻¹) ∘ Ad(e)` -/

/-- The Hopf automorphism `Inn(q⁻¹) ∘ Ad(e)` of `G`, acting on points by `γ ↦ q⁻¹ (e γ e⁻¹) q`. -/
def thetaAut (ha : a ≠ 0) (q : G D a) : Aut (gspinHopf D a) :=
  (gspinHopf D a).innerAut ((gspinHopfRationalPointsMulEquiv D a).symm q)⁻¹ * adEAut D ha

theorem ratEquiv_pointsAction_thetaAut (ha : a ≠ 0) (q : G D a)
    (x : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :
    gspinHopfRationalPointsMulEquiv D a
        (TauCeti.CommHopfAlgCat.pointsAction (MonoidHom.id _) ℚ (thetaAut ha q) x) =
      q⁻¹ * conjEG D ha (gspinHopfRationalPointsMulEquiv D a x) * q := by
  rw [thetaAut, map_mul, MulAut.mul_apply, pointsAction_adEAut, pointsAction_innerAut_rat]
  simp only [map_mul, map_inv, ratEquiv_adEHopfG, MulEquiv.apply_symm_apply, inv_inv]

theorem thetaAut_mul_self (ha : a ≠ 0) {q : G D a} (hq : conjEG D ha q * q = 1) :
    thetaAut ha q * thetaAut ha q = 1 := by
  set y := ((gspinHopfRationalPointsMulEquiv D a).symm q)⁻¹
  have hc := TauCeti.CommHopfAlgCat.innerAut_pointsAction (MonoidHom.id (Aut (gspinHopf D a)))
    (adEAut D ha) y
  simp only [MonoidHom.id_apply] at hc
  have hy : y * TauCeti.CommHopfAlgCat.pointsAction (MonoidHom.id _) ℚ (adEAut D ha) y = 1 := by
    apply (gspinHopfRationalPointsMulEquiv D a).injective
    rw [pointsAction_adEAut, map_mul, ratEquiv_adEHopfG, map_one, map_inv, map_inv,
      MulEquiv.apply_symm_apply, ← mul_inv_rev, hq, inv_one]
  calc thetaAut ha q * thetaAut ha q
      = (gspinHopf D a).innerAut y * (adEAut D ha * (gspinHopf D a).innerAut y) *
          adEAut D ha := by simp only [thetaAut, y, mul_assoc]
    _ = (gspinHopf D a).innerAut y * ((gspinHopf D a).innerAut
          (TauCeti.CommHopfAlgCat.pointsAction (MonoidHom.id _) ℚ (adEAut D ha) y) *
            adEAut D ha) * adEAut D ha := by rw [hc]
    _ = (gspinHopf D a).innerAut (y *
          TauCeti.CommHopfAlgCat.pointsAction (MonoidHom.id _) ℚ (adEAut D ha) y) *
            (adEAut D ha * adEAut D ha) := by rw [map_mul]; simp only [mul_assoc]
    _ = 1 := by rw [hy, map_one, adEAut_mul_self, one_mul]

/-- The homomorphism `ℤˣ →* M` sending `-1` to an involution `x`. -/
def unitsIntHom {M : Type*} [Monoid M] (x : M) (hx : x * x = 1) : ℤˣ →* M where
  toFun u := if u = 1 then 1 else x
  map_one' := by simp
  map_mul' u v := by
    have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp [h1, hx]

theorem unitsIntHom_neg_one {M : Type*} [Monoid M] (x : M) (hx : x * x = 1) :
    unitsIntHom x hx (-1) = x := by
  show (if (-1 : ℤˣ) = 1 then 1 else x) = x
  simp [show (-1 : ℤˣ) ≠ 1 by decide]

/-- `ℤˣ = {±1}` acting on `G` by `-1 ↦ θ = Inn(q⁻¹) ∘ Ad(e)`, by Hopf automorphisms. -/
def rhoTheta (ha : a ≠ 0) {q : G D a} (hq : conjEG D ha q * q = 1) :
    ℤˣ →* Aut (gspinHopf D a) :=
  unitsIntHom (thetaAut ha q) (thetaAut_mul_self ha hq)

theorem ratEquiv_pointsAction_rhoTheta_neg_one (ha : a ≠ 0) {q : G D a}
    (hq : conjEG D ha q * q = 1) (x : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :
    gspinHopfRationalPointsMulEquiv D a
        (TauCeti.CommHopfAlgCat.pointsAction (rhoTheta ha hq) ℚ (-1) x) =
      q⁻¹ * conjEG D ha (gspinHopfRationalPointsMulEquiv D a x) * q := by
  rw [← ratEquiv_pointsAction_thetaAut ha q x, ← unitsIntHom_neg_one (thetaAut ha q)
    (thetaAut_mul_self ha hq)]
  rfl

/-! ### Subgroups stable under `θ` -/

variable {Γ : Subgroup (G D a)} (ha' : a ≠ 0) {q : G D a} (hq : conjEG D ha' q * q = 1)
  (hΓ : ∀ γ ∈ Γ, q⁻¹ * conjEG D ha' γ * q ∈ Γ)

include hΓ in
/-- A subgroup of `G(ℚ)` stable under `γ ↦ q⁻¹ (e γ e⁻¹) q` is stable under `ℤˣ` acting through
`rhoTheta`. -/
theorem mapsTo_rhoTheta (s : ℤˣ) (x : WithConv (gspinHopf D a →ₐ[ℚ] ℚ))
    (hx : x ∈ Γ.comap (gspinHopfRationalPointsMulEquiv D a).toMonoidHom) :
    TauCeti.CommHopfAlgCat.pointsAction (rhoTheta ha' hq) ℚ s x ∈
      Γ.comap (gspinHopfRationalPointsMulEquiv D a).toMonoidHom := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hx
  · show gspinHopfRationalPointsMulEquiv D a _ ∈ Γ
    rw [ratEquiv_pointsAction_rhoTheta_neg_one]
    exact hΓ _ hx

/-- The `ℤˣ`-group structure (Borel–Serre §3.4) on a `θ`-stable subgroup, from the Hopf
automorphism `θ = Inn(q⁻¹) ∘ Ad(e)`. -/
abbrev stableAction :
    MulDistribMulAction ℤˣ (Γ.comap (gspinHopfRationalPointsMulEquiv D a).toMonoidHom) :=
  TauCeti.CommHopfAlgCat.subgroupPointsAction (rhoTheta ha' hq)
    (Γ.comap (gspinHopfRationalPointsMulEquiv D a).toMonoidHom) (mapsTo_rhoTheta ha' hq hΓ)

/-- On a `θ`-stable subgroup, `-1` acts by `γ ↦ q⁻¹ (e γ e⁻¹) q`. -/
theorem ratEquiv_neg_one_smul (x : Γ.comap (gspinHopfRationalPointsMulEquiv D a).toMonoidHom) :
    letI := stableAction ha' hq hΓ
    gspinHopfRationalPointsMulEquiv D a (((-1 : ℤˣ) • x :
        Γ.comap (gspinHopfRationalPointsMulEquiv D a).toMonoidHom) :
        WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) =
      q⁻¹ * conjEG D ha' (gspinHopfRationalPointsMulEquiv D a x) * q :=
  ratEquiv_pointsAction_rhoTheta_neg_one ha' hq _

end RealLocus.GammaArithmetic
