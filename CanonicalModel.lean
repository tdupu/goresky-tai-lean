import BlackBox.Defs.CanonicalModel
import ReflexField

/-!
# Canonical models of Shimura varieties: the GSpin datum

The general definitions (`PureDatum.ShPoints`, special pairs and the reflex norm, `IsArtinLift`,
`galoisPoints`, `IsCanonicalModel`, `deligneConj`, `conjHom`, `conjClass`,
`PureDatum.IsConjStable`, `PureDatum.ShPoints.conj`, `ComplexConjugationFormula` and their proved
lemmas) were moved on 2026-12-21 to `BlackBox/Defs/CanonicalModel.lean`, with names unchanged,
so that the canonical-model boxes can use them without importing the project. This file keeps the
GSpin results:

* **GSpin** (`RealLocus.Concrete`): `deligneHom_conj : h_{x̄} = h_x ∘ c`,
  `conjClass_deligneClass` (the class is conj-stable), the surjection `deligneClassPoint : 𝒟 → X`
  and `deligneClassPoint_conj`. So `σ = c ∘ τ_e` (`sigmaD x = τ_e(x̄)` by definition).
  The identification of `PureDatum.ShPoints` of the assembled GSpin datum with the project's `Sh`
  is `ShIdentification.lean`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All definitions and proofs are AI-generated and kernel-checked; not reviewed by a
human.
-/

/-! ### The GSpin datum: `h_x ∘ c = h_{x̄}`

`gt-short`'s involution is `σ[x, g] = [σ_D x, Ad(e) g]` with `σ_D x = τ_e(x̄)`
(`RealDomain.sigmaD`, `ShimuraComplex.sigmaSh`). Under `x ↦ h_x` (`deligneHom`), `x ↦ x̄` is
`h ↦ h ∘ c` (`deligneHom_conj`), so `σ = c ∘ τ_e` with `c` the conjugation of
`TauCeti.Shimura.PureDatum.ShPoints.conj`. The GSpin `PureDatum` is not assembled yet
(`ShimuraDatum.lean`), so this is stated for the class `X = deligneClass`: `X` is stable under
`h ↦ h ∘ c` (`conjClass_deligneClass`, the `IsConjStable` condition), and the surjection
`𝒟 → X`, `x ↦ h_x` (`deligneClassPoint`, `deligneClassPoint_surjective`), carries `x̄` to
`h_x ∘ c` (`deligneClassPoint_conj`). -/

namespace RealLocus.Concrete

open CategoryTheory TauCeti TauCeti.Shimura RealLocus.GSpinScheme TensorProduct
  OrientedPositivePlanes

variable (D : Datum) (a : ℚ)

noncomputable section

/-- The conjugation action of `G_ℝ(ℝ)` on homomorphisms `𝕊 → G_ℝ` (as in `ShimuraDatum.lean`). -/
noncomputable local instance {D : Datum} {a : ℚ} :
    MulAction (HopfAlgebra.points (R := ℝ) (H := ℝ ⊗[ℚ] (gspinHopf D a)) (CommAlgCat.of ℝ ℝ))
      (TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a) ⟶
        _root_.CommHopfAlgCat.of ℝ DeligneTorus.S) :=
  CommHopfAlgCat.instMulActionHom (H := TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a))
    (L := _root_.CommHopfAlgCat.of ℝ DeligneTorus.S)

/-- `h_{x̄}(t) = h_x(t̄)` on `A`-points, for every real algebra `A`. -/
theorem psiR_conj {R : Type} [CommRing R] [Algebra ℝ R] [Algebra ℚ R] [IsScalarTower ℚ ℝ R]
    (x : RealDomain D a) (t : ℂ ⊗[ℝ] R) :
    psiR D a (conj _ x) t = psiR D a x (conjTensor R t) := by
  induction t using TensorProduct.inductionOn with
  | tmul z r =>
    rw [conjTensor_tmul, psiR_tmul, psiR_tmul, gammaR_planeCplx, gammaR_planeCplx, JR_conj]
    simp [Complex.conj_re, Complex.conj_im]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]

theorem deligneR_conj {R : Type} [CommRing R] [Algebra ℝ R] [Algebra ℚ R] [IsScalarTower ℚ ℝ R]
    (x : RealDomain D a) (u : (ℂ ⊗[ℝ] R)ˣ) :
    deligneR D a (conj _ x) u =
      deligneR D a x (Units.map (conjTensor R : ℂ ⊗[ℝ] R →* ℂ ⊗[ℝ] R) u) := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_deligneR, coe_deligneR, Units.coe_map, psiR_conj]
  rfl

theorem deligneComp_conj (x : RealDomain D a) (A : CommAlgCat.{0} ℝ)
    (p : WithConv (DeligneTorus.S →ₐ[ℝ] A)) :
    deligneComp D a (conj _ x) A p = deligneComp D a x A (deligneConjComp A p) := by
  let := ratAlgebra A
  have := ratAlgebra_isScalarTower A
  simp only [deligneComp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
  rw [pointsMulEquiv_deligneConjComp, deligneR_conj]

/-- **`h_{x̄} = h_x ∘ c`** as morphisms `𝕊 → G_ℝ` of algebraic groups: reversing the orientation of
the plane `x` is precomposition with complex conjugation of `𝕊` (the Hopf-level form of
`ShimuraDatum.deligneReal_conj`). -/
theorem deligneHom_conj (x : RealDomain D a) :
    deligneHom D a (conj _ x) = conjHom (deligneHom D a x) := by
  rw [← CommHopfAlgCat.homOfPointsMap_mapPointsFunctor (conjHom (deligneHom D a x))]
  conv_lhs => rw [deligneHom]
  congr 1
  ext A p
  change deligneComp D a (conj _ x) A p = _
  rw [conjHom, CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, deligneConj_points,
    deligneHom_points]
  exact deligneComp_conj D a x A p

/-- **The GSpin class `X` is stable under `h ↦ h ∘ c`** (the `IsConjStable` condition, for the
class `deligneClass` that will be the `X` of the GSpin `PureDatum`). -/
theorem conjClass_deligneClass (ha : a ≠ 0) (x : RealDomain D a) :
    conjClass (deligneClass D a x) = deligneClass D a x := by
  show conjClass (ShimuraData.ConjugacyClass.ofHom (deligneHom D a x)) = deligneClass D a x
  rw [conjClass_ofHom, ← deligneHom_conj]
  exact ShimuraData.ConjugacyClass.mem_orbit_iff.mp
    (deligneHom_mem_orbit_deligneClass D a ha x _)

/-- The map `𝒟 → X`, `x ↦ h_x`, into the class of `h_{x₀}`. -/
def deligneClassPoint (ha : a ≠ 0) (x₀ x : RealDomain D a) : (deligneClass D a x₀).orbit :=
  ⟨deligneHom D a x, deligneHom_mem_orbit_deligneClass D a ha x₀ x⟩

/-- Every member of `X` is some `h_x`. -/
theorem deligneClassPoint_surjective (ha : a ≠ 0) (x₀ : RealDomain D a) :
    Function.Surjective (deligneClassPoint D a ha x₀) := by
  rintro ⟨h, hh⟩
  rw [deligneClass, ShimuraData.ConjugacyClass.orbit_ofHom] at hh
  obtain ⟨g, rfl⟩ := hh
  exact ⟨_, Subtype.ext (smul_deligneHom_eq_deligneHom D a g x₀).symm⟩

/-- **Under `x ↦ h_x`, `x ↦ x̄` is `h ↦ h ∘ c`.** -/
theorem deligneClassPoint_conj (ha : a ≠ 0) (x₀ x : RealDomain D a) :
    (deligneClassPoint D a ha x₀ (conj _ x)).val = conjHom (deligneClassPoint D a ha x₀ x).val :=
  deligneHom_conj D a x

end

end RealLocus.Concrete

#print axioms TauCeti.Shimura.mem_range_includeRight_of_forall_fixed
#print axioms TauCeti.Shimura.mapValue_includeRight_normPoints
#print axioms TauCeti.Shimura.PureDatum.ShPoints.mk_eq_mk_iff
#print axioms TauCeti.Shimura.PureDatum.SpecialPair.reflexNormG
#print axioms TauCeti.Shimura.PureDatum.reflexField_le
#print axioms TauCeti.Shimura.IsCanonicalModel
#print axioms TauCeti.Shimura.PureDatum.SpecialPair.exists_finiteDimensional_forall_coeff_mem
#print axioms TauCeti.Shimura.PureDatum.SpecialPair.numberField_reflexField
#print axioms TauCeti.Shimura.PureDatum.SpecialPair.isCocharacterModel_cocharacterModel
#print axioms TauCeti.Shimura.PureDatum.SpecialPair.IsCocharacterModel.eq_cocharacterModel
#print axioms TauCeti.Shimura.isCanonicalModel_iff_forall_model
#print axioms TauCeti.Shimura.deligneConj_comp_self
#print axioms TauCeti.Shimura.PureDatum.ShPoints.conj_conj
#print axioms TauCeti.Shimura.ComplexConjugationFormula
#print axioms RealLocus.Concrete.deligneHom_conj
#print axioms RealLocus.Concrete.conjClass_deligneClass
#print axioms RealLocus.Concrete.deligneClassPoint_surjective
#print axioms RealLocus.Concrete.deligneClassPoint_conj
