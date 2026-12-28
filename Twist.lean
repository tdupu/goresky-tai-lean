import BlackBox.Defs.ComplexPoints
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.Topology.Algebra.PointTopology.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.Descent.Projective.Field
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Products
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import TwistDescent

/-!
# Twisting a scheme over `ℚ` by an involution: complex points and complex conjugation

`gt-short` Theorem 1.1(1) (proof, §5) twists the canonical model `X` of `Sh_K` by the cocycle
`Gal(F/ℚ) → ⟨τ_e⟩`, `F` imaginary quadratic (Poonen, *Rational points on varieties*, §4.5), so
that complex conjugation on the twist `X'` is `c ∘ τ_e`. The twist is a scheme `X'` over `ℚ`
with an isomorphism `φ : X'_F ≅ X_F` over `F` that carries the Galois action of `σ` on `X'_F`
to the *twisted* action `τ ⊗ σ` on `X_F`. This file

* packages that output as `TwistDatum` (project-free, for any field `F`, any `ℚ`-automorphism
  `σ` of `F` and any endomorphism `τ` of `X` over `ℚ`);
* proves the **complex-points half** of the twisting theorem
  (`TwistDatum.pointsHomeomorph_conjPoints`): if `F ⊆ ℂ` with `c ∘ ι ∘ σ = ι`, then
  `X'(ℂ) ≃ₜ X(ℂ)` and under it complex conjugation of `X'(ℂ)` is `τ(ℂ) ∘ conj`;
* proves that **smoothness descends** to the twist (`TwistDatum.smooth`, Mathlib's fpqc descent
  of smoothness);
* assembles the target statement `TwistTarget` from a twist datum whose `X'` is
  quasi-projective (`twistTarget_of_twistDatum`);
* **proves the twisting theorem** `twistTarget`: for `X` smooth and quasi-projective over `ℚ` and
  an involution `τ` over `ℚ`, `TwistTarget f τ hτ` holds (with `F = ℚ(i) = ℚ[x]/(x² + 1)`,
  `QI`). No sorry, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`, no box.

## Existence of the twist (formerly gaps G1 and G2)

* `isIso_splitMap`: for `[F : ℚ] = 2` and `σ ≠ 1`, `Spec F ⨿ Spec F ≅ Spec F ×_ℚ Spec F`
  (`F ⊗_ℚ F ≅ F × F`, by a dimension count). Then `TwistDescent.ofInvolution` (file
  `TwistDescent.lean`) turns the semilinear involution `τ ⊗ σ` of `X_F` into a Tau Ceti
  `DescentDatum` along `Spec F ⟶ Spec ℚ`.
* `exists_twistDatum_of_isOpenImmersion`: for `Γ` projective over `ℚ` with an involution `s` and
  a stable open `X ⊆ Γ`, the datum of `s ⊗ σ` on `Γ_F` is effective (stable quasi-affine cover
  `V ∩ (s ⊗ σ)⁻¹ V`, `V` an affine open containing `{x, (s ⊗ σ) x}`, Tau Ceti
  `exists_isAffineOpen_superset_of_isProjectiveOver` and
  `exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine`); its descent `Γ'` is projective
  (Tau Ceti `isProjectiveOver_of_isPullback_of_finite`); `X_F` is a stable open of `Γ_F`, so it
  descends to an open `X'` of `Γ'` (Tau Ceti
  `Hom.exists_baseChange_hom_isIso_of_isOpenImmersion`), which is therefore quasi-projective.
* `exists_twistDatum`: for `X ⊆ Y` open, `Y` projective, `Γ` is the scheme-theoretic image of the
  graph `X ⟶ Y ×_ℚ Y`, `x ↦ (x, τ x)` (a quasi-compact immersion, so `X ⟶ Γ` is an open
  immersion); the swap of `Y × Y` restricts to an involution of `Γ` extending `τ`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.SchemePointTopology

open scoped TauCeti.SchemePointTopology TauCeti.PointTopology

noncomputable section

namespace RealLocus.Twist

open RealLocus.StatementOne

/-! ### Base change to a field and semilinear maps -/

section BaseChange

variable {F : Type} [Field F] [Algebra ℚ F]

/-- `Spec` of a `ℚ`-algebra endomorphism `σ` of `F`. -/
abbrev specGal (σ : F →ₐ[ℚ] F) : Spec (.of F) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom σ.toRingHom)

theorem specGal_comp (σ : F →ₐ[ℚ] F) :
    specGal σ ≫ Spec.algebraMap ℚ F = Spec.algebraMap ℚ F := by
  rw [specGal, Spec.algebraMap, ← Spec.map_comp]
  congr 1
  ext x
  exact σ.commutes x

variable (F) {X : Scheme.{0}} (f : X ⟶ Spec (.of ℚ))

/-- A base change `X_F` of a scheme `X` over `ℚ` to `Spec F`: a pullback square
`X_F ⟶ X`, `X_F ⟶ Spec F` over `Spec ℚ`. -/
structure BaseChange where
  /-- The base change `X_F`. -/
  P : Scheme.{0}
  /-- The structure morphism `X_F ⟶ Spec F`. -/
  π : P ⟶ Spec (.of F)
  /-- The projection `X_F ⟶ X`. -/
  q : P ⟶ X
  isPullback : IsPullback q π f (Spec.algebraMap ℚ F)

variable {F f}

/-- The `σ`-semilinear map `g ⊗ σ` of `X_F` induced by an endomorphism `g` of `X` over `ℚ` and
`σ ∈ Aut(F/ℚ)`: it is `g` on the `X` factor and `Spec σ` on the `Spec F` factor. -/
def BaseChange.semilinear (B : BaseChange F f) (g : X ⟶ X) (hg : g ≫ f = f) (σ : F →ₐ[ℚ] F) :
    B.P ⟶ B.P :=
  B.isPullback.lift (B.q ≫ g) (B.π ≫ specGal σ) (by
    rw [Category.assoc, hg, Category.assoc, specGal_comp, B.isPullback.w])

@[reassoc (attr := simp)]
theorem BaseChange.semilinear_q (B : BaseChange F f) (g : X ⟶ X) (hg : g ≫ f = f)
    (σ : F →ₐ[ℚ] F) : B.semilinear g hg σ ≫ B.q = B.q ≫ g :=
  B.isPullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem BaseChange.semilinear_π (B : BaseChange F f) (g : X ⟶ X) (hg : g ≫ f = f)
    (σ : F →ₐ[ℚ] F) : B.semilinear g hg σ ≫ B.π = B.π ≫ specGal σ :=
  B.isPullback.lift_snd _ _ _

end BaseChange

/-! ### Twist data -/

variable (F : Type) [Field F] [Algebra ℚ F] {X : Scheme.{0}} (f : X ⟶ Spec (.of ℚ))
  (τ : X ⟶ X) (hτ : τ ≫ f = f) (σ : F →ₐ[ℚ] F)

/-- **A twist of `X` by `τ` along `σ`.** A scheme `X'` over `ℚ`, base changes `X'_F` and `X_F`,
and an isomorphism `φ : X'_F ≅ X_F` over `F` carrying the Galois action `1 ⊗ σ` of `X'_F` to
the twisted action `τ ⊗ σ` of `X_F`. For `F/ℚ` quadratic and `τ` an involution this is the
twist of `X` by the cocycle `Gal(F/ℚ) → ⟨τ⟩` (Poonen §4.5). -/
structure TwistDatum where
  /-- The twisted scheme `X'`. -/
  X' : Scheme.{0}
  /-- The structure morphism `X' ⟶ Spec ℚ`. -/
  f' : X' ⟶ Spec (.of ℚ)
  /-- A base change of `X'` to `F`. -/
  B' : BaseChange F f'
  /-- A base change of `X` to `F`. -/
  B : BaseChange F f
  /-- The identification `X'_F ≅ X_F`. -/
  φ : B'.P ≅ B.P
  hφ : φ.hom ≫ B.π = B'.π
  /-- `φ` carries `1 ⊗ σ` to `τ ⊗ σ`. -/
  twist : B'.semilinear (𝟙 _) (Category.id_comp _) σ ≫ φ.hom = φ.hom ≫ B.semilinear τ hτ σ

variable {F f τ hτ σ}

/-! ### Complex points of the twist -/

section Points

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [TopologicalSpace R]
  [ContinuousMul R] [IsLocalRing R] [IsOpenUnits R]

/-- An isomorphism over the base induces a homeomorphism on points. -/
def mapIsoHomeomorph {Y Z : Scheme.{0}} {fY : Y ⟶ Spec (.of k)} {fZ : Z ⟶ Spec (.of k)}
    (e : Y ≅ Z) (he : e.hom ≫ fZ = fY) : Points (R := R) fY ≃ₜ Points (R := R) fZ where
  toFun := map e.hom he
  invFun := map e.inv (by rw [← he, e.inv_hom_id_assoc])
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  continuous_toFun := continuous_map _ _
  continuous_invFun := continuous_map _ _

end Points

variable [Algebra F ℂ] [IsScalarTower ℚ F ℂ]

/-- The homeomorphism `X'(ℂ) ≃ₜ X(ℂ)` of a twist: `X'(ℂ) = X'_F(ℂ) ≅ X_F(ℂ) = X(ℂ)`, the
complex points of the base changes taken over `F ⊆ ℂ`. -/
def TwistDatum.pointsHomeomorph (D : TwistDatum F f τ hτ σ) :
    ComplexPoints D.f' ≃ₜ ComplexPoints f :=
  (pointsBaseChangeHomeomorph (R := ℂ) D.B'.isPullback).symm.trans
    ((mapIsoHomeomorph (R := ℂ) D.φ D.hφ).trans (pointsBaseChangeHomeomorph D.B.isPullback))

theorem TwistDatum.pointsHomeomorph_val (D : TwistDatum F f τ hτ σ) (z : ComplexPoints D.f') :
    (D.pointsHomeomorph z).val =
      D.B'.isPullback.lift z.val (Spec.algebraMap F ℂ) (by
        rw [z.property, Spec.algebraMap_comp_algebraMap]) ≫ D.φ.hom ≫ D.B.q := by
  simp [TwistDatum.pointsHomeomorph, mapIsoHomeomorph]

/-- On `X'_F(ℂ)`, complex conjugation of the `ℚ`-point is the Galois map `1 ⊗ σ` after complex
conjugation, provided `c ∘ ι ∘ σ = ι` for the embedding `ι : F → ℂ`. -/
theorem BaseChange.lift_conj {Y : Scheme.{0}} {g : Y ⟶ Spec (.of ℚ)} (B : BaseChange F g)
    (hσ : (conjQ.comp (IsScalarTower.toAlgHom ℚ F ℂ)).comp σ = IsScalarTower.toAlgHom ℚ F ℂ)
    (z : ComplexPoints g) :
    B.isPullback.lift (conjPoints g z).val (Spec.algebraMap F ℂ) (by
        rw [(conjPoints g z).property, Spec.algebraMap_comp_algebraMap]) =
      Spec.map (CommRingCat.ofHom conjQ.toRingHom) ≫
        B.isPullback.lift z.val (Spec.algebraMap F ℂ) (by
          rw [z.property, Spec.algebraMap_comp_algebraMap]) ≫
        B.semilinear (𝟙 _) (Category.id_comp _) σ := by
  refine B.isPullback.hom_ext ?_ ?_
  · simp [conjPoints]
  · simp only [IsPullback.lift_snd, Category.assoc, BaseChange.semilinear_π,
      IsPullback.lift_snd_assoc]
    rw [specGal, Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    have := DFunLike.congr_fun hσ x
    simpa using this.symm

/-- **Complex conjugation on a twist.** Under `X'(ℂ) ≃ₜ X(ℂ)`, complex conjugation of `X'(ℂ)`
becomes `τ(ℂ) ∘ conj` on `X(ℂ)`, when `c ∘ ι ∘ σ = ι` (for `F` imaginary quadratic, `σ` is the
nontrivial automorphism). -/
theorem TwistDatum.pointsHomeomorph_conjPoints (D : TwistDatum F f τ hτ σ)
    (hσ : (conjQ.comp (IsScalarTower.toAlgHom ℚ F ℂ)).comp σ = IsScalarTower.toAlgHom ℚ F ℂ)
    (z : ComplexPoints D.f') :
    D.pointsHomeomorph (conjPoints D.f' z) = map τ hτ (conjPoints f (D.pointsHomeomorph z)) := by
  refine Subtype.ext ?_
  rw [TwistDatum.pointsHomeomorph_val, BaseChange.lift_conj D.B' hσ z, map_val, conjPoints,
    mapAlgHom_val, TwistDatum.pointsHomeomorph_val]
  simp only [Category.assoc]
  rw [reassoc_of% D.twist, BaseChange.semilinear_q]

/-! ### Smoothness of the twist -/

omit [Algebra F ℂ] [IsScalarTower ℚ F ℂ] in
theorem spec_algebraMap_fpqc :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})
      (Spec.algebraMap ℚ F) := by
  have h := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap ℚ F))).2
    (by
      change (algebraMap ℚ F).FaithfullyFlat
      rw [RingHom.faithfullyFlat_algebraMap_iff]
      infer_instance)
  exact ⟨⟨h.2, h.1⟩, inferInstance⟩

omit [Algebra F ℂ] [IsScalarTower ℚ F ℂ] in
/-- **Smoothness descends to the twist** (fpqc descent of smoothness along `Spec F ⟶ Spec ℚ`). -/
theorem TwistDatum.smooth (D : TwistDatum F f τ hτ σ) [Smooth f] : Smooth D.f' := by
  have h₁ : Smooth D.B.π := MorphismProperty.of_isPullback (P := @Smooth) D.B.isPullback ‹_›
  have h₂ : Smooth D.B'.π := by
    rw [← D.hφ]
    infer_instance
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})) D.B'.isPullback.flip spec_algebraMap_fpqc h₂

/-! ### The target statement -/

/-- **The twisting theorem, target form.** There is a smooth quasi-projective `X'` over `ℚ` and
a homeomorphism `X'(ℂ) ≃ₜ X(ℂ)` under which complex conjugation of `X'(ℂ)` is `τ(ℂ) ∘ conj`. -/
def TwistTarget (f : X ⟶ Spec (.of ℚ)) (τ : X ⟶ X) (hτ : τ ≫ f = f) : Prop :=
  ∃ (X' : Scheme.{0}) (f' : X' ⟶ Spec (.of ℚ)) (h : ComplexPoints f' ≃ₜ ComplexPoints f),
    Smooth f' ∧ IsQuasiProjectiveOver f' ∧
      ∀ z, h (conjPoints f' z) = map τ hτ (conjPoints f (h z))

/-- The target statement from a twist datum whose twisted scheme is quasi-projective (gap G2). -/
theorem twistTarget_of_twistDatum (D : TwistDatum F f τ hτ σ) [Smooth f]
    (hσ : (conjQ.comp (IsScalarTower.toAlgHom ℚ F ℂ)).comp σ = IsScalarTower.toAlgHom ℚ F ℂ)
    (hqp : IsQuasiProjectiveOver D.f') : TwistTarget f τ hτ :=
  ⟨D.X', D.f', D.pointsHomeomorph, D.smooth, hqp, D.pointsHomeomorph_conjPoints hσ⟩

/-! ### Existence of the twist (gaps G1 and G2) -/

section Existence

open RealLocus.TwistDescent
open scoped TensorProduct

variable {K : Type} [Field K] [Algebra ℚ K]

/-- `Spec K ⟶ Spec ℚ`. -/
local notation "𝒑" => Spec.algebraMap ℚ K

theorem specGal_comp_specGal (σ : K →ₐ[ℚ] K) (hσσ : σ.comp σ = AlgHom.id ℚ K) :
    specGal σ ≫ specGal σ = 𝟙 _ := by
  rw [specGal, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simpa using DFunLike.congr_fun hσσ x

/-- The ring map `K ⊗_ℚ K → K × K`, `a ⊗ b ↦ (a b, σ(a) b)`. -/
def splitRingHom (σ : K →ₐ[ℚ] K) : K ⊗[ℚ] K →ₐ[ℚ] K × K :=
  Algebra.TensorProduct.productMap ((AlgHom.id ℚ K).prod σ)
    ((AlgHom.id ℚ K).prod (AlgHom.id ℚ K))

theorem splitRingHom_tmul (σ : K →ₐ[ℚ] K) (a b : K) :
    splitRingHom σ (a ⊗ₜ b) = (a * b, σ a * b) := rfl

/-- For `[K : ℚ] = 2` and `σ ≠ 1`, `K ⊗_ℚ K → K × K` is bijective. -/
theorem bijective_splitRingHom [FiniteDimensional ℚ K] (hF : Module.finrank ℚ K = 2)
    (σ : K →ₐ[ℚ] K) {α : K} (hα : σ α ≠ α) : Function.Bijective (splitRingHom σ) := by
  have hd : σ α - α ≠ 0 := sub_ne_zero.mpr hα
  let u : K ⊗[ℚ] K := (1 ⊗ₜ (σ α - α)⁻¹) * (α ⊗ₜ 1 - 1 ⊗ₜ α)
  have hu : splitRingHom σ u = (0, 1) := by
    simp only [u, map_mul, map_sub, splitRingHom_tmul, map_one, mul_one, one_mul]
    ext
    · simp
    · simp [inv_mul_cancel₀ hd]
  have hsurj : Function.Surjective (splitRingHom σ) := by
    rintro ⟨x, y⟩
    refine ⟨(1 ⊗ₜ x) * (1 - u) + (1 ⊗ₜ y) * u, ?_⟩
    simp only [map_add, map_mul, map_sub, map_one, hu, splitRingHom_tmul, map_one, one_mul]
    ext <;> simp
  refine ⟨?_, hsurj⟩
  have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (splitRingHom σ).toLinearMap) (by
      rw [Module.finrank_tensorProduct, Module.finrank_prod, hF])
  exact h.mpr hsurj

/-- `S' ⨿ S' ≅ S' ×_S S'` for `S' = Spec K ⟶ Spec ℚ = S`. -/
theorem isIso_splitMap [FiniteDimensional ℚ K] (hF : Module.finrank ℚ K = 2)
    (σ : K →ₐ[ℚ] K) {α : K} (hα : σ α ≠ α) :
    IsIso (splitMap (Spec.algebraMap ℚ K) (specGal_comp σ)) := by
  let e : K ⊗[ℚ] K ≃+* K × K :=
    RingEquiv.ofBijective (splitRingHom σ) (bijective_splitRingHom hF σ hα)
  have : IsIso (CommRingCat.ofHom (splitRingHom σ : K ⊗[ℚ] K →+* K × K)) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  have heq : splitMap (Spec.algebraMap ℚ K) (specGal_comp σ) =
      coprodSpec K K ≫ Spec.map (CommRingCat.ofHom (splitRingHom σ : K ⊗[ℚ] K →+* K × K)) ≫
        (pullbackSpecIso ℚ K K).inv := by
    refine coprod.hom_ext ?_ ?_ <;> refine pullback.hom_ext ?_ ?_ <;>
      simp only [splitMap, coprod.inl_desc_assoc, coprod.inr_desc_assoc, pullback.lift_fst,
        pullback.lift_snd, coprodSpec_inl_assoc, coprodSpec_inr_assoc, Category.assoc,
        pullbackSpecIso_inv_fst, pullbackSpecIso_inv_snd, ← Spec.map_comp, specGal] <;>
      first
      | (rw [← Spec.map_id]; congr 1; ext x; simp [splitRingHom_tmul])
      | (congr 1; ext x; simp [splitRingHom_tmul])
  rw [heq]
  infer_instance

/-- The standard base change `X ×_ℚ Spec K`. -/
abbrev BaseChange.std {X : Scheme.{0}} (f : X ⟶ Spec (.of ℚ)) : BaseChange K f :=
  ⟨pullback f (Spec.algebraMap ℚ K), pullback.snd _ _, pullback.fst _ _,
    IsPullback.of_hasPullback _ _⟩

@[reassoc (attr := simp)]
theorem BaseChange.std_semilinear_fst {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ)} (g : X ⟶ X)
    (hg : g ≫ f = f) (σ : K →ₐ[ℚ] K) :
    (BaseChange.std (K := K) f).semilinear g hg σ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g :=
  BaseChange.semilinear_q _ _ _ _

@[reassoc (attr := simp)]
theorem BaseChange.std_semilinear_snd {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ)} (g : X ⟶ X)
    (hg : g ≫ f = f) (σ : K →ₐ[ℚ] K) :
    (BaseChange.std (K := K) f).semilinear g hg σ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ specGal σ :=
  BaseChange.semilinear_π _ _ _ _

theorem BaseChange.semilinear_semilinear {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ)}
    (B : BaseChange K f) (g : X ⟶ X) (hg : g ≫ f = f) (σ : K →ₐ[ℚ] K) (hgg : g ≫ g = 𝟙 X)
    (hσσ : specGal σ ≫ specGal σ = 𝟙 _) :
    B.semilinear g hg σ ≫ B.semilinear g hg σ = 𝟙 _ :=
  B.isPullback.hom_ext (by simp [hgg]) (by simp [hσσ])

/-- **The twist of an open of a projective scheme with an involution.** Let `Γ` be projective
over `ℚ` with an involution `s` over `ℚ`, and `X ⊆ Γ` an open stable under `s`, on which `s`
restricts to `τ`. Then the twist of `X` by `τ` along a quadratic `K/ℚ` exists, and it is an open
of the twist of `Γ`, which is projective; so the twist of `X` is quasi-projective. -/
theorem exists_twistDatum_of_isOpenImmersion [FiniteDimensional ℚ K]
    (hF : Module.finrank ℚ K = 2) (σ : K →ₐ[ℚ] K) (hσσ : σ.comp σ = AlgHom.id ℚ K) {α : K}
    (hα : σ α ≠ α) {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ)} {τ : X ⟶ X} (hτ : τ ≫ f = f)
    (hττ : τ ≫ τ = 𝟙 X) {Γ : Scheme.{0}} (fΓ : Γ ⟶ Spec (.of ℚ))
    [hΓ : @Scheme.IsProjectiveOver ℚ _ Γ (OverClass.ofHom fΓ)] (s : Γ ⟶ Γ) (hs : s ≫ fΓ = fΓ)
    (hss : s ≫ s = 𝟙 Γ) (i : X ⟶ Γ) [IsOpenImmersion i] (hi : i ≫ fΓ = f)
    (hiτ : τ ≫ i = i ≫ s) :
    ∃ D : TwistDatum K f τ hτ σ, IsQuasiProjectiveOver D.f' := by
  have hκ := isIso_splitMap hF σ hα
  have hσσ' := specGal_comp_specGal σ hσσ
  obtain ⟨⟨hsurj, hflat⟩, -⟩ := spec_algebraMap_fpqc (F := K)
  have : Surjective 𝒑 := hsurj
  have : Flat 𝒑 := hflat
  let BΓ : BaseChange K fΓ := BaseChange.std fΓ
  let BX : BaseChange K f := BaseChange.std f
  let gΓ := BΓ.semilinear s hs σ
  let gX := BX.semilinear τ hτ σ
  have hgΓ : gΓ ≫ (Over.mk BΓ.π).hom = (Over.mk BΓ.π).hom ≫ specGal σ := BΓ.semilinear_π _ _ _
  have hgX : gX ≫ (Over.mk BX.π).hom = (Over.mk BX.π).hom ≫ specGal σ := BX.semilinear_π _ _ _
  have hggΓ : gΓ ≫ gΓ = 𝟙 _ := BΓ.semilinear_semilinear s hs σ hss hσσ'
  have hggX : gX ≫ gX = 𝟙 _ := BX.semilinear_semilinear τ hτ σ hττ hσσ'
  -- The twist of `Γ`.
  let : Γ.Over (Spec (.of ℚ)) := OverClass.ofHom fΓ
  let : (pullback fΓ 𝒑).Over (Spec (.of K)) := OverClass.ofHom (pullback.snd fΓ 𝒑)
  have hΓF : (pullback fΓ 𝒑).IsProjectiveOver K :=
    Scheme.IsProjectiveOver.of_isPullback (R := ℚ) (S := K) (π := pullback.fst fΓ 𝒑)
      (IsPullback.of_hasPullback fΓ 𝒑)
  have : IsProper (pullback.snd fΓ 𝒑) :=
    inferInstanceAs (IsProper (pullback fΓ 𝒑 ↘ Spec (.of K)))
  have : IsLocallyNoetherian (pullback fΓ 𝒑) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd fΓ 𝒑)
  have : CompactSpace (pullback fΓ 𝒑 : Scheme.{0}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd fΓ 𝒑)
  have : IsNoetherian (pullback fΓ 𝒑) := ⟨⟩
  have : TopologicalSpace.NoetherianSpace (Over.mk BΓ.π).left :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (pullback fΓ 𝒑 : Scheme.{0}))
  have hV : ∀ x : (Over.mk BΓ.π).left, ∃ V : (Over.mk BΓ.π).left.Opens,
      IsAffineOpen V ∧ x ∈ V ∧ gΓ x ∈ V := fun x => by
    obtain ⟨V, hV, hsV, -⟩ := Scheme.exists_isAffineOpen_superset_of_isProjectiveOver K
      (X := pullback fΓ 𝒑) (s := {x, gΓ x}) (W := ⊤)
      ((Set.finite_singleton _).insert _) (fun _ _ => trivial)
    exact ⟨V, hV, hsV (Set.mem_insert _ _), hsV (Set.mem_insert_of_mem _ rfl)⟩
  obtain ⟨Y, g, hg⟩ :=
    exists_baseChange_hom_isIso_ofInvolution (W := Over.mk BΓ.π) hκ gΓ hgΓ hggΓ hσσ' hV
  let : Y.left.Over (Spec (.of ℚ)) := OverClass.ofHom Y.hom
  let : (pullback Y.hom 𝒑).Over (Spec (.of K)) := OverClass.ofHom (pullback.snd Y.hom 𝒑)
  let gl : pullback Y.hom 𝒑 ⟶ pullback fΓ 𝒑 := g.hom.left
  have : IsIso gl := Functor.map_isIso (Over.forget _) g.hom
  have : gl.IsOver (Spec (.of K)) := ⟨Over.w g.hom⟩
  have : (pullback Y.hom 𝒑).IsProjectiveOver K :=
    Scheme.IsProjectiveOver.of_isClosedImmersion (Y := pullback fΓ 𝒑) K gl
  have hYproj : Y.left.IsProjectiveOver ℚ :=
    Scheme.isProjectiveOver_of_isPullback_of_finite (k := ℚ) (K := K)
      (π := pullback.fst Y.hom 𝒑) (IsPullback.of_hasPullback Y.hom 𝒑)
  -- `X_F` is an open of `Γ_F` compatible with the descent data.
  let iF : (Over.mk BX.π) ⟶ (Over.mk BΓ.π) :=
    Over.homMk (pullback.map f 𝒑 fΓ 𝒑 i (𝟙 _) (𝟙 _) (by simp [hi]) (by simp))
      (by simp [BX, BΓ, pullback.map])
  have hiF : gX ≫ iF.left = iF.left ≫ gΓ := by
    refine pullback.hom_ext ?_ ?_
    · simp [gX, gΓ, iF, BX, BΓ, pullback.map, hiτ]
    · simp [gX, gΓ, iF, BX, BΓ, pullback.map]
  have : IsIso g.hom := hg
  let f₀ := g.inv.comp (homOfComm hκ hσσ' hgX hgΓ hggX hggΓ iF hiF)
  have : IsOpenImmersion f₀.hom.left := by
    rw [TauCeti.DescentDatum.Hom.comp_hom, Over.comp_left, TauCeti.DescentDatum.Hom.inv_hom]
    change IsOpenImmersion (pullback.map f 𝒑 fΓ 𝒑 i (𝟙 _) (𝟙 _)
      (by simp [hi]) (by simp) ≫ (inv g.hom).left)
    infer_instance
  obtain ⟨U₀, h, hh, -⟩ := f₀.exists_baseChange_hom_isIso_of_isOpenImmersion
  have : IsIso h.hom := hh
  have : IsIso h.hom.left := Functor.map_isIso (Over.forget _) h.hom
  let f' : U₀.toScheme ⟶ Spec (.of ℚ) := U₀.ι ≫ Y.hom
  have htw := RealLocus.TwistDescent.Hom.twistMap_comm (hσp := specGal_comp σ) h
  rw [twistMap_ofInvolution] at htw
  refine ⟨⟨U₀.toScheme, f', BaseChange.std f', BX, asIso h.hom.left, Over.w h.hom, ?_⟩,
    ⟨Y.left, Y.hom, U₀.ι, inferInstance, rfl, hYproj⟩⟩
  rw [asIso_hom, ← htw]
  congr 1
  have h₁ := TauCeti.DescentDatum.baseChange_act_fst 𝒑 (Over.mk f')
  have h₂ := TauCeti.DescentDatum.baseChange_act_snd 𝒑 (Over.mk f')
  simp only [Over.mk_hom] at h₁ h₂
  refine pullback.hom_ext ?_ ?_
  · simp only [twistMap, Category.assoc]
    erw [h₁]
    simp [f']
  · simp only [twistMap, Category.assoc]
    erw [h₂]
    simp [f']

/-- **Existence of the twist (gaps G1 and G2).** For `X` quasi-projective over `ℚ`, an involution
`τ` of `X` over `ℚ` and a quadratic `K/ℚ` with nontrivial automorphism `σ`, there is a twist
datum whose twisted scheme is quasi-projective. The scheme-theoretic closure `Γ` of the graph
`X ⟶ Y × Y`, `x ↦ (x, τ x)` (`Y` a projective closure of `X`) is projective, carries the
involution induced by the swap, and contains `X` as a stable open; apply
`exists_twistDatum_of_isOpenImmersion`. -/
theorem exists_twistDatum [FiniteDimensional ℚ K] (hK : Module.finrank ℚ K = 2)
    (σ : K →ₐ[ℚ] K) (hσσ : σ.comp σ = AlgHom.id ℚ K) {α : K} (hα : σ α ≠ α)
    {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ)} {τ : X ⟶ X} (hτ : τ ≫ f = f) (hττ : τ ≫ τ = 𝟙 X)
    (hqp : IsQuasiProjectiveOver f) :
    ∃ D : TwistDatum K f τ hτ σ, IsQuasiProjectiveOver D.f' := by
  obtain ⟨Y, fY, j, hj, hjf, hY⟩ := hqp
  let : Y.Over (Spec (.of ℚ)) := OverClass.ofHom fY
  have : IsProper fY := inferInstanceAs (IsProper (Y ↘ Spec (.of ℚ)))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian fY
  let : (pullback fY fY).Over (Spec (.of ℚ)) := OverClass.ofHom (pullback.fst fY fY ≫ fY)
  have hfst : (pullback.fst fY fY).IsOver (Spec (.of ℚ)) := ⟨rfl⟩
  have hZ : (pullback fY fY).IsProjectiveOver ℚ :=
    @Scheme.IsProjectiveOver.pullback ℚ _ Y Y _ _ hY hY
      (OverClass.ofHom (pullback.fst fY fY ≫ fY)) hfst
  -- The graph of `τ`, as an immersion `X ⟶ Y × Y`.
  let e : X ⟶ pullback fY fY :=
    pullback.lift j (τ ≫ j) (by rw [hjf, Category.assoc, hjf, hτ])
  have : IsImmersion (e ≫ pullback.fst fY fY) := by
    rw [pullback.lift_fst]
    infer_instance
  have : IsImmersion e := IsImmersion.of_comp e (pullback.fst fY fY)
  have : QuasiCompact (e ≫ pullback.fst fY fY) := by
    rw [pullback.lift_fst]
    infer_instance
  have : QuasiCompact e := QuasiCompact.of_comp e (pullback.fst fY fY)
  -- The swap of `Y × Y` preserves the graph.
  let sZ : pullback fY fY ⟶ pullback fY fY :=
    pullback.lift (pullback.snd fY fY) (pullback.fst fY fY) pullback.condition.symm
  have hes : e ≫ sZ = τ ≫ e :=
    pullback.hom_ext (by simp [e, sZ]) (by simp [e, sZ, reassoc_of% hττ])
  have hsZ : sZ ≫ sZ = 𝟙 _ := pullback.hom_ext (by simp [sZ]) (by simp [sZ])
  have : IsIso τ := ⟨τ, hττ, hττ⟩
  have hker : e.ker ≤ (e.imageι ≫ sZ).ker := by
    rw [← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.map_ker, hes, Scheme.Hom.ker_comp_of_isIso]
  -- The closure `Γ` of the graph and its involution.
  let sΓ : e.image ⟶ e.image :=
    (e.imageι ≫ sZ).toImage ≫ Scheme.IdealSheafData.inclusion hker
  have hsΓ : sΓ ≫ e.imageι = e.imageι ≫ sZ := by
    simp [sΓ, Scheme.IdealSheafData.inclusion_subschemeι]
  let fΓ : e.image ⟶ Spec (.of ℚ) := e.imageι ≫ pullback.fst fY fY ≫ fY
  let : e.image.Over (Spec (.of ℚ)) := OverClass.ofHom fΓ
  have : e.imageι.IsOver (Spec (.of ℚ)) := ⟨rfl⟩
  have hΓ : e.image.IsProjectiveOver ℚ :=
    Scheme.IsProjectiveOver.of_isClosedImmersion ℚ e.imageι
  refine exists_twistDatum_of_isOpenImmersion hK σ hσσ hα hτ hττ fΓ (hΓ := hΓ) sΓ ?_ ?_
    e.toImage ?_ ?_
  · simp [fΓ, reassoc_of% hsΓ, sZ, pullback.condition]
  · rw [← cancel_mono e.imageι, Category.assoc, hsΓ, reassoc_of% hsΓ, hsZ]
    simp
  · simp [fΓ, e, hjf]
  · rw [← cancel_mono e.imageι, Category.assoc, Category.assoc, hsΓ, Scheme.Hom.toImage_imageι,
      Scheme.Hom.toImage_imageι_assoc, hes]

end Existence

/-! ### The Gaussian field `ℚ(i)` -/

section GaussianField

open Polynomial

/-- `ℚ(i) = ℚ[x]/(x² + 1)`, an imaginary quadratic field. -/
abbrev QI : Type := AdjoinRoot (Polynomial.X ^ 2 + 1 : ℚ[X])

/-- The `ℚ`-algebra structure of `ℚ(i)` as a quotient of `ℚ[x]` (not the generic one of a field
of characteristic zero, which is not reducibly equal to it). -/
local instance (priority := high) instAlgebraQI : Algebra ℚ QI := AdjoinRoot.instAlgebra _

theorem natDegree_X_sq_add_one : (Polynomial.X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
  compute_degree!

instance fact_irreducible_X_sq_add_one : Fact (Irreducible (Polynomial.X ^ 2 + 1 : ℚ[X])) :=
  ⟨irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_X_sq_add_one]; decide)
    fun x hx => by
      simp [IsRoot] at hx
      nlinarith [sq_nonneg x]⟩

theorem X_sq_add_one_ne_zero : (Polynomial.X ^ 2 + 1 : ℚ[X]) ≠ 0 := fun h => by
  simpa [h] using natDegree_X_sq_add_one

instance : FiniteDimensional ℚ QI := (AdjoinRoot.powerBasis X_sq_add_one_ne_zero).finite

theorem finrank_QI : Module.finrank ℚ QI = 2 := by
  rw [(AdjoinRoot.powerBasis X_sq_add_one_ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_X_sq_add_one]

theorem root_sq_add_one : AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X]) ^ 2 + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : ℚ[X])
  rwa [eval₂_add, eval₂_X_pow, eval₂_one] at h

/-- Complex conjugation of `ℚ(i)`: `i ↦ -i`. -/
def conjQI : QI →ₐ[ℚ] QI :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ QI) (-AdjoinRoot.root _) (by
    simp only [eval₂_add, eval₂_X_pow, eval₂_one, neg_sq, root_sq_add_one])

/-- The embedding `ℚ(i) → ℂ`, `i ↦ I`. -/
def embQI : QI →ₐ[ℚ] ℂ :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℂ) Complex.I (by
    simp only [eval₂_add, eval₂_X_pow, eval₂_one, Complex.I_sq]
    ring)

@[simp]
theorem conjQI_root : conjQI (AdjoinRoot.root _) = -AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X]) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp]
theorem embQI_root : embQI (AdjoinRoot.root _) = Complex.I :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem conjQI_comp_conjQI : conjQI.comp conjQI = AlgHom.id ℚ QI :=
  AdjoinRoot.algHom_ext (by simp)

theorem conjQI_root_ne :
    conjQI (AdjoinRoot.root _) ≠ AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X]) := by
  rw [conjQI_root]
  intro h
  have h0 : AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X]) = 0 := by
    have h2 : (2 : QI) * AdjoinRoot.root (Polynomial.X ^ 2 + 1 : ℚ[X]) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have := root_sq_add_one
  rw [h0] at this
  simp at this

end GaussianField

/-! ### The twisting theorem -/

/-- **The twisting theorem.** For `X` smooth and quasi-projective over `ℚ` and an involution `τ`
of `X` over `ℚ`, there is a smooth quasi-projective `X'` over `ℚ` with `X'(ℂ) ≃ₜ X(ℂ)` under which
complex conjugation of `X'(ℂ)` is `τ(ℂ) ∘ conj`: the twist of `X` by `τ` along `ℚ(i)/ℚ`. -/
theorem twistTarget {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ)} [Smooth f] {τ : X ⟶ X}
    (hτ : τ ≫ f = f) (hττ : τ ≫ τ = 𝟙 X) (hqp : IsQuasiProjectiveOver f) :
    TwistTarget f τ hτ := by
  let : Algebra QI ℂ := embQI.toRingHom.toAlgebra
  have : IsScalarTower ℚ QI ℂ := IsScalarTower.of_algebraMap_eq fun r => (embQI.commutes r).symm
  obtain ⟨D, hD⟩ := exists_twistDatum finrank_QI conjQI conjQI_comp_conjQI conjQI_root_ne hτ hττ hqp
  refine twistTarget_of_twistDatum D ?_ hD
  refine AdjoinRoot.algHom_ext ?_
  change conjQ (embQI (conjQI _)) = embQI _
  simp

end RealLocus.Twist
