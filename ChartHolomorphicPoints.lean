import ChartHolomorphicFrames
import ShimuraDatum

/-!
# Points of `GSpin` with values in a subalgebra (gap (H), group layer)

For a real algebra `E`, `pointsOf : G_ℝ(E) ≃* GSpin(Q̃_a)(E)` reads a point of the Hopf algebra
`ℝ ⊗[ℚ] 𝒪(G)` as a unit of `E ⊗[ℚ] C(Q̃_a)` (its `pointUnit`).

* `exists_mapValue_eq`: a point whose unit and inverse unit have all coordinates in a subalgebra
  `T ⊆ E` comes from a `T`-valued point. In particular all its values lie in `T`.
* `family_mem`: for a family `c : P → G_ℝ(ℂ)` whose coordinates (of `c z` and `(c z)⁻¹`) lie in a
  subalgebra `S` of `P → ℂ` (e.g. functions analytic at `w`), every value `z ↦ c z f` lies in `S`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory TensorProduct TauCeti WithConv RealLocus.GSpinScheme RealLocus.Concrete

noncomputable section

namespace RealLocus.ChartHol

variable (D : Datum) (a : ℚ)

local notation "Cl" => CliffordAlgebra (formMtilde D a)

section PointsOf

variable {E : Type} [CommRing E] [Algebra ℝ E] [Algebra ℚ E] [IsScalarTower ℚ ℝ E]

/-- `G_ℝ(E) ≃* GSpin(Q̃_a)(E)`. -/
def pointsOf : WithConv (HR D a →ₐ[ℝ] E) ≃* pointsGroup (formMtilde D a) E :=
  (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := E)).symm.trans
    (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ E))

theorem coe_pointsOf (p : WithConv (HR D a →ₐ[ℝ] E)) :
    ((pointsOf D a p : pointsGroup (formMtilde D a) E) : (E ⊗[ℚ] Cl)ˣ) = pointUnit D a p :=
  rfl

theorem pointsOf_inv (p : WithConv (HR D a →ₐ[ℝ] E)) :
    pointsOf D a p⁻¹ = (pointsOf D a p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← map_mul, ← map_one (pointsOf D a)]
    congr 1
    exact inv_mul_cancel (G := WithConv (HR D a →ₐ[ℝ] E)) p)

variable {E' : Type} [CommRing E'] [Algebra ℝ E'] [Algebra ℚ E'] [IsScalarTower ℚ ℝ E']

theorem pointsOf_mapValue (φ : E →ₐ[ℝ] E') (p : WithConv (HR D a →ₐ[ℝ] E)) :
    pointsOf D a (AlgHom.mapValue φ p) =
      pointsMap (formMtilde D a) (φ.restrictScalars ℚ) (pointsOf D a p) := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_pointsMap]
  exact coe_pointUnit_mapValue D a φ p

omit [Algebra ℝ E] [IsScalarTower ℚ ℝ E] in
theorem tmap_injective {B : Type} [CommRing B] [Algebra ℚ B] (φ : E →ₐ[ℚ] B)
    (hφ : Function.Injective φ) : Function.Injective (tmap (formMtilde D a) φ) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  refine (eq_zero_iff_coords z).mpr fun i => hφ ?_
  rw [← coords_tmap, hz, map_zero, map_zero, Pi.zero_apply]

/-- **Points with coordinates in a subalgebra.** -/
theorem exists_mapValue_eq (T : Subalgebra ℝ E) (p : WithConv (HR D a →ₐ[ℝ] E))
    (h₁ : ∀ i, coords (formMtilde D a) E (pointUnit D a p : E ⊗[ℚ] Cl) i ∈ T)
    (h₂ : ∀ i, coords (formMtilde D a) E (pointUnit D a p⁻¹ : E ⊗[ℚ] Cl) i ∈ T) :
    ∃ A : WithConv (HR D a →ₐ[ℝ] T), AlgHom.mapValue T.val A = p := by
  letI : Algebra ℚ T := ratAlgebra T
  haveI : IsScalarTower ℚ ℝ T := ratAlgebra_isScalarTower T
  let φ : T →ₐ[ℚ] E := T.val.restrictScalars ℚ
  have hφ : Function.Injective φ := Subtype.val_injective
  let g := pointsOf D a p
  have hmem : ∀ v, coordsOfPoint g v ∈ T := by
    rintro ⟨s, i⟩
    cases s
    · exact h₁ i
    · have := h₂ i
      rw [← coe_pointsOf, pointsOf_inv] at this
      exact this
  let c : Var (formMtilde D a) → T := fun v => ⟨coordsOfPoint g v, hmem v⟩
  have hφc : φ ∘ c = coordsOfPoint g := rfl
  have hc : ∀ r, relations (formMtilde D a) T (eltOf _ c false) (eltOf _ c true) r = 0 := by
    intro r
    apply tmap_injective D a φ hφ
    rw [tmap_relations, eltOf, eltOf, tmap_coords_symm, tmap_coords_symm, map_zero]
    exact relations_coordsOfPoint g r
  let g' := pointOfCoords (formMtilde D a) c hc
  have hg' : pointsMap (formMtilde D a) φ g' = g := by
    apply Subtype.ext
    apply Units.ext
    rw [coe_pointsMap, coe_pointOfCoords, eltOf, tmap_coords_symm]
    exact eltOf_coordsOfPoint_false g
  refine ⟨(pointsOf D a).symm g', (pointsOf D a).injective ?_⟩
  rw [pointsOf_mapValue, MulEquiv.apply_symm_apply]
  exact hg'

end PointsOf

section Family

variable {P : Type}

/-- **Families of complex points.** If the coordinates of `c z` and `(c z)⁻¹` lie in a
subalgebra `S` of `P → ℂ`, so does every value `z ↦ c z f`. -/
theorem family_mem (S : Subalgebra ℝ (P → ℂ)) (c : P → WithConv (HR D a →ₐ[ℝ] ℂ))
    (h₁ : ∀ i, (fun z => coords (formMtilde D a) ℂ (pointUnit D a (c z) : ℂ ⊗[ℚ] Cl) i) ∈ S)
    (h₂ : ∀ i, (fun z => coords (formMtilde D a) ℂ (pointUnit D a (c z)⁻¹ : ℂ ⊗[ℚ] Cl) i) ∈ S)
    (f : HR D a) : (fun z => (c z).ofConv f) ∈ S := by
  let ev : P → ((P → ℂ) →ₐ[ℝ] ℂ) := fun z => Pi.evalAlgHom ℝ (fun _ => ℂ) z
  let c' : Var (formMtilde D a) → (P → ℂ) := fun v z => coordsOfPoint (pointsOf D a (c z)) v
  have hev : ∀ z s, tmap (formMtilde D a) ((ev z).restrictScalars ℚ) (eltOf _ c' s) =
      eltOf _ (coordsOfPoint (pointsOf D a (c z))) s := by
    intro z s
    rw [eltOf, tmap_coords_symm]
    rfl
  have hzero : ∀ X : (P → ℂ) ⊗[ℚ] Cl,
      (∀ z, tmap (formMtilde D a) ((ev z).restrictScalars ℚ) X = 0) → X = 0 := by
    intro X hX
    refine (eq_zero_iff_coords X).mpr fun i => funext fun z => ?_
    have h := congrArg (fun Y => coords (formMtilde D a) ℂ Y i) (hX z)
    simp only [coords_tmap, map_zero, Pi.zero_apply] at h
    exact h
  have hc : ∀ r, relations (formMtilde D a) (P → ℂ) (eltOf _ c' false) (eltOf _ c' true) r = 0 :=
    fun r => hzero _ fun z => by
      rw [tmap_relations, hev, hev]
      exact relations_coordsOfPoint _ r
  let C := (pointsOf D a).symm (pointOfCoords (formMtilde D a) c' hc)
  have hC : ∀ z, AlgHom.mapValue (ev z) C = c z := by
    intro z
    apply (pointsOf D a).injective
    rw [pointsOf_mapValue, MulEquiv.apply_symm_apply]
    apply Subtype.ext
    apply Units.ext
    rw [coe_pointsMap, coe_pointOfCoords, hev]
    exact eltOf_coordsOfPoint_false _
  obtain ⟨A, hA⟩ := exists_mapValue_eq D a S C
    (fun i => by
      rw [← coe_pointsOf, MulEquiv.apply_symm_apply, coe_pointOfCoords, eltOf,
        LinearEquiv.apply_symm_apply]
      exact h₁ i)
    (fun i => by
      rw [← coe_pointsOf, pointsOf_inv, MulEquiv.apply_symm_apply]
      change coords (formMtilde D a) (P → ℂ) (eltOf _ c' true) i ∈ S
      rw [eltOf, LinearEquiv.apply_symm_apply]
      have h := h₂ i
      simp only [← coe_pointsOf, pointsOf_inv] at h
      exact h)
  have : (fun z => (c z).ofConv f) = ((A.ofConv f : S) : P → ℂ) := by
    funext z
    rw [← hC z, ← hA]
    rfl
  rw [this]
  exact (A.ofConv f).2

end Family

end RealLocus.ChartHol
