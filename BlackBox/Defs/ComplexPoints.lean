import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily

/-!
# Quasi-projective schemes, complex points and complex conjugation

Project-free definitions for the canonical-model boxes B3′ and B4′ (`BLACKBOXES.md`, "Part (1)
boxes for approval"). This `Defs` file imports only Mathlib and Tau Ceti, as the box contract
requires. (Moved here from `StatementOne.lean` on 2026-12-21, declaration names unchanged;
`StatementOne.lean` imports it and keeps the statement of Theorem 1.1(1).)

* *Quasi-projective* (`IsQuasiProjectiveOver`): `f : X ⟶ Spec k` factors as an open immersion
  `X ⟶ Y` followed by the structure morphism of a scheme `Y` projective over `k` in the sense of
  Tau Ceti's `Scheme.IsProjectiveOver` (a closed subscheme of `Proj (Sym_k M)`, `M` finite).
  This is Hartshorne's definition (II.4, II.5); no library defines quasi-projectivity.
* `X(ℂ)` (`ComplexPoints f`) for `f : X ⟶ Spec ℚ` is Tau Ceti's `SchemePointTopology.Points`:
  the morphisms `Spec ℂ ⟶ X` over `Spec ℚ`, with Tau Ceti's chart topology (the classical
  topology of `X(ℂ)`).
* Complex conjugation on `X(ℂ)` (`conjPoints f`) is composition with `Spec(c)`, `c` complex
  conjugation as a `ℚ`-algebra map (`conjQ`), i.e. Tau Ceti's `mapAlgHom conjQ`. It is a
  continuous involution (`conjPoints_conjPoints`, `continuous_conjPoints`, `conjHomeomorph`).

The namespace `RealLocus.StatementOne` is the project's; a Tau Ceti contribution would rename it.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory AlgebraicGeometry TauCeti.SchemePointTopology

open scoped TauCeti.SchemePointTopology TauCeti.PointTopology

noncomputable section

namespace RealLocus.StatementOne

universe u

/-! ### Quasi-projective schemes -/

section QuasiProjective

variable {k : Type u} [CommRing k] {X : Scheme.{u}}

/-- **Quasi-projective over `k`** (Hartshorne II.4–II.5): the structure morphism `f : X ⟶ Spec k`
factors as an open immersion `j : X ⟶ Y` followed by the structure morphism `fY` of a scheme
`Y` projective over `k` (Tau Ceti `Scheme.IsProjectiveOver`: a closed subscheme over `k` of
`Proj (Sym_k M)`, `M` a finite `k`-module). -/
def IsQuasiProjectiveOver (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (Y : Scheme.{u}) (fY : Y ⟶ Spec (.of k)) (j : X ⟶ Y), IsOpenImmersion j ∧ j ≫ fY = f ∧
    @Scheme.IsProjectiveOver k _ Y (OverClass.ofHom fY)

/-- A scheme projective over `k` is quasi-projective over `k`. -/
theorem isQuasiProjectiveOver_of_isProjectiveOver [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] : IsQuasiProjectiveOver (X ↘ Spec (.of k)) :=
  ⟨X, X ↘ Spec (.of k), 𝟙 X, inferInstance, Category.id_comp _, ‹_›⟩

end QuasiProjective

/-! ### Complex points and complex conjugation -/

section ComplexPoints

/-- Complex conjugation as a `ℚ`-algebra endomorphism of `ℂ`. -/
def conjQ : ℂ →ₐ[ℚ] ℂ :=
  { starRingEnd ℂ with
    commutes' := fun r => by
      change (starRingEnd ℂ) (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r
      rw [eq_ratCast (algebraMap ℚ ℂ) r]
      exact map_ratCast (starRingEnd ℂ) r }

@[simp]
theorem conjQ_apply (z : ℂ) : conjQ z = (starRingEnd ℂ) z := rfl

theorem conjQ_comp_conjQ : conjQ.comp conjQ = AlgHom.id ℚ ℂ :=
  AlgHom.ext fun z => by simp

theorem continuous_conjQ : Continuous conjQ := Complex.continuous_conj

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℚ))

/-- **`X(ℂ)`**: the morphisms `Spec ℂ ⟶ X` over `Spec ℚ`, with Tau Ceti's chart topology. -/
abbrev ComplexPoints : Type := Points (R := ℂ) f

/-- **Complex conjugation on `X(ℂ)`**: composition with `Spec(c) : Spec ℂ ⟶ Spec ℂ`. -/
def conjPoints : ComplexPoints f → ComplexPoints f := mapAlgHom conjQ

/-- Complex conjugation on `X(ℂ)` is an involution. -/
theorem conjPoints_conjPoints (z : ComplexPoints f) : conjPoints f (conjPoints f z) = z := by
  simp only [conjPoints, mapAlgHom_mapAlgHom, conjQ_comp_conjQ, mapAlgHom_id]

/-- Complex conjugation on `X(ℂ)` is continuous: on each affine chart it is `x ↦ c ∘ x`. -/
theorem continuous_conjPoints : Continuous (conjPoints f) := by
  refine (continuous_iff f _).2 fun A i hi _ => ?_
  have h : conjPoints f ∘ chartPoint f A i hi = chartPoint f A i hi ∘ fun x => conjQ.comp x :=
    funext fun x => mapAlgHom_chartPoint f A i hi conjQ x
  rw [h]
  exact (continuous_chartPoint f A i hi).comp
    (TauCeti.PointTopology.continuous_map_codomain conjQ continuous_conjQ)

/-- Complex conjugation on `X(ℂ)` as a self-homeomorphism. -/
def conjHomeomorph : ComplexPoints f ≃ₜ ComplexPoints f where
  toFun := conjPoints f
  invFun := conjPoints f
  left_inv := conjPoints_conjPoints f
  right_inv := conjPoints_conjPoints f
  continuous_toFun := continuous_conjPoints f
  continuous_invFun := continuous_conjPoints f

/-- Complex conjugation commutes with morphisms over `ℚ`. -/
theorem map_conjPoints {Y : Scheme.{0}} {fY : Y ⟶ Spec (.of ℚ)} (g : X ⟶ Y) (hg : g ≫ fY = f)
    (z : ComplexPoints f) : map g hg (conjPoints f z) = conjPoints fY (map g hg z) :=
  (map_mapAlgHom g hg conjQ z)

end ComplexPoints

end RealLocus.StatementOne
