import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LevelArithmetic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Arithmetic subgroups of affine groups over number fields

Project-free definitions for black box B1 (Borel–Serre 1964, Prop. 3.8(ii),
`BlackBox/BorelSerreH1.lean`). This `Defs` file imports only Mathlib and Tau Ceti, as the box
contract requires. (Moved here from `ArithmeticGroup.lean` on 2026-12-21, declaration names
unchanged; `ArithmeticGroup.lean` re-exports it.)

Let `K` be a number field and `G = Spec H` an affine group over `K`. A subgroup `Γ ≤ G(K)` is
**arithmetic** (`TauCeti.AdelicPoints.IsArithmetic`) if it is commensurable with
`G(K) ∩ U = TauCeti.AdelicPoints.levelArithmetic 1 U` for some compact open subgroup `U` of the
finite adelic points `G(𝔸_{K,f})` (Tau Ceti `FiniteAdelicPoints (𝓞 K) K H`, point topology).

## Relation to the source definitions

Borel–Serre, *Théorèmes de finitude en cohomologie galoisienne*, Comment. Math. Helv. 39 (1964),
§3.1 (p. 134), and Platonov–Rapinchuk, *Algebraic groups and number theory* (1994), §4.1
(p. 171), call `Γ ≤ G(ℚ)` arithmetic ("de type arithmétique dans `G_ℚ`") if it is commensurable
with `G_ℤ(r) = r⁻¹(GL_n(ℤ))` for a `ℚ`-embedding `r : G ↪ GL_n`; Borel–Serre note that the
condition does not depend on `r`. For a `ℚ`-embedding `r`, the subgroup
`U_r = {x ∈ G(𝔸_f) : r(x) ∈ GL_n(ℤ̂)}` is compact open and `G(ℚ) ∩ U_r = G_ℤ(r)`; any two compact
open `U, U'` give commensurable groups (Tau Ceti `commensurable_levelArithmetic`). Hence the two
definitions agree for linear algebraic groups over `ℚ`. This comparison is not formalized here (no
library has matrix realisations of `Spec H`); it is recorded as a form divergence of box B1 in
`BLACKBOXES.md`.

The action of a finite group `g` on `G` by `K`-automorphisms (Borel–Serre §3.4 (c)) is Tau
Ceti's vocabulary: a monoid homomorphism `ρ : g →* Aut H` into the automorphisms of `H` in
`CommHopfAlgCat K`, acting on points by `TauCeti.CommHopfAlgCat.pointsAction ρ K`.

## Main declarations

* `TauCeti.AdelicPoints.IsArithmetic`: arithmetic subgroups of `G(K)`.
* `TauCeti.AdelicPoints.IsArithmetic.of_commensurable`: invariance under commensurability.
* `TauCeti.AdelicPoints.isArithmetic_levelArithmetic`: `G(K) ∩ x U x⁻¹` is arithmetic for every
  compact open `U` and every `x`.
* `TauCeti.AdelicPoints.IsArithmetic.inf_of_finiteIndex`: intersecting with a finite-index
  subgroup of `G(K)` keeps arithmeticity.
* `TauCeti.CommHopfAlgCat.subgroupPointsAction`: the action of `g` on a `g`-stable subgroup of
  `G(K)`, as a `MulDistribMulAction`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel; they
have not been reviewed by a human.
-/

open NumberField IsDedekindDomain

namespace TauCeti.AdelicPoints

variable {K : Type*} [Field K] [NumberField K] {H : Type*} [CommRing H] [HopfAlgebra K H]

/-- A subgroup `Γ` of `G(K)`, `G = Spec H` an affine group over the number field `K`, is
**arithmetic** if it is commensurable with `G(K) ∩ U` for a compact open subgroup `U` of
`G(𝔸_{K,f})`. Over `ℚ` this is Borel–Serre's "de type arithmétique" (1964, §3.1) and
Platonov–Rapinchuk's arithmetic subgroup (§4.1), see the module docstring. -/
def IsArithmetic (Γ : Subgroup (WithConv (H →ₐ[K] K))) : Prop :=
  ∃ U : Subgroup (FiniteAdelicPoints (𝓞 K) K H),
    IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)) ∧
      IsOpen (U : Set (FiniteAdelicPoints (𝓞 K) K H)) ∧ Γ.Commensurable (levelArithmetic 1 U)

/-- Arithmeticity only depends on the commensurability class. -/
theorem IsArithmetic.of_commensurable {Γ Γ' : Subgroup (WithConv (H →ₐ[K] K))}
    (hΓ : IsArithmetic Γ) (h : Γ.Commensurable Γ') : IsArithmetic Γ' := by
  obtain ⟨U, hUc, hUo, hU⟩ := hΓ
  exact ⟨U, hUc, hUo, h.symm.trans hU⟩

/-- `Γ_{x,U} = G(K) ∩ x U x⁻¹` is arithmetic for a compact open level `U`. -/
theorem isArithmetic_levelArithmetic (x : FiniteAdelicPoints (𝓞 K) K H)
    {U : Subgroup (FiniteAdelicPoints (𝓞 K) K H)}
    (hUc : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hUo : IsOpen (U : Set (FiniteAdelicPoints (𝓞 K) K H))) :
    IsArithmetic (levelArithmetic x U) :=
  ⟨U, hUc, hUo, commensurable_levelArithmetic x 1 hUc hUo hUc hUo⟩

/-- `P ⊓ Γ` is commensurable with `Γ` when `P` has finite index. -/
theorem _root_.Subgroup.commensurable_inf_of_finiteIndex {G : Type*} [Group G]
    (P Γ : Subgroup G) [P.FiniteIndex] : Γ.Commensurable (P ⊓ Γ) := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · rw [Subgroup.relIndex_eq_one.mpr inf_le_right]
    exact one_ne_zero
  · rw [Subgroup.inf_relIndex_right]
    exact fun h ↦ Subgroup.FiniteIndex.index_ne_zero (H := P)
      (Subgroup.index_eq_zero_of_relIndex_eq_zero h)

/-- Intersecting an arithmetic subgroup with a subgroup of finite index of `G(K)` gives an
arithmetic subgroup. -/
theorem IsArithmetic.inf_of_finiteIndex {Γ : Subgroup (WithConv (H →ₐ[K] K))}
    (hΓ : IsArithmetic Γ) (P : Subgroup (WithConv (H →ₐ[K] K))) [P.FiniteIndex] :
    IsArithmetic (P ⊓ Γ) :=
  hΓ.of_commensurable (Subgroup.commensurable_inf_of_finiteIndex P Γ)

end TauCeti.AdelicPoints

namespace TauCeti.CommHopfAlgCat

open CategoryTheory

universe u w

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} {Θ : Type w} [Monoid Θ]

/-- The action of `Θ` on a subgroup `Γ ≤ G(R)` stable under the action `pointsAction ρ R` of `Θ`
by Hopf automorphisms, as a `MulDistribMulAction` (Borel–Serre's `g`-group structure, §1.2 and
§3.4 (ii)). -/
@[reducible]
noncomputable def subgroupPointsAction (ρ : Θ →* Aut H) (Γ : Subgroup (WithConv (H →ₐ[R] R)))
    (hΓ : ∀ (s : Θ), ∀ γ ∈ Γ, pointsAction ρ R s γ ∈ Γ) : MulDistribMulAction Θ Γ where
  smul s γ := ⟨pointsAction ρ R s γ, hΓ s γ γ.2⟩
  one_smul γ := Subtype.ext (by
    show pointsAction ρ R 1 (γ : WithConv (H →ₐ[R] R)) = γ
    simp)
  mul_smul s t γ := Subtype.ext (by
    show pointsAction ρ R (s * t) (γ : WithConv (H →ₐ[R] R)) =
      pointsAction ρ R s (pointsAction ρ R t γ)
    simp)
  smul_mul s γ δ := Subtype.ext (map_mul (pointsAction ρ R s) (γ : WithConv (H →ₐ[R] R)) δ)
  smul_one s := Subtype.ext (map_one (pointsAction ρ R s))

theorem coe_subgroupPointsAction_smul (ρ : Θ →* Aut H) (Γ : Subgroup (WithConv (H →ₐ[R] R)))
    (hΓ : ∀ (s : Θ), ∀ γ ∈ Γ, pointsAction ρ R s γ ∈ Γ) (s : Θ) (γ : Γ) :
    letI := subgroupPointsAction ρ Γ hΓ
    ((s • γ : Γ) : WithConv (H →ₐ[R] R)) = pointsAction ρ R s γ := rfl

end TauCeti.CommHopfAlgCat
