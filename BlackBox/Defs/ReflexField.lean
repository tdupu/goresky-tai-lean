import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Geometry.Shimura.ShimuraData.Pure
import TauCeti.Geometry.Shimura.ShimuraData.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# The reflex field of a Shimura datum

Project-free definitions shared by the canonical-model boxes B3′ and B4′ (`BLACKBOXES.md`, "Part
(1) boxes for approval"). This `Defs` file imports only Mathlib and Tau Ceti, as the box contract
requires. (Moved here from `ReflexField.lean` on 2026-12-21, declaration names unchanged;
`ReflexField.lean` imports it and keeps the GSpin computation `E(G, X) = ℚ`.)

Let `G` be an affine group over `ℚ` (a commutative Hopf `ℚ`-algebra) and `X` a `G(ℝ)`-conjugacy
class of homomorphisms `h : 𝕊 → G_ℝ` (Tau Ceti's `ShimuraData.ConjugacyClass`).

* `hodgeCocharacter h : 𝔾_{m,ℂ} → G_ℂ` is `μ_h(z) = h_ℂ(z, 1)` (upstream
  `DeligneTorus.cocharacter`), transported along `ℂ ⊗_ℝ (ℝ ⊗_ℚ 𝒪(G)) ≅ ℂ ⊗_ℚ 𝒪(G)`
  (`baseChangeTowerIso`) so that it is a cocharacter of the *rational* group `G` over `ℂ`.
* `hodgeCocharacterClass X = c(X)`: its `G(ℂ)`-conjugacy class, independent of `h ∈ X`.
* `reflexField X = E(G, X) ⊆ ℂ`: the fixed field of `{σ ∈ Aut(ℂ/ℚ) : σ c(X) = c(X)}`
  (upstream `CocharacterClass.fieldOfDefinition`); `PureDatum.reflexField D = reflexField D.X`.
* `reflexField_eq_bot_of_forall_smul_eq`: if every `σ ∈ Aut(ℂ/ℚ)` fixes `c(X)`, then `E = ℚ`.

This is Deligne's definition (*Variétés de Shimura*, 1979, 2.2.1) as stated in Milne,
*Introduction to Shimura varieties* (2017), §12: "the reflex field `E(G,X)` is the field of
definition of `c(X)`". **Pinpoint unverified** (the numbering "Def. 12.2" was not re-read in the
PDF); upstream `CocharacterClass/Galois.lean` cites Milne §12 for the same construction.

`[E : ℚ] < ∞` is not proved for a general datum (upstream's finiteness results for
`fieldOfDefinition` need an integral extension; they do not apply to `ℂ/ℚ`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All statements and proofs are AI-generated and kernel-checked; not reviewed by a
human.
-/

open CategoryTheory

namespace TauCeti.Shimura

noncomputable section

variable {G : _root_.CommHopfAlgCat.{0} ℚ}

local notation "S₀" => _root_.CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Lℂ" => _root_.CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)

open scoped TensorProduct in
/-- The conjugation action on homomorphisms into a real scalar extension (as in Tau Ceti's
`ShimuraData/Pure.lean`: instance search needs the point type unfolded). -/
noncomputable local instance {A : _root_.CommHopfAlgCat.{0} ℚ} {B : _root_.CommHopfAlgCat ℝ} :
    MulAction (HopfAlgebra.points (R := ℝ) (H := ℝ ⊗[ℚ] A) (CommAlgCat.of ℝ ℝ))
      (CommHopfAlgCat.baseChange (K := ℝ) A ⟶ B) :=
  CommHopfAlgCat.instMulActionHom (H := CommHopfAlgCat.baseChange (K := ℝ) A) (L := B)

/-- **The Hodge cocharacter** `μ_h : 𝔾_{m,ℂ} → G_ℂ`, `μ_h(z) = h_ℂ(z, 1)`, of a homomorphism
`h : 𝕊 → G_ℝ`, as a cocharacter of the rational group `G` over `ℂ` (upstream
`DeligneTorus.cocharacter` composed with `ℂ ⊗_ℚ 𝒪(G) ≅ ℂ ⊗_ℝ (ℝ ⊗_ℚ 𝒪(G))`). -/
def hodgeCocharacter (h : CommHopfAlgCat.baseChange (K := ℝ) G ⟶ S₀) :
    CommHopfAlgCat.baseChange (K := ℂ) G ⟶ Lℂ :=
  (CommHopfAlgCat.baseChangeTowerIso (E := ℝ) ℚ ℂ G).inv ≫ DeligneTorus.cocharacter h

/-- On a rational coordinate function, `μ_h` is `DeligneTorus.cocharacter h` on `1 ⊗ (1 ⊗ f)`. -/
theorem hodgeCocharacter_hom_one_tmul (h : CommHopfAlgCat.baseChange (K := ℝ) G ⟶ S₀) (f : G) :
    (hodgeCocharacter h).hom ((1 : ℂ) ⊗ₜ[ℚ] f) =
      (DeligneTorus.cocharacter h).hom ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] f)) := by
  rw [hodgeCocharacter, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    CommHopfAlgCat.baseChangeTowerIso_inv_apply]

/-- **The conjugacy class `c(X)`** of the Hodge cocharacters of the members of `X`, a
`G(ℂ)`-conjugacy class of cocharacters of `G_ℂ`. -/
def hodgeCocharacterClass (X : ShimuraData.ConjugacyClass (CommHopfAlgCat.baseChange (K := ℝ) G)) :
    CocharacterClass (CommHopfAlgCat.baseChange (K := ℂ) G) :=
  CocharacterClass.map (CommHopfAlgCat.baseChangeTowerIso (E := ℝ) ℚ ℂ G).inv X.cocharacterClass

/-- `c(X)` is represented by `μ_h` for every `h ∈ X`. -/
theorem hodgeCocharacterClass_eq_of_mem_orbit
    {X : ShimuraData.ConjugacyClass (CommHopfAlgCat.baseChange (K := ℝ) G)}
    {h : CommHopfAlgCat.baseChange (K := ℝ) G ⟶ S₀}
    (hh : h ∈ X.orbit) :
    hodgeCocharacterClass X = CocharacterClass.ofHom (hodgeCocharacter h) := by
  rw [hodgeCocharacterClass, ShimuraData.ConjugacyClass.cocharacterClass_eq_of_mem_orbit hh,
    CocharacterClass.map_ofHom]
  rfl

/-- `c(X)` of the class of `h` is the class of `μ_h`. -/
@[simp]
theorem hodgeCocharacterClass_ofHom (h : CommHopfAlgCat.baseChange (K := ℝ) G ⟶ S₀) :
    hodgeCocharacterClass (ShimuraData.ConjugacyClass.ofHom h) =
      CocharacterClass.ofHom (hodgeCocharacter h) :=
  hodgeCocharacterClass_eq_of_mem_orbit (ShimuraData.ConjugacyClass.mem_orbit_iff.mpr rfl)

/-- **The reflex field** `E(G, X) ⊆ ℂ`: the field of definition of `c(X)`, i.e. the fixed field of
the stabiliser of `c(X)` in `Aut(ℂ/ℚ)` (Deligne 1979, 2.2.1; Milne, *Introduction to Shimura
varieties*, §12). -/
def reflexField (X : ShimuraData.ConjugacyClass (CommHopfAlgCat.baseChange (K := ℝ) G)) :
    IntermediateField ℚ ℂ :=
  (hodgeCocharacterClass X).fieldOfDefinition

/-- A complex number lies in `E(G, X)` iff it is fixed by every `σ ∈ Aut(ℂ/ℚ)` fixing `c(X)`. -/
theorem mem_reflexField_iff (X : ShimuraData.ConjugacyClass (CommHopfAlgCat.baseChange (K := ℝ) G))
    (z : ℂ) :
    z ∈ reflexField X ↔
      ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ • hodgeCocharacterClass X = hodgeCocharacterClass X → σ z = z := by
  rw [reflexField, CocharacterClass.mem_fieldOfDefinition_iff]
  simp only [MulAction.mem_stabilizer_iff]

/-- **`E(G, X) = ℚ` when `c(X)` is `Aut(ℂ/ℚ)`-stable.** -/
theorem reflexField_eq_bot_of_forall_smul_eq
    (X : ShimuraData.ConjugacyClass (CommHopfAlgCat.baseChange (K := ℝ) G))
    (h : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ • hodgeCocharacterClass X = hodgeCocharacterClass X) :
    reflexField X = ⊥ := by
  have hstab : MulAction.stabilizer (ℂ ≃ₐ[ℚ] ℂ) (hodgeCocharacterClass X) = ⊤ := by
    ext σ
    simp only [MulAction.mem_stabilizer_iff, h σ, Subgroup.mem_top]
  rw [reflexField, CocharacterClass.fieldOfDefinition_eq_fixedField, hstab]
  exact TauCeti.IsAlgClosed.fixedField_top_eq_bot

/-- Two cocharacters of `G_ℂ` agree if they agree on the rational coordinate functions. -/
theorem cocharacter_ext {ν₁ ν₂ : CommHopfAlgCat.baseChange (K := ℂ) G ⟶ Lℂ}
    (h : ∀ f : G, ν₁.hom ((1 : ℂ) ⊗ₜ[ℚ] f) = ν₂.hom ((1 : ℂ) ⊗ₜ[ℚ] f)) : ν₁ = ν₂ := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply (AlgHom.liftEquiv ℚ ℂ G _).symm.injective
  exact AlgHom.ext fun f => by
    simpa only [AlgHom.liftEquiv_symm_apply, BialgHom.coe_toAlgHom] using h f

/-- The reflex field of a pure Shimura datum. -/
def PureDatum.reflexField (D : PureDatum) : IntermediateField ℚ ℂ :=
  Shimura.reflexField D.X

end

end TauCeti.Shimura
