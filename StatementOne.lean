import ShimuraComplex
import DomainComplex
import LevelNPink
import BlackBox.Defs.ComplexPoints
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily

/-!
# The statement of `gt-short` Theorem 1.1(1): the rational model

`latex/real-locus/gt-short.tex`, Theorem `thm:main`, item `item:m-model`:

> Let `K ⊂ G(ℚ̂)` be a neat compact open subgroup with `eKe⁻¹ = K`, and let `F` be an imaginary
> quadratic field. There is a smooth quasi-projective variety `Sh̃_{K,F}` over `ℚ` with
> `Sh̃_{K,F}(ℂ) = Sh_K(ℂ)`, whose complex conjugation is `σ`. Hence `Sh̃_{K,F}(ℝ) = Sh_K(ℂ)^σ`.

This file **states** the item on real objects (`ThmMainPartOne`, `ThmMainPartOneStatement`); it
does not prove it. The proof is `PartOne.thmMainPartOneStatement` (PartOneFinal.lean), modulo the
approved boxes B3′, P4b′, B4′. The proof (§5, first paragraph) needs canonical models (`imp:canonical`), the
complex-conjugation formula (`imp:cc`) and Galois descent (`imp:descent`); the black-box
candidates for these are drafted in `BLACKBOXES.md`, "Part (1) statement-level box candidates".
Canonical models are not needed to *state* the item (plan
`scratch/2026-12-21-shimura-plan/plan.md` §3).

## The vocabulary used (`BlackBox/Defs/ComplexPoints.lean`)

`IsQuasiProjectiveOver`, `ComplexPoints`, `conjQ`, `conjPoints` and their lemmas were moved on
2026-12-21 to `BlackBox/Defs/ComplexPoints.lean`, names unchanged, so that the canonical-model
boxes can use them without importing the project.

* `X` is a Mathlib `Scheme` with a structure morphism `f : X ⟶ Spec ℚ`.
  *Smooth*: Mathlib's `AlgebraicGeometry.Smooth f`.
  *Quasi-projective* (`IsQuasiProjectiveOver`, defined here): `f` factors as an open immersion
  `X ⟶ Y` followed by the structure morphism of a scheme `Y` projective over `ℚ` in the sense of
  Tau Ceti's `Scheme.IsProjectiveOver` (a closed subscheme of `Proj (Sym_ℚ M)`, `M` finite).
  This is Hartshorne's definition (II.4, II.5); no library defines quasi-projectivity.
* `X(ℂ)` (`ComplexPoints f`) is Tau Ceti's `SchemePointTopology.Points`: the morphisms
  `Spec ℂ ⟶ X` over `Spec ℚ`, with Tau Ceti's chart topology (the final topology for the affine
  open charts, each carrying the topology of coordinate evaluation, i.e. the subspace topology
  of `ℂⁿ`). This is the classical topology of `X(ℂ)`.
* Complex conjugation on `X(ℂ)` (`conjPoints f`) is composition with `Spec(c) : Spec ℂ ⟶ Spec ℂ`,
  `c` complex conjugation as a `ℚ`-algebra map (`conjQ`), i.e. Tau Ceti's `mapAlgHom conjQ`. It is
  a continuous involution (`conjPoints_conjPoints`, `continuous_conjPoints`, `conjHomeomorph`).
* *Holomorphy.* No library attaches a complex analytic space to a scheme over `ℚ`. Tau Ceti has
  holomorphic families of complex points, `IsAnalyticFamilyAt`: a family `P → X(ℂ)` from a
  normed `ℂ`-space is holomorphic at `w` when every regular function near the image pulls back to
  a function analytic at `w`. The statement asks that `φ⁻¹ : Sh_K(ℂ) → X(ℂ)`, composed with the
  uniformization `τ ↦ [ψ⁻¹ τ, g]` (`ψ` the tube-domain chart of `𝒟`, DomainComplex.lean), is
  holomorphic at every point of the chart, for every `g ∈ G(𝔸_f)`.

## Why the statement is honest

For neat `K` the maps `x ↦ [x, g]` are local biholomorphisms `𝒟 → Sh_K(ℂ)` onto the components
`Γ_j \ 𝒟⁺`, so the condition says that `φ⁻¹` is a holomorphic map of complex manifolds. Since
`X` is smooth, `X(ℂ)` is a complex manifold, and a holomorphic homeomorphism between complex
manifolds is biholomorphic (its inverse is holomorphic: a bijective holomorphic map of complex
manifolds of the same dimension is biholomorphic). So `ThmMainPartOne` says: `X_ℂ^an ≅ Sh_K` as
complex manifolds, and the induced real structure is `σ`. By Borel's extension theorem and
GAGA, the algebraic structure on `Sh_K(ℂ)` with this property is unique, so `X_ℂ` is determined;
`σ` then determines the `ℚ`-structure (Galois descent along `ℂ/ℝ` and Artin's theorem are not
needed for the statement). A bare bijection intertwining two involutions would be almost
vacuous; it is not used.

The condition does not depend on which of the two invariant complex structures (`imp:helgason`)
is put on `𝒟`: if `φ⁻¹` is antiholomorphic, then `conjPoints f ∘ φ⁻¹` is holomorphic and
intertwines the same involutions.

## Divergences from gt-short

* **F.** The field `F` in `Sh̃_{K,F}` only records how the model was constructed (Poonen's descent
  along `F/ℚ`; `X'_F ≅ X_F` with the canonical model). The item asserts only the existence of a
  model with the stated properties, so `F` does not appear.
* **"variety"**: a smooth quasi-projective scheme over `ℚ`. Smoothness over a field implies
  reducedness, and quasi-projective implies finite type and separated; irreducibility is not
  asserted by gt-short (`Sh_K(ℂ)` is disconnected in general).
* **`eKe⁻¹ = K`** is stated as `eKe⁻¹ ⊆ K` (`adEAdelic` is an involution, so these agree), and
  neatness is Pink's (`LevelN.IsPinkNeat`, LevelNPink.lean), as in FinalTheorem.lean. `G(ℚ̂)` is
  `FiniteAdelicPoints (𝓞 ℚ) ℚ (gspinHopf D a)`. `Datum` is a positive diagonal `q` (D8 of
  FinalTheorem.lean).
* **"Hence `Sh̃(ℝ) = Sh_K(ℂ)^σ`"** is a consequence (`X(ℝ)` is the fixed set of complex
  conjugation on `X(ℂ)`); it is not part of `ThmMainPartOne` and not formalized here.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory AlgebraicGeometry NumberField TauCeti.SchemePointTopology

open scoped TauCeti.SchemePointTopology TauCeti.PointTopology

noncomputable section

namespace RealLocus.StatementOne

/-! ### The statement -/

section Statement

open RealLocus.Concrete RealLocus.ShimuraComplex

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

/-- **`gt-short` Theorem 1.1(1)** for one `e`-stable level `K`: there are a smooth
quasi-projective scheme `X` over `ℚ` and a homeomorphism `φ : X(ℂ) ≃ Sh_K(ℂ)` such that

* `φ⁻¹` is holomorphic: for every `g ∈ G(𝔸_f)` the family `τ ↦ φ⁻¹[ψ⁻¹ τ, g]` of complex points,
  `ψ : 𝒟 → W_ℂ` the tube-domain chart, is holomorphic at every point `ψ x` of the chart;
* complex conjugation on `X(ℂ)` corresponds to `σ[x, g] = [r_e x̄, e g e⁻¹]`. -/
def ThmMainPartOne (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (Fact.out : 0 < a).ne' k ∈ K) : Prop :=
  ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of ℚ)), Smooth f ∧ IsQuasiProjectiveOver f ∧
    ∃ φ : ComplexPoints f ≃ₜ Sh D a (𝓞 ℚ) Fact.out K,
      (∀ (g : GAf D a (𝓞 ℚ)) (x : RealDomain D a),
        IsAnalyticFamilyAt
          (fun τ : TubeSpace D =>
            φ.symm (Sh.mk D a (𝓞 ℚ) Fact.out K ((domainChartHomeomorph D a).symm τ) g))
          (domainChartHomeomorph D a x)) ∧
      ∀ z : ComplexPoints f, φ (conjPoints f z) = sigmaSh D a (𝓞 ℚ) Fact.out K hKe (φ z)

/-- **`gt-short` Theorem 1.1(1)**: for every neat (Pink) compact open `K ≤ G(𝔸_f)` with
`eKe⁻¹ ⊆ K`, `ThmMainPartOne` holds. Stated here; proved for every `Datum` and rational
`a > 0` as `PartOne.thmMainPartOneStatement` (PartOneFinal.lean), modulo B3′, P4b′, B4′. -/
def ThmMainPartOneStatement : Prop :=
  ∀ (K : Subgroup (GAf D a (𝓞 ℚ))), IsOpen (K : Set (GAf D a (𝓞 ℚ))) →
    IsCompact (K : Set (GAf D a (𝓞 ℚ))) → LevelN.IsPinkNeat K →
    ∀ hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (Fact.out : 0 < a).ne' k ∈ K,
      ThmMainPartOne D a K hKe

/-- Under `ThmMainPartOne`, `σ` is complex conjugation transported by `φ`:
`σ = φ ∘ c_X ∘ φ⁻¹`. -/
theorem sigmaSh_eq_of_thmMainPartOne {K : Subgroup (GAf D a (𝓞 ℚ))}
    {hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (Fact.out : 0 < a).ne' k ∈ K} {X : Scheme.{0}}
    {f : X ⟶ Spec (.of ℚ)} (φ : ComplexPoints f ≃ₜ Sh D a (𝓞 ℚ) Fact.out K)
    (hφ : ∀ z : ComplexPoints f, φ (conjPoints f z) = sigmaSh D a (𝓞 ℚ) Fact.out K hKe (φ z))
    (w : Sh D a (𝓞 ℚ) Fact.out K) :
    sigmaSh D a (𝓞 ℚ) Fact.out K hKe w = φ (conjPoints f (φ.symm w)) := by
  rw [hφ, φ.apply_symm_apply]

/-- Under `ThmMainPartOne`, `φ` maps the fixed points of complex conjugation on `X(ℂ)` onto
`Sh_K(ℂ)^σ`. -/
theorem image_fixed_of_thmMainPartOne {K : Subgroup (GAf D a (𝓞 ℚ))}
    {hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (Fact.out : 0 < a).ne' k ∈ K} {X : Scheme.{0}}
    {f : X ⟶ Spec (.of ℚ)} (φ : ComplexPoints f ≃ₜ Sh D a (𝓞 ℚ) Fact.out K)
    (hφ : ∀ z : ComplexPoints f, φ (conjPoints f z) = sigmaSh D a (𝓞 ℚ) Fact.out K hKe (φ z)) :
    φ '' {z | conjPoints f z = z} = {w | sigmaSh D a (𝓞 ℚ) Fact.out K hKe w = w} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [Set.mem_ofPred_eq] at hz ⊢
    rw [← hφ, hz]
  · intro hw
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    simp only [Set.mem_ofPred_eq] at hw ⊢
    apply φ.injective
    rw [hφ, φ.apply_symm_apply, hw]

end Statement

end RealLocus.StatementOne

#print axioms RealLocus.StatementOne.conjPoints_conjPoints
#print axioms RealLocus.StatementOne.continuous_conjPoints
#print axioms RealLocus.StatementOne.map_conjPoints
#print axioms RealLocus.StatementOne.isQuasiProjectiveOver_of_isProjectiveOver
#print axioms RealLocus.StatementOne.ThmMainPartOneStatement
#print axioms RealLocus.StatementOne.image_fixed_of_thmMainPartOne
