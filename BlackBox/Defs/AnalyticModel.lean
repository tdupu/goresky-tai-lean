import BlackBox.Defs.CanonicalModel
import BlackBox.Defs.HolomorphicDatum

/-!
# Analytic models of `Sh_K(G,X)(ℂ)`

Project-free definition of the model predicate of the canonical-model boxes B3′ and B4′
(`BLACKBOXES.md`, "Part (1) boxes for approval"). This `Defs` file imports only Mathlib, Tau Ceti
and other `BlackBox/Defs` files, as the box contract requires.

Let `D = (G, X)` be a pure Shimura datum, `K ≤ G(𝔸_f)`, `f : Y ⟶ Spec E(G,X)` a scheme over the
reflex field and `φ : Y(ℂ) ≃ Sh_K(G,X)(ℂ)` a bijection. `IsAnalyticModel D K f φ` says that, for
every `a ∈ G(𝔸_f)`, the map `X → Y(ℂ)`, `x ↦ φ⁻¹[x, a]_K`, is holomorphic
(`PureDatum.IsHolomorphicMap`, `BlackBox/Defs/HolomorphicDatum.lean`): it carries every family
`u : P → X` that is holomorphic for the complex structure of Milne, *Introduction to Shimura
varieties* (2017), Prop. 5.9, to an analytic family of complex points of `Y` (Tau Ceti
`SchemePointTopology.IsAnalyticFamilyAt`).

## Why this is the source's notion of "model" at neat level

Deligne 1979, 2.2.5, and Milne SVI Def. 12.8: a model is a scheme over `E` with an isomorphism
`Y_ℂ ≅ Sh_K(G,X)` of complex varieties, `Sh_K(G,X)` with its Baily–Borel structure (SVI
Thm 3.12). For `K` neat, `Sh_K(G,X)` is a complex manifold and the maps `x ↦ [x, a]_K` are local
biholomorphisms onto it. If moreover `Y` is smooth, `Y(ℂ)` is a complex manifold, so
`IsAnalyticModel` says that `φ⁻¹` is a holomorphic bijection of complex manifolds, hence
biholomorphic; by Borel's extension theorem (SVI Thm 3.14) `φ` is then algebraic. The converse is
immediate. These implications are not formalized; they are recorded as a divergence of B3′/B4′.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. The Lean definition is AI-generated and checked by the Lean kernel; it has not been
reviewed by a human.
-/

open CategoryTheory AlgebraicGeometry

namespace TauCeti.Shimura

/-- **Analytic model.** `φ : Y(ℂ) ≃ Sh_K(G,X)(ℂ)` is analytic if, for every `a ∈ G(𝔸_f)`, the map
`x ↦ φ⁻¹[x, a]_K` from `X` to `Y(ℂ)` is holomorphic: it carries families in `X` holomorphic for the
complex structure of Milne SVI Prop. 5.9 (`PureDatum.IsHolomorphicAt`) to analytic families of
complex points (`SchemePointTopology.IsAnalyticFamilyAt`). -/
def IsAnalyticModel (D : PureDatum) (K : Subgroup D.FinAdelicPoints) {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of D.reflexField))
    (φ : SchemePointTopology.Points (R := ℂ) f ≃ D.ShPoints K) : Prop :=
  ∀ a : D.FinAdelicPoints, D.IsHolomorphicMap (fun x => φ.symm (PureDatum.ShPoints.mk D x a))

/-- Unfolded form of `IsAnalyticModel`. -/
theorem isAnalyticModel_iff (D : PureDatum) (K : Subgroup D.FinAdelicPoints) {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of D.reflexField))
    (φ : SchemePointTopology.Points (R := ℂ) f ≃ D.ShPoints K) :
    IsAnalyticModel D K f φ ↔
      ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] (u : P → D.Point) (w : P)
        (a : D.FinAdelicPoints), D.IsHolomorphicAt u w →
          SchemePointTopology.IsAnalyticFamilyAt
            (fun z => φ.symm (PureDatum.ShPoints.mk D (u z) a)) w :=
  ⟨fun h P _ _ u w a hu => h a P u w hu, fun h a P _ _ u w hu => h P u w a hu⟩

end TauCeti.Shimura
