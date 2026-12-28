import TauCeti.Geometry.Shimura.ShimuraData.Pure
import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily

/-!
# Holomorphic families in the class of a pure Shimura datum

Project-free definitions for the canonical-model boxes B3′ and B4′ (`BLACKBOXES.md`, "Part (1)
boxes for approval"). This `Defs` file imports only Mathlib and Tau Ceti, as the box contract
requires.

Let `D = (G, X)` be a pure Shimura datum (Tau Ceti `TauCeti.Shimura.PureDatum`). Milne,
*Introduction to Shimura varieties* (revised 2017), Prop. 5.9, p. 56: `X` has a unique complex
structure for which, for every representation `ρ : G_ℝ → GL(V)`, `(V, ρ ∘ h)_{h ∈ X}` is a
holomorphic family of Hodge structures. Following Milne §2, pp. 28–29, a family `(h_s)_s` of Hodge
structures on `V` is

* *continuous* if each `V^{p,q}_s` has constant dimension and varies continuously in the
  Grassmannian of `V(ℂ)`;
* *holomorphic* if moreover each Hodge filtration `F^p_s = ⊕_{r ≥ p} V^{r,q}_s` varies
  holomorphically in the Grassmannian.

No library has a complex structure on `X` (Tau Ceti `59c6e45` has none on
`ShimuraData.ConjugacyClass.orbit`). We therefore define holomorphy of a *family*
`u : P → X`, `P` a complex normed space, directly by Milne's criterion. This is the structure
Milne's Prop. 5.9 characterizes: a map into `X` is holomorphic for the complex structure of 5.9
iff it is holomorphic in this sense.

## Formulation choices

* **Grassmannian-valued maps by local frames.** A family `F : P → Submodule ℂ W` varies
  continuously (holomorphically) at `w` (`TauCeti.HasContinuousFrameAt`,
  `TauCeti.HasAnalyticFrameAt`) if, near `w`, `F z` is the span of `n` linearly independent vectors
  `s₁ z, …, sₙ z` with each `sᵢ` continuous (analytic) at `w`. Analyticity of a vector-valued map is
  tested on linear functionals, so no norm on `W` is chosen. For finite-dimensional `W` this is the
  same as continuity (analyticity) at `w` of `z ↦ F z` into the Grassmannian: graph charts give a
  frame `eᵢ + A(z) eᵢ` with `A` continuous (analytic) at `w`, and conversely
  (compare Tau Ceti `finiteGrassmannian.contMDiffAt_of_eventually_eq_frameSpan`, the frame
  criterion for its coordinate Grassmannian `TauCeti.finiteGrassmannian`). Linear independence
  near `w` encodes the constant dimension.
* **All representations.** `PureDatum.IsHolomorphicAt` quantifies over *all* finite-dimensional
  real representations of `G_ℝ` (comodules over `ℝ ⊗[ℚ] 𝒪(G)`), exactly as in Prop. 5.9. Milne's
  proof shows that one faithful representation suffices (every representation is built from a
  faithful one, Milne 2017 *Algebraic groups* 4.14). That equivalence is not formalized here; the
  "for every representation" form is the one stated in the source.
* **Hodge components.** For `x ∈ X` and a real representation `V` of `G_ℝ`, the Deligne torus acts
  on `V` through `x` (Tau Ceti `Comodule.Corestrict` along the coordinate map of `x`), and
  `V^{p,q}` is Tau Ceti's `DeligneTorus.hodgeComponent`, in the homology sign convention
  `h(z) = z^{-p} z̄^{-q}` on `V^{p,q}` used by Milne §2.
* **No separate continuity of `u`.** `X` carries no topology here. The weight `w_X` is constant on
  `X` (Milne, p. 56) and `h ↦ (F^•_h, w_X)` determines `h`; Milne's topology on `X` is the one
  pulled back from the flag variety, which the frame conditions already control.

## Main declarations

* `TauCeti.HasContinuousFrameAt`, `TauCeti.HasAnalyticFrameAt`: continuous and holomorphic
  variation at a point of a family of subspaces.
* `TauCeti.Shimura.PureDatum.hodgeComodule`: `V` as a representation of the Deligne torus through
  `x ∈ X`.
* `TauCeti.Shimura.PureDatum.hodgeComponentAt`, `TauCeti.Shimura.PureDatum.hodgeFiltration`:
  `V^{p,q}_x` and `F^p_x`.
* `TauCeti.Shimura.PureDatum.IsHolomorphicAt`: a family `u : P → X` is holomorphic at `w`.
* `TauCeti.Shimura.PureDatum.IsHolomorphicMap`: a map from `X` to the complex points of a scheme
  is holomorphic: it carries holomorphic families to analytic families
  (Tau Ceti `SchemePointTopology.IsAnalyticFamilyAt`).
* `TauCeti.Shimura.PureDatum.isHolomorphicAt_const`: constant families are holomorphic.

## The model predicate of B3′ / B4′

`IsAnalyticModel D K f φ` (`BlackBox/Defs/AnalyticModel.lean`) is, by definition,
`∀ a, D.IsHolomorphicMap (fun x => φ.symm (PureDatum.ShPoints.mk D x a))`. It lives in its own
`Defs` file because it also needs `PureDatum.ShPoints` (`BlackBox/Defs/CanonicalModel.lean`);
`IsHolomorphicMap` is the whole analytic content of that predicate.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. The Lean definitions and proofs are AI-generated and checked by the Lean kernel; they
have not been reviewed by a human.
-/

open CategoryTheory TensorProduct Filter Topology AlgebraicGeometry

namespace TauCeti

section Frames

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace 𝕜 P] {W : Type*} [AddCommGroup W] [Module 𝕜 W]

/-- A family `F : P → Submodule 𝕜 W` of subspaces **varies continuously at** `w` if, for `z` near
`w`, `F z` is spanned by `n` linearly independent vectors `s₁ z, …, sₙ z`, where each `sᵢ` is
continuous at `w` (tested on linear functionals). For finite-dimensional `W` this is continuity at
`w` of `z ↦ F z` into the Grassmannian of `n`-planes. -/
def HasContinuousFrameAt (F : P → Submodule 𝕜 W) (w : P) : Prop :=
  ∃ (n : ℕ) (s : Fin n → P → W),
    (∀ i (ℓ : Module.Dual 𝕜 W), ContinuousAt (fun z ↦ ℓ (s i z)) w) ∧
    ∀ᶠ z in 𝓝 w, LinearIndependent 𝕜 (fun i ↦ s i z) ∧
      Submodule.span 𝕜 (Set.range fun i ↦ s i z) = F z

/-- A family `F : P → Submodule 𝕜 W` of subspaces **varies analytically (holomorphically for
`𝕜 = ℂ`) at** `w` if, for `z` near `w`, `F z` is spanned by `n` linearly independent vectors
`s₁ z, …, sₙ z`, where each `sᵢ` is analytic at `w` (tested on linear functionals). For
finite-dimensional `W` this is analyticity at `w` of `z ↦ F z` into the Grassmannian of
`n`-planes. -/
def HasAnalyticFrameAt (F : P → Submodule 𝕜 W) (w : P) : Prop :=
  ∃ (n : ℕ) (s : Fin n → P → W),
    (∀ i (ℓ : Module.Dual 𝕜 W), AnalyticAt 𝕜 (fun z ↦ ℓ (s i z)) w) ∧
    ∀ᶠ z in 𝓝 w, LinearIndependent 𝕜 (fun i ↦ s i z) ∧
      Submodule.span 𝕜 (Set.range fun i ↦ s i z) = F z

/-- An analytically varying family of subspaces varies continuously. -/
theorem HasAnalyticFrameAt.hasContinuousFrameAt {F : P → Submodule 𝕜 W} {w : P}
    (h : HasAnalyticFrameAt F w) : HasContinuousFrameAt F w := by
  obtain ⟨n, s, hs, hF⟩ := h
  exact ⟨n, s, fun i ℓ ↦ (hs i ℓ).continuousAt, hF⟩

/-- A basis of a finite-dimensional subspace, read in the ambient space, is linearly independent
and spans the subspace. -/
private theorem linearIndependent_span_finBasis (F : Submodule 𝕜 W) [Module.Finite 𝕜 F] :
    LinearIndependent 𝕜 (fun i ↦ (Module.finBasis 𝕜 F i : W)) ∧
      Submodule.span 𝕜 (Set.range fun i ↦ (Module.finBasis 𝕜 F i : W)) = F := by
  refine ⟨(Module.finBasis 𝕜 F).linearIndependent.map' F.subtype (by simp), ?_⟩
  have h := congrArg (Submodule.map F.subtype) (Module.finBasis 𝕜 F).span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  exact h

/-- A constant finite-dimensional subspace varies analytically. -/
theorem hasAnalyticFrameAt_const (F : Submodule 𝕜 W) [Module.Finite 𝕜 F] (w : P) :
    HasAnalyticFrameAt (fun _ : P ↦ F) w :=
  ⟨_, fun i _ ↦ (Module.finBasis 𝕜 F i : W), fun _ _ ↦ analyticAt_const,
    Eventually.of_forall fun _ ↦ linearIndependent_span_finBasis F⟩

end Frames

namespace Shimura

namespace PureDatum

variable (D : PureDatum)

/-- The real points of `G` act on real representations of `G_ℝ`: these are comodules over the
coordinate Hopf algebra `ℝ ⊗[ℚ] 𝒪(G)` of `G_ℝ`. For `x ∈ X`, the representation `V` becomes a
representation of the Deligne torus `S` through `x : S → G_ℝ`, by corestricting the coaction along
the coordinate map of `x`. Not an instance: `V` carries one such structure for each `x`. -/
@[reducible]
noncomputable def hodgeComodule (V : Type*) [AddCommGroup V] [Module ℝ V]
    [Comodule ℝ (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj) V] (x : D.Point) :
    Comodule ℝ DeligneTorus.S V :=
  Comodule.Corestrict (M := V) x.val.hom.toCoalgHom

variable (V : Type*) [AddCommGroup V] [Module ℝ V]
  [Comodule ℝ (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj) V]

/-- The Hodge component `V^{p,q}_x ⊆ ℂ ⊗[ℝ] V` of the Hodge structure `ρ ∘ h_x` on a real
representation `ρ` of `G_ℝ` (Tau Ceti `DeligneTorus.hodgeComponent`, homology sign convention:
`h_x(z)` acts on `V^{p,q}_x` by `z^{-p} z̄^{-q}`; Milne, *Introduction to Shimura varieties*, §2,
p. 26). -/
noncomputable def hodgeComponentAt (x : D.Point) (p q : ℤ) : Submodule ℂ (ℂ ⊗[ℝ] V) :=
  letI := D.hodgeComodule V x
  DeligneTorus.hodgeComponent V p q

/-- The Hodge filtration `F^p_x = ⊕_{r ≥ p} V^{r,q}_x` of `ρ ∘ h_x` (Milne, *Introduction to
Shimura varieties*, §2, p. 26). -/
noncomputable def hodgeFiltration (x : D.Point) (p : ℤ) : Submodule ℂ (ℂ ⊗[ℝ] V) :=
  ⨆ (r : ℤ) (_ : p ≤ r) (q : ℤ), D.hodgeComponentAt V x r q

/-- **Holomorphic families in the class `X` of a pure Shimura datum** (Milne, *Introduction to
Shimura varieties*, Prop. 5.9, p. 56, with the definitions of §2, pp. 28–29). A family
`u : P → X`, `P` a complex normed space, is holomorphic at `w` if, for every finite-dimensional
real representation `V` of `G_ℝ`, the family of Hodge structures `(V, ρ ∘ h_{u z})_z` is
holomorphic at `w`: every Hodge component `V^{p,q}_{u z}` varies continuously and every Hodge
filtration `F^p_{u z}` varies holomorphically at `w`, as subspaces of `ℂ ⊗[ℝ] V`. By Prop. 5.9
these are the families holomorphic for the unique complex structure on `X` described there. -/
def IsHolomorphicAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] (u : P → D.Point)
    (w : P) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [Comodule ℝ (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj) V],
    (∀ p q, HasContinuousFrameAt (fun z ↦ D.hodgeComponentAt V (u z) p q) w) ∧
      ∀ p, HasAnalyticFrameAt (fun z ↦ D.hodgeFiltration V (u z) p) w

/-- **Holomorphic maps from `X` to the complex points of a scheme.** A map
`F : X → Y(ℂ)`, `Y` a scheme over a ring `k ⊆ ℂ`, is holomorphic if it carries every family
`u : P → X` holomorphic at `w` (`PureDatum.IsHolomorphicAt`) to a family of complex points analytic
at `w` (Tau Ceti `SchemePointTopology.IsAnalyticFamilyAt`: regular functions pull back to
functions analytic at `w`). The model predicate `IsAnalyticModel` of boxes B3′/B4′ asks this of
`x ↦ φ⁻¹[x, a]_K` for every `a ∈ G(𝔸_f)`. -/
def IsHolomorphicMap {k : Type} [CommRing k] [Algebra k ℂ] {Y : Scheme.{0}}
    {f : Y ⟶ Spec (.of k)} (F : D.Point → SchemePointTopology.Points (R := ℂ) f) : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] (u : P → D.Point) (w : P),
    D.IsHolomorphicAt u w → SchemePointTopology.IsAnalyticFamilyAt (F ∘ u) w

/-- **Constant families are holomorphic.** Every Hodge component and Hodge filtration of a
finite-dimensional representation is finite-dimensional, so a constant family has constant
frames. -/
theorem isHolomorphicAt_const {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (x : D.Point) (w : P) : D.IsHolomorphicAt (fun _ : P ↦ x) w := by
  intro V _ _ _ _
  exact ⟨fun p q ↦ (hasAnalyticFrameAt_const _ w).hasContinuousFrameAt,
    fun p ↦ hasAnalyticFrameAt_const _ w⟩

end PureDatum

end Shimura

end TauCeti
