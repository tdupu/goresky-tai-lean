import RealQuadraticSpace
import Reflection
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt

/-!
# The real domain `𝒟` of oriented positive definite planes

`latex/real-locus/gt-short.tex`, §1.1 ("Domain"): `𝒟` is the set of oriented
positive definite planes in `M̃_ℝ`, with orientation reversal `x ↦ x̄`, the
action of the real orthogonal group, and the map `w ↦ x_w` from the
hyperboloid sheet, whose image is `ℋ_e`. Lemma 3.2 (`lem:sigma`) says that the
planes fixed by `σ_𝒟(x) = r_e x̄` are the planes `x_w`.

## Representation

An oriented plane is an ordered pair `(u, v)` (a *frame*) whose span is
positive definite, in the form `∀ (s,t) ≠ 0, 0 < Q(s u + t v)`, modulo the
relation `(u, v) ~ (αu + βv, γu + δv)` with `αδ - βγ > 0` (the action of
`GL₂⁺(ℝ)`). Positive definiteness of the span forces `u, v` to be linearly
independent (`IsPositiveFrame.eq_zero_of_combo`), so this is the classical
description of an oriented `2`-plane, and `𝒟` is the quotient of an open
subset of `V × V`.

We chose frames over the quadric model `{[z] ∈ ℙ(M̃_ℂ) : B(z,z) = 0,
B(z, z̄) > 0}` because:

* every operation used in the manuscript is a map on frames: `x̄` is
  `(u, v) ↦ (u, -v)` (complex conjugation `z ↦ z̄` on `z = u + iv`), and a
  linear isometry `g` acts by `(u, v) ↦ (g u, g v)`;
* the topology is the quotient topology of the subspace topology, so
  continuity of these operations is `Continuous.quotient_map'`;
* the fixed-point statement of Lemma 3.2 is a computation with `2 × 2`
  matrices.

The frame `(u, v)` corresponds to `[u + iv]` in the quadric model when `(u,v)`
is orthonormal; the translation is not needed here.

The construction is generic in a real quadratic form `Q` (`OrientedPositivePlanes Q`)
and is specialised to `M̃_a ⊗ ℝ` as `Concrete.RealDomain D a`.

## Main declarations

* `RealLocus.OrientedPositivePlanes Q`: oriented positive definite planes.
* `RealLocus.OrientedPositivePlanes.conj`: orientation reversal; involutive,
  continuous, without fixed points.
* `RealLocus.isometryGroup Q`: the real orthogonal group of `Q`, as linear
  automorphisms preserving `Q`; it acts on `OrientedPositivePlanes Q`
  (`MulAction`), continuously for each element and commuting with `conj`.
* `RealLocus.OrientedPositivePlanes.ContainsVector`: the plane contains a vector.
* `RealLocus.Concrete.realReflectE`, `reflectionE`: the reflection `r_e` over `ℝ`.
* `RealLocus.Concrete.sigmaD`: `σ_𝒟(x) = r_e x̄`, an involution.
* `RealLocus.Concrete.planeOfHyperboloid`, `hyperbolicLocus`: `w ↦ x_w` and `ℋ_e`.
* `RealLocus.Concrete.sigmaD_eq_self_iff`: `σ_𝒟 x = x` iff the plane contains `e`.
* `RealLocus.Concrete.sigmaD_eq_self_iff_mem`: `σ_𝒟 x = x` iff `x ∈ ℋ_e` or
  `x̄ ∈ ℋ_e`.

## Next work

* The complex-manifold structure on `𝒟` (via the quadric model) and
  holomorphy of the action, antiholomorphy of `x ↦ x̄`.
* The two components `𝒟^±` and the identification of `𝒟^+` as the component
  containing `ℋ_e`; then `Fix(σ_𝒟) ∩ 𝒟^+ = ℋ_e` follows from
  `sigmaD_eq_self_iff_mem` once one knows `x̄_w ∉ 𝒟^+`.
* The action of `G(ℝ)` through `Ad`, from `GSpinAction.lean` after base change.
-/

namespace RealLocus

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-- An ordered pair `(u, v)` spans a positive definite plane:
`Q(s u + t v) > 0` whenever `(s, t) ≠ 0`. -/
def IsPositiveFrame (p : V × V) : Prop :=
  ∀ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) → 0 < Q (s • p.1 + t • p.2)

/-- `q` is obtained from `p` by a real `2 × 2` matrix of positive determinant:
`q = (αu + βv, γu + δv)` with `αδ - βγ > 0`. -/
def FrameRel (p q : V × V) : Prop :=
  ∃ α β γ δ : ℝ, 0 < α * δ - β * γ ∧
    q.1 = α • p.1 + β • p.2 ∧ q.2 = γ • p.1 + δ • p.2

/-- `w` lies in the span of the frame `p`. -/
def InSpan (p : V × V) (w : V) : Prop :=
  ∃ s t : ℝ, w = s • p.1 + t • p.2

variable {Q}

theorem FrameRel.refl (p : V × V) : FrameRel p p :=
  ⟨1, 0, 0, 1, by norm_num, by simp, by simp⟩

theorem FrameRel.symm {p q : V × V} (h : FrameRel p q) : FrameRel q p := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  have hΔ : α * δ - β * γ ≠ 0 := ne_of_gt hdet
  refine ⟨δ / (α * δ - β * γ), -β / (α * δ - β * γ), -γ / (α * δ - β * γ),
    α / (α * δ - β * γ), ?_, ?_, ?_⟩
  · have key : δ / (α * δ - β * γ) * (α / (α * δ - β * γ)) -
        -β / (α * δ - β * γ) * (-γ / (α * δ - β * γ)) =
        1 / (α * δ - β * γ) := by
      field_simp
    rw [key]
    exact one_div_pos.mpr hdet
  · have e1 : δ • q.1 - β • q.2 = (α * δ - β * γ) • p.1 := by
      rw [h1, h2]
      module
    calc p.1 = (α * δ - β * γ)⁻¹ • ((α * δ - β * γ) • p.1) := by
          rw [smul_smul, inv_mul_cancel₀ hΔ, one_smul]
      _ = (α * δ - β * γ)⁻¹ • (δ • q.1 - β • q.2) := by rw [e1]
      _ = _ := by module
  · have e2 : α • q.2 - γ • q.1 = (α * δ - β * γ) • p.2 := by
      rw [h1, h2]
      module
    calc p.2 = (α * δ - β * γ)⁻¹ • ((α * δ - β * γ) • p.2) := by
          rw [smul_smul, inv_mul_cancel₀ hΔ, one_smul]
      _ = (α * δ - β * γ)⁻¹ • (α • q.2 - γ • q.1) := by rw [e2]
      _ = _ := by module

theorem FrameRel.trans {p q r : V × V} (h : FrameRel p q) (h' : FrameRel q r) :
    FrameRel p r := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  obtain ⟨α', β', γ', δ', hdet', h1', h2'⟩ := h'
  refine ⟨α' * α + β' * γ, α' * β + β' * δ, γ' * α + δ' * γ, γ' * β + δ' * δ,
    ?_, ?_, ?_⟩
  · have key : (α' * α + β' * γ) * (γ' * β + δ' * δ) -
        (α' * β + β' * δ) * (γ' * α + δ' * γ) =
        (α' * δ' - β' * γ') * (α * δ - β * γ) := by ring
    rw [key]
    exact mul_pos hdet' hdet
  · rw [h1', h1, h2]
    module
  · rw [h2', h1, h2]
    module

/-- The vectors of a positive frame are linearly independent. -/
theorem IsPositiveFrame.eq_zero_of_combo {p : V × V} (hp : IsPositiveFrame Q p)
    {s t : ℝ} (h : s • p.1 + t • p.2 = 0) : s = 0 ∧ t = 0 := by
  by_contra hcon
  have hpos := hp s t (not_and_or.mp hcon)
  rw [h, QuadraticMap.map_zero] at hpos
  exact lt_irrefl _ hpos

/-- Positivity is invariant under the frame relation. -/
theorem IsPositiveFrame.of_frameRel {p q : V × V} (hp : IsPositiveFrame Q p)
    (h : FrameRel p q) : IsPositiveFrame Q q := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  intro s t hst
  have hcomb : s • q.1 + t • q.2 =
      (s * α + t * γ) • p.1 + (s * β + t * δ) • p.2 := by
    rw [h1, h2]
    module
  rw [hcomb]
  apply hp
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  have hΔ : α * δ - β * γ ≠ 0 := ne_of_gt hdet
  have hs : s * (α * δ - β * γ) = 0 := by linear_combination δ * hc1 - γ * hc2
  have ht : t * (α * δ - β * γ) = 0 := by linear_combination -β * hc1 + α * hc2
  rcases hst with hs' | ht'
  · exact hs' ((mul_eq_zero.mp hs).resolve_right hΔ)
  · exact ht' ((mul_eq_zero.mp ht).resolve_right hΔ)

/-- A positive frame is never related to its orientation reversal. -/
theorem IsPositiveFrame.not_frameRel_conj {p : V × V} (hp : IsPositiveFrame Q p) :
    ¬ FrameRel p (p.1, -p.2) := by
  rintro ⟨α, β, γ, δ, hdet, h1, h2⟩
  dsimp only at h1 h2
  have e1 : (α - 1) • p.1 + β • p.2 = 0 := by
    have key : (α - 1) • p.1 + β • p.2 = (α • p.1 + β • p.2) - p.1 := by module
    rw [key, ← h1, sub_self]
  have e2 : γ • p.1 + (δ + 1) • p.2 = 0 := by
    have key : γ • p.1 + (δ + 1) • p.2 = (γ • p.1 + δ • p.2) + p.2 := by module
    rw [key, ← h2, neg_add_cancel]
  obtain ⟨ha, hb⟩ := hp.eq_zero_of_combo e1
  obtain ⟨hc, hd⟩ := hp.eq_zero_of_combo e2
  rw [show α = 1 by linarith, show δ = -1 by linarith, hb, hc] at hdet
  norm_num at hdet

theorem InSpan.of_frameRel {p q : V × V} (h : FrameRel q p) {w : V}
    (hw : InSpan p w) : InSpan q w := by
  obtain ⟨α, β, γ, δ, -, h1, h2⟩ := h
  obtain ⟨s, t, rfl⟩ := hw
  exact ⟨s * α + t * γ, s * β + t * δ, by rw [h1, h2]; module⟩

variable (Q)

/-- Frames spanning a positive definite plane, with the subspace topology. -/
abbrev PositiveFrame := {p : V × V // IsPositiveFrame Q p}

/-- Two positive frames are equivalent when they span the same plane with the
same orientation. -/
def frameSetoid : Setoid (PositiveFrame Q) where
  r p q := FrameRel p.1 q.1
  iseqv := ⟨fun p => FrameRel.refl p.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The oriented positive definite planes of `(V, Q)`. -/
abbrev OrientedPositivePlanes := Quotient (frameSetoid Q)

namespace OrientedPositivePlanes

/-- Reverse the orientation of a frame: `(u, v) ↦ (u, -v)`. -/
def conjFrame (p : PositiveFrame Q) : PositiveFrame Q :=
  ⟨(p.1.1, -p.1.2), fun s t hst => by
    show 0 < Q (s • p.1.1 + t • -p.1.2)
    have key : s • p.1.1 + t • -p.1.2 = s • p.1.1 + (-t) • p.1.2 := by module
    rw [key]
    exact p.2 s (-t) (hst.imp id neg_ne_zero.mpr)⟩

theorem conjFrame_rel {p q : PositiveFrame Q} (h : frameSetoid Q p q) :
    frameSetoid Q (conjFrame Q p) (conjFrame Q q) := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  refine ⟨α, -β, -γ, δ, ?_, ?_, ?_⟩
  · have key : α * δ - -β * -γ = α * δ - β * γ := by ring
    rw [key]
    exact hdet
  · show q.1.1 = α • p.1.1 + -β • -p.1.2
    rw [h1]
    module
  · show -q.1.2 = -γ • p.1.1 + δ • -p.1.2
    rw [h2]
    module

/-- Orientation reversal `x ↦ x̄`. -/
def conj : OrientedPositivePlanes Q → OrientedPositivePlanes Q :=
  Quotient.map' (conjFrame Q) (by intro p q h; exact conjFrame_rel Q h)

theorem conj_mk (p : PositiveFrame Q) :
    conj Q (Quotient.mk'' p) = Quotient.mk'' (conjFrame Q p) := rfl

theorem conj_conj (x : OrientedPositivePlanes Q) : conj Q (conj Q x) = x := by
  induction x using Quotient.inductionOn' with
  | h p =>
    show Quotient.mk'' (conjFrame Q (conjFrame Q p)) = Quotient.mk'' p
    congr 1
    exact Subtype.ext (Prod.ext rfl (neg_neg _))

theorem conj_involutive : Function.Involutive (conj Q) := conj_conj Q

/-- Orientation reversal has no fixed points. -/
theorem conj_ne_self (x : OrientedPositivePlanes Q) : conj Q x ≠ x := by
  induction x using Quotient.inductionOn' with
  | h p =>
    intro h
    change Quotient.mk'' (conjFrame Q p) = Quotient.mk'' p at h
    have h' : FrameRel (conjFrame Q p).1 p.1 := Quotient.exact' h
    exact p.2.not_frameRel_conj h'.symm

/-- The plane `x` contains the vector `w`. -/
def ContainsVector (x : OrientedPositivePlanes Q) (w : V) : Prop :=
  Quotient.liftOn' x (fun p => InSpan p.1 w) (by
    intro p q h
    have h' : FrameRel p.1 q.1 := h
    exact propext ⟨fun hw => hw.of_frameRel h'.symm, fun hw => hw.of_frameRel h'⟩)

theorem containsVector_mk (p : PositiveFrame Q) (w : V) :
    ContainsVector Q (Quotient.mk'' p) w ↔ InSpan p.1 w := Iff.rfl

/-- Reversing orientation does not change the underlying plane. -/
theorem containsVector_conj (x : OrientedPositivePlanes Q) (w : V) :
    ContainsVector Q (conj Q x) w ↔ ContainsVector Q x w := by
  induction x using Quotient.inductionOn' with
  | h p =>
    show InSpan (p.1.1, -p.1.2) w ↔ InSpan p.1 w
    constructor
    · rintro ⟨s, t, rfl⟩
      exact ⟨s, -t, by simp⟩
    · rintro ⟨s, t, rfl⟩
      exact ⟨s, -t, by simp⟩

end OrientedPositivePlanes

/-- The real orthogonal group of `Q`: linear automorphisms preserving `Q`. -/
def isometryGroup : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {g | ∀ v, Q (g v) = Q v}
  one_mem' := by
    intro _
    rfl
  mul_mem' := by
    intro g h hg hh v
    show Q (g (h v)) = Q v
    rw [hg, hh]
  inv_mem' := by
    intro g hg v
    show Q (g.symm v) = Q v
    conv_rhs => rw [← g.apply_symm_apply v]
    exact (hg _).symm

theorem mem_isometryGroup {g : V ≃ₗ[ℝ] V} :
    g ∈ isometryGroup Q ↔ ∀ v, Q (g v) = Q v := Iff.rfl

namespace OrientedPositivePlanes

/-- An isometry acts on frames by `(u, v) ↦ (g u, g v)`. -/
def mapFrame (g : isometryGroup Q) (p : PositiveFrame Q) : PositiveFrame Q :=
  ⟨((g : V ≃ₗ[ℝ] V) p.1.1, (g : V ≃ₗ[ℝ] V) p.1.2), fun s t hst => by
    show 0 < Q (s • (g : V ≃ₗ[ℝ] V) p.1.1 + t • (g : V ≃ₗ[ℝ] V) p.1.2)
    rw [← map_smul, ← map_smul, ← map_add, (mem_isometryGroup Q).mp g.2]
    exact p.2 s t hst⟩

theorem mapFrame_rel (g : isometryGroup Q) {p q : PositiveFrame Q}
    (h : frameSetoid Q p q) : frameSetoid Q (mapFrame Q g p) (mapFrame Q g q) := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  refine ⟨α, β, γ, δ, hdet, ?_, ?_⟩
  · show (g : V ≃ₗ[ℝ] V) q.1.1 =
      α • (g : V ≃ₗ[ℝ] V) p.1.1 + β • (g : V ≃ₗ[ℝ] V) p.1.2
    rw [h1, map_add, map_smul, map_smul]
  · show (g : V ≃ₗ[ℝ] V) q.1.2 =
      γ • (g : V ≃ₗ[ℝ] V) p.1.1 + δ • (g : V ≃ₗ[ℝ] V) p.1.2
    rw [h2, map_add, map_smul, map_smul]

/-- The action of an isometry on oriented positive planes. -/
def planeMap (g : isometryGroup Q) :
    OrientedPositivePlanes Q → OrientedPositivePlanes Q :=
  Quotient.map' (mapFrame Q g) (by intro p q h; exact mapFrame_rel Q g h)

instance : MulAction (isometryGroup Q) (OrientedPositivePlanes Q) where
  smul := planeMap Q
  one_smul x := by
    induction x using Quotient.inductionOn' with
    | h p => rfl
  mul_smul g h x := by
    induction x using Quotient.inductionOn' with
    | h p => rfl

theorem smul_mk (g : isometryGroup Q) (p : PositiveFrame Q) :
    g • (Quotient.mk'' p : OrientedPositivePlanes Q) =
      Quotient.mk'' (mapFrame Q g p) := rfl

/-- Isometries commute with orientation reversal: `g x̄ = (g x)‾`. -/
theorem conj_smul (g : isometryGroup Q) (x : OrientedPositivePlanes Q) :
    conj Q (g • x) = g • conj Q x := by
  induction x using Quotient.inductionOn' with
  | h p =>
    show Quotient.mk'' (conjFrame Q (mapFrame Q g p)) =
      Quotient.mk'' (mapFrame Q g (conjFrame Q p))
    congr 1
    exact Subtype.ext (Prod.ext rfl (map_neg _ _).symm)

section Topology

variable [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem continuous_conjFrame : Continuous (conjFrame Q) :=
  ((continuous_fst.comp continuous_subtypeVal).prodMk
    (continuous_snd.comp continuous_subtypeVal).neg).subtype_mk _

/-- Orientation reversal is continuous. -/
theorem continuous_conj : Continuous (conj Q) :=
  (continuous_conjFrame Q).quotient_map' _

variable [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

theorem continuous_mapFrame (g : isometryGroup Q) : Continuous (mapFrame Q g) := by
  have hg : Continuous ((g : V ≃ₗ[ℝ] V) : V → V) :=
    LinearMap.continuous_of_finiteDimensional ((g : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V)
  exact ((hg.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
    (hg.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

/-- Each isometry acts continuously on the oriented positive planes. -/
theorem continuous_smul_const (g : isometryGroup Q) :
    Continuous (fun x : OrientedPositivePlanes Q => g • x) :=
  (continuous_mapFrame Q g).quotient_map' (by intro p q h; exact mapFrame_rel Q g h)

end Topology

end OrientedPositivePlanes

end Generic

namespace Concrete

open OrientedPositivePlanes

variable (D : Datum) (a : ℚ)

/-- The real domain `𝒟`: oriented positive definite planes in `M̃_a ⊗ ℝ`. -/
abbrev RealDomain := OrientedPositivePlanes (realFormMtilde D a)

example : TopologicalSpace (RealDomain D a) := inferInstance

/-- The reflection `r_e` over `ℝ`, in the splitting `M̃_ℝ = M_ℝ ⊕ ℝe`. -/
def realReflectE : RealMtilde D ≃ₗ[ℝ] RealMtilde D where
  toFun v := (v.1, -v.2)
  invFun v := (v.1, -v.2)
  left_inv v := Prod.ext rfl (neg_neg _)
  right_inv v := Prod.ext rfl (neg_neg _)
  map_add' x y := Prod.ext rfl (neg_add _ _)
  map_smul' r x := Prod.ext rfl (by simp)

theorem realReflectE_apply (v : RealMtilde D) : realReflectE D v = (v.1, -v.2) := rfl

theorem realReflectE_form (v : RealMtilde D) :
    realFormMtilde D a (realReflectE D v) = realFormMtilde D a v := by
  simp [realReflectE_apply, realFormMtilde_apply]

/-- `r_e` over `ℝ` is the scalar extension of the rational reflection. -/
theorem realReflectE_rat (v : Mtilde D) :
    realReflectE D (MtildeToReal D v) = MtildeToReal D (reflectE D v) := by
  simp [realReflectE_apply, MtildeToReal, reflectE_apply]

theorem realReflectE_realE : realReflectE D (realE D) = -realE D :=
  Prod.ext (by simp [realReflectE_apply, realE]) (by simp [realReflectE_apply, realE])

theorem realReflectE_of_snd {v : RealMtilde D} (h : v.2 = 0) : realReflectE D v = v :=
  Prod.ext rfl (by simp [realReflectE_apply, h])

theorem sub_realReflectE (v : RealMtilde D) :
    v - realReflectE D v = (2 * v.2) • realE D := by
  refine Prod.ext (by simp [realReflectE_apply, realE]) ?_
  simp [realReflectE_apply, realE]
  ring

/-- `r_e` as an element of the real orthogonal group of `M̃_a`. -/
def reflectionE : isometryGroup (realFormMtilde D a) :=
  ⟨realReflectE D, (mem_isometryGroup _).mpr (realReflectE_form D a)⟩

theorem reflectionE_mul_self : reflectionE D a * reflectionE D a = 1 :=
  Subtype.ext (LinearEquiv.ext fun _ => Prod.ext rfl (neg_neg _))

/-- `σ_𝒟(x) = r_e x̄`. -/
def sigmaD (x : RealDomain D a) : RealDomain D a :=
  reflectionE D a • conj _ x

theorem sigmaD_conj (x : RealDomain D a) : sigmaD D a (conj _ x) = conj _ (sigmaD D a x) := by
  simp only [sigmaD, conj_smul]

theorem sigmaD_sigmaD (x : RealDomain D a) : sigmaD D a (sigmaD D a x) = x := by
  simp only [sigmaD, conj_smul, conj_conj, smul_smul, reflectionE_mul_self, one_smul]

theorem continuous_sigmaD : Continuous (sigmaD D a) :=
  (continuous_smul_const _ (reflectionE D a)).comp (continuous_conj _)

/-- The frame `(e, w)` for `w` on the upper hyperboloid sheet. -/
def hyperboloidFrame (ha : 0 < a) (w : UpperHyperboloid D) :
    PositiveFrame (realFormMtilde D a) :=
  ⟨(realE D, hyperboloidVector D w.1), fun s t hst =>
    realFormMtilde_plane_pos D a ha w s t hst⟩

/-- `x_w`: the plane `ℝe ⊕ ℝw` oriented by `(e, w)`. -/
def planeOfHyperboloid (ha : 0 < a) (w : UpperHyperboloid D) : RealDomain D a :=
  Quotient.mk'' (hyperboloidFrame D a ha w)

/-- `ℋ_e = {x_w : w ∈ ℋ_M}`. -/
def hyperbolicLocus (ha : 0 < a) : Set (RealDomain D a) :=
  Set.range (planeOfHyperboloid D a ha)

/-- A plane containing `e` has a frame `(e, w)` with `w ∈ M_ℝ`. -/
theorem exists_eFrame (p : PositiveFrame (realFormMtilde D a))
    (h : InSpan p.1 (realE D)) :
    ∃ q : PositiveFrame (realFormMtilde D a),
      FrameRel p.1 q.1 ∧ q.1.1 = realE D ∧ q.1.2.2 = 0 := by
  obtain ⟨s, t, hst⟩ := h
  have hne : s ≠ 0 ∨ t ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : realE D = 0 := by rw [hst, hc.1, hc.2]; simp
    have h2 := congrArg Prod.snd h0
    simp [realE] at h2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((-t) • p.1.1 + s • p.1.2).2 := ⟨_, rfl⟩
  have hrel : FrameRel p.1 (realE D, ((-t) • p.1.1 + s • p.1.2) - c • realE D) := by
    refine ⟨s, t, -t - c * s, s - c * t, ?_, hst, ?_⟩
    · have key : s * (s - c * t) - t * (-t - c * s) = s ^ 2 + t ^ 2 := by ring
      rw [key]
      rcases hne with h | h
      · linarith [sq_pos_of_ne_zero h, sq_nonneg t]
      · linarith [sq_pos_of_ne_zero h, sq_nonneg s]
    · show (-t) • p.1.1 + s • p.1.2 - c • realE D =
        (-t - c * s) • p.1.1 + (s - c * t) • p.1.2
      rw [hst]
      module
  refine ⟨⟨_, p.2.of_frameRel hrel⟩, hrel, rfl, ?_⟩
  show ((-t) • p.1.1 + s • p.1.2 - c • realE D).2 = 0
  simp [realE, hc]

/-- The planes fixed by `σ_𝒟` are exactly the planes containing `e`
(with either orientation). -/
theorem sigmaD_eq_self_iff (x : RealDomain D a) :
    sigmaD D a x = x ↔ ContainsVector _ x (realE D) := by
  induction x using Quotient.inductionOn' with
  | h p =>
  obtain ⟨⟨u, v⟩, hp⟩ := p
  constructor
  · intro h
    change Quotient.mk'' (mapFrame _ (reflectionE D a) (conjFrame _ ⟨(u, v), hp⟩)) =
      Quotient.mk'' ⟨(u, v), hp⟩ at h
    have hrel : FrameRel (u, v) (realReflectE D u, realReflectE D (-v)) :=
      FrameRel.symm (Quotient.exact' h)
    obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := hrel
    dsimp only at h1 h2
    rw [map_neg] at h2
    show InSpan (u, v) (realE D)
    by_cases hu : u.2 = 0
    · by_cases hv : v.2 = 0
      · exfalso
        rw [realReflectE_of_snd D hu] at h1
        rw [realReflectE_of_snd D hv] at h2
        exact hp.not_frameRel_conj ⟨α, β, γ, δ, hdet, h1, h2⟩
      · have key := sub_realReflectE D v
        have h2' : realReflectE D v = -(γ • u + δ • v) := by rw [← h2, neg_neg]
        rw [h2'] at key
        have h2v : (2 * v.2) ≠ 0 := mul_ne_zero two_ne_zero hv
        refine ⟨(2 * v.2)⁻¹ * γ, (2 * v.2)⁻¹ * (1 + δ), ?_⟩
        calc realE D = (2 * v.2)⁻¹ • ((2 * v.2) • realE D) := by
              rw [smul_smul, inv_mul_cancel₀ h2v, one_smul]
          _ = (2 * v.2)⁻¹ • (v - -(γ • u + δ • v)) := by rw [key]
          _ = ((2 * v.2)⁻¹ * γ) • (u, v).1 + ((2 * v.2)⁻¹ * (1 + δ)) • (u, v).2 := by
              dsimp only
              module
    · have key := sub_realReflectE D u
      rw [h1] at key
      have h2u : (2 * u.2) ≠ 0 := mul_ne_zero two_ne_zero hu
      refine ⟨(2 * u.2)⁻¹ * (1 - α), -((2 * u.2)⁻¹ * β), ?_⟩
      calc realE D = (2 * u.2)⁻¹ • ((2 * u.2) • realE D) := by
            rw [smul_smul, inv_mul_cancel₀ h2u, one_smul]
        _ = (2 * u.2)⁻¹ • (u - (α • u + β • v)) := by rw [key]
        _ = ((2 * u.2)⁻¹ * (1 - α)) • (u, v).1 + (-((2 * u.2)⁻¹ * β)) • (u, v).2 := by
            dsimp only
            module
  · intro hcont
    obtain ⟨q, hpq, hq1, hq2⟩ := exists_eFrame D a ⟨(u, v), hp⟩ hcont
    have hx : (Quotient.mk'' ⟨(u, v), hp⟩ : RealDomain D a) = Quotient.mk'' q :=
      Quotient.sound' hpq
    rw [hx]
    obtain ⟨⟨e', w⟩, hq⟩ := q
    dsimp only at hq1 hq2
    subst hq1
    show Quotient.mk'' (mapFrame _ (reflectionE D a) (conjFrame _ ⟨(realE D, w), hq⟩)) =
      Quotient.mk'' ⟨(realE D, w), hq⟩
    apply Quotient.sound'
    refine ⟨-1, 0, 0, -1, by norm_num, ?_, ?_⟩
    · show realE D = (-1 : ℝ) • realReflectE D (realE D) + (0 : ℝ) • realReflectE D (-w)
      rw [realReflectE_realE]
      module
    · show w = (0 : ℝ) • realReflectE D (realE D) + (-1 : ℝ) • realReflectE D (-w)
      rw [map_neg, realReflectE_of_snd D hq2]
      module

/-- Each `x_w` is fixed by `σ_𝒟`. -/
theorem sigmaD_planeOfHyperboloid (ha : 0 < a) (w : UpperHyperboloid D) :
    sigmaD D a (planeOfHyperboloid D a ha w) = planeOfHyperboloid D a ha w :=
  (sigmaD_eq_self_iff D a _).mpr ⟨1, 0, by simp [hyperboloidFrame]⟩

/-- `x_w` and `x̄_w` are distinct. -/
theorem conj_planeOfHyperboloid_ne (ha : 0 < a) (w : UpperHyperboloid D) :
    conj _ (planeOfHyperboloid D a ha w) ≠ planeOfHyperboloid D a ha w :=
  conj_ne_self _ _

/-- Lemma 3.2 at the level of oriented planes:
`Fix(σ_𝒟) = ℋ_e ∪ \overline{ℋ_e}`. -/
theorem sigmaD_eq_self_iff_mem (ha : 0 < a) (x : RealDomain D a) :
    sigmaD D a x = x ↔
      x ∈ hyperbolicLocus D a ha ∨ conj _ x ∈ hyperbolicLocus D a ha := by
  constructor
  · intro hx
    induction x using Quotient.inductionOn' with
    | h p =>
    rw [sigmaD_eq_self_iff] at hx
    obtain ⟨q, hpq, hq1, hq2⟩ := exists_eFrame D a p hx
    have hxq : (Quotient.mk'' p : RealDomain D a) = Quotient.mk'' q := Quotient.sound' hpq
    rw [hxq]
    obtain ⟨⟨e', w⟩, hq⟩ := q
    dsimp only at hq1 hq2
    subst hq1
    have hQw : 0 < realFormM D w.1 := by
      have hpos := hq 0 1 (Or.inr one_ne_zero)
      simpa [realFormMtilde_apply, hq2] using hpos
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt (realFormM D w.1) := ⟨_, rfl⟩
    have hcpos : 0 < c := by rw [hc]; exact Real.sqrt_pos.mpr hQw
    have hc0 : c ≠ 0 := hcpos.ne'
    have hsq : c ^ 2 = realFormM D w.1 := by rw [hc]; exact Real.sq_sqrt hQw.le
    have hw₀ : realFormM D (c⁻¹ • w.1) = 1 := by
      rw [QuadraticMap.map_smul, smul_eq_mul, ← hsq]
      field_simp
    have hyz := hw₀
    rw [realFormM_apply] at hyz
    have hn := realVectorNorm_nonneg D (c⁻¹ • w.1).2
    have hne : (c⁻¹ • w.1).1.1 + (c⁻¹ • w.1).1.2 ≠ 0 := by
      intro h0
      have hz : (c⁻¹ • w.1).1.2 = -(c⁻¹ • w.1).1.1 := by linarith
      rw [hz] at hyz
      nlinarith [sq_nonneg (c⁻¹ • w.1).1.1]
    have hw : w = c • hyperboloidVector D (c⁻¹ • w.1) := by
      refine Prod.ext ?_ ?_
      · simp [hyperboloidVector, smul_smul, mul_inv_cancel₀ hc0]
      · simp [hyperboloidVector, hq2]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right
      have hw₁ : realFormM D (-(c⁻¹ • w.1)) = 1 := by rw [QuadraticMap.map_neg, hw₀]
      have ht₁ : 0 < (-(c⁻¹ • w.1)).1.1 + (-(c⁻¹ • w.1)).1.2 := by
        simp only [Prod.fst_neg, Prod.snd_neg]
        linarith
      refine ⟨⟨-(c⁻¹ • w.1), hw₁, ht₁⟩, ?_⟩
      apply Quotient.sound'
      refine ⟨1, 0, 0, c, by simpa using hcpos, by simp [hyperboloidFrame, conjFrame], ?_⟩
      show -w = (0 : ℝ) • realE D + c • hyperboloidVector D (-(c⁻¹ • w.1))
      conv_lhs => rw [hw]
      simp [hyperboloidVector]
    · left
      refine ⟨⟨c⁻¹ • w.1, hw₀, hpos⟩, ?_⟩
      apply Quotient.sound'
      refine ⟨1, 0, 0, c, by simpa using hcpos, by simp [hyperboloidFrame], ?_⟩
      show w = (0 : ℝ) • realE D + c • hyperboloidVector D (c⁻¹ • w.1)
      conv_lhs => rw [hw]
      simp
  · rintro (⟨w, rfl⟩ | ⟨w, hw⟩)
    · exact sigmaD_planeOfHyperboloid D a ha w
    · have hx : x = conj _ (planeOfHyperboloid D a ha w) := by rw [hw, conj_conj]
      rw [hx, sigmaD_conj, sigmaD_planeOfHyperboloid]

end Concrete

end RealLocus
