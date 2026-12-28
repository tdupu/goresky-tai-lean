import RealDomain
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
# The two components `𝒟^±` of the real domain

`latex/real-locus/gt-short.tex`, §1.1 ("Domain"): the manifold `𝒟` of oriented
positive definite planes in `M̃_ℝ` has two components `𝒟^±`, exchanged by
`x ↦ x̄`; the sheet is chosen so that `x_w ∈ 𝒟^+`. Lemma 3.2 (`lem:sigma`):
`σ_𝒟` preserves `𝒟^+` and `Fix(σ_𝒟) ∩ 𝒟^+ = ℋ_e`. Lemma 3.1(4)
(`lem:grading`, item `g-plus`) uses that a reflection in a positive vector
exchanges `𝒟^±`.

## The orientation invariant

Let `P₀ = ℝe ⊕ ℝf` with `f = (y, z, x) = (1, 1, 0)`, a positive definite
plane; its orthogonal complement `{t = 0, y + z = 0}` is negative
semidefinite. For a frame `(u, v)` put
`planeDet (u, v) = t(u) (y+z)(v) - (y+z)(u) t(v)`,
the determinant of the projection of the frame to `P₀` in the coordinates
`(t, y + z)`. On a positive frame it is nonzero (a combination killed by the
projection has `Q ≤ 0`); under `GL₂⁺` it is multiplied by a positive
determinant; orientation reversal changes its sign. So
`𝒟^+ = {planeDet > 0}` and `𝒟^- = {planeDet < 0}` are well defined, open,
disjoint, cover `𝒟`, and are exchanged by `x ↦ x̄`.

## Connectedness

The linear maps `squeeze λ` (`0 ≤ λ ≤ 1`) shrink the component of a vector
in `P₀^⊥` by `λ`; they do not decrease `Q`, so they map positive frames to
positive frames, and they do not change `planeDet`. At `λ = 0` every frame
lands in `P₀`, where all frames with `planeDet > 0` define one oriented
plane. Hence `𝒟^+` is path connected, and, being clopen, it is the connected
component of each of its points (`connectedComponent_eq_domainPlus`).

## Main declarations

* `planeDet`, `domainPlus`, `domainMinus`: the invariant and `𝒟^±`.
* `isOpen_domainPlus`, `isOpen_domainMinus`, `domainPlus_union_domainMinus`,
  `disjoint_domainPlus_domainMinus`, `conj_mem_domainPlus_iff`.
* `isPathConnected_domainPlus`, `isPathConnected_domainMinus`,
  `connectedComponent_eq_domainPlus`, `connectedComponent_eq_domainMinus`.
* `hyperbolicLocus_subset_domainPlus`, `conj_hyperbolicLocus_subset_domainMinus`.
* `sigmaD_mem_domainPlus_iff`, `fix_sigmaD_inter_domainPlus` (Lemma 3.2, last claims).
* `plusStabilizer`: the isometries preserving `𝒟^+`, a subgroup;
  `mapsTo_domainPlus_or_domainMinus`: every isometry preserves or exchanges `𝒟^±`.
* `reflectionIso_smul_mk`: the reflection in the first vector of a positive
  frame reverses the orientation of that plane;
  `positiveReflection_smul_mem_domainPlus_iff`: the reflection in any vector
  with `Q̃(u) > 0` exchanges `𝒟^±`; `reflectionE_smul_mem_domainPlus_iff`.

## Next work

* Full Lemma 3.1(4): `G(ℝ)_+ = {Ns > 0}` needs a reflection in a negative
  vector to preserve `𝒟^±` (the same squeezing argument with a negative
  vector does not apply directly; use the factorisation of `Ad g` into
  reflections) and the spinor-norm formula `Ns(λu₁⋯u₂ₘ) = λ²∏Q(uᵢ)`.
* The quadric model and the complex structure (task 4 of the dispatch).
-/

namespace RealLocus

open OrientedPositivePlanes

section GenericReflection

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-- The reflection in a vector of nonzero norm, as an element of `isometryGroup Q`. -/
noncomputable def reflectionIso (u : V) [Invertible (Q u)] : isometryGroup Q :=
  ⟨TauCeti.QuadraticMap.reflection Q u,
    (mem_isometryGroup Q).mpr
      (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp
        (TauCeti.QuadraticMap.reflection_mem_orthogonalGroup Q u))⟩

/-- The reflection in the first vector `u` of a positive frame `(u, v)` reverses the
orientation of the plane: `r_u x = x̄`. -/
theorem reflectionIso_smul_mk (p : PositiveFrame Q) [Invertible (Q p.1.1)] :
    reflectionIso Q p.1.1 • (Quotient.mk'' p : OrientedPositivePlanes Q) =
      conj Q (Quotient.mk'' p) := by
  rw [smul_mk, conj_mk]
  apply Quotient.sound'
  show FrameRel (mapFrame Q (reflectionIso Q p.1.1) p).1 (conjFrame Q p).1
  apply FrameRel.symm
  refine ⟨-1, 0, -(⅟(Q p.1.1) * QuadraticMap.polar Q p.1.1 p.1.2), -1, by norm_num, ?_, ?_⟩
  · show TauCeti.QuadraticMap.reflection Q p.1.1 p.1.1 = (-1 : ℝ) • p.1.1 + (0 : ℝ) • -p.1.2
    rw [TauCeti.QuadraticMap.reflection_apply_self]
    module
  · show TauCeti.QuadraticMap.reflection Q p.1.1 p.1.2 =
      -(⅟(Q p.1.1) * QuadraticMap.polar Q p.1.1 p.1.2) • p.1.1 + (-1 : ℝ) • -p.1.2
    rw [TauCeti.QuadraticMap.reflection_apply]
    module

end GenericReflection

namespace Concrete

variable (D : Datum) (a : ℚ)

/-! ### The invariant -/

/-- `planeDet (u, v) = t(u)·(y+z)(v) - (y+z)(u)·t(v)`: the orientation of the projection of
the frame to the positive plane `ℝe ⊕ ℝ(1,1,0)`. -/
def planeDet (p : RealMtilde D × RealMtilde D) : ℝ :=
  p.1.2 * (p.2.1.1.1 + p.2.1.1.2) - (p.1.1.1.1 + p.1.1.1.2) * p.2.2

theorem continuous_planeDet : Continuous (planeDet D) := by
  unfold planeDet
  fun_prop

/-- A vector with `t = 0` and `y + z = 0` has `Q̃ ≤ 0`. -/
theorem realFormMtilde_nonpos_of_proj_eq_zero {w : RealMtilde D} (ht : w.2 = 0)
    (hyz : w.1.1.1 + w.1.1.2 = 0) : realFormMtilde D a w ≤ 0 := by
  rw [realFormMtilde_apply, realFormM_apply, ht]
  have hz : w.1.1.2 = -w.1.1.1 := by linarith
  rw [hz]
  nlinarith [realVectorNorm_nonneg D w.1.2, sq_nonneg w.1.1.1]

theorem combo_snd (s r : ℝ) (u v : RealMtilde D) : (s • u + r • v).2 = s * u.2 + r * v.2 := by
  simp

theorem combo_time (s r : ℝ) (u v : RealMtilde D) :
    (s • u + r • v).1.1.1 + (s • u + r • v).1.1.2 =
      s * (u.1.1.1 + u.1.1.2) + r * (v.1.1.1 + v.1.1.2) := by
  simp
  ring

/-- `planeDet` does not vanish on a positive frame. -/
theorem planeDet_ne_zero (p : PositiveFrame (realFormMtilde D a)) : planeDet D p.1 ≠ 0 := by
  obtain ⟨⟨u, v⟩, hp⟩ := p
  intro h0
  simp only [planeDet] at h0
  set tu := u.2
  set tv := v.2
  set Tu := u.1.1.1 + u.1.1.2
  set Tv := v.1.1.1 + v.1.1.2
  -- find `(s, r) ≠ 0` with `s • u + r • v` in the kernel of the projection
  have key : ∃ s r : ℝ, (s ≠ 0 ∨ r ≠ 0) ∧ s * tu + r * tv = 0 ∧ s * Tu + r * Tv = 0 := by
    by_cases h1 : tu = 0 ∧ tv = 0
    · by_cases h2 : Tu = 0 ∧ Tv = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h1.1]; ring, by rw [h2.1]; ring⟩
      · refine ⟨Tv, -Tu, ?_, ?_, by ring⟩
        · by_contra hc
          push Not at hc
          exact h2 ⟨by linarith [hc.2], hc.1⟩
        · rw [h1.1, h1.2]; ring
    · refine ⟨tv, -tu, ?_, by ring, by linarith⟩
      by_contra hc
      push Not at hc
      exact h1 ⟨by linarith [hc.2], hc.1⟩
  obtain ⟨s, r, hsr, h1, h2⟩ := key
  have hpos := hp s r hsr
  have hle := realFormMtilde_nonpos_of_proj_eq_zero D a (w := s • u + r • v)
    (by rw [combo_snd]; exact h1) (by rw [combo_time]; exact h2)
  exact absurd hpos (not_lt.mpr hle)

/-- Under the frame relation `planeDet` is multiplied by `αδ - βγ`. -/
theorem planeDet_of_eq {p q : RealMtilde D × RealMtilde D} {α β γ δ : ℝ}
    (h1 : q.1 = α • p.1 + β • p.2) (h2 : q.2 = γ • p.1 + δ • p.2) :
    planeDet D q = (α * δ - β * γ) * planeDet D p := by
  simp only [planeDet, h1, h2, combo_snd, combo_time]
  ring

theorem planeDet_pos_iff_of_frameRel {p q : RealMtilde D × RealMtilde D} (h : FrameRel p q) :
    0 < planeDet D q ↔ 0 < planeDet D p := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  rw [planeDet_of_eq D h1 h2]
  exact mul_pos_iff_of_pos_left hdet

theorem planeDet_neg_iff_of_frameRel {p q : RealMtilde D × RealMtilde D} (h : FrameRel p q) :
    planeDet D q < 0 ↔ planeDet D p < 0 := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  rw [planeDet_of_eq D h1 h2]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    nlinarith

theorem planeDet_conjFrame (p : PositiveFrame (realFormMtilde D a)) :
    planeDet D (conjFrame _ p).1 = -planeDet D p.1 := by
  show planeDet D (p.1.1, -p.1.2) = _
  simp only [planeDet, Prod.snd_neg, Prod.fst_neg]
  ring

/-! ### The components -/

/-- `x ∈ 𝒟^+`: the oriented plane projects to `ℝe ⊕ ℝ(1,1,0)` with positive orientation. -/
def IsPlus (x : RealDomain D a) : Prop :=
  Quotient.liftOn' x (fun p => 0 < planeDet D p.1) (by
    intro p q h
    exact propext (planeDet_pos_iff_of_frameRel D h).symm)

/-- `x ∈ 𝒟^-`. -/
def IsMinus (x : RealDomain D a) : Prop :=
  Quotient.liftOn' x (fun p => planeDet D p.1 < 0) (by
    intro p q h
    exact propext (planeDet_neg_iff_of_frameRel D h).symm)

/-- `𝒟^+`. -/
def domainPlus : Set (RealDomain D a) := {x | IsPlus D a x}

/-- `𝒟^-`. -/
def domainMinus : Set (RealDomain D a) := {x | IsMinus D a x}

theorem mk_mem_domainPlus (p : PositiveFrame (realFormMtilde D a)) :
    (Quotient.mk'' p : RealDomain D a) ∈ domainPlus D a ↔ 0 < planeDet D p.1 := Iff.rfl

theorem mk_mem_domainMinus (p : PositiveFrame (realFormMtilde D a)) :
    (Quotient.mk'' p : RealDomain D a) ∈ domainMinus D a ↔ planeDet D p.1 < 0 := Iff.rfl

theorem isOpen_domainPlus : IsOpen (domainPlus D a) := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  show IsOpen {p : PositiveFrame (realFormMtilde D a) | 0 < planeDet D p.1}
  exact isOpen_lt continuous_const
    ((continuous_planeDet D).comp continuous_subtypeVal)

theorem isOpen_domainMinus : IsOpen (domainMinus D a) := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  show IsOpen {p : PositiveFrame (realFormMtilde D a) | planeDet D p.1 < 0}
  exact isOpen_lt ((continuous_planeDet D).comp continuous_subtypeVal) continuous_const

theorem disjoint_domainPlus_domainMinus : Disjoint (domainPlus D a) (domainMinus D a) := by
  rw [Set.disjoint_left]
  intro x
  induction x using Quotient.inductionOn with
  | h p =>
    intro h1 h2
    rw [mk_mem_domainPlus] at h1
    rw [mk_mem_domainMinus] at h2
    linarith

theorem domainPlus_union_domainMinus : domainPlus D a ∪ domainMinus D a = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  induction x using Quotient.inductionOn with
  | h p =>
    rcases lt_or_gt_of_ne (planeDet_ne_zero D a p) with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem compl_domainPlus : (domainPlus D a)ᶜ = domainMinus D a := by
  ext x
  constructor
  · intro hx
    have := (domainPlus_union_domainMinus D a).symm ▸ Set.mem_univ x
    exact this.resolve_left hx
  · intro hx h
    exact Set.disjoint_left.mp (disjoint_domainPlus_domainMinus D a) h hx

theorem isClopen_domainPlus : IsClopen (domainPlus D a) :=
  ⟨by rw [← isOpen_compl_iff, compl_domainPlus]; exact isOpen_domainMinus D a,
    isOpen_domainPlus D a⟩

theorem isClopen_domainMinus : IsClopen (domainMinus D a) := by
  rw [← compl_domainPlus]
  exact (isClopen_domainPlus D a).compl

/-- Orientation reversal exchanges `𝒟^±`. -/
theorem conj_mem_domainPlus_iff (x : RealDomain D a) :
    conj _ x ∈ domainPlus D a ↔ x ∈ domainMinus D a := by
  induction x using Quotient.inductionOn with
  | h p =>
    rw [conj_mk, mk_mem_domainPlus, mk_mem_domainMinus, planeDet_conjFrame]
    exact neg_pos

theorem conj_mem_domainMinus_iff (x : RealDomain D a) :
    conj _ x ∈ domainMinus D a ↔ x ∈ domainPlus D a := by
  rw [← conj_mem_domainPlus_iff, conj_conj]

theorem conj_image_domainPlus : conj _ '' domainPlus D a = domainMinus D a := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (conj_mem_domainMinus_iff D a y).mpr hy
  · intro hx
    exact ⟨conj _ x, (conj_mem_domainPlus_iff D a x).mpr hx, conj_conj _ x⟩

/-! ### `ℋ_e ⊆ 𝒟^+` -/

theorem planeOfHyperboloid_mem_domainPlus (ha : 0 < a) (w : UpperHyperboloid D) :
    planeOfHyperboloid D a ha w ∈ domainPlus D a := by
  show 0 < planeDet D (realE D, hyperboloidVector D w.1)
  simp only [planeDet, realE, hyperboloidVector]
  simpa using w.2.2

theorem hyperbolicLocus_subset_domainPlus (ha : 0 < a) :
    hyperbolicLocus D a ha ⊆ domainPlus D a := by
  rintro _ ⟨w, rfl⟩
  exact planeOfHyperboloid_mem_domainPlus D a ha w

theorem conj_hyperbolicLocus_subset_domainMinus (ha : 0 < a) :
    conj _ '' hyperbolicLocus D a ha ⊆ domainMinus D a := by
  rintro _ ⟨x, hx, rfl⟩
  exact (conj_mem_domainMinus_iff D a x).mpr (hyperbolicLocus_subset_domainPlus D a ha hx)

/-! ### Lemma 3.2 -/

/-- `r_e` exchanges `𝒟^±`. -/
theorem reflectionE_smul_mem_domainPlus_iff (x : RealDomain D a) :
    reflectionE D a • x ∈ domainPlus D a ↔ x ∈ domainMinus D a := by
  induction x using Quotient.inductionOn with
  | h p =>
    rw [smul_mk, mk_mem_domainPlus, mk_mem_domainMinus]
    show 0 < planeDet D (realReflectE D p.1.1, realReflectE D p.1.2) ↔ _
    have : planeDet D (realReflectE D p.1.1, realReflectE D p.1.2) = -planeDet D p.1 := by
      simp only [planeDet, realReflectE_apply]
      ring
    rw [this]
    exact neg_pos

/-- `σ_𝒟` preserves `𝒟^+` (Lemma 3.2). -/
theorem sigmaD_mem_domainPlus_iff (x : RealDomain D a) :
    sigmaD D a x ∈ domainPlus D a ↔ x ∈ domainPlus D a := by
  rw [sigmaD, reflectionE_smul_mem_domainPlus_iff, conj_mem_domainMinus_iff]

/-- `Fix(σ_𝒟) ∩ 𝒟^+ = ℋ_e` (Lemma 3.2, last claim). -/
theorem fix_sigmaD_inter_domainPlus (ha : 0 < a) :
    {x | sigmaD D a x = x} ∩ domainPlus D a = hyperbolicLocus D a ha := by
  ext x
  constructor
  · rintro ⟨hfix, hplus⟩
    rcases (sigmaD_eq_self_iff_mem D a ha x).mp hfix with h | h
    · exact h
    · exfalso
      have hm : conj _ (conj _ x) ∈ domainMinus D a :=
        conj_hyperbolicLocus_subset_domainMinus D a ha ⟨_, h, rfl⟩
      rw [conj_conj] at hm
      exact Set.disjoint_left.mp (disjoint_domainPlus_domainMinus D a) hplus hm
  · intro hx
    obtain ⟨w, rfl⟩ := hx
    exact ⟨sigmaD_planeOfHyperboloid D a ha w, planeOfHyperboloid_mem_domainPlus D a ha w⟩

/-! ### Path connectedness -/

/-- Shrink the `P₀^⊥` component of `v` by `λ`, where `P₀ = ℝe ⊕ ℝ(1,1,0)`. -/
noncomputable def squeeze (l : ℝ) (v : RealMtilde D) : RealMtilde D :=
  ((((v.1.1.1 + v.1.1.2) / 2 + l * ((v.1.1.1 - v.1.1.2) / 2),
      (v.1.1.1 + v.1.1.2) / 2 - l * ((v.1.1.1 - v.1.1.2) / 2)), l • v.1.2), v.2)

theorem squeeze_combo (l s r : ℝ) (u v : RealMtilde D) :
    squeeze D l (s • u + r • v) = s • squeeze D l u + r • squeeze D l v := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · simp [squeeze]; ring
  · simp [squeeze]; ring
  · simp only [squeeze, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
    module
  · simp [squeeze]

theorem squeeze_one (v : RealMtilde D) : squeeze D 1 v = v := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl
  · simp [squeeze]; ring
  · simp [squeeze]; ring
  · simp [squeeze]

/-- `Q̃(squeeze λ w) = Q̃(w) + (1 - λ²)((y - z)²/4 + nrd(x))`. -/
theorem realFormMtilde_squeeze (l : ℝ) (w : RealMtilde D) :
    realFormMtilde D a (squeeze D l w) = realFormMtilde D a w +
      (1 - l ^ 2) * (((w.1.1.1 - w.1.1.2) / 2) ^ 2 + realVectorNorm D w.1.2) := by
  simp only [realFormMtilde_apply, realFormM_apply, squeeze]
  rw [QuadraticMap.map_smul, smul_eq_mul]
  ring

theorem le_realFormMtilde_squeeze {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (w : RealMtilde D) :
    realFormMtilde D a w ≤ realFormMtilde D a (squeeze D l w) := by
  rw [realFormMtilde_squeeze]
  have hl : 0 ≤ 1 - l ^ 2 := by nlinarith
  have := realVectorNorm_nonneg D w.1.2
  have := sq_nonneg ((w.1.1.1 - w.1.1.2) / 2)
  nlinarith

theorem planeDet_squeeze (l : ℝ) (p : RealMtilde D × RealMtilde D) :
    planeDet D (squeeze D l p.1, squeeze D l p.2) = planeDet D p := by
  simp only [planeDet, squeeze]
  ring

/-- `squeeze λ`, `λ ∈ [0, 1]`, on positive frames. -/
noncomputable def squeezeFrame (l : unitInterval) (p : PositiveFrame (realFormMtilde D a)) :
    PositiveFrame (realFormMtilde D a) :=
  ⟨(squeeze D l p.1.1, squeeze D l p.1.2), fun s r hsr => by
    show 0 < realFormMtilde D a (s • squeeze D l p.1.1 + r • squeeze D l p.1.2)
    rw [← squeeze_combo]
    exact lt_of_lt_of_le (p.2 s r hsr) (le_realFormMtilde_squeeze D a l.2.1 l.2.2 _)⟩

/-- The vector `f = (1, 1, 0)`. -/
def basepointF : RealMtilde D := (((1, 1), 0), 0)

/-- The frame `(e, f)` of the plane `P₀`. -/
def basepointFrame (ha : 0 < a) : PositiveFrame (realFormMtilde D a) :=
  ⟨(realE D, basepointF D), fun s r hsr => by
    have ha' : (0 : ℝ) < a := Rat.cast_pos.mpr ha
    show 0 < realFormMtilde D a (s • realE D + r • basepointF D)
    simp only [realFormMtilde_apply, realFormM_apply, realE, basepointF]
    simp
    rcases hsr with hs | hr
    · have := sq_pos_of_ne_zero hs
      nlinarith [sq_nonneg r, mul_pos ha' this]
    · have := sq_pos_of_ne_zero hr
      nlinarith [sq_nonneg s, mul_nonneg ha'.le (sq_nonneg s)]⟩

/-- The base point `x₀ ∈ 𝒟^+`: the plane `P₀` oriented by `(e, f)`. -/
def domainBasepoint (ha : 0 < a) : RealDomain D a := Quotient.mk'' (basepointFrame D a ha)

theorem domainBasepoint_mem (ha : 0 < a) : domainBasepoint D a ha ∈ domainPlus D a := by
  show 0 < planeDet D (realE D, basepointF D)
  simp [planeDet, realE, basepointF]

theorem squeezeFrame_zero (ha : 0 < a) (p : PositiveFrame (realFormMtilde D a))
    (hp : 0 < planeDet D p.1) :
    (Quotient.mk'' (squeezeFrame D a 0 p) : RealDomain D a) = domainBasepoint D a ha := by
  apply Quotient.sound'
  show FrameRel (squeeze D 0 p.1.1, squeeze D 0 p.1.2) (realE D, basepointF D)
  apply FrameRel.symm
  refine ⟨p.1.1.2, (p.1.1.1.1.1 + p.1.1.1.1.2) / 2, p.1.2.2,
    (p.1.2.1.1.1 + p.1.2.1.1.2) / 2, ?_, ?_, ?_⟩
  · simp only [planeDet] at hp
    nlinarith
  · refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_ <;>
      simp [squeeze, realE, basepointF]
  · refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_ <;>
      simp [squeeze, realE, basepointF]

theorem continuous_squeeze (v : RealMtilde D) : Continuous fun l : ℝ => squeeze D l v := by
  unfold squeeze
  fun_prop

/-- Each point of `𝒟^+` is joined to the base point inside `𝒟^+`. -/
theorem joinedIn_domainBasepoint (ha : 0 < a) {x : RealDomain D a}
    (hx : x ∈ domainPlus D a) : JoinedIn (domainPlus D a) x (domainBasepoint D a ha) := by
  induction x using Quotient.inductionOn with
  | h p =>
  have hp : 0 < planeDet D p.1 := hx
  let γ : Path (Quotient.mk'' p : RealDomain D a) (domainBasepoint D a ha) :=
    { toFun := fun t => Quotient.mk'' (squeezeFrame D a (unitInterval.symm t) p)
      continuous_toFun := by
        refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
        have hs : Continuous fun t : unitInterval => ((unitInterval.symm t : unitInterval) : ℝ) :=
          continuous_subtypeVal.comp unitInterval.continuous_symm
        exact ((continuous_squeeze D p.1.1).comp hs).prodMk
          ((continuous_squeeze D p.1.2).comp hs)
      source' := by
        show (Quotient.mk'' (squeezeFrame D a (unitInterval.symm 0) p) : RealDomain D a) = _
        rw [unitInterval.symm_zero]
        congr 1
        exact Subtype.ext (Prod.ext (squeeze_one D _) (squeeze_one D _))
      target' := by
        show (Quotient.mk'' (squeezeFrame D a (unitInterval.symm 1) p) : RealDomain D a) = _
        rw [unitInterval.symm_one]
        exact squeezeFrame_zero D a ha p hp }
  refine ⟨γ, fun t => ?_⟩
  show 0 < planeDet D (squeeze D _ p.1.1, squeeze D _ p.1.2)
  rw [planeDet_squeeze]
  exact hp

/-- `𝒟^+` is path connected. -/
theorem isPathConnected_domainPlus (ha : 0 < a) : IsPathConnected (domainPlus D a) :=
  ⟨domainBasepoint D a ha, domainBasepoint_mem D a ha, fun _ hy =>
    (joinedIn_domainBasepoint D a ha hy).symm⟩

/-- `𝒟^-` is path connected. -/
theorem isPathConnected_domainMinus (ha : 0 < a) : IsPathConnected (domainMinus D a) := by
  rw [← conj_image_domainPlus]
  exact (isPathConnected_domainPlus D a ha).image (continuous_conj _)

/-- `𝒟^+` is the connected component of each of its points. -/
theorem connectedComponent_eq_domainPlus (ha : 0 < a) {x : RealDomain D a}
    (hx : x ∈ domainPlus D a) : connectedComponent x = domainPlus D a :=
  Set.Subset.antisymm ((isClopen_domainPlus D a).connectedComponent_subset hx)
    ((isPathConnected_domainPlus D a ha).isConnected.isPreconnected.subset_connectedComponent hx)

/-- `𝒟^-` is the connected component of each of its points. -/
theorem connectedComponent_eq_domainMinus (ha : 0 < a) {x : RealDomain D a}
    (hx : x ∈ domainMinus D a) : connectedComponent x = domainMinus D a :=
  Set.Subset.antisymm ((isClopen_domainMinus D a).connectedComponent_subset hx)
    ((isPathConnected_domainMinus D a ha).isConnected.isPreconnected.subset_connectedComponent hx)

/-! ### Isometries and the components -/

/-- The isometries preserving `𝒟^+` (`G(ℝ)_+` is the preimage of this subgroup under `Ad`). -/
def plusStabilizer : Subgroup (isometryGroup (realFormMtilde D a)) where
  carrier := {g | ∀ x, g • x ∈ domainPlus D a ↔ x ∈ domainPlus D a}
  one_mem' := by
    intro x
    rw [one_smul]
  mul_mem' := by
    intro g h hg hh x
    show (g * h) • x ∈ domainPlus D a ↔ _
    rw [mul_smul, hg, hh]
  inv_mem' := by
    intro g hg x
    rw [← hg, smul_inv_smul]

/-- Mapping `𝒟^+` into itself suffices to lie in `plusStabilizer`. -/
theorem mem_plusStabilizer_iff (g : isometryGroup (realFormMtilde D a)) :
    g ∈ plusStabilizer D a ↔ ∀ x ∈ domainPlus D a, g • x ∈ domainPlus D a := by
  constructor
  · intro hg x hx
    exact (hg x).mpr hx
  · intro hg x
    refine ⟨fun hgx => ?_, hg x⟩
    by_contra hx
    have hxm : x ∈ domainMinus D a := by rw [← compl_domainPlus]; exact hx
    have h1 := hg _ ((conj_mem_domainPlus_iff D a x).mpr hxm)
    rw [← conj_smul, conj_mem_domainPlus_iff] at h1
    exact Set.disjoint_left.mp (disjoint_domainPlus_domainMinus D a) hgx h1

/-- Every isometry maps `𝒟^+` into `𝒟^+` or into `𝒟^-`. -/
theorem mapsTo_domainPlus_or_domainMinus (ha : 0 < a) (g : isometryGroup (realFormMtilde D a)) :
    (∀ x ∈ domainPlus D a, g • x ∈ domainPlus D a) ∨
      (∀ x ∈ domainPlus D a, g • x ∈ domainMinus D a) := by
  have hc : IsPreconnected ((fun x => g • x) '' domainPlus D a) :=
    (isPathConnected_domainPlus D a ha).isConnected.isPreconnected.image _
      (continuous_smul_const _ g).continuousOn
  rcases hc.subset_or_subset (isOpen_domainPlus D a) (isOpen_domainMinus D a)
      (disjoint_domainPlus_domainMinus D a)
      (by rw [domainPlus_union_domainMinus]; exact Set.subset_univ _) with h | h
  · exact Or.inl fun x hx => h ⟨x, hx, rfl⟩
  · exact Or.inr fun x hx => h ⟨x, hx, rfl⟩

/-- A vector `u` with `Q̃(u) > 0` is the first vector of a positive frame. -/
theorem exists_positiveFrame_fst (ha : 0 < a) (u : RealMtilde D)
    (hu : 0 < realFormMtilde D a u) :
    ∃ p : PositiveFrame (realFormMtilde D a), p.1.1 = u := by
  have ha' : (0 : ℝ) < a := Rat.cast_pos.mpr ha
  set α : ℝ := 2 * a * u.2
  set β : ℝ := -(u.1.1.1 + u.1.1.2)
  set v : RealMtilde D := α • basepointF D + β • realE D
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hc
    push Not at hc
    have ht : u.2 = 0 := by
      have : 2 * (a : ℝ) * u.2 = 0 := hc.1
      have h2a : 2 * (a : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp this).resolve_left h2a
    have hT : u.1.1.1 + u.1.1.2 = 0 := by linarith [hc.2]
    exact absurd hu (not_lt.mpr (realFormMtilde_nonpos_of_proj_eq_zero D a ht hT))
  have hQ : ∀ s r : ℝ, realFormMtilde D a (s • u + r • v) =
      s ^ 2 * realFormMtilde D a u + r ^ 2 * (α ^ 2 + a * β ^ 2) := by
    intro s r
    have hx : (s • u + r • v).1.2 = s • u.1.2 := by simp [v, basepointF, realE]
    simp only [realFormMtilde_apply, realFormM_apply, hx]
    rw [QuadraticMap.map_smul, smul_eq_mul]
    simp only [v, basepointF, realE, α, β]
    simp
    ring
  refine ⟨⟨(u, v), fun s r hsr => ?_⟩, rfl⟩
  show 0 < realFormMtilde D a (s • u + r • v)
  rw [hQ]
  have hv : 0 < α ^ 2 + a * β ^ 2 := by
    rcases hαβ with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [mul_nonneg ha'.le (sq_nonneg β)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg α, mul_pos ha' this]
  rcases hsr with hs | hr
  · have := sq_pos_of_ne_zero hs
    nlinarith [mul_pos this hu, sq_nonneg r, mul_nonneg (sq_nonneg r) hv.le]
  · have := sq_pos_of_ne_zero hr
    nlinarith [mul_pos this hv, mul_nonneg (sq_nonneg s) hu.le]

/-- The reflection in a vector with `Q̃(u) > 0`. -/
noncomputable def positiveReflection (u : RealMtilde D) (hu : 0 < realFormMtilde D a u) :
    isometryGroup (realFormMtilde D a) :=
  letI : Invertible (realFormMtilde D a u) := invertibleOfNonzero hu.ne'
  reflectionIso (realFormMtilde D a) u

/-- The reflection in a vector with `Q̃(u) > 0` exchanges `𝒟^±` (the step of Lemma 3.1(4) for
positive vectors). -/
theorem positiveReflection_smul_mem_domainPlus_iff (ha : 0 < a) (u : RealMtilde D)
    (hu : 0 < realFormMtilde D a u) (x : RealDomain D a) :
    positiveReflection D a u hu • x ∈ domainPlus D a ↔ x ∈ domainMinus D a := by
  set g := positiveReflection D a u hu
  -- `g` reverses the orientation of a plane through `u`
  obtain ⟨p, hpu⟩ := exists_positiveFrame_fst D a ha u hu
  have hflip : ∀ y : RealDomain D a, (y = Quotient.mk'' p ∨ y = conj _ (Quotient.mk'' p)) →
      g • y = conj _ y := by
    have h0 : g • (Quotient.mk'' p : RealDomain D a) = conj _ (Quotient.mk'' p) := by
      let _ : Invertible (realFormMtilde D a p.1.1) := invertibleOfNonzero (hpu ▸ hu.ne')
      have := reflectionIso_smul_mk (realFormMtilde D a) p
      subst hpu
      exact this
    rintro y (rfl | rfl)
    · exact h0
    · rw [← conj_smul, h0]
  -- so `g` does not map `𝒟^+` into `𝒟^+`
  have hswap : ∀ x ∈ domainPlus D a, g • x ∈ domainMinus D a := by
    rcases mapsTo_domainPlus_or_domainMinus D a ha g with h | h
    · exfalso
      have hy : ∃ y, (y = Quotient.mk'' p ∨ y = conj _ (Quotient.mk'' p)) ∧
          y ∈ domainPlus D a := by
        by_cases hp : (Quotient.mk'' p : RealDomain D a) ∈ domainPlus D a
        · exact ⟨_, Or.inl rfl, hp⟩
        · refine ⟨_, Or.inr rfl, (conj_mem_domainPlus_iff D a _).mpr ?_⟩
          rw [← compl_domainPlus]
          exact hp
      obtain ⟨y, hy, hyp⟩ := hy
      have h1 := h y hyp
      rw [hflip y hy, conj_mem_domainPlus_iff] at h1
      exact Set.disjoint_left.mp (disjoint_domainPlus_domainMinus D a) hyp h1
    · exact h
  constructor
  · intro hgx
    by_contra hx
    have hxp : x ∈ domainPlus D a := by
      by_contra hxp
      exact hx (by rw [← compl_domainPlus]; exact hxp)
    exact Set.disjoint_left.mp (disjoint_domainPlus_domainMinus D a) hgx (hswap x hxp)
  · intro hx
    have h1 := hswap _ ((conj_mem_domainPlus_iff D a x).mpr hx)
    rw [← conj_smul, conj_mem_domainMinus_iff] at h1
    exact h1

/-- A reflection in a positive vector does not preserve `𝒟^+`. -/
theorem positiveReflection_not_mem_plusStabilizer (ha : 0 < a) (u : RealMtilde D)
    (hu : 0 < realFormMtilde D a u) : positiveReflection D a u hu ∉ plusStabilizer D a := by
  intro h
  have h1 := (h (domainBasepoint D a ha)).mpr (domainBasepoint_mem D a ha)
  rw [positiveReflection_smul_mem_domainPlus_iff D a ha] at h1
  exact Set.disjoint_left.mp (disjoint_domainPlus_domainMinus D a)
    (domainBasepoint_mem D a ha) h1

end Concrete

end RealLocus

#print axioms RealLocus.reflectionIso_smul_mk
#print axioms RealLocus.Concrete.domainPlus_union_domainMinus
#print axioms RealLocus.Concrete.isOpen_domainPlus
#print axioms RealLocus.Concrete.conj_mem_domainPlus_iff
#print axioms RealLocus.Concrete.fix_sigmaD_inter_domainPlus
#print axioms RealLocus.Concrete.sigmaD_mem_domainPlus_iff
#print axioms RealLocus.Concrete.connectedComponent_eq_domainPlus
#print axioms RealLocus.Concrete.connectedComponent_eq_domainMinus
#print axioms RealLocus.Concrete.mem_plusStabilizer_iff
#print axioms RealLocus.Concrete.positiveReflection_smul_mem_domainPlus_iff
#print axioms RealLocus.Concrete.positiveReflection_not_mem_plusStabilizer
