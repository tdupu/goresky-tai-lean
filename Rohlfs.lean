import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# An abstract fixed-point decomposition (Rohlfs)

This file formalizes `latex/real-locus/gt-short.tex`, Lemma `lem:rohlfs`
(section "An abstract fixed-point decomposition").

A group `Δ` acts on a space `X`, `θ` is an involutive endomorphism (hence
automorphism) of `Δ`, and `τ` is an involution of `X` with
`τ (δ • x) = θ δ • τ x`. The manuscript asks for a complex manifold and an
antiholomorphic `τ`; only the underlying topology is used, so we work with a
continuous involution of a locally compact Hausdorff space (every manifold is
such a space). The action is assumed free and properly discontinuous in the
sense of Mathlib's `ProperlyDiscontinuousSMul`.

Nonabelian `H¹(θ, Δ)` is defined directly: a cocycle is `γ` with
`γ θ(γ) = 1`, and `γ ∼ θ(δ) γ δ⁻¹`. (Tau Ceti's `NonabelianH1` is phrased for
continuous cocycles of a topological group acting on another and uses the
relation `γ' = a⁻¹ γ θ(a)`; the two agree via `a = θ(δ)⁻¹`, but the direct
definition matches the manuscript literally.)

## Main results

* `RohlfsData.isCocycle_of_nonempty`, `RohlfsData.twistedTau_involutive`,
  `RohlfsData.fixedPoints_twistedTau`: item (1).
* `RohlfsData.fixedPoints_tauBar_eq_iUnion`,
  `RohlfsData.classPiece_pairwise_disjoint`: item (2).
* `RohlfsData.isClopen_piece`, `RohlfsData.pieceMap_isEmbedding`,
  `RohlfsData.range_pieceMap`, `RohlfsData.pieceHomeomorph`: item (3).
-/

namespace RealLocus.Rohlfs

open Topology

/-- The data of `lem:rohlfs`: an involutive endomorphism `θ` of `Δ` and an
involution `τ` of `X` that is `θ`-equivariant. -/
structure RohlfsData (Δ X : Type*) [Group Δ] [MulAction Δ X] where
  /-- The involutive automorphism of `Δ`. -/
  θ : Δ →* Δ
  θ_θ : ∀ δ, θ (θ δ) = δ
  /-- The involution of `X`. -/
  τ : X → X
  τ_τ : ∀ x, τ (τ x) = x
  τ_smul : ∀ (δ : Δ) (x : X), τ (δ • x) = θ δ • τ x

namespace RohlfsData

variable {Δ X : Type*} [Group Δ] [MulAction Δ X] (S : RohlfsData Δ X)

/-! ### Cocycles and nonabelian `H¹` -/

/-- `γ` is a cocycle if `γ θ(γ) = 1`. -/
def IsCocycle (γ : Δ) : Prop := γ * S.θ γ = 1

/-- The twisted relation `γ' = θ(δ) γ δ⁻¹`. -/
def Cohomologous (γ γ' : Δ) : Prop := ∃ δ : Δ, γ' = S.θ δ * γ * δ⁻¹

theorem cohomologous_refl (γ : Δ) : S.Cohomologous γ γ := ⟨1, by simp⟩

theorem cohomologous_symm {γ γ' : Δ} (h : S.Cohomologous γ γ') :
    S.Cohomologous γ' γ := by
  obtain ⟨δ, rfl⟩ := h
  exact ⟨δ⁻¹, by simp [mul_assoc]⟩

theorem cohomologous_trans {γ γ' γ'' : Δ} (h : S.Cohomologous γ γ')
    (h' : S.Cohomologous γ' γ'') : S.Cohomologous γ γ'' := by
  obtain ⟨δ, rfl⟩ := h
  obtain ⟨δ', rfl⟩ := h'
  exact ⟨δ' * δ, by simp [mul_assoc]⟩

/-- The cocycles. -/
def Cocycles : Type _ := {γ : Δ // S.IsCocycle γ}

/-- Cohomology of cocycles. -/
instance cohomSetoid : Setoid S.Cocycles where
  r γ γ' := S.Cohomologous γ.1 γ'.1
  iseqv := ⟨fun γ => S.cohomologous_refl γ.1, fun h => S.cohomologous_symm h,
    fun h h' => S.cohomologous_trans h h'⟩

/-- Nonabelian cohomology `H¹(θ, Δ)`: cocycles modulo `γ ∼ θ(δ) γ δ⁻¹`. -/
def H1 : Type _ := Quotient S.cohomSetoid

/-! ### Twisted fixed sets and twisted centralizers -/

/-- `X^(γ) = {x : τ x = γ x}`. -/
def twistedFixed (γ : Δ) : Set X := {x | S.τ x = γ • x}

/-- `Δ_γ = {δ : θ(δ) γ δ⁻¹ = γ}`. -/
def twistedCentralizer (γ : Δ) : Subgroup Δ where
  carrier := {δ | S.θ δ * γ * δ⁻¹ = γ}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul, mul_inv_rev] at *
    calc S.θ a * S.θ b * γ * (b⁻¹ * a⁻¹) = S.θ a * (S.θ b * γ * b⁻¹) * a⁻¹ := by
          simp [mul_assoc]
      _ = γ := by rw [hb, ha]
  inv_mem' := by
    intro a ha
    have h : S.θ a * γ = γ * a := mul_inv_eq_iff_eq_mul.1 ha
    show S.θ a⁻¹ * γ * a⁻¹⁻¹ = γ
    rw [map_inv, inv_inv, mul_assoc, ← h, inv_mul_cancel_left]

theorem mem_twistedCentralizer_iff {γ δ : Δ} :
    δ ∈ S.twistedCentralizer γ ↔ S.θ δ * γ = γ * δ :=
  mul_inv_eq_iff_eq_mul

/-- `Δ_γ` acts on `X^(γ)`. -/
instance twistedAction (γ : Δ) :
    MulAction (S.twistedCentralizer γ) (S.twistedFixed γ) where
  smul δ x := ⟨(δ : Δ) • (x : X), by
    have hδ := (S.mem_twistedCentralizer_iff).1 δ.2
    have hx : S.τ x = γ • (x : X) := x.2
    change S.τ ((δ : Δ) • (x : X)) = γ • (δ : Δ) • (x : X)
    rw [S.τ_smul, hx, smul_smul, hδ, mul_smul]⟩
  one_smul x := Subtype.ext (one_smul Δ (x : X))
  mul_smul a b x := Subtype.ext (mul_smul (a : Δ) (b : Δ) (x : X))

@[simp]
theorem coe_twistedAction_smul (γ : Δ) (δ : S.twistedCentralizer γ)
    (x : S.twistedFixed γ) : ((δ • x : S.twistedFixed γ) : X) = (δ : Δ) • (x : X) :=
  rfl

/-- The twisted involution `x ↦ γ⁻¹ τ(x)`. -/
def twistedTau (γ : Δ) (x : X) : X := γ⁻¹ • S.τ x

/-! ### Item (1) -/

/-- If `X^(γ)` is nonempty, then `γ` is a cocycle (`lem:rohlfs`(1)). -/
theorem isCocycle_of_nonempty
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1)
    {γ : Δ} (hne : (S.twistedFixed γ).Nonempty) : S.IsCocycle γ := by
  obtain ⟨x, hx⟩ := hne
  have hx' : S.τ x = γ • x := hx
  have h1 : (S.θ γ * γ) • x = x := by
    have := S.τ_τ x
    rw [hx', S.τ_smul, hx', smul_smul] at this
    exact this
  have h2 : S.θ γ * γ = 1 := hfree _ x h1
  -- conjugate by `γ`
  unfold IsCocycle
  have : S.θ γ = γ⁻¹ := eq_inv_of_mul_eq_one_left h2
  rw [this, mul_inv_cancel]

/-- For a cocycle, `γ⁻¹ τ` is an involution (`lem:rohlfs`(1)). -/
theorem twistedTau_involutive {γ : Δ} (hγ : S.IsCocycle γ) :
    Function.Involutive (S.twistedTau γ) := by
  intro x
  unfold twistedTau
  rw [S.τ_smul, S.τ_τ, smul_smul, map_inv]
  have : S.θ γ = γ⁻¹ := eq_inv_of_mul_eq_one_right hγ
  rw [this, inv_inv, inv_mul_cancel, one_smul]

/-- The fixed set of `γ⁻¹ τ` is `X^(γ)` (`lem:rohlfs`(1)). -/
theorem fixedPoints_twistedTau (γ : Δ) :
    Function.fixedPoints (S.twistedTau γ) = S.twistedFixed γ := by
  ext x
  change γ⁻¹ • S.τ x = x ↔ S.τ x = γ • x
  constructor
  · intro h
    calc S.τ x = γ • γ⁻¹ • S.τ x := (smul_inv_smul γ _).symm
      _ = γ • x := by rw [h]
  · intro h
    rw [h, inv_smul_smul]

/-! ### The quotient and the descended involution -/

variable (Δ X) in
/-- The orbit space `Δ \ X`. -/
abbrev Quot' : Type _ := MulAction.orbitRel.Quotient Δ X

variable (Δ) in
/-- The quotient map `X → Δ \ X`. -/
abbrev qmk (x : X) : Quot' Δ X := Quotient.mk (MulAction.orbitRel Δ X) x

/-- The descended involution `τ̄` of `Δ \ X`. -/
def tauBar : Quot' Δ X → Quot' Δ X :=
  Quotient.map S.τ (by
    rintro x y ⟨δ, rfl⟩
    exact ⟨S.θ δ, (S.τ_smul δ y).symm⟩)

@[simp]
theorem tauBar_qmk (x : X) : S.tauBar (qmk Δ x) = qmk Δ (S.τ x) := rfl

theorem qmk_eq_qmk_iff {x y : X} : qmk Δ x = qmk Δ y ↔ ∃ δ : Δ, δ • y = x :=
  Quotient.eq''

theorem tauBar_involutive : Function.Involutive S.tauBar := by
  rintro ⟨x⟩
  exact congrArg (qmk Δ) (S.τ_τ x)

/-- The image of `X^(γ)` in `Δ \ X`. -/
def piece (γ : Δ) : Set (Quot' Δ X) := qmk Δ '' S.twistedFixed γ

theorem smul_mem_twistedFixed {γ : Δ} {x : X} (hx : x ∈ S.twistedFixed γ) (δ : Δ) :
    δ • x ∈ S.twistedFixed (S.θ δ * γ * δ⁻¹) := by
  change S.τ (δ • x) = (S.θ δ * γ * δ⁻¹) • δ • x
  rw [S.τ_smul, hx, smul_smul, smul_smul, inv_mul_cancel_right]

/-- Freeness forces the twisted equation to determine `γ`. -/
theorem eq_of_smul_mem
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1)
    {γ γ' δ : Δ} {x : X} (hx : x ∈ S.twistedFixed γ)
    (hδx : δ • x ∈ S.twistedFixed γ') : γ' = S.θ δ * γ * δ⁻¹ := by
  have h1 : S.τ (δ • x) = γ' • δ • x := hδx
  rw [S.τ_smul, (hx : S.τ x = γ • x), smul_smul, smul_smul] at h1
  have h2 : ((γ' * δ)⁻¹ * (S.θ δ * γ)) • x = x := by
    rw [mul_smul, h1, inv_smul_smul]
  have h3 := hfree _ x h2
  rw [inv_mul_eq_one] at h3
  rw [← h3, mul_inv_cancel_right]

theorem piece_eq_of_cohomologous {γ γ' : Δ} (h : S.Cohomologous γ γ') :
    S.piece γ = S.piece γ' := by
  obtain ⟨δ, rfl⟩ := h
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨δ • x, S.smul_mem_twistedFixed hx δ, (qmk_eq_qmk_iff (Δ := Δ)).2 ⟨δ, rfl⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨δ⁻¹ • x, ?_, (qmk_eq_qmk_iff (Δ := Δ)).2 ⟨δ⁻¹, rfl⟩⟩
    have := S.smul_mem_twistedFixed hx δ⁻¹
    simpa [mul_assoc] using this

theorem cohomologous_of_not_disjoint
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1)
    {γ γ' : Δ} (h : ¬ Disjoint (S.piece γ) (S.piece γ')) : S.Cohomologous γ γ' := by
  rw [Set.not_disjoint_iff] at h
  obtain ⟨_, ⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩ := h
  obtain ⟨δ, rfl⟩ := (qmk_eq_qmk_iff (Δ := Δ)).1 hxy.symm
  exact S.cohomologous_symm ⟨δ, S.eq_of_smul_mem hfree hy hx⟩

/-- Pieces of two cocycles either coincide or are disjoint. -/
theorem piece_eq_or_disjoint
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1) (γ γ' : Δ) :
    S.piece γ = S.piece γ' ∨ Disjoint (S.piece γ) (S.piece γ') := by
  by_cases h : Disjoint (S.piece γ) (S.piece γ')
  · exact Or.inr h
  · exact Or.inl (S.piece_eq_of_cohomologous (S.cohomologous_of_not_disjoint hfree h))

/-! ### Item (2) -/

/-- The piece attached to a cohomology class. -/
def classPiece (c : S.H1) : Set (Quot' Δ X) :=
  Quotient.liftOn c (fun γ => S.piece γ.1) (fun _ _ h => S.piece_eq_of_cohomologous h)

@[simp]
theorem classPiece_mk (γ : S.Cocycles) :
    S.classPiece (Quotient.mk _ γ) = S.piece γ.1 := rfl

theorem piece_subset_fixedPoints (γ : Δ) :
    S.piece γ ⊆ Function.fixedPoints S.tauBar := by
  rintro _ ⟨x, hx, rfl⟩
  change qmk Δ (S.τ x) = qmk Δ x
  rw [(hx : S.τ x = γ • x)]
  exact (qmk_eq_qmk_iff (Δ := Δ)).2 ⟨γ, rfl⟩

/-- `lem:rohlfs`(2), covering: `Fix(τ̄)` is the union over `H¹(θ, Δ)` of
the images of the `X^(γ)`. (Classes with `X^(γ) = ∅` contribute nothing.) -/
theorem fixedPoints_tauBar_eq_iUnion
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1) :
    Function.fixedPoints S.tauBar = ⋃ c : S.H1, S.classPiece c := by
  apply le_antisymm
  · rintro ⟨x⟩ (hx : qmk Δ (S.τ x) = qmk Δ x)
    obtain ⟨γ, hγ⟩ := (qmk_eq_qmk_iff (Δ := Δ)).1 hx
    have hmem : x ∈ S.twistedFixed γ := hγ.symm
    have hcoc : S.IsCocycle γ := S.isCocycle_of_nonempty hfree ⟨x, hmem⟩
    exact Set.mem_iUnion.2 ⟨Quotient.mk _ ⟨γ, hcoc⟩, ⟨x, hmem, rfl⟩⟩
  · refine Set.iUnion_subset fun c => ?_
    induction c using Quotient.inductionOn with
    | h γ => exact S.piece_subset_fixedPoints γ.1

/-- `lem:rohlfs`(2), disjointness: distinct classes have disjoint images. -/
theorem classPiece_pairwise_disjoint
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1) :
    Pairwise (fun c c' => Disjoint (S.classPiece c) (S.classPiece c')) := by
  intro c c' hcc'
  induction c using Quotient.inductionOn with
  | h γ =>
  induction c' using Quotient.inductionOn with
  | h γ' =>
  by_contra h
  exact hcc' (Quotient.sound (S.cohomologous_of_not_disjoint hfree h))

/-! ### Item (3) -/

/-- The map `Δ_γ \ X^(γ) → Δ \ X`. -/
def pieceMap (γ : Δ) :
    MulAction.orbitRel.Quotient (S.twistedCentralizer γ) (S.twistedFixed γ) →
      Quot' Δ X :=
  Quotient.lift (fun x : S.twistedFixed γ => qmk Δ (x : X)) (by
    rintro x y ⟨δ, rfl⟩
    exact (qmk_eq_qmk_iff (Δ := Δ) (X := X)).2 ⟨(δ : Δ), rfl⟩)

theorem pieceMap_mk (γ : Δ) (x : S.twistedFixed γ) :
    S.pieceMap γ (Quotient.mk _ x) = qmk Δ (x : X) := rfl

theorem range_pieceMap (γ : Δ) : Set.range (S.pieceMap γ) = S.piece γ := by
  ext q
  constructor
  · rintro ⟨⟨x⟩, rfl⟩
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩

/-- Injectivity of `Δ_γ \ X^(γ) → Δ \ X`, by freeness. -/
theorem pieceMap_injective
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1) (γ : Δ) :
    Function.Injective (S.pieceMap γ) := by
  rintro ⟨x⟩ ⟨y⟩ (h : qmk Δ (x : X) = qmk Δ (y : X))
  obtain ⟨δ, hδ⟩ := (qmk_eq_qmk_iff (Δ := Δ)).1 h
  have hγ : γ = S.θ δ * γ * δ⁻¹ :=
    S.eq_of_smul_mem hfree y.2 (by rw [hδ]; exact x.2)
  have hδmem : δ ∈ S.twistedCentralizer γ := hγ.symm
  exact Quotient.sound ⟨⟨δ, hδmem⟩, Subtype.ext hδ⟩

variable [TopologicalSpace X]

theorem continuous_pieceMap (γ : Δ) : Continuous (S.pieceMap γ) := by
  unfold pieceMap
  exact Continuous.quotient_lift (continuous_quotient_mk'.comp continuous_subtypeVal) _

variable [T2Space X] [LocallyCompactSpace X] [ContinuousConstSMul Δ X]
  [ProperlyDiscontinuousSMul Δ X]

/-- Near a point of `X^(γ)`, a twisted equation `τ y = γ' y` forces `γ' = γ`. -/
theorem local_uniqueness
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1)
    (hτ : Continuous S.τ) {γ : Δ} {x : X} (hx : x ∈ S.twistedFixed γ) :
    ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ γ' : Δ, S.τ y = γ' • y → γ' = γ := by
  obtain ⟨Ω, hΩ, hsep⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Δ x
  have hs : Continuous (S.twistedTau γ) := (continuous_const_smul γ⁻¹).comp hτ
  have hsx : S.twistedTau γ x = x := by
    have : x ∈ Function.fixedPoints (S.twistedTau γ) := by
      rw [S.fixedPoints_twistedTau]; exact hx
    exact this
  have hsΩ : S.twistedTau γ ⁻¹' Ω ∈ 𝓝 x := by
    have hΩ' : Ω ∈ 𝓝 (S.twistedTau γ x) := by rw [hsx]; exact hΩ
    exact hs.continuousAt.preimage_mem_nhds hΩ'
  refine ⟨Ω ∩ S.twistedTau γ ⁻¹' Ω, Filter.inter_mem hΩ hsΩ, ?_⟩
  intro y hy γ' hγ'
  have hmeet : (((γ⁻¹ * γ') • ·) '' Ω ∩ Ω).Nonempty := by
    refine ⟨(γ⁻¹ * γ') • y, ⟨y, hy.1, rfl⟩, ?_⟩
    have : S.twistedTau γ y = (γ⁻¹ * γ') • y := by
      rw [twistedTau, hγ', mul_smul]
    rw [← this]
    exact hy.2
  have h1 := hsep _ hmeet
  have h2 := hfree _ x h1
  rw [inv_mul_eq_one] at h2
  exact h2.symm

/-- The map `X^(γ) → Fix(τ̄)` is open. -/
theorem isOpenMap_toFixed
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1)
    (hτ : Continuous S.τ) (γ : Δ) :
    IsOpenMap (fun x : S.twistedFixed γ =>
      (⟨qmk Δ (x : X), S.piece_subset_fixedPoints γ ⟨x, x.2, rfl⟩⟩ :
        Function.fixedPoints S.tauBar)) := by
  let V : Set (Quot' Δ X) := Function.fixedPoints S.tauBar
  let q : X → Quot' Δ X := qmk Δ
  have hSW : S.twistedFixed γ ⊆ q ⁻¹' V := fun x hx =>
    S.piece_subset_fixedPoints γ ⟨x, hx, rfl⟩
  let i : S.twistedFixed γ → (q ⁻¹' V) := Set.inclusion hSW
  have hRi : IsOpen (Set.range i) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    obtain ⟨N, hN, huniq⟩ := S.local_uniqueness hfree hτ x.2
    refine Filter.mem_of_superset
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds (x := i x) hN) ?_
    intro y hy
    have hyV : q y.1 ∈ V := y.2
    obtain ⟨γ', hγ'⟩ := (qmk_eq_qmk_iff (Δ := Δ)).1 (show qmk Δ (S.τ y.1) = qmk Δ y.1 from hyV)
    have := huniq y.1 hy γ' hγ'.symm
    subst this
    exact ⟨⟨y.1, hγ'.symm⟩, rfl⟩
  have hi : IsOpenEmbedding i := ⟨Topology.IsEmbedding.inclusion hSW, hRi⟩
  have hq : IsOpenMap (V.restrictPreimage q) :=
    IsOpenMap.restrictPreimage
      (MulAction.isOpenQuotientMap_quotientMk (Γ := Δ) (T := X)).isOpenMap V
  have heq : (fun x : S.twistedFixed γ =>
      (⟨qmk Δ (x : X), S.piece_subset_fixedPoints γ ⟨x, x.2, rfl⟩⟩ :
        Function.fixedPoints S.tauBar)) = V.restrictPreimage q ∘ i := by
    funext x
    rfl
  rw [heq]
  exact hq.comp hi.isOpenMap

/-- The map `Δ_γ \ X^(γ) → Fix(τ̄)`. -/
def pieceMapToFixed (γ : Δ) :
    MulAction.orbitRel.Quotient (S.twistedCentralizer γ) (S.twistedFixed γ) →
      Function.fixedPoints S.tauBar :=
  fun p => ⟨S.pieceMap γ p,
    S.piece_subset_fixedPoints γ ((S.range_pieceMap γ) ▸ Set.mem_range_self p)⟩

/-- `Δ_γ \ X^(γ) → Fix(τ̄)` is an open embedding. -/
theorem pieceMapToFixed_isOpenEmbedding
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1)
    (hτ : Continuous S.τ) (γ : Δ) :
    IsOpenEmbedding (S.pieceMapToFixed γ) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (S.continuous_pieceMap γ).subtype_mk _
  · intro p p' h
    exact S.pieceMap_injective hfree γ (congrArg Subtype.val h)
  · apply IsOpenMap.of_comp continuous_quotient_mk' Quot.mk_surjective
    exact S.isOpenMap_toFixed hfree hτ γ

/-- `lem:rohlfs`(3), first part: each piece is open and closed in `Fix(τ̄)`. -/
theorem isClopen_piece
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1)
    (hτ : Continuous S.τ) (γ : Δ) :
    IsClopen ((↑) ⁻¹' S.piece γ : Set (Function.fixedPoints S.tauBar)) := by
  have hopen : ∀ γ' : Δ,
      IsOpen ((↑) ⁻¹' S.piece γ' : Set (Function.fixedPoints S.tauBar)) := by
    intro γ'
    have h := (S.isOpenMap_toFixed hfree hτ γ') Set.univ isOpen_univ
    convert h using 1
    ext p
    constructor
    · rintro ⟨x, hx, hxp⟩
      exact ⟨⟨x, hx⟩, trivial, Subtype.ext hxp⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
  refine ⟨?_, hopen γ⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hpγ
  have hp : p.1 ∈ ⋃ c, S.classPiece c := by
    rw [← S.fixedPoints_tauBar_eq_iUnion hfree]; exact p.2
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hp
  induction c using Quotient.inductionOn with
  | h γ' =>
  have hc' : p.1 ∈ S.piece γ'.1 := hc
  refine ⟨((↑) : Function.fixedPoints S.tauBar → Quot' Δ X) ⁻¹' S.piece γ'.1, ?_,
    hopen γ'.1, (hc' : _)⟩
  intro r hr hrγ
  rcases S.piece_eq_or_disjoint hfree γ γ'.1 with heq | hdisj
  · exact hpγ (show p.1 ∈ S.piece γ by rw [heq]; exact hc')
  · exact Set.disjoint_left.1 hdisj hrγ hr

/-- `lem:rohlfs`(3), second part: `Δ_γ \ X^(γ) → Δ \ X` is a topological
embedding (a homeomorphism onto its image, which is `S.piece γ`). -/
theorem pieceMap_isEmbedding
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1)
    (hτ : Continuous S.τ) (γ : Δ) : IsEmbedding (S.pieceMap γ) :=
  IsEmbedding.subtypeVal.comp
    (S.pieceMapToFixed_isOpenEmbedding hfree hτ γ).isEmbedding

/-- The homeomorphism `Δ_γ \ X^(γ) ≃ₜ` (image of `X^(γ)` in `Δ \ X`). -/
noncomputable def pieceHomeomorph
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1)
    (hτ : Continuous S.τ) (γ : Δ) :
    MulAction.orbitRel.Quotient (S.twistedCentralizer γ) (S.twistedFixed γ) ≃ₜ S.piece γ :=
  (S.pieceMap_isEmbedding hfree hτ γ).toHomeomorph.trans
    (Homeomorph.setCongr (S.range_pieceMap γ))

theorem pieceHomeomorph_apply
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1)
    (hτ : Continuous S.τ) (γ : Δ) (p) :
    (S.pieceHomeomorph hfree hτ γ p : Quot' Δ X) = S.pieceMap γ p := rfl

end RohlfsData

end RealLocus.Rohlfs
