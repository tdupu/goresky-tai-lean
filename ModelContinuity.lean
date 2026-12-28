import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Topology.Algebra.PointTopology.Smooth.Chart
import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
import TauCeti.Topology.Algebra.PointTopology.Scheme.BaseChange
import TauCeti.Topology.Algebra.PointTopology.Scheme.Separation
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import BlackBox.Defs.ComplexPoints
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# A continuous bijection from a manifold onto the complex points of a smooth scheme is a
homeomorphism

Let `M` be a σ-compact topological manifold without boundary, charted on a finite-dimensional
real normed space `E`, and let `N` be a Hausdorff space in which every point has an open
neighbourhood homeomorphic to an open subset of some finite-dimensional real normed space (the
dimension may depend on the point). Then every continuous bijection `g : M → N` is open, hence a
homeomorphism (`isOpenMap_of_continuous_bijective`, `homeomorphOfContinuousBijective`).

Proof. Fix `y ∈ N` and a chart `e : N ⊇ V → F` at `y`.
* `dim E ≤ dim F`: `e ∘ g` read in a chart of `M` is a continuous injection from a nonempty open
  subset of `E` into `F` (invariance of dimension, Tau Ceti).
* `dim F ≤ dim E`: `M = ⋃ₙ Kₙ` with `Kₙ` compact, so the target of `e` is the countable union of
  the relatively closed sets `e(g(Kₙ) ∩ V)`. By Baire one of them has an interior point; there
  `g⁻¹ ∘ e⁻¹` is continuous (`g` restricted to the compact `Kₙ` is a closed embedding), and read
  in a chart of `M` it is a continuous injection from a nonempty open subset of `F` into `E`.
* With equal dimensions, invariance of domain (Tau Ceti `IsOpen.image_of_continuousOn_of_injOn`)
  makes `e ∘ g` open on `g⁻¹(V)`, so `g` is open near `y`.

For a smooth separated scheme `X` over a ring `k ⊆ ℂ`, `X(ℂ)` has such charts
(`exists_chart_points`): after base change to `Spec ℂ` (`pointsBaseChangeHomeomorph`), the points
of an affine open `Spec A` are an open subset of `X(ℂ)` (`isOpenEmbedding_chartPoint`) and carry
charts to `ℂⁿ` (`Algebra.Smooth.exists_openPartialHomeomorph_points`). It is Hausdorff
(`t2Space_of_isSeparated`); a quasi-projective scheme is separated
(`isSeparated_of_isQuasiProjectiveOver`). Hence `isOpenMap_points_of_continuous_bijective`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open Set Function Topology Module

noncomputable section

namespace RealLocus.ModelContinuity

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M]
  {N : Type*} [TopologicalSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- A continuous injection `g : M → N` whose range meets the source of a chart
`e : N → F` forces `dim E ≤ dim F`. -/
theorem finrank_le_of_chart [ChartedSpace E M] {g : M → N} (hg : Continuous g) (hinj : Injective g)
    (e : OpenPartialHomeomorph N F) {x : M} (hx : g x ∈ e.source) :
    finrank ℝ E ≤ finrank ℝ F := by
  set c := chartAt E x
  set U : Set E := c.target ∩ c.symm ⁻¹' (g ⁻¹' e.source)
  have hU : IsOpen U := c.isOpen_inter_preimage_symm (e.open_source.preimage hg)
  have hxc : x ∈ c.source := mem_chart_source E x
  have hne : U.Nonempty := ⟨c x, c.map_source hxc, by
    simp only [mem_preimage, c.left_inv hxc]; exact hx⟩
  refine hU.finrank_le_of_continuousOn_of_injOn hne (f := fun z => e (g (c.symm z))) ?_ ?_
  · exact e.continuousOn.comp (hg.comp_continuousOn (c.continuousOn_symm.mono inter_subset_left))
      fun z hz => hz.2
  · intro z hz w hw h
    have h₁ : g (c.symm z) = g (c.symm w) := e.injOn hz.2 hw.2 h
    have h₂ := hinj h₁
    have hz' : z ∈ c.symm.source := by rw [OpenPartialHomeomorph.symm_source]; exact hz.1
    have hw' : w ∈ c.symm.source := by rw [OpenPartialHomeomorph.symm_source]; exact hw.1
    exact c.symm.injOn hz' hw' h₂

/-- The inverse of a continuous injection is continuous on the image of a compact set, in a
Hausdorff target. -/
theorem continuousOn_symm_image_compact [T2Space N] {g : M → N} (hg : Continuous g)
    (hbij : Bijective g) {C : Set M} (hC : IsCompact C) :
    ContinuousOn (Equiv.ofBijective g hbij).symm (g '' C) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hι : IsClosedEmbedding (g ∘ Subtype.val : C → N) :=
    (hg.comp continuous_subtypeVal).isClosedEmbedding (hbij.1.comp Subtype.val_injective)
  let h := hι.isEmbedding.toHomeomorph
  have hrange : ∀ s ∈ g '' C, s ∈ range (g ∘ Subtype.val : C → N) := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_subtypeVal.comp (h.symm.continuous.comp
    ((continuous_subtypeVal (p := fun s => s ∈ g '' C)).subtype_mk
      fun s => hrange s.1 s.2))).congr fun s => ?_
  change ((h.symm ⟨s.1, hrange s.1 s.2⟩ : C) : M) = (Equiv.ofBijective g hbij).symm s.1
  rw [eq_comm, Equiv.symm_apply_eq]
  exact (congrArg Subtype.val (h.apply_symm_apply ⟨s.1, hrange s.1 s.2⟩)).symm

omit [FiniteDimensional ℝ F] in
/-- **Baire.** For a continuous bijection `g` from a σ-compact manifold `M` charted on `E` onto a
Hausdorff space `N`, a chart `e : N → F` with nonempty source forces `dim F ≤ dim E`. -/
theorem finrank_le_of_chart_of_bijective [ChartedSpace E M] [SigmaCompactSpace M] [T2Space N]
    [FiniteDimensional ℝ F] {g : M → N} (hg : Continuous g) (hbij : Bijective g)
    (e : OpenPartialHomeomorph N F) {y : N} (hy : y ∈ e.source) :
    finrank ℝ F ≤ finrank ℝ E := by
  let gi : N → M := (Equiv.ofBijective g hbij).symm
  have hggi : ∀ s, g (gi s) = s := fun s => (Equiv.ofBijective g hbij).apply_symm_apply s
  have : LocallyCompactSpace e.target := e.open_target.locallyCompactSpace
  have : Nonempty e.target := ⟨⟨e y, e.map_source hy⟩⟩
  have hsymm : Continuous (e.target.domRestrict e.symm) := e.continuousOn_symm.domRestrict
  let C : ℕ → Set e.target := fun n => {t | e.symm t ∈ g '' compactCovering M n}
  have hC : ∀ n, IsClosed (C n) := fun n =>
    ((isCompact_compactCovering M n).image hg).isClosed.preimage hsymm
  have hU : ⋃ n, C n = univ := by
    refine eq_univ_of_forall fun t => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_compactCovering M).symm ▸ mem_univ (gi (e.symm t)) :
      gi (e.symm t) ∈ ⋃ n, compactCovering M n)
    exact ⟨n, gi (e.symm t), hn, hggi _⟩
  obtain ⟨n, t₀, ht₀⟩ := nonempty_interior_of_iUnion_of_closed hC hU
  set W : Set F := Subtype.val '' interior (C n)
  have hW : IsOpen W := e.open_target.isOpenMap_subtypeVal _ isOpen_interior
  have hWt : W ⊆ e.target := by rintro _ ⟨t, -, rfl⟩; exact t.2
  have hWC : MapsTo e.symm W (g '' compactCovering M n) := by
    rintro _ ⟨t, ht, rfl⟩; exact (interior_subset ht : t ∈ C n)
  let h : F → M := fun w => gi (e.symm w)
  have hh : ContinuousOn h W :=
    ContinuousOn.comp (g := gi)
      (continuousOn_symm_image_compact hg hbij (isCompact_compactCovering M n))
      (e.continuousOn_symm.mono hWt) hWC
  have hw₀ : (t₀ : F) ∈ W := ⟨t₀, ht₀, rfl⟩
  set c := chartAt E (h t₀)
  set W' := W ∩ h ⁻¹' c.source
  have hW' : IsOpen W' := hh.isOpen_inter_preimage hW c.open_source
  refine hW'.finrank_le_of_continuousOn_of_injOn ⟨t₀, hw₀, mem_chart_source E _⟩
    (f := fun w => c (h w)) (c.continuousOn.comp (hh.mono inter_subset_left) fun w hw => hw.2) ?_
  intro w hw w' hw' hww'
  have h₁ : h w = h w' := c.injOn hw.2 hw'.2 hww'
  have h₂ : e.symm w = e.symm w' := by rw [← hggi (e.symm w), ← hggi (e.symm w')]; exact congrArg g h₁
  have hws : w ∈ e.symm.source := by rw [OpenPartialHomeomorph.symm_source]; exact hWt hw.1
  have hws' : w' ∈ e.symm.source := by rw [OpenPartialHomeomorph.symm_source]; exact hWt hw'.1
  exact e.symm.injOn hws hws' h₂

/-- **A continuous bijection from a σ-compact manifold onto a locally Euclidean Hausdorff space is
open.** `M` is charted on a finite-dimensional real normed space `E` and σ-compact; every point of
the Hausdorff space `N` lies in the source of a chart into some finite-dimensional real normed
space. -/
theorem isOpenMap_of_continuous_bijective [ChartedSpace E M] [SigmaCompactSpace M] [T2Space N]
    (hN : ∀ y : N, ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (e : OpenPartialHomeomorph N F), y ∈ e.source)
    {g : M → N} (hg : Continuous g) (hbij : Bijective g) : IsOpenMap g := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxO, rfl⟩
  obtain ⟨F, _, _, _, e, hx⟩ := hN (g x)
  have hEF : finrank ℝ E = finrank ℝ F :=
    le_antisymm (finrank_le_of_chart hg hbij.1 e hx)
      (finrank_le_of_chart_of_bijective hg hbij e hx)
  set W := O ∩ g ⁻¹' e.source
  have hW : IsOpen W := hO.inter (e.open_source.preimage hg)
  have hopen : IsOpen ((fun z => e (g z)) '' W) :=
    hW.image_of_continuousOn_of_injOn (N := F)
      (e.continuousOn.comp hg.continuousOn fun _ hz => hz.2)
      (fun z hz w hw hzw => hbij.1 (e.injOn hz.2 hw.2 hzw)) hEF
  have hsub : e.source ∩ e ⁻¹' ((fun z => e (g z)) '' W) ⊆ g '' O := by
    rintro z ⟨hz, w, hw, hzw⟩
    exact ⟨w, hw.1, e.injOn hw.2 hz hzw⟩
  exact Filter.mem_of_superset
    ((e.isOpen_inter_preimage hopen).mem_nhds ⟨hx, x, ⟨hxO, hx⟩, rfl⟩) hsub

/-- The inverse of a continuous bijection as in `isOpenMap_of_continuous_bijective` is
continuous. -/
theorem continuous_symm_of_continuous_bijective [ChartedSpace E M] [SigmaCompactSpace M]
    [T2Space N]
    (hN : ∀ y : N, ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (e : OpenPartialHomeomorph N F), y ∈ e.source)
    {g : M → N} (hg : Continuous g) (hbij : Bijective g) :
    Continuous (Equiv.ofBijective g hbij).symm := by
  refine continuous_def.2 fun U hU => ?_
  rw [← Equiv.image_eq_preimage_symm]
  exact isOpenMap_of_continuous_bijective (E := E) hN hg hbij U hU

/-- **The homeomorphism defined by a continuous bijection** as in
`isOpenMap_of_continuous_bijective`. -/
def homeomorphOfContinuousBijective [ChartedSpace E M] [SigmaCompactSpace M] [T2Space N]
    (hN : ∀ y : N, ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (e : OpenPartialHomeomorph N F), y ∈ e.source)
    {g : M → N} (hg : Continuous g) (hbij : Bijective g) : M ≃ₜ N where
  toEquiv := Equiv.ofBijective g hbij
  continuous_toFun := hg
  continuous_invFun := continuous_symm_of_continuous_bijective (E := E) hN hg hbij

end Abstract

section Points

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.SchemePointTopology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

/-- **Charts on the complex points of a smooth complex scheme.** -/
theorem exists_chart_points_complex {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [Smooth π]
    (x : Points (R := ℂ) π) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph (Points (R := ℂ) π) (Fin n → ℂ)), x ∈ e.source := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := x.val (IsLocalRing.closedPoint ℂ)) (U := ⊤) trivial
  let := π.sectionsAlgebra W
  have hi : hW.fromSpec ≫ π = Spec.algebraMap ℂ (CommAlgCat.of ℂ Γ(X, W)) := π.fromSpec_toSpec hW
  have : Algebra.Smooth ℂ Γ(X, W) := by
    have h := HasRingHomProperty.appLE @Smooth π (inferInstance : Smooth π)
      ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ (fun _ _ => trivial)
    have h₁ := RingHom.Smooth.respectsIso.right _
      (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.symm h
    rw [← RingHom.smooth_algebraMap, π.algebraMap_sections]
    exact h₁
  obtain ⟨z, rfl⟩ : x ∈ Set.range (chartPoint π (.of ℂ Γ(X, W)) hW.fromSpec hi) := by
    refine (mem_range_chartPoint_iff_closedPoint π (.of ℂ Γ(X, W)) hW.fromSpec hi x).2 ?_
    simpa only [IsAffineOpen.opensRange_fromSpec] using hxW
  obtain ⟨n, e, -, -, hz, -⟩ := Algebra.Smooth.exists_openPartialHomeomorph_points z
  have hc := isOpenEmbedding_chartPoint (R := ℂ) π (.of ℂ Γ(X, W)) hW.fromSpec hi
  refine ⟨n, e.liftOpenEmbedding hc, ?_⟩
  rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
  exact Set.mem_image_of_mem _ hz

/-- **Charts on the complex points of a smooth scheme over `k ⊆ ℂ`.** Every point of `X(ℂ)` lies in
the source of a chart onto an open subset of some `ℂⁿ`. -/
theorem exists_chart_points {k : Type} [CommRing k] [Algebra k ℂ] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [Smooth f] (x : Points (R := ℂ) f) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph (Points (R := ℂ) f) (Fin n → ℂ)), x ∈ e.source := by
  have hP := IsPullback.of_hasPullback f (Spec.algebraMap k ℂ)
  let h := pointsBaseChangeHomeomorph (R := ℂ) hP
  obtain ⟨n, e, hx⟩ := exists_chart_points_complex (pullback.snd f (Spec.algebraMap k ℂ))
    (h.symm x)
  refine ⟨n, h.symm.toOpenPartialHomeomorph.trans e, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨mem_univ _, hx⟩

/-- A quasi-projective scheme is separated. -/
theorem isSeparated_of_isQuasiProjectiveOver {k : Type} [CommRing k] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of k)} (hf : RealLocus.StatementOne.IsQuasiProjectiveOver f) :
    IsSeparated f := by
  obtain ⟨Y, fY, j, hj, rfl, hY⟩ := hf
  let : Y.Over (Spec (.of k)) := OverClass.ofHom fY
  have : Y.IsProjectiveOver k := hY
  have : IsProper (Y ↘ Spec (.of k)) := inferInstance
  have : IsSeparated fY := (inferInstance : IsProper (Y ↘ Spec (.of k))).toIsSeparated
  infer_instance

/-- **A continuous bijection from a σ-compact manifold onto the complex points of a smooth
separated scheme over `k ⊆ ℂ` is open.** -/
theorem isOpenMap_points_of_continuous_bijective {k : Type} [CommRing k] [Algebra k ℂ]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [Smooth f] [IsSeparated f]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [SigmaCompactSpace M]
    {g : M → Points (R := ℂ) f} (hg : Continuous g) (hbij : Bijective g) : IsOpenMap g := by
  have := t2Space_of_isSeparated (R := ℂ) f
  refine isOpenMap_of_continuous_bijective (E := E) (fun y => ?_) hg hbij
  obtain ⟨n, e, hy⟩ := exists_chart_points f y
  exact ⟨Fin n → ℂ, inferInstance, inferInstance, inferInstance, e, hy⟩

end Points

end RealLocus.ModelContinuity

end

#print axioms RealLocus.ModelContinuity.isOpenMap_of_continuous_bijective
#print axioms RealLocus.ModelContinuity.isOpenMap_points_of_continuous_bijective
