import Holomorphy
import ProperDiscontinuity
import LevelNPink
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The complex-manifold structure on `Sh_K(ℂ)`

`latex/real-locus/gt-short.tex`, §1.1 ("Shimura varieties"), Lemma 3.2 (`lem:sigma`) and
Lemma 3.3 (`lem:neat`). For an open level `K` all of whose arithmetic groups are neat and act
properly discontinuously (in particular every neat compact open `K`, `isNeatOpenLevel_of_isCompact`),
`Sh_K(ℂ)` is a complex-analytic manifold modelled on the tube space `W_ℂ` of DomainComplex.lean,
`σ` is antiholomorphic, and every `x ↦ [x, g]` on `𝒟⁺` is a local biholomorphism.

## Main declarations

* `gluedChartedSpace`, `gluedChartedSpace_isManifold`, `isLocalDiffeomorphAt_glued`: a space
  covered by open embeddings `ι_j : M_j → X` of manifolds with disjoint images is a manifold, and
  each `ι_j` is a local diffeomorphism. (Mathlib has this only for `M ⊕ M'`.)
* `isLocalDiffeomorph_quotientMk`: for a free, properly discontinuous action by
  `Cⁿ` maps, the quotient map `M → G \ M` is a local diffeomorphism for Mathlib's quotient charts
  (a TODO of `Mathlib.Geometry.Manifold.Instances.Quotient`).
* `IsNeatOpenLevel`: `K` open, `IsNeatLevel ℂ K`, and `ProperlyDiscontinuousLevel`;
  `isNeatOpenLevel_of_isCompact` (and `_int`, `_ringOfIntegers`, `_of_isPinkNeat`) derives the
  last condition for compact `K` (ProperDiscontinuity.lean).
* `properlyDiscontinuousSMul_Gamma`, `isCancelSMul_Gamma` (instances): Holomorphy.lean's
  hypotheses for `Γ_j \ 𝒟⁺`, discharged by Lemma 3.3 (`levelGroup_eq_one_of_smul_eq`).
* `instChartedSpaceSh`, `instIsManifoldSh`: `Sh_K(ℂ)` is an analytic manifold, glued from the
  components `Γ_j \ 𝒟⁺` through `ShimuraComplex.compHomeomorph`.
* `isLocalDiffeomorph_shMk`: `x ↦ [x, g]`, `𝒟⁺ → Sh_K(ℂ)`, is a local biholomorphism; in
  particular holomorphic (`contMDiff_shMk`).
* `IsAntiholomorphicAt`, `isAntiholomorphicAt_sigmaSh`: in the charts at `z` and `σ z`, `σ` is
  `τ ↦ h(τ̄)` with `h` holomorphic (here `h` is the tube action of the isometry `Ad(δ) r_e`),
  the chart version of Holomorphy.lean's `IsAntiholomorphicChart`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open scoped ContDiff Manifold Topology
open Topology Set

set_option linter.unusedSectionVars false

noncomputable section

namespace RealLocus.ShManifold

/-! ### Charts as partial diffeomorphisms -/

section ChartPD

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {n : WithTop ℕ∞} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A member of the maximal atlas, as a partial diffeomorphism onto an open subset of `E`. -/
def chartPD (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) :
    PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) M E n where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
  contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he

end ChartPD

/-! ### Gluing manifolds along open embeddings with disjoint images -/

section Glue

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {n : WithTop ℕ∞}
  {J : Type*} {M : J → Type*} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace E (M j)]
  {X : Type*} [TopologicalSpace X]
  (ι : ∀ j, M j → X) (hι : ∀ j, IsOpenEmbedding (ι j))
  (idx : X → Σ j, M j) (hidx : ∀ z, ι (idx z).1 (idx z).2 = z)

/-- The charted space on `X` whose charts are those of the `M_j`, pushed along `ι_j`. -/
@[reducible]
def gluedChartedSpace : ChartedSpace E X where
  atlas := ⋃ j, (fun e : OpenPartialHomeomorph (M j) E => e.liftOpenEmbedding (hι j)) ''
    atlas E (M j)
  chartAt z := (chartAt E (idx z).2).liftOpenEmbedding (hι (idx z).1)
  mem_chart_source z := ⟨(idx z).2, mem_chart_source E _, hidx z⟩
  chart_mem_atlas z := mem_iUnion.mpr ⟨(idx z).1, _, chart_mem_atlas E _, rfl⟩

theorem lift_mem_gluedAtlas (j : J) {e : OpenPartialHomeomorph (M j) E}
    (he : e ∈ atlas E (M j)) :
    letI : ChartedSpace E X := gluedChartedSpace ι hι idx hidx
    e.liftOpenEmbedding (hι j) ∈ atlas E X :=
  mem_iUnion.mpr ⟨j, e, he, rfl⟩

/-- **Gluing**: if the images of the `ι_j` are disjoint, `X` is a `Cⁿ` manifold. -/
theorem gluedChartedSpace_isManifold [∀ j, IsManifold 𝓘(𝕜, E) n (M j)]
    (hdisj : ∀ j k (x : M j) (y : M k), ι j x = ι k y → j = k) :
    letI : ChartedSpace E X := gluedChartedSpace ι hι idx hidx
    IsManifold 𝓘(𝕜, E) n X := by
  let : ChartedSpace E X := gluedChartedSpace ι hι idx hidx
  refine { compatible := ?_ }
  intro e e' he he'
  obtain ⟨j, f, hf, rfl⟩ := mem_iUnion.mp he
  obtain ⟨k, f', hf', rfl⟩ := mem_iUnion.mp he'
  by_cases hjk : j = k
  · subst hjk
    rw [OpenPartialHomeomorph.liftOpenEmbedding_symm_trans]
    exact HasGroupoid.compatible hf hf'
  · apply ContDiffGroupoid.mem_of_source_eq_empty
    ext y
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨-, hy⟩
    obtain ⟨y', -, hy'⟩ := hy
    exact hjk (hdisj k j y' _ hy').symm

/-- In the glued structure, each `ι_j` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_glued [∀ j, IsManifold 𝓘(𝕜, E) n (M j)]
    (hdisj : ∀ j k (x : M j) (y : M k), ι j x = ι k y → j = k) (j : J) (q : M j) :
    letI : ChartedSpace E X := gluedChartedSpace ι hι idx hidx
    IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) n (ι j) q := by
  let : ChartedSpace E X := gluedChartedSpace ι hι idx hidx
  have := gluedChartedSpace_isManifold (𝕜 := 𝕜) (E := E) (n := n) ι hι idx hidx hdisj
  have he' : (chartAt E q).liftOpenEmbedding (hι j) ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n X :=
    IsManifold.subset_maximalAtlas (lift_mem_gluedAtlas ι hι idx hidx j (chart_mem_atlas E q))
  refine ⟨(chartPD (chartAt E q) (IsManifold.chart_mem_maximalAtlas q)).trans
    (chartPD _ he').symm, ⟨mem_chart_source E q, ?_⟩, ?_⟩
  · exact (chartAt E q).map_source (mem_chart_source E q)
  · rintro y ⟨hy, -⟩
    show ι j y = ι j ((chartAt E q).symm (chartAt E q y))
    rw [(chartAt E q).left_inv hy]

/-- The glued chart at `z`, on the image of `ι_{j(z)}`. -/
theorem gluedChartAt_apply (z : X) (y : M (idx z).1) :
    letI : ChartedSpace E X := gluedChartedSpace ι hι idx hidx
    chartAt E z (ι (idx z).1 y) = chartAt E (idx z).2 y :=
  OpenPartialHomeomorph.liftOpenEmbedding_apply _ _

end Glue

/-! ### The quotient map by a free properly discontinuous action is a local diffeomorphism -/

section Quotient

open MulAction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul 𝓘(𝕜, E) n G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M]

/-- `γ •` as a diffeomorphism. -/
def smulDiffeomorph (γ : G) : Diffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) M M n where
  toEquiv := MulAction.toPerm γ
  contMDiff_toFun := ContMDiffConstSMul.contMDiff_const_smul γ
  contMDiff_invFun := ContMDiffConstSMul.contMDiff_const_smul γ⁻¹

/-- The inverse of Mathlib's quotient chart at `q`, on the chart of `M` at `q.out`, is the
quotient map. -/
theorem chartAt_quotient_symm_apply (q : orbitRel.Quotient G M) {y : M}
    (hy : y ∈ (chartAt E q.out).source) :
    (chartAt E q).symm (chartAt E q.out y) = Quotient.mk (orbitRel G M) y := by
  show (((isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := M)).localInverseAt
    q.out).trans (chartAt E q.out)).symm (chartAt E q.out y) = _
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
    Function.comp_apply, (chartAt E q.out).left_inv hy, IsLocalHomeomorph.localInverseAt_symm]

theorem chartAt_quotient_self (q : orbitRel.Quotient G M) :
    chartAt E q q = chartAt E q.out q.out := by
  have h := (isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul (G := G)
    (E := M)).localInverseAt_apply_self (x := q.out)
  rw [Quotient.out_eq q] at h
  show (((isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := M)).localInverseAt
    q.out).trans (chartAt E q.out)) q = _
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, h]

/-- The open set around `q.out` on which the quotient chart at `q` is the chart at `q.out`. -/
def quotSource (q : orbitRel.Quotient G M) : Set M :=
  (chartAt E q.out).source ∩ (chartAt E q.out) ⁻¹' (chartAt E q).target

theorem isOpen_quotSource (q : orbitRel.Quotient G M) : IsOpen (quotSource (E := E) q) :=
  (chartAt E q.out).isOpen_inter_preimage (chartAt E q).open_target

theorem out_mem_quotSource (q : orbitRel.Quotient G M) : q.out ∈ quotSource (E := E) q := by
  refine ⟨mem_chart_source E _, ?_⟩
  show chartAt E q.out q.out ∈ (chartAt E q).target
  rw [← chartAt_quotient_self]
  exact (chartAt E q).map_source (mem_chart_source E q)

/-- Near `q.out`, the quotient chart at `q` composed with the quotient map is the chart of `M`. -/
theorem chartAt_quotient_mk (q : orbitRel.Quotient G M) {y : M} (hy : y ∈ quotSource (E := E) q) :
    chartAt E q (Quotient.mk (orbitRel G M) y) = chartAt E q.out y := by
  rw [← chartAt_quotient_symm_apply q hy.1, (chartAt E q).right_inv hy.2]

theorem eventually_chartAt_quotient_mk (q : orbitRel.Quotient G M) :
    ∀ᶠ y in 𝓝 q.out, chartAt E q (Quotient.mk (orbitRel G M) y) = chartAt E q.out y :=
  Filter.mem_of_superset ((isOpen_quotSource q).mem_nhds (out_mem_quotSource q))
    fun _ hy => chartAt_quotient_mk q hy

variable [IsManifold 𝓘(𝕜, E) n M]

theorem isLocalDiffeomorphAt_quotientMk_out (q : orbitRel.Quotient G M) :
    IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) n (Quotient.mk (orbitRel G M)) q.out := by
  refine ⟨(chartPD (chartAt E q.out) (IsManifold.chart_mem_maximalAtlas q.out)).trans
    (chartPD (chartAt E q) (IsManifold.chart_mem_maximalAtlas q)).symm,
    out_mem_quotSource q, ?_⟩
  rintro y hy
  exact (chartAt_quotient_symm_apply q hy.1).symm

/-- **The quotient map is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_quotientMk :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) n (Quotient.mk (orbitRel G M)) := by
  intro x
  obtain ⟨γ, hγ⟩ : (Quotient.mk (orbitRel G M) x).out ∈ orbit G x :=
    Quotient.mk_out (s := orbitRel G M) x
  have h := IsLocalDiffeomorphAt.comp
    (hf := (smulDiffeomorph (𝕜 := 𝕜) (E := E) (n := n) γ).isLocalDiffeomorph x)
    (hg := hγ ▸ isLocalDiffeomorphAt_quotientMk_out (n := n) (Quotient.mk (orbitRel G M) x))
  have heq : (Quotient.mk (orbitRel G M) ∘ smulDiffeomorph (𝕜 := 𝕜) (E := E) (n := n) γ) =
      Quotient.mk (orbitRel G M) :=
    funext fun y => Quotient.sound ⟨γ, rfl⟩
  rwa [heq] at h

end Quotient

/-! ### Antiholomorphic maps in charts -/

section Antiholomorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Star E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]

/-- `f` is antiholomorphic at `z`: it is continuous at `z` and, in the charts at `z` and `f z`,
it is `τ ↦ h(τ̄)` near `z` with `h` holomorphic at `chart z z`‾. -/
def IsAntiholomorphicAt (f : M → N) (z : M) : Prop :=
  ContinuousAt f z ∧ ∃ h : E → E, ContDiffAt ℂ ω h (star (chartAt E z z)) ∧
    ∀ᶠ z' in 𝓝 z, chartAt E (f z) (f z') = h (star (chartAt E z z'))

end Antiholomorphic

/-! ### Neat open levels -/

open TauCeti.AdelicPoints IsDedekindDomain RealLocus.Concrete RealLocus.ShimuraComplex
  RealLocus.MainTheorem OrientedPositivePlanes

variable (D : Datum) (a : ℚ) [Fact (0 < a)]
  (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (K : Subgroup (GAf D a R))

/-- The hypotheses on the level `K` used to make `Sh_K(ℂ)` a complex manifold: `K` is open,
neat (`IsNeatLevel ℂ`), and its arithmetic groups act properly discontinuously on `𝒟`. -/
class IsNeatOpenLevel : Prop where
  isOpen : IsOpen (K : Set (GAf D a R))
  neat : IsNeatLevel ℂ K
  properlyDiscontinuous : ProperlyDiscontinuousLevel D a R K

/-- Every neat compact open level is a `IsNeatOpenLevel` (proper discontinuity from
ProperDiscontinuity.lean), for `R` with `R ∩ ℚ = ℤ`. -/
theorem isNeatOpenLevel_of_isCompact (hR : ∀ r : R, ∃ n : ℤ, algebraMap R ℚ r = n)
    (hKo : IsOpen (K : Set (GAf D a R))) (hKc : IsCompact (K : Set (GAf D a R)))
    (hneat : IsNeatLevel ℂ K) : IsNeatOpenLevel D a R K :=
  ⟨hKo, hneat, ProperDiscontinuity.properlyDiscontinuousLevel D a R K hR hKc⟩

theorem isNeatOpenLevel_int (K : Subgroup (GAf D a ℤ)) (hKo : IsOpen (K : Set (GAf D a ℤ)))
    (hKc : IsCompact (K : Set (GAf D a ℤ))) (hneat : IsNeatLevel ℂ K) :
    IsNeatOpenLevel D a ℤ K :=
  ⟨hKo, hneat, ProperDiscontinuity.properlyDiscontinuousLevel_int D a K hKc⟩

open NumberField in
theorem isNeatOpenLevel_ringOfIntegers (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    (hneat : IsNeatLevel ℂ K) : IsNeatOpenLevel D a (𝓞 ℚ) K :=
  ⟨hKo, hneat, ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers D a K hKc⟩

open NumberField in
/-- The levels of `gt-short` (Pink-neat compact open, as in StatementOne.lean). -/
theorem isNeatOpenLevel_of_isPinkNeat (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    (hK : LevelN.IsPinkNeat K) : IsNeatOpenLevel D a (𝓞 ℚ) K :=
  isNeatOpenLevel_ringOfIntegers D a K hKo hKc hK.isNeatLevel_complex

/-! ### Lemma 3.3: `Γ_j` acts freely and properly discontinuously on `𝒟⁺` -/

section Gamma

variable [IsNeatOpenLevel D a R K]

instance properlyDiscontinuousSMul_Gamma (j : CompIndex D a R (ha0 a) K) :
    ProperlyDiscontinuousSMul (Gamma D a R (ha0 a) K j) (domainPlusOpens D a) := by
  refine ⟨fun {C L} hC hL => ?_⟩
  have hfin := IsNeatOpenLevel.properlyDiscontinuous (D := D) (a := a) (R := R) (K := K)
    (compRep D a R (ha0 a) K j) _ _ (hC.image continuous_subtypeVal)
    (hL.image continuous_subtypeVal)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨_, ⟨x, hx, rfl⟩, hxL⟩
  refine ⟨(mem_levelGroup_iff D a R K _ _).mpr ((mem_Gamma_iff D a R (ha0 a) K j _).mp γ.2).2,
    (γ : G D a) • (x : RealDomain D a), ⟨x, ⟨x, hx, rfl⟩, rfl⟩, ⟨_, hxL, rfl⟩⟩

theorem Gamma_eq_one_of_smul_eq {j : CompIndex D a R (ha0 a) K} {γ : Gamma D a R (ha0 a) K j}
    {x : domainPlusOpens D a} (h : γ • x = x) : γ = 1 :=
  Subtype.ext (levelGroup_eq_one_of_smul_eq D a R K (IsNeatOpenLevel.neat (D := D) (a := a))
    (IsNeatOpenLevel.properlyDiscontinuous (D := D) (a := a) (R := R) (K := K))
    (compRep D a R (ha0 a) K j)
    ((mem_levelGroup_iff D a R K _ _).mpr ((mem_Gamma_iff D a R (ha0 a) K j _).mp γ.2).2)
    (congrArg Subtype.val h))

/-- **Lemma 3.3, freeness**: `Γ_j` acts freely on `𝒟⁺`. -/
instance isCancelSMul_Gamma (j : CompIndex D a R (ha0 a) K) :
    IsCancelSMul (Gamma D a R (ha0 a) K j) (domainPlusOpens D a) where
  left_cancel' γ x y h := by
    have := congrArg (γ⁻¹ • ·) h
    simpa only [inv_smul_smul] using this
  right_cancel' γ δ x h := by
    have h1 : (δ⁻¹ * γ) • x = x := by rw [mul_smul, h, inv_smul_smul]
    have h2 := Gamma_eq_one_of_smul_eq D a R K h1
    rw [inv_mul_eq_one] at h2
    exact h2.symm

/-- **`Γ_j \ 𝒟⁺` is a complex manifold** (Holomorphy.lean's hypotheses discharged). -/
example (j : CompIndex D a R (ha0 a) K) :
    IsManifold 𝓘(ℂ, TubeSpace D) ω
      (MulAction.orbitRel.Quotient (Gamma D a R (ha0 a) K j) (domainPlusOpens D a)) :=
  isManifold_gammaQuotient D a R (ha0 a) K j

end Gamma

/-! ### The manifold `Sh_K(ℂ)` -/

section Sh

/-- The component `Γ_j \ 𝒟⁺`. -/
abbrev CompQuot (j : CompIndex D a R (ha0 a) K) : Type :=
  MulAction.orbitRel.Quotient (Gamma D a R (ha0 a) K j) (domainPlusOpens D a)

/-- The inclusion `Γ_j \ 𝒟⁺ → Sh_K(ℂ)`, `[x] ↦ [x, g_j]`. -/
def compIncl (j : CompIndex D a R (ha0 a) K) (q : CompQuot D a R K j) : Sh D a R (ha0 a) K :=
  compMap D a R (ha0 a) K ⟨j, (gammaQuotHomeomorph D a R (ha0 a) K j).symm q⟩

theorem compIncl_mk (j : CompIndex D a R (ha0 a) K) (y : domainPlusOpens D a) :
    compIncl D a R K j (Quotient.mk _ y) =
      Sh.mk D a R (ha0 a) K (y : RealDomain D a) (compRep D a R (ha0 a) K j) := rfl

variable [IsNeatOpenLevel D a R K]

theorem isOpenEmbedding_compIncl (j : CompIndex D a R (ha0 a) K) :
    IsOpenEmbedding (compIncl D a R K j) :=
  (compHomeomorph D a R (ha0 a) K IsNeatOpenLevel.isOpen).isOpenEmbedding.comp
    ((IsOpenEmbedding.sigmaMk (i := j)).comp
      (gammaQuotHomeomorph D a R (ha0 a) K j).symm.isOpenEmbedding)

/-- The component of a point of `Sh_K(ℂ)`. -/
def compIdx (z : Sh D a R (ha0 a) K) : Σ j : CompIndex D a R (ha0 a) K, CompQuot D a R K j :=
  let s := (compHomeomorph D a R (ha0 a) K IsNeatOpenLevel.isOpen).symm z
  ⟨s.1, gammaQuotHomeomorph D a R (ha0 a) K s.1 s.2⟩

theorem compIncl_apply (j : CompIndex D a R (ha0 a) K) (p : GammaQuot D a R (ha0 a) K j) :
    compIncl D a R K j (gammaQuotHomeomorph D a R (ha0 a) K j p) = compMap D a R (ha0 a) K ⟨j, p⟩ := by
  unfold compIncl
  rw [Homeomorph.symm_apply_apply]

theorem compIncl_compIdx (z : Sh D a R (ha0 a) K) :
    compIncl D a R K (compIdx D a R K z).1 (compIdx D a R K z).2 = z := by
  exact (compIncl_apply D a R K _ _).trans
    ((compHomeomorph D a R (ha0 a) K IsNeatOpenLevel.isOpen).apply_symm_apply z)

theorem compIncl_disjoint (j k : CompIndex D a R (ha0 a) K) (x : CompQuot D a R K j)
    (y : CompQuot D a R K k) (h : compIncl D a R K j x = compIncl D a R K k y) : j = k :=
  congrArg Sigma.fst (compMap_injective D a R (ha0 a) K h)

/-- **The charts of `Sh_K(ℂ)`**: those of the components `Γ_j \ 𝒟⁺`, through
`compHomeomorph`. -/
instance instChartedSpaceSh : ChartedSpace (TubeSpace D) (Sh D a R (ha0 a) K) :=
  gluedChartedSpace (compIncl D a R K) (isOpenEmbedding_compIncl D a R K) (compIdx D a R K)
    (compIncl_compIdx D a R K)

/-- **`Sh_K(ℂ)` is a complex-analytic manifold.** -/
instance instIsManifoldSh : IsManifold 𝓘(ℂ, TubeSpace D) ω (Sh D a R (ha0 a) K) :=
  gluedChartedSpace_isManifold (compIncl D a R K) (isOpenEmbedding_compIncl D a R K) (compIdx D a R K)
    (compIncl_compIdx D a R K) (compIncl_disjoint D a R K)

theorem isLocalDiffeomorphAt_compIncl (j : CompIndex D a R (ha0 a) K) (q : CompQuot D a R K j) :
    IsLocalDiffeomorphAt 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω (compIncl D a R K j) q :=
  isLocalDiffeomorphAt_glued (compIncl D a R K) (isOpenEmbedding_compIncl D a R K) (compIdx D a R K)
    (compIncl_compIdx D a R K) (compIncl_disjoint D a R K) j q

/-- `y ↦ [y, g_j]` is a local biholomorphism `𝒟⁺ → Sh_K(ℂ)`. -/
theorem isLocalDiffeomorph_compIncl_mk (j : CompIndex D a R (ha0 a) K) :
    IsLocalDiffeomorph 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω
      (fun y : domainPlusOpens D a => compIncl D a R K j (Quotient.mk _ y)) := fun y =>
  IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_quotientMk y)
    (hg := isLocalDiffeomorphAt_compIncl D a R K j _)

/-- `γ ∈ G(ℚ)₊` acts biholomorphically on `𝒟⁺`. -/
def gplusDiffeomorph (γ : G D a) (hγ : γ ∈ GPlusQ D a (ha0 a).ne') :
    Diffeomorph 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) (domainPlusOpens D a)
      (domainPlusOpens D a) ω where
  toFun y := ⟨ratIso D a (ha0 a).ne' γ • (y : RealDomain D a),
    (ratIso_smul_mem_domainPlus_iff D a (ha0 a) γ y.2).mpr hγ⟩
  invFun y := ⟨ratIso D a (ha0 a).ne' γ⁻¹ • (y : RealDomain D a),
    (ratIso_smul_mem_domainPlus_iff D a (ha0 a) γ⁻¹ y.2).mpr ((GPlusQ D a _).inv_mem hγ)⟩
  left_inv y := Subtype.ext (by simp [map_inv])
  right_inv y := Subtype.ext (by simp [map_inv])
  contMDiff_toFun := (contMDiff_subtypeVal_comp_iff (domainPlusOpens D a) _).mp
    ((contMDiff_ratIso_smul D a (ha0 a).ne' γ).comp contMDiff_subtypeVal)
  contMDiff_invFun := (contMDiff_subtypeVal_comp_iff (domainPlusOpens D a) _).mp
    ((contMDiff_ratIso_smul D a (ha0 a).ne' γ⁻¹).comp contMDiff_subtypeVal)

/-- **`x ↦ [x, g]` is a local biholomorphism `𝒟⁺ → Sh_K(ℂ)`** for every `g ∈ G(𝔸_f)`. -/
theorem isLocalDiffeomorph_shMk (g : GAf D a R) :
    IsLocalDiffeomorph 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω
      (fun y : domainPlusOpens D a => Sh.mk D a R (ha0 a) K (y : RealDomain D a) g) := by
  set j : CompIndex D a R (ha0 a) K := DoubleCoset.mk (GPlusQf D a R (ha0 a)) K g
  obtain ⟨h, hh, k, hk, hout⟩ := DoubleCoset.mk_out_eq_mul (GPlusQf D a R (ha0 a)) K g
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hh
  have heq : (fun y : domainPlusOpens D a => Sh.mk D a R (ha0 a) K (y : RealDomain D a) g) =
      (fun y : domainPlusOpens D a => compIncl D a R K j (Quotient.mk _ y)) ∘
        gplusDiffeomorph D a γ hγ := by
    funext y
    show _ = Sh.mk D a R (ha0 a) K (ratIso D a (ha0 a).ne' γ • (y : RealDomain D a))
      (compRep D a R (ha0 a) K j)
    rw [Sh.mk_eq_mk_iff]
    exact ⟨γ, k, hk, rfl, hout⟩
  rw [heq]
  exact fun y => IsLocalDiffeomorphAt.comp (hf := (gplusDiffeomorph D a γ hγ).isLocalDiffeomorph y)
    (hg := isLocalDiffeomorph_compIncl_mk D a R K j _)

/-- **`x ↦ [x, g]` is holomorphic** on `𝒟⁺`. -/
theorem contMDiff_shMk (g : GAf D a R) :
    ContMDiff 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω
      (fun y : domainPlusOpens D a => Sh.mk D a R (ha0 a) K (y : RealDomain D a) g) :=
  (isLocalDiffeomorph_shMk D a R K g).contMDiff

/-! ### Antiholomorphy of `σ` -/

/-- The chart of `𝒟⁺` is the tube-domain chart. -/
theorem chartAt_domainPlus_apply (y' y : domainPlusOpens D a) :
    chartAt (TubeSpace D) y' y = domainChart D a y := rfl

/-- Near the representative of `z`, the chart of `Sh_K(ℂ)` at `z` is the tube chart. -/
theorem eventually_chartAt_Sh (z : Sh D a R (ha0 a) K) :
    ∀ᶠ y in 𝓝 (compIdx D a R K z).2.out,
      chartAt (TubeSpace D) z (compIncl D a R K (compIdx D a R K z).1 (Quotient.mk _ y)) =
        domainChart D a y := by
  filter_upwards [eventually_chartAt_quotient_mk (E := TubeSpace D) (compIdx D a R K z).2]
    with y hy
  rw [gluedChartAt_apply (compIncl D a R K) (isOpenEmbedding_compIncl D a R K) (compIdx D a R K) (compIncl_compIdx D a R K), hy, chartAt_domainPlus_apply]

theorem compIncl_mk_out (z : Sh D a R (ha0 a) K) :
    compIncl D a R K (compIdx D a R K z).1 (Quotient.mk _ (compIdx D a R K z).2.out) = z := by
  rw [Quotient.out_eq]
  exact compIncl_compIdx D a R K z

theorem isOpenMap_compIncl_mk (j : CompIndex D a R (ha0 a) K) :
    IsOpenMap (fun y : domainPlusOpens D a => compIncl D a R K j (Quotient.mk _ y)) :=
  (isOpenEmbedding_compIncl D a R K j).isOpenMap.comp
    isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.isOpenMap

/-- **Lemma 3.2: `σ` is antiholomorphic** on `Sh_K(ℂ)`: near every `z`, in the charts at `z` and
`σ z`, `σ` is `τ ↦ h(τ̄)` with `h` the (holomorphic) tube action of an isometry
`Ad(δ) r_e`, `δ ∈ G(ℚ)₊`. -/
theorem isAntiholomorphicAt_sigmaSh (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K)
    (z : Sh D a R (ha0 a) K) :
    IsAntiholomorphicAt (E := TubeSpace D) (sigmaSh D a R (ha0 a) K hKe) z := by
  set j := (compIdx D a R K z).1
  set x := (compIdx D a R K z).2.out
  have hz : compIncl D a R K j (Quotient.mk _ x) = z := compIncl_mk_out D a R K z
  set z'' := sigmaSh D a R (ha0 a) K hKe z
  set j'' := (compIdx D a R K z'').1
  set x'' := (compIdx D a R K z'').2.out
  have hz'' : compIncl D a R K j'' (Quotient.mk _ x'') = z'' := compIncl_mk_out D a R K z''
  have h1 : Sh.mk D a R (ha0 a) K (sigmaD D a x) (adEAdelic D a R (ha0 a).ne'
      (compRep D a R (ha0 a) K j)) =
      Sh.mk D a R (ha0 a) K (x'' : RealDomain D a) (compRep D a R (ha0 a) K j'') := by
    rw [← sigmaSh_mk, ← compIncl_mk, ← compIncl_mk, hz, hz'']
  obtain ⟨δ, k, hk, hx'', hg''⟩ := (Sh.mk_eq_mk_iff D a R (ha0 a) K).mp h1
  have hσ : ∀ y : domainPlusOpens D a, sigmaD D a (y : RealDomain D a) ∈ domainPlus D a :=
    fun y => (sigmaD_mem_domainPlus_iff D a _).mpr y.2
  have hδ : δ ∈ GPlusQ D a (ha0 a).ne' :=
    (ratIso_smul_mem_domainPlus_iff D a (ha0 a) δ (hσ x)).mp (hx'' ▸ x''.2)
  set w : domainPlusOpens D a → domainPlusOpens D a := fun y =>
    ⟨ratIso D a (ha0 a).ne' δ • sigmaD D a (y : RealDomain D a),
      (ratIso_smul_mem_domainPlus_iff D a (ha0 a) δ (hσ y)).mpr hδ⟩ with hw
  have hwc : Continuous w :=
    (((continuous_smul_const _ (ratIso D a (ha0 a).ne' δ)).comp (continuous_sigmaD D a)).comp
      continuous_subtypeVal).subtype_mk _
  have hwx : w x = x'' := Subtype.ext hx''.symm
  have key : ∀ y : domainPlusOpens D a,
      sigmaSh D a R (ha0 a) K hKe (compIncl D a R K j (Quotient.mk _ y)) =
        compIncl D a R K j'' (Quotient.mk _ (w y)) := by
    intro y
    rw [compIncl_mk, compIncl_mk, sigmaSh_mk, Sh.mk_eq_mk_iff]
    exact ⟨δ, k, hk, rfl, hg''⟩
  set A : isometryGroup (realFormMtilde D a) := ratIso D a (ha0 a).ne' δ * reflectionE D a
  set h : TubeSpace D → TubeSpace D :=
    tubeAction D a ((A : RealMtilde D ≃ₗ[ℝ] RealMtilde D) : RealMtilde D →ₗ[ℝ] RealMtilde D)
  have hdom : ∀ y : domainPlusOpens D a,
      domainChart D a (w y) = h (star (domainChart D a y)) := by
    intro y
    show domainChart D a (ratIso D a (ha0 a).ne' δ • (reflectionE D a •
      conj _ (y : RealDomain D a))) = _
    rw [← mul_smul, domainChart_smul, domainChart_conj]
  have e1 := eventually_chartAt_Sh D a R K z
  have e2 : ∀ᶠ y in 𝓝 x, chartAt (TubeSpace D) z''
      (compIncl D a R K j'' (Quotient.mk _ (w y))) = domainChart D a (w y) := by
    have e : ∀ᶠ y in 𝓝 (w x), chartAt (TubeSpace D) z''
        (compIncl D a R K j'' (Quotient.mk _ y)) = domainChart D a y := by
      rw [hwx]
      exact eventually_chartAt_Sh D a R K z''
    exact (hwc.tendsto x).eventually e
  have hev : {y | chartAt (TubeSpace D) z''
      (sigmaSh D a R (ha0 a) K hKe (compIncl D a R K j (Quotient.mk _ y))) =
        h (star (chartAt (TubeSpace D) z (compIncl D a R K j (Quotient.mk _ y))))} ∈ 𝓝 x := by
    filter_upwards [e1, e2] with y hy1 hy2
    rw [key, hy2, hy1, hdom]
  have hzz : chartAt (TubeSpace D) z z = domainChart D a x := by
    have := e1.self_of_nhds
    rwa [hz] at this
  refine ⟨(continuous_sigmaSh D a R (ha0 a) K hKe).continuousAt, h, ?_, ?_⟩
  · rw [hzz]
    exact (contDiffOn_tubeAction D a A).contDiffAt ((isOpen_tubeSet D a).mem_nhds
      (star_mem_tubeSet D a (domainChart_mem D a x)))
  · have himg := (isOpenMap_compIncl_mk D a R K j).image_mem_nhds hev
    rw [hz] at himg
    filter_upwards [himg] with z' ⟨y, hy, hyz⟩
    rw [← hyz]
    exact hy

end Sh

open NumberField in
/-- The levels of StatementOne.lean (Pink-neat compact open over `𝓞 ℚ`, `ha = Fact.out`): there
`Sh_K(ℂ)` is a complex-analytic manifold. -/
example (K : Subgroup (GAf D a (𝓞 ℚ))) (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ))))
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) (hK : LevelN.IsPinkNeat K) :
    letI : IsNeatOpenLevel D a (𝓞 ℚ) K := isNeatOpenLevel_of_isPinkNeat D a K hKo hKc hK
    IsManifold 𝓘(ℂ, TubeSpace D) ω (Sh D a (𝓞 ℚ) Fact.out K) :=
  letI : IsNeatOpenLevel D a (𝓞 ℚ) K := isNeatOpenLevel_of_isPinkNeat D a K hKo hKc hK
  inferInstance

end RealLocus.ShManifold

end

#print axioms RealLocus.ShManifold.gluedChartedSpace_isManifold
#print axioms RealLocus.ShManifold.isLocalDiffeomorph_quotientMk
#print axioms RealLocus.ShManifold.isCancelSMul_Gamma
#print axioms RealLocus.ShManifold.properlyDiscontinuousSMul_Gamma
#print axioms RealLocus.ShManifold.instIsManifoldSh
#print axioms RealLocus.ShManifold.isLocalDiffeomorph_shMk
#print axioms RealLocus.ShManifold.contMDiff_shMk
#print axioms RealLocus.ShManifold.isAntiholomorphicAt_sigmaSh
#print axioms RealLocus.ShManifold.isNeatOpenLevel_of_isPinkNeat
