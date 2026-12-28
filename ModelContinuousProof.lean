import PartOne
import ShManifold
import ModelContinuity
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Gap (C) of PartOne.lean: continuity of an analytic canonical model

`PartOne.ModelContinuous D a hdim K` says: for a smooth quasi-projective canonical model `(X, φ)`
with `IsAnalyticModel`, the bijection `z ↦ shEquiv⁻¹ (φ z)` from `X(ℂ)` to `Sh_K(ℂ)` is
continuous. We prove it (`modelContinuous`) for Pink-neat compact open `K`, assuming
`PartOne.ChartHolomorphic D a hdim` (gap (H), a hypothesis of PartOne's
`thmMainPartOne_of`, proved as `ChartHol.chartHolomorphic`; `PartOneFinal.lean` combines the two).
Here `hdim : 4 ≤ dim M̃_a`, which always holds (`four_le_finrank_Mtilde`):

* the inverse `s ↦ φ⁻¹ (shEquiv s)` is continuous (`continuous_shPoints_symm`; the argument of
  `thmMainPartOne_of`, from `IsAnalyticModel` and (H));
* `Sh_K(ℂ)` is a manifold charted on `TubeSpace D` (`ShManifold.instChartedSpaceSh`, for neat
  `K`) and σ-compact (`sigmaCompactSpace_sh`: `𝒟` is second countable and locally compact,
  `G(𝔸_f)` is second countable, so `G(𝔸_f)/K` is countable and `Sh_K(ℂ)` is a countable union of
  the continuous images `x ↦ [x, g]` of `𝒟`);
* `X(ℂ)` is Hausdorff and locally homeomorphic to opens in `ℂⁿ`; invariance of domain makes the
  continuous bijection `Sh_K(ℂ) → X(ℂ)` open (`ModelContinuity.isOpenMap_points_of_continuous_bijective`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.Shimura Topology Set Filter
open TauCeti.SchemePointTopology RealLocus.StatementOne
open RealLocus.Concrete RealLocus.ShimuraComplex RealLocus.GSpinScheme
open RealLocus.ShIdentification NumberField RealLocus.PartOne RealLocus.ShManifold

noncomputable section

namespace RealLocus.ModelContinuousProof

variable (D : Datum) (a : ℚ) [Fact (0 < a)] (hdim : 4 ≤ Module.finrank ℚ (Mtilde D))

/-- `𝒟` is second countable: it embeds openly in `TubeSpace D`. -/
instance instSecondCountableTopologyRealDomain : SecondCountableTopology (RealDomain D a) :=
  (isOpenEmbedding_domainChart D a).isEmbedding.secondCountableTopology

omit [Fact (0 < a)] in
/-- For open `K`, `G(𝔸_f)/K` is countable: its classes are disjoint nonempty open sets in the
second countable `G(𝔸_f)`. -/
theorem countable_quotient (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) : Countable (GAf D a (𝓞 ℚ) ⧸ K) := by
  have hc := Set.PairwiseDisjoint.countable_of_isOpen
    (s := fun c : GAf D a (𝓞 ℚ) ⧸ K => {b : GAf D a (𝓞 ℚ) | (b : GAf D a (𝓞 ℚ) ⧸ K) = c})
    (a := univ) ?_ ?_ ?_
  · exact Set.countable_univ_iff.mp hc
  · intro c _ d _ hcd
    exact Set.disjoint_left.2 fun b hb hb' => hcd (hb.symm.trans hb')
  · intro c _
    have hset : {b : GAf D a (𝓞 ℚ) | (b : GAf D a (𝓞 ℚ) ⧸ K) = c} =
        (fun b => c.out⁻¹ * b) ⁻¹' (K : Set (GAf D a (𝓞 ℚ))) := by
      ext b
      have h := @QuotientGroup.eq _ _ K c.out b
      rw [QuotientGroup.out_eq'] at h
      exact eq_comm.trans h
    rw [hset]
    exact hKo.preimage (continuous_const.mul continuous_id)
  · intro c _
    exact ⟨c.out, QuotientGroup.out_eq' c⟩

/-- **`Sh_K(ℂ)` is σ-compact** for open `K`: it is the countable union over `G(𝔸_f)/K` of the
continuous images of the σ-compact `𝒟` under `x ↦ [x, g]`. -/
theorem sigmaCompactSpace_sh (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) :
    SigmaCompactSpace (Sh D a (𝓞 ℚ) Fact.out K) := by
  have := countable_quotient D a K hKo
  rw [← isSigmaCompact_univ_iff]
  have huniv : (univ : Set (Sh D a (𝓞 ℚ) Fact.out K)) =
      ⋃ c : GAf D a (𝓞 ℚ) ⧸ K,
        range fun x : RealDomain D a => Sh.mk D a (𝓞 ℚ) Fact.out K x c.out := by
    refine (eq_univ_of_forall fun z => ?_).symm
    obtain ⟨x, b, rfl⟩ := Sh.mk_surjective D a (𝓞 ℚ) Fact.out K z
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K b
    refine mem_iUnion.2 ⟨(b : GAf D a (𝓞 ℚ) ⧸ K), x, ?_⟩
    change Sh.mk D a (𝓞 ℚ) Fact.out K x (b : GAf D a (𝓞 ℚ) ⧸ K).out = _
    rw [hk]
    refine (Sh.mk_eq_mk_iff D a (𝓞 ℚ) Fact.out K).2 ⟨1, (k : GAf D a (𝓞 ℚ))⁻¹, K.inv_mem k.2,
      by simp, by simp [mul_assoc]⟩
  rw [huniv]
  exact isSigmaCompact_iUnion _ fun c => isSigmaCompact_range
    ((continuous_Sh_mk D a (𝓞 ℚ) Fact.out K).comp (continuous_id.prodMk continuous_const))

/-- **The inverse of an analytic model is continuous** (the argument of
`PartOne.thmMainPartOne_of`): `s ↦ φ⁻¹ (shEquiv s)` from `Sh_K(ℂ)` to `X(ℂ)`, from
`IsAnalyticModel` and gap (H). -/
theorem continuous_shPoints_symm (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) (hch : ChartHolomorphic D a hdim)
    {X : Scheme.{0}} (f : X ⟶ Spec (.of (gspin D a hdim).reflexField))
    (φ : Points (R := ℂ) f ≃ (gspin D a hdim).ShPoints K)
    (han : IsAnalyticModel (gspin D a hdim) K f φ) :
    Continuous fun s : Sh D a (𝓞 ℚ) Fact.out K =>
      φ.symm (shEquiv Fact.out hdim (domainBasepoint D a Fact.out) K s) := by
  have ha : 0 < a := Fact.out
  refine (isQuotientMap_quotient_mk' (s := shSetoid D a (𝓞 ℚ) ha K)).continuous_iff.mpr ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨x, b⟩
  have hsrc : ∀ x' : RealDomain D a, x' ∈ (domainChartHomeomorph D a).source := fun x' => by
    rw [domainChartHomeomorph_source]; trivial
  have hFb : ContinuousAt (fun x' => φ.symm
      (shEquiv ha hdim (domainBasepoint D a ha) K (Sh.mk D a (𝓞 ℚ) ha K x' b))) x := by
    have h₁ := ((han b (TubeSpace D) (chartFamily D a hdim) _ (hch x)).continuousAt).comp
      ((domainChartHomeomorph D a).continuousAt (hsrc x))
    refine h₁.congr (Eventually.of_forall fun x' => ?_)
    simp only [Function.comp_apply, chartFamily, (domainChartHomeomorph D a).left_inv (hsrc x')]
    rfl
  have hnhds : {p : RealDomain D a × GAf D a (𝓞 ℚ) | b⁻¹ * p.2 ∈ K} ∈ 𝓝 (x, b) := by
    refine IsOpen.mem_nhds (hKo.preimage (continuous_const.mul continuous_snd)) ?_
    simp [K.one_mem]
  refine (hFb.comp continuousAt_fst).congr (Filter.mem_of_superset hnhds fun p hp => ?_)
  change φ.symm (shEquiv ha hdim (domainBasepoint D a ha) K (Sh.mk D a (𝓞 ℚ) ha K p.1 b)) =
    φ.symm (shEquiv ha hdim (domainBasepoint D a ha) K (Sh.mk D a (𝓞 ℚ) ha K p.1 p.2))
  congr 2
  refine (Sh.mk_eq_mk_iff D a (𝓞 ℚ) ha K).mpr ⟨1, b⁻¹ * p.2, hp, by simp, ?_⟩
  simp

/-- **Gap (C) of PartOne.lean holds** for Pink-neat compact open `K`, given gap (H)
`ChartHolomorphic`: the bijection `X(ℂ) → Sh_K(ℂ)` of a smooth quasi-projective analytic
canonical model is continuous. Its inverse is continuous (`continuous_shPoints_symm`), `Sh_K(ℂ)`
is a σ-compact manifold, and `X(ℂ)` is Hausdorff and locally Euclidean, so by invariance of
domain the inverse is open. -/
theorem modelContinuous (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    (hK : LevelN.IsPinkNeat K) (hch : ChartHolomorphic D a hdim) :
    ModelContinuous D a hdim K := by
  intro X f φ hsm hqp han _
  have ha : 0 < a := Fact.out
  have := hsm
  have : IsSeparated f := ModelContinuity.isSeparated_of_isQuasiProjectiveOver hqp
  have : IsNeatOpenLevel D a (𝓞 ℚ) K := isNeatOpenLevel_of_isPinkNeat D a K hKo hKc hK
  have : SigmaCompactSpace (Sh D a (𝓞 ℚ) ha K) := sigmaCompactSpace_sh D a K hKo
  let ψ : Sh D a (𝓞 ℚ) ha K ≃ Points (R := ℂ) f :=
    (shEquiv ha hdim (domainBasepoint D a ha) K).trans φ.symm
  have hψ : Continuous ψ := continuous_shPoints_symm D a hdim K hKo hch f φ han
  have hopen : IsOpenMap ψ :=
    ModelContinuity.isOpenMap_points_of_continuous_bijective f (E := TubeSpace D) hψ
      ψ.bijective
  have hcont : Continuous ψ.symm := by
    refine continuous_def.2 fun U hU => ?_
    rw [← Equiv.image_eq_preimage_symm]
    exact hopen U hU
  exact hcont

end RealLocus.ModelContinuousProof

end

#print axioms RealLocus.ModelContinuousProof.modelContinuous
