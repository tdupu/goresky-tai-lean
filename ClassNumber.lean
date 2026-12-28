import BlackBox.BorelClassNumber
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Finiteness of class sets for arbitrary open levels

This file formalizes the finiteness of `G(ℚ) \ G(𝔸_f) / K` used in
`latex/real-locus/gt-short.tex` for an arbitrary compact open level `K`.

The black box `TauCeti.IntegralModel.SIntegerModel.finite_doubleCoset_range_finiteDiagonal`
(Borel 1963, Thm. 5.1; Platonov–Rapinchuk, Thm. 5.1) gives finiteness for the maximal level
`K₀ = ∏_v 𝓗(𝒪_v)` of an integral model `𝓗` over `𝒪_K`. Here we deduce it for every open subgroup
`U` of `G(𝔸_{K,f})`:

* `K₀` is compact (each `𝓗(𝒪_v)` is compact, and `K₀` is the product `∏_v 𝓗(𝒪_v)` inside the
  restricted product) and open;
* `V = U ∩ K₀` is open in the compact group `K₀`, hence of finite index in it, so each double coset
  `G(K) x K₀` is a union of finitely many double cosets `G(K) y V`;
* `V ≤ U`, so `G(K) \ G(𝔸_f) / V` surjects onto `G(K) \ G(𝔸_f) / U`.

Compactness of `U` is not needed.

## Main results

* `DoubleCoset.finite_quotient_of_le`, `DoubleCoset.finite_quotient_of_relIndex_ne_zero`: the
  group-theoretic transfer of finiteness.
* `TauCeti.IntegralModel.SIntegerModel.isCompact_localPoints`: integral points are compact.
* `TauCeti.IntegralModel.SIntegerModel.isCompact_integralLevel`,
  `TauCeti.IntegralModel.SIntegerModel.isOpen_integralLevel`: `∏_v 𝓗(𝒪_v)` is compact open.
* `TauCeti.IntegralModel.SIntegerModel.finite_doubleCoset_range_finiteDiagonal_of_isOpen`:
  finiteness of `G(K) \ G(𝔸_{K,f}) / U` for every open subgroup `U`.
-/

open NumberField IsDedekindDomain TensorProduct

namespace DoubleCoset

variable {G : Type*} [Group G]

/-- Enlarging the right-hand subgroup preserves finiteness of the double coset space. -/
theorem finite_quotient_of_le {Γ V U : Subgroup G} (hVU : V ≤ U)
    [Finite (Quotient (Γ : Set G) V)] : Finite (Quotient (Γ : Set G) U) := by
  refine Finite.of_surjective (fun q : Quotient (Γ : Set G) V ↦ mk Γ U q.out) fun q ↦ ?_
  refine ⟨mk Γ V q.out, ?_⟩
  obtain ⟨h, hh, k, hk, he⟩ := mk_out_eq_mul Γ V q.out
  show mk Γ U (mk Γ V q.out).out = q
  rw [he]
  conv_rhs => rw [← out_eq' q]
  rw [eq]
  exact ⟨h⁻¹, inv_mem hh, k⁻¹, inv_mem (hVU hk), by group⟩

/-- Passing to a subgroup of finite index preserves finiteness of the double coset space. -/
theorem finite_quotient_of_relIndex_ne_zero {Γ V U : Subgroup G}
    (hfin : V.relIndex U ≠ 0) [Finite (Quotient (Γ : Set G) U)] :
    Finite (Quotient (Γ : Set G) V) := by
  have : (V.subgroupOf U).FiniteIndex := ⟨hfin⟩
  refine Finite.of_surjective
    (fun p : Quotient (Γ : Set G) U × (U ⧸ V.subgroupOf U) ↦
      mk Γ V (p.1.out * ((p.2.out : U) : G))) fun q ↦ ?_
  obtain ⟨g, rfl⟩ : ∃ g, mk Γ V g = q := ⟨q.out, out_eq' q⟩
  obtain ⟨γ, hγ, k, hk, he⟩ := mk_out_eq_mul Γ U g
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (V.subgroupOf U) (⟨k, hk⟩⁻¹ : U)
  refine ⟨(mk Γ U g, QuotientGroup.mk (⟨k, hk⟩⁻¹ : U)), ?_⟩
  simp only [he, hw]
  rw [eq]
  refine ⟨γ⁻¹, inv_mem hγ, ((w : U) : G)⁻¹, inv_mem (Subgroup.mem_subgroupOf.mp w.2), ?_⟩
  simp [mul_assoc]

end DoubleCoset

namespace TauCeti.IntegralModel.SIntegerModel

open TauCeti.AdelicPoints TauCeti.PointTopology Topology

universe u

section Compact

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)

/-- The integral points `𝓗(𝒪_v)` of an integral model at a place `v ∉ S` with locally compact
completion are compact: they are the points whose values on finitely many generators of `𝓗` lie
in the compact ring `𝒪_v`, and evaluation at generators is a closed embedding. -/
theorem isCompact_localPoints (v : HeightOneSpectrum R) (hv : v ∉ S)
    [IsNonarchimedeanLocalField (v.adicCompletion K)] :
    IsCompact (M.localPoints v hv : Set (LocalPoints R K H v)) := by
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (S.integer K) M.coord).FG)
  let a : t → H := fun i ↦ M.genericFiberEquiv (1 ⊗ₜ (i : M.coord))
  have ha : Algebra.adjoin K (Set.range a) = ⊤ := by
    let f : K ⊗[S.integer K] M.coord →ₐ[K] H := M.genericFiberEquiv.toAlgEquiv
    have hr :
        Set.range a = f '' ((fun x : M.coord ↦ (1 : K) ⊗ₜ[S.integer K] x) '' (t : Set _)) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨1 ⊗ₜ (i : M.coord), ⟨i, i.2, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
    rw [hr, Algebra.adjoin_image, Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ ht,
      Algebra.map_top, AlgHom.range_eq_top]
    exact M.genericFiberEquiv.toAlgEquiv.surjective
  have hemb := isClosedEmbedding_eval_generators (k := K) (R := v.adicCompletion K) ha
  have hO : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace (v.adicCompletionIntegers K)))
  have hset : (M.localPoints v hv : Set (LocalPoints R K H v)) =
      WithConv.ofConv ⁻¹' ((fun (x : H →ₐ[K] v.adicCompletion K) i ↦ x (a i)) ⁻¹'
        Set.univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))) := by
    ext g
    simp [M.mem_localPoints_iff_of_adjoin_eq_top v hv ht, a]
  rw [hset]
  exact isHomeomorph_ofConv.homeomorph.isCompact_preimage.mpr
    (hemb.isCompact_preimage (isCompact_univ_pi fun _ ↦ hO))

end Compact

section Level

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  (M : SIntegerModel R K H ∅)

/-- The maximal level `∏_v 𝓗(𝒪_v)` of an integral model over `R`, as a subgroup of the finite
adelic points. -/
noncomputable abbrev integralLevel : Subgroup (FiniteAdelicPoints R K H) :=
  ⨅ v, (M.localPoints v (Set.notMem_empty v)).comap (finiteLocalProjection R K H v)

theorem mem_integralLevel_iff {x : FiniteAdelicPoints R K H} :
    x ∈ M.integralLevel ↔ ∀ v, finiteLocalProjection R K H v x ∈ M.level v := by
  simp [integralLevel, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- The maximal level is open. -/
theorem isOpen_integralLevel : IsOpen (M.integralLevel : Set (FiniteAdelicPoints R K H)) := by
  have : (M.integralLevel : Set (FiniteAdelicPoints R K H)) =
      {x | ∀ v, finiteLocalProjection R K H v x ∈ M.level v} := by
    ext x
    exact M.mem_integralLevel_iff
  rw [this]
  exact M.isOpen_setOf_forall_finiteLocalProjection_mem_level

/-- The maximal level is compact when every completion is a local field: it is the product
`∏_v 𝓗(𝒪_v)` of compact groups inside the restricted product. -/
theorem isCompact_integralLevel [∀ v : HeightOneSpectrum R,
    IsNonarchimedeanLocalField (v.adicCompletion K)] :
    IsCompact (M.integralLevel : Set (FiniteAdelicPoints R K H)) := by
  let Φ := M.restrictedProductContinuousMulEquiv Set.finite_empty
  have hc : ∀ v, CompactSpace (M.level v : Set (LocalPoints R K H v)) := fun v ↦ by
    rw [M.level_of_notMem (Set.notMem_empty v)]
    exact isCompact_iff_compactSpace.mp (M.isCompact_localPoints v _)
  have hrange : IsCompact (Set.range (RestrictedProduct.structureMap
      (fun v ↦ LocalPoints R K H v) (fun v ↦ (M.level v : Set (LocalPoints R K H v)))
      Filter.cofinite)) :=
    isCompact_range RestrictedProduct.isEmbedding_structureMap.continuous
  have hset : (M.integralLevel : Set (FiniteAdelicPoints R K H)) = Φ ⁻¹' Set.range
      (RestrictedProduct.structureMap (fun v ↦ LocalPoints R K H v)
        (fun v ↦ (M.level v : Set (LocalPoints R K H v))) Filter.cofinite) := by
    ext x
    rw [SetLike.mem_coe, M.mem_integralLevel_iff, Set.mem_preimage]
    constructor
    · intro hx
      exact ⟨fun v ↦ ⟨Φ x v, by simpa [Φ] using hx v⟩, rfl⟩
    · rintro ⟨y, hy⟩ v
      have := (y v).2
      rw [show (y v : LocalPoints R K H v) = Φ x v from congrArg (· v) hy] at this
      simpa [Φ] using this
  rw [hset]
  exact Φ.toHomeomorph.isCompact_preimage.mpr hrange

end Level

/-- **Finiteness of class sets for open levels.** Let `G = Spec H` be an affine group over a number
field `K` with an integral model over `𝒪_K`. For every open subgroup `U` of `G(𝔸_{K,f})`, in
particular every compact open level, `G(K) \ G(𝔸_{K,f}) / U` is finite. Deduced from the black box
`finite_doubleCoset_range_finiteDiagonal` for the maximal level `∏_v 𝓗(𝒪_v)`. -/
theorem finite_doubleCoset_range_finiteDiagonal_of_isOpen {K : Type u} [Field K] [NumberField K]
    {H : Type u} [CommRing H] [HopfAlgebra K H] (M : SIntegerModel (𝓞 K) K H ∅)
    (U : Subgroup (FiniteAdelicPoints (𝓞 K) K H))
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 K) K H))) :
    Finite (DoubleCoset.Quotient
      ((finiteDiagonal (𝓞 K) K H).range : Set (FiniteAdelicPoints (𝓞 K) K H))
      (U : Set (FiniteAdelicPoints (𝓞 K) K H))) := by
  have := M.finite_doubleCoset_range_finiteDiagonal
  have hV : IsOpen ((U ⊓ M.integralLevel : Subgroup _) : Set (FiniteAdelicPoints (𝓞 K) K H)) :=
    hU.inter M.isOpen_integralLevel
  have hfin := Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hV M.isCompact_integralLevel
  have := DoubleCoset.finite_quotient_of_relIndex_ne_zero (Γ := (finiteDiagonal (𝓞 K) K H).range)
    hfin
  exact DoubleCoset.finite_quotient_of_le (V := U ⊓ M.integralLevel) inf_le_left

end TauCeti.IntegralModel.SIntegerModel
