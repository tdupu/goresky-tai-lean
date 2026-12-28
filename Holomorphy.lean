import DomainComplex
import GPlus
import ShimuraComplex
import Similarity
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Quotient

/-!
# Holomorphy of the group actions, of `σ_𝒟` and of the similarity map

`latex/real-locus/gt-short.tex`, §1.1 ("Domain"), Lemma 3.2 and Theorem 1.3(2). The complex
structure on `𝒟` is the single tube-domain chart of `DomainComplex.lean`.

## Main declarations

* `contMDiff_adIso_smul`, `contMDiff_ratIso_smul`: `G(ℝ)` (through `adIso`) and `G(ℚ)`
  (through `ratIso`) act holomorphically on `𝒟`.
* `IsAntiholomorphicChart`: a map `𝒟_a → 𝒟_{a'}` is antiholomorphic when in the tube charts it
  is `τ ↦ h(τ̄)` with `h` analytic on the tube. Mathlib has no notion of antiholomorphic map
  between manifolds; since `x ↦ x̄` is `τ ↦ τ̄` in the chart (`domainChart_conj`), this is
  equivalent to `f ∘ conj` being holomorphic, which is also proved.
* `isAntiholomorphicChart_sigmaD`, `contMDiff_sigmaD_comp_conj`: `σ_𝒟 = r_e ∘ conj` is
  antiholomorphic, `h = r_e` in tube coordinates; `isAntiholomorphicChart_conj`: orientation
  reversal (which exchanges `𝒟^±`, `conj_mem_domainPlus_iff`) is antiholomorphic.
* `contMDiff_planeMap`, `planeDiffeomorph`: a real similitude `M̃_{a,ℝ} → M̃_{a',ℝ}` of positive
  factor induces a biholomorphism `𝒟_a ≅ 𝒟_{a'}`; `domainSimilarityBiholomorph` is
  Theorem 1.3(2)'s `domainSimilarityHomeomorph` upgraded to a biholomorphism
  (`coe_domainSimilarityBiholomorph`).
* `ShimuraComplex.isManifold_gammaQuotient`, `ShimuraComplex.gammaQuotHomeomorph`: when `Γ_j`
  acts freely and properly discontinuously on `𝒟⁺`, the orbit space `Γ_j \ 𝒟⁺` is a complex
  manifold (Mathlib's `MulAction.isManifold_quotient`), homeomorphic to the component
  `GammaQuot j` of `ShimuraComplex.lean`.

## Not done

* Antiholomorphy of `σ` on `Sh_K(ℂ)`: the complex structure is put on each `Γ_j \ 𝒟⁺`
  separately; a complex structure on `Sh_K(ℂ)` itself (through `compHomeomorph`) and the map
  `σ` between components `j ↦ j'` are not yet formalized.
* The hypotheses `ProperlyDiscontinuousSMul` and `IsCancelSMul` (freeness) for `Γ_j` are taken
  as instances; they are not derived from neatness of `K` here.
-/

open scoped ContDiff Manifold

/-! ### Subtypes of open sets: an analytic version of `ContMDiff.subtypeVal_comp_iff` -/

section OpensAux

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

theorem RealLocus.contMDiff_subtypeVal_comp_iff {n : ℕ∞ω} (U : TopologicalSpace.Opens M')
    (f : M → U) :
    ContMDiff I I' n (Subtype.val ∘ f) ↔ ContMDiff I I' n f := by
  simp only [ContMDiff, ContMDiffAt, ContMDiffWithinAt]
  exact forall_congr' fun x => ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _

end OpensAux

namespace RealLocus

open OrientedPositivePlanes

namespace Concrete

variable (D : Datum) (a : ℚ)

/-! ### 1. `G(ℝ)` and `G(ℚ)` act holomorphically -/

/-- `G(ℝ)` acts holomorphically on `𝒟` through `Ad = adIso`. -/
theorem contMDiff_adIso_smul [Fact (0 < a)] (g : RealG D a) :
    ContMDiff 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω
      (fun x : RealDomain D a => adIso (realFormMtilde D a) g • x) :=
  contMDiff_smul_domain D a _

/-- `G(ℚ)` acts holomorphically on `𝒟` through `ratIso`. -/
theorem contMDiff_ratIso_smul [Fact (0 < a)] (ha : a ≠ 0) (γ : G D a) :
    ContMDiff 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω
      (fun x : RealDomain D a => ShimuraComplex.ratIso D a ha γ • x) :=
  contMDiff_smul_domain D a _

/-! ### 2. `σ_𝒟` and orientation reversal are antiholomorphic -/

/-- `f : 𝒟_a → 𝒟_{a'}` is antiholomorphic: in the tube charts `f` is `τ ↦ h(τ̄)` with `h`
analytic on the tube. -/
def IsAntiholomorphicChart (a a' : ℚ) (f : RealDomain D a → RealDomain D a') : Prop :=
  ∃ h : TubeSpace D → TubeSpace D, ContDiffOn ℂ ω h (tubeSet D a) ∧
    ∀ x, domainChart D a' (f x) = h (star (domainChart D a x))

/-- Orientation reversal `x ↦ x̄` (which exchanges `𝒟^±`) is antiholomorphic: `h = id`. -/
theorem isAntiholomorphicChart_conj :
    IsAntiholomorphicChart D a a (conj (realFormMtilde D a)) :=
  ⟨id, contDiffOn_id, fun x => domainChart_conj D a x⟩

/-- In tube coordinates `σ_𝒟(τ) = r_e(τ̄)`, with `r_e` acting by `tubeAction`. -/
theorem domainChart_sigmaD (x : RealDomain D a) :
    domainChart D a (sigmaD D a x) =
      tubeAction D a ((reflectionE D a : RealMtilde D ≃ₗ[ℝ] RealMtilde D) :
        RealMtilde D →ₗ[ℝ] RealMtilde D) (star (domainChart D a x)) := by
  show domainChart D a (reflectionE D a • conj _ x) = _
  rw [domainChart_smul, domainChart_conj]

/-- **`σ_𝒟` is antiholomorphic** (`gt-short.tex` §1.1, Lemma 3.2). -/
theorem isAntiholomorphicChart_sigmaD : IsAntiholomorphicChart D a a (sigmaD D a) :=
  ⟨_, contDiffOn_tubeAction D a (reflectionE D a), domainChart_sigmaD D a⟩

/-- Equivalently, `σ_𝒟 ∘ conj = r_e` is holomorphic. -/
theorem contMDiff_sigmaD_comp_conj [Fact (0 < a)] :
    ContMDiff 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω
      (fun x : RealDomain D a => sigmaD D a (conj _ x)) := by
  have h : (fun x : RealDomain D a => sigmaD D a (conj _ x)) =
      fun x => reflectionE D a • x := by
    funext x
    show reflectionE D a • conj _ (conj _ x) = _
    rw [conj_conj]
  rw [h]
  exact contMDiff_smul_domain D a _

/-- `conj ∘ conj = id` is holomorphic, the corresponding statement for orientation reversal. -/
theorem contMDiff_conj_comp_conj [Fact (0 < a)] :
    ContMDiff 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω
      (fun x : RealDomain D a => conj _ (conj (realFormMtilde D a) x)) := by
  have h : (fun x : RealDomain D a => conj _ (conj (realFormMtilde D a) x)) = id :=
    funext fun x => conj_conj _ x
  rw [h]
  exact contMDiff_id

/-! ### 3. Similitudes induce biholomorphisms (Theorem 1.3(2)) -/

variable {D a} {a' : ℚ}

theorem polar_similitude (Φ : Similitude (realFormMtilde D a) (realFormMtilde D a'))
    (u v : RealMtilde D) :
    QuadraticMap.polar (realFormMtilde D a') (Φ.toLinearEquiv u) (Φ.toLinearEquiv v) =
      (Φ.factor : ℝ) * QuadraticMap.polar (realFormMtilde D a) u v := by
  unfold QuadraticMap.polar
  rw [← map_add, Φ.map_app, Φ.map_app, Φ.map_app]
  ring

/-- In tube coordinates the plane map of `Φ` is `τ ↦ (Φ_ℂ Φ(τ))_W / (Φ_ℂ Φ(τ))_y`. -/
theorem domainChart_planeMap (Φ : Similitude (realFormMtilde D a) (realFormMtilde D a'))
    (hΦ : Φ.IsPositive) (x : RealDomain D a) :
    domainChart D a' (Similitude.planeMap hΦ x) =
      tubeAction D a (Φ.toLinearEquiv : RealMtilde D →ₗ[ℝ] RealMtilde D)
        (domainChart D a x) := by
  set τ : tubeSet D a := ⟨domainChart D a x, domainChart_mem D a x⟩
  have hx : x = tubeToDomain D a τ := (tubeToDomain_domainChart D a x).symm
  have hτ : domainChart D a x = τ.1 := rfl
  rw [hτ, hx, tubeAction_eq_isoCoord]
  obtain ⟨hQ, hP⟩ := tubeFrame_iso D a τ.1
  show domainChart D a' (Quotient.mk'' (Similitude.mapFrame hΦ (tubeFrame D a τ))) = _
  rw [domainChart_mk_iso]
  · rfl
  · show realFormMtilde D a' (Φ.toLinearEquiv (tubeU D a τ.1)) =
      realFormMtilde D a' (Φ.toLinearEquiv (tubeV D a τ.1))
    rw [Φ.map_app, Φ.map_app, hQ]
  · show QuadraticMap.polar (realFormMtilde D a') (Φ.toLinearEquiv (tubeU D a τ.1))
      (Φ.toLinearEquiv (tubeV D a τ.1)) = 0
    rw [polar_similitude, hP, mul_zero]

/-- The plane map of a positive similitude is analytic in tube coordinates. -/
theorem contDiffOn_tubeAction_similitude
    (Φ : Similitude (realFormMtilde D a) (realFormMtilde D a')) (hΦ : Φ.IsPositive) :
    ContDiffOn ℂ ω (tubeAction D a (Φ.toLinearEquiv : RealMtilde D →ₗ[ℝ] RealMtilde D))
      (tubeSet D a) := by
  set gl : RealMtilde D →ₗ[ℝ] RealMtilde D := (Φ.toLinearEquiv : RealMtilde D →ₗ[ℝ] RealMtilde D)
  have hL : ContDiff ℂ ω fun τ : TubeSpace D => complexify D gl (isoLift D a τ) :=
    (LinearMap.toContinuousLinearMap (complexify D gl)).contDiff.comp (contDiff_isoLift D a)
  intro τ hτ
  have hne : (complexify D gl (isoLift D a τ)).1.1.1 ≠ 0 := by
    rw [complexify_isoLift]
    exact yPair_ne_zero D a' _ (Similitude.mapFrame hΦ (tubeFrame D a ⟨τ, hτ⟩)).2
  have hy : ContDiffAt ℂ ω (fun τ : TubeSpace D => (complexify D gl (isoLift D a τ)).1.1.1) τ :=
    (contDiff_fst.comp (contDiff_fst.comp (contDiff_fst.comp hL))).contDiffAt
  have hw : ContDiffAt ℂ ω (fun τ : TubeSpace D =>
      ((complexify D gl (isoLift D a τ)).1.2, (complexify D gl (isoLift D a τ)).2)) τ :=
    ((contDiff_snd.comp (contDiff_fst.comp hL)).prodMk (contDiff_snd.comp hL)).contDiffAt
  exact ((hy.inv hne).smul hw).contDiffWithinAt

/-- The plane map of a positive similitude `M̃_{a,ℝ} → M̃_{a',ℝ}` is holomorphic. -/
theorem contMDiff_planeMap [Fact (0 < a)] [Fact (0 < a')]
    (Φ : Similitude (realFormMtilde D a) (realFormMtilde D a')) (hΦ : Φ.IsPositive) :
    ContMDiff 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω
      (Similitude.planeMap hΦ : RealDomain D a → RealDomain D a') := by
  apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_domainChart D a')
  have hchart : ContMDiff 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω (domainChart D a) :=
    contMDiff_isOpenEmbedding (isOpenEmbedding_domainChart D a)
  have hR := (contDiffOn_tubeAction_similitude Φ hΦ).contMDiffOn.comp_contMDiff hchart
    (fun x => domainChart_mem D a x)
  have heq : (domainChart D a' ∘ (Similitude.planeMap hΦ : RealDomain D a → RealDomain D a')) =
      tubeAction D a (Φ.toLinearEquiv : RealMtilde D →ₗ[ℝ] RealMtilde D) ∘ domainChart D a := by
    funext x
    exact domainChart_planeMap Φ hΦ x
  rw [heq]
  exact hR

/-- A positive similitude `M̃_{a,ℝ} → M̃_{a',ℝ}` induces a biholomorphism `𝒟_a ≅ 𝒟_{a'}`. -/
noncomputable def planeDiffeomorph [Fact (0 < a)] [Fact (0 < a')]
    (Φ : Similitude (realFormMtilde D a) (realFormMtilde D a')) (hΦ : Φ.IsPositive) :
    Diffeomorph 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) (RealDomain D a) (RealDomain D a') ω where
  toEquiv := (Similitude.planeHomeomorph hΦ).toEquiv
  contMDiff_toFun := contMDiff_planeMap Φ hΦ
  contMDiff_invFun := contMDiff_planeMap Φ.symm hΦ.symm

theorem coe_planeDiffeomorph [Fact (0 < a)] [Fact (0 < a')]
    (Φ : Similitude (realFormMtilde D a) (realFormMtilde D a')) (hΦ : Φ.IsPositive) :
    ⇑(planeDiffeomorph Φ hΦ) = ⇑(Similitude.planeHomeomorph hΦ) := rfl

variable (D a)

/-- `a' = λ c² a > 0` when `a, λ > 0`, `c ≠ 0`. -/
theorem fact_pos_similar (ha : 0 < a) (c lam : ℚ) (hc : c ≠ 0) (hlam : 0 < lam) :
    Fact (0 < lam * c ^ 2 * a) :=
  ⟨mul_pos (mul_pos hlam (lt_of_le_of_ne (sq_nonneg c) (pow_ne_zero 2 hc).symm)) ha⟩

/-- **Theorem 1.3(2), biholomorphism.** The map `𝒟_a → 𝒟_{a'}` induced by
`Φ_ℝ = (φ ⊕ c⁻¹) ⊗ ℝ` is a biholomorphism (both directions analytic in the tube charts). -/
noncomputable def domainSimilarityBiholomorph (c lam : ℚ) (hc : c ≠ 0) (hlam : 0 < lam)
    (φ : M D ≃ₗ[ℚ] M D) (hφ : ∀ m, formM D (φ m) = lam * formM D m)
    [Fact (0 < a)] [Fact (0 < lam * c ^ 2 * a)] :
    Diffeomorph 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) (RealDomain D a)
      (RealDomain D (lam * c ^ 2 * a)) ω :=
  planeDiffeomorph _ (realBaseChangeSimilitude_isPositive D a c lam hc hlam φ hφ)

theorem coe_domainSimilarityBiholomorph (c lam : ℚ) (hc : c ≠ 0) (hlam : 0 < lam)
    (φ : M D ≃ₗ[ℚ] M D) (hφ : ∀ m, formM D (φ m) = lam * formM D m)
    [Fact (0 < a)] [Fact (0 < lam * c ^ 2 * a)] :
    ⇑(domainSimilarityBiholomorph D a c lam hc hlam φ hφ) =
      ⇑(domainSimilarityHomeomorph D a c lam hc hlam φ hφ) := rfl

/-- The inverse of `domainSimilarityHomeomorph` is holomorphic too. -/
theorem contMDiff_domainSimilarityHomeomorph_symm (c lam : ℚ) (hc : c ≠ 0) (hlam : 0 < lam)
    (φ : M D ≃ₗ[ℚ] M D) (hφ : ∀ m, formM D (φ m) = lam * formM D m)
    [Fact (0 < a)] [Fact (0 < lam * c ^ 2 * a)] :
    ContMDiff 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω
      (domainSimilarityHomeomorph D a c lam hc hlam φ hφ).symm :=
  (domainSimilarityBiholomorph D a c lam hc hlam φ hφ).contMDiff_invFun

/-! ### Topology of `𝒟⁺` -/

instance instT2SpaceRealDomain : T2Space (RealDomain D a) :=
  (isOpenEmbedding_domainChart D a).isEmbedding.t2Space

instance instLocallyCompactSpaceRealDomain : LocallyCompactSpace (RealDomain D a) :=
  (isOpenEmbedding_domainChart D a).locallyCompactSpace

instance instLocallyCompactSpaceDomainPlusOpens : LocallyCompactSpace (domainPlusOpens D a) :=
  (domainPlusOpens D a).isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace

end Concrete

/-! ### 4. The components `Γ_j \ 𝒟⁺` -/

namespace ShimuraComplex

open Concrete

variable (D : Datum) (a : ℚ)
  (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (ha : 0 < a) (K : Subgroup (GAf D a R))

theorem ratIso_smul_mem_domainPlus_of_mem_Gamma (j : CompIndex D a R ha K)
    (γ : Gamma D a R ha K j) (x : domainPlusOpens D a) :
    ratIso D a ha.ne' (γ : G D a) • (x : RealDomain D a) ∈ domainPlusOpens D a :=
  (ratIso_smul_mem_domainPlus_iff D a ha γ x.2).mpr ((mem_Gamma_iff D a R ha K j γ).mp γ.2).1

/-- `Γ_j ⊂ G(ℚ)₊` acts on `𝒟⁺` through `ratIso`. -/
noncomputable instance gammaMulAction (j : CompIndex D a R ha K) :
    MulAction (Gamma D a R ha K j) (domainPlusOpens D a) where
  smul γ x := ⟨ratIso D a ha.ne' (γ : G D a) • (x : RealDomain D a),
    ratIso_smul_mem_domainPlus_of_mem_Gamma D a R ha K j γ x⟩
  one_smul x := Subtype.ext (by
    show ratIso D a ha.ne' ((1 : Gamma D a R ha K j) : G D a) • (x : RealDomain D a) = x
    simp)
  mul_smul γ γ' x := Subtype.ext (by
    show ratIso D a ha.ne' ((γ * γ' : Gamma D a R ha K j) : G D a) • (x : RealDomain D a) =
      ratIso D a ha.ne' (γ : G D a) • ratIso D a ha.ne' (γ' : G D a) • (x : RealDomain D a)
    rw [Subgroup.coe_mul, map_mul, mul_smul])

theorem coe_gamma_smul (j : CompIndex D a R ha K) (γ : Gamma D a R ha K j)
    (x : domainPlusOpens D a) :
    ((γ • x : domainPlusOpens D a) : RealDomain D a) =
      ratIso D a ha.ne' (γ : G D a) • (x : RealDomain D a) := rfl

instance gammaContinuousConstSMul (j : CompIndex D a R ha K) :
    ContinuousConstSMul (Gamma D a R ha K j) (domainPlusOpens D a) :=
  ⟨fun γ => ((continuous_smul_const _ (ratIso D a ha.ne' (γ : G D a))).comp
    continuous_subtypeVal).subtype_mk _⟩

/-- `Γ_j` acts holomorphically on `𝒟⁺`. -/
instance gammaContMDiffConstSMul [Fact (0 < a)] (j : CompIndex D a R ha K) :
    ContMDiffConstSMul 𝓘(ℂ, TubeSpace D) ω (Gamma D a R ha K j) (domainPlusOpens D a) :=
  ⟨fun γ => (contMDiff_subtypeVal_comp_iff (domainPlusOpens D a) _).mp
    ((contMDiff_ratIso_smul D a ha.ne' (γ : G D a)).comp contMDiff_subtypeVal)⟩

/-- **`Γ_j \ 𝒟⁺` is a complex manifold** when `Γ_j` acts freely (`IsCancelSMul`) and properly
discontinuously. -/
theorem isManifold_gammaQuotient [Fact (0 < a)] (j : CompIndex D a R ha K)
    [ProperlyDiscontinuousSMul (Gamma D a R ha K j) (domainPlusOpens D a)]
    [IsCancelSMul (Gamma D a R ha K j) (domainPlusOpens D a)] :
    IsManifold 𝓘(ℂ, TubeSpace D) ω
      (MulAction.orbitRel.Quotient (Gamma D a R ha K j) (domainPlusOpens D a)) :=
  inferInstance

/-- The orbit space `Γ_j \ 𝒟⁺` is the component `GammaQuot j` of `ShimuraComplex.lean`. -/
noncomputable def gammaQuotHomeomorph (j : CompIndex D a R ha K) :
    GammaQuot D a R ha K j ≃ₜ
      MulAction.orbitRel.Quotient (Gamma D a R ha K j) (domainPlusOpens D a) where
  toFun := Quotient.map' (fun x : DPlus D a => (⟨x.1, x.2⟩ : domainPlusOpens D a))
    (fun x y h => by
      obtain ⟨γ, hγ, hy⟩ := h
      refine ⟨(⟨γ, hγ⟩ : Gamma D a R ha K j)⁻¹, Subtype.ext ?_⟩
      show ratIso D a ha.ne' (γ⁻¹) • (y : RealDomain D a) = x
      rw [hy, map_inv, inv_smul_smul])
  invFun := Quotient.map' (fun x : domainPlusOpens D a => (⟨x.1, x.2⟩ : DPlus D a))
    (fun x y h => by
      obtain ⟨γ, hγ⟩ := h
      refine ⟨(γ : G D a)⁻¹, (Gamma D a R ha K j).inv_mem γ.2, ?_⟩
      have h1 : ratIso D a ha.ne' (γ : G D a) • (y : RealDomain D a) = x :=
        congrArg Subtype.val hγ
      show (y : RealDomain D a) = ratIso D a ha.ne' ((γ : G D a)⁻¹) • (x : RealDomain D a)
      rw [← h1, map_inv, inv_smul_smul])
  left_inv q := Quotient.inductionOn q fun _ => rfl
  right_inv q := Quotient.inductionOn q fun _ => rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).quotient_map' _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).quotient_map' _

end ShimuraComplex

end RealLocus

#print axioms RealLocus.Concrete.contMDiff_adIso_smul
#print axioms RealLocus.Concrete.contMDiff_ratIso_smul
#print axioms RealLocus.Concrete.isAntiholomorphicChart_conj
#print axioms RealLocus.Concrete.isAntiholomorphicChart_sigmaD
#print axioms RealLocus.Concrete.contMDiff_sigmaD_comp_conj
#print axioms RealLocus.Concrete.contMDiff_planeMap
#print axioms RealLocus.Concrete.planeDiffeomorph
#print axioms RealLocus.Concrete.domainSimilarityBiholomorph
#print axioms RealLocus.Concrete.coe_domainSimilarityBiholomorph
#print axioms RealLocus.Concrete.contMDiff_domainSimilarityHomeomorph_symm
#print axioms RealLocus.ShimuraComplex.isManifold_gammaQuotient
#print axioms RealLocus.ShimuraComplex.gammaQuotHomeomorph
