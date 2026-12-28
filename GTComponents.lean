import GTQuotient
import ProperDiscontinuity
import OrderBasisExists

/-!
# Goresky–Tai: the component and the class pieces at the quotient level

`latex/real-locus/gt-short.tex`, Theorem 1.4(3) (`item:gt-compare`): for `K = K_{𝒪_GT}(N)`,
`Φ` induces a biholomorphism `Γ_K \ 𝒟⁺ ≅ Γ_N \ 𝔥₂` carrying `σ` to `τ_GT`; it carries the
component `Γ \ ℋ_M` onto the image of `Γ(N) \ 𝔥₂^{τ_GT}`, and it carries the decomposition of
Theorem 1.1(3) on `Γ_K \ 𝒟⁺`, class by class, onto the decomposition of `(Γ_N \ 𝔥₂)^{τ_GT}`.

`GTDomain.descentHomeomorph_image_classPiece` matches the Rohlfs pieces of `(Γ_K, Ad e)` on
`𝒟⁺` with those of `(Γ_N, τ_GT)` on `𝔥₂`. This file adds the two missing links.

## 1. The component, at the quotient level

* `image_descentBiholomorph_fixed`: `descentBiholomorph` maps the image of
  `Fix(σ_𝒟) ∩ 𝒟⁺ = ℋ_e` in `Γ_K \ 𝒟⁺` onto the image of `𝔥₂^{τ_GT} = {Ω : τ_GT Ω = Ω}` in
  `Γ_N \ 𝔥₂`.
* `range_hyperboloid_eq`: the image of `Γ \ ℋ_M → Γ_K \ 𝒟⁺`, `[w] ↦ [x_w]`, is the image of
  `Fix(σ_𝒟) ∩ 𝒟⁺`; so `image_descentBiholomorph_component`: `descentBiholomorph` maps the
  component `Γ \ ℋ_M` onto the image of `Γ(N) \ 𝔥₂^{τ_GT}`.
* `preimage_componentK_eq_connectedComponent`, `preimage_componentN_eq_connectedComponent`:
  these images are connected components of `Fix(σ̄) ⊆ Γ_K \ 𝒟⁺` and of
  `Fix(τ̄_GT) ⊆ Γ_N \ 𝔥₂` (`N ≥ 3`; freeness and proper discontinuity from GTQuotient.lean).

## 2. The level `K_{𝒪_GT}(N)`

`𝒪_GT` has no explicit `ℤ`-basis, but it is an order of `C⁺(M̃_a)` in the sense of
OrderBasisExists.lean (`isOrder_OGTEven`): `κ(𝒪_GT) = Λ ∩ JΛJ⁻¹` with `Λ = End_ℤ L`, which is a
subgroup of the finitely generated `Λ ≅ M₄(ℤ)` (matrices in the `ℤ`-basis `latCoord` of `L`),
and every endomorphism of `S₀` has a nonzero integer multiple in `Λ ∩ JΛJ⁻¹`
(`exists_nsmul_mem_LamGT`), so it spans. Hence (`KGT_level`, via
`OrderBasisExists.prop_KN_neat_isOrder`): **`K_{𝒪_GT}(N)` is open, compact, neat in Pink's sense
and `IsNeatLevel ℂ`** for `N ≥ 3`, and it is `e`-stable (`GTAdelic.adEAdelic_mem_KN_OGT`).
Proper discontinuity of its arithmetic groups follows (`ProperDiscontinuity`).

## 3. The class pieces of Theorem 1.1(3)

For `K = K_{𝒪_GT}(N)` over `R = 𝓞 ℚ`, `Γ_1 = G(ℚ)₊ ∩ K` (`MainTheorem.gammaG _ _ _ K 1`) is
`Γ_K` (`gammaG_one_eq`), and the trivial twist datum `trivialDatum` (`q = 1`, `θ = Ad e`,
`σ_1 = σ_𝒟`) is the Rohlfs datum `rohlfsKPlus` (`gammaKEquiv_theta`, `plusHomeomorph_sigmaPlus`).
Let `gtChart : Γ_N \ 𝔥₂ → Sh_K(ℂ)` be `chart 1 ∘ (Γ_K \ 𝒟⁺ = Γ_1 \ 𝒟⁺) ∘ (descent)⁻¹`, and
`gtH1Equiv : H¹(⟨τ_GT⟩, Γ_N) ≃ H¹(θ_1, Γ_1)` the induced bijection. Then:

* `fixPiece_trivialDatum_eq`: **for every class `c`, Theorem 1.1(3)'s piece
  `fixPiece trivialDatum (gtH1Equiv c)` is `gtChart '' (Γ_{N,γ} \ {Z : τ_GT Z = γ Z})`**, the
  Goresky–Tai piece of `c`;
* `isOpenEmbedding_gtChart`, `range_gtChart`, `gtChart_tauBar`: `gtChart` is an open embedding
  onto the component `[𝒟⁺ × 1]` of `Sh_K(ℂ)`, carrying `τ̄_GT` to `σ`;
* `fixSh_inter_range_gtChart`: `Sh_K(ℂ)^σ ∩ [𝒟⁺ × 1] = gtChart '' (Γ_N \ 𝔥₂)^{τ_GT}`;
* `range_componentMap_eq_gtChart`: Theorem 1.1(2)'s component (`componentMap`) is
  `gtChart '' (image of 𝔥₂^{τ_GT})`, and it is a connected component of `Sh_K(ℂ)^σ`
  (`gt_component_connectedComponent`);
* `isClopen_gtPiece`, `disjoint_gtPiece`: with the level properties of §2, the GT pieces are open
  and closed in `Sh_K(ℂ)^σ` and pairwise disjoint (Theorem 1.1(3) for this `K`).
* `thm_gt_components`: the bundled statement.

The Goresky–Tai side `(Γ_N \ 𝔥₂)^{τ_GT} = ⨆_{[γ]} Γ_{N,γ} \ {Z : τ_GT Z = γ Z}` is Rohlfs' lemma
(Rohlfs.lean) for `rohlfsNPlus`, proved, not cited.

Instance search does not find `MainTheorem.instMulActionG` and `instMulActionGammaG` at
`D = D0 d hd`, so the file restates them as local instances (the same terms).

No black box is used.

## Not done

Theorem 1.1(3) as assembled in FinalTheorem.lean decomposes over all components `j`, with a
normalised datum `T j` chosen by `exists_twistDatum_of_meetsFix`; for the component of `g = 1`
this file uses `trivialDatum`, as the manuscript does (`g₁ = 1`). The other components `j ≠ 1`
of `Sh_K(ℂ)` are not compared with Goresky–Tai, who work on `Γ_N \ 𝔥₂` only.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CliffordAlgebra IsDedekindDomain NumberField TauCeti.AdelicPoints

noncomputable section

namespace RealLocus.GT

open QuadraticAlgebra RealLocus.Concrete RealLocus.LevelN RealLocus.ShimuraComplex
  RealLocus.Rohlfs RealLocus.OrderBasisExists

/-! ### `𝒪_GT` is an order of `C⁺(M̃_a)` -/

section Order

variable {d : ℤ}

/-- An endomorphism of `S₀` with an integer matrix in the `ℤ`-basis of `L` preserves `L`. -/
theorem mem_Lam_of_latMat_int (hsf : Squarefree d) {X : Module.End ℚ (Sd d)}
    (hX : ∀ i j, ∃ n : ℤ, latMat d X i j = n) : X ∈ Lam d := by
  intro s hs
  choose v hv using latCoord_int hsf hs
  choose A hA using hX
  have hXs : X s = (latCoord d).symm (fun i => ((∑ j, A i j * v j : ℤ) : ℚ)) := by
    apply (latCoord d).injective
    rw [LinearEquiv.apply_symm_apply, ← latMat_mulVec]
    funext i
    simp [Matrix.mulVec, dotProduct, hA, hv]
  rw [hXs]
  exact latCoord_symm_mem _

/-- Every endomorphism of `S₀` has a nonzero integer multiple in `Λ = End_ℤ L`. -/
theorem exists_nsmul_mem_Lam (hsf : Squarefree d) (X : Module.End ℚ (Sd d)) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : ℚ) • X ∈ Lam d := by
  classical
  refine ⟨∏ p : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2), (latMat d X p.1 p.2).den,
    Finset.prod_ne_zero_iff.mpr fun p _ => (latMat d X p.1 p.2).den_nz, ?_⟩
  apply mem_Lam_of_latMat_int hsf
  intro i j
  obtain ⟨k, hk⟩ : (latMat d X i j).den ∣
      ∏ p : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2), (latMat d X p.1 p.2).den :=
    Finset.dvd_prod_of_mem (fun p : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) =>
      (latMat d X p.1 p.2).den) (Finset.mem_univ (i, j))
  refine ⟨k * (latMat d X i j).num, ?_⟩
  have h := Rat.mul_den_eq_num (latMat d X i j)
  rw [latMat_smul, Matrix.smul_apply, smul_eq_mul, hk]
  push_cast
  rw [← h]
  ring

/-- Every endomorphism of `S₀` has a nonzero integer multiple in `Λ ∩ J Λ J⁻¹`. -/
theorem exists_nsmul_mem_LamGT (hsf : Squarefree d) (X : Module.End ℚ (Sd d)) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : ℚ) • X ∈ LamGT d := by
  obtain ⟨n₁, hn₁, h₁⟩ := exists_nsmul_mem_Lam hsf X
  obtain ⟨n₂, hn₂, h₂⟩ := exists_nsmul_mem_Lam hsf (Jinv d * X * J d)
  refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, show _ ∧ _ from ⟨?_, ?_⟩⟩
  · have e : ((n₁ * n₂ : ℕ) : ℚ) • X = n₂ • ((n₁ : ℚ) • X) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      congr 1
      push_cast
      ring
    rw [e]
    exact nsmul_mem (show (n₁ : ℚ) • X ∈ LamSub d from h₁) n₂
  · have e : Jinv d * (((n₁ * n₂ : ℕ) : ℚ) • X) * J d = n₁ • ((n₂ : ℚ) • (Jinv d * X * J d)) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_smul_comm, smul_mul_assoc]
      congr 1
      push_cast
      ring
    rw [e]
    exact nsmul_mem (show (n₂ : ℚ) • (Jinv d * X * J d) ∈ LamSub d from h₂) n₁

variable {hd : d < 0} {γ : Kd d} {a : ℚ}

/-- **`𝒪_GT = κ⁻¹(Λ ∩ JΛJ⁻¹)` as a subring of `C⁺(M̃_a)`**; inside `C(M̃_a)` it is `OGTSub`
(`toCliff_OGTEven`). -/
def OGTEven (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    Subring (even (formMtilde (D0 d hd) a)) :=
  (LamGTSub d hd.ne).comap (kappa (hd := hd) hd.ne ha ha0).toRingEquiv.toRingHom

theorem toCliff_OGTEven (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    toCliff _ (OGTEven (hd := hd) ha ha0) = OGTSub ha ha0 :=
  rfl

/-- **`𝒪_GT` is an order of `C⁺(M̃_a)`**: finitely generated as an abelian group, and spanning
`C⁺(M̃_a)` over `ℚ`. -/
theorem isOrder_OGTEven (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d) :
    IsOrder (OGTEven (hd := hd) ha ha0) := by
  set κ := kappa (hd := hd) hd.ne ha ha0
  constructor
  · let f : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ →ₗ[ℤ] even (formMtilde (D0 d hd) a) :=
      (AddMonoidHom.mk' (fun A => κ.symm ((latCoord d).symm.toLinearMap ∘ₗ
        Matrix.toLin' ((Int.castRingHom ℚ).mapMatrix A) ∘ₗ (latCoord d).toLinearMap))
        (fun A B => by simp only [map_add, LinearMap.add_comp, LinearMap.comp_add])).toIntLinearMap
    have hfg : (LinearMap.range f).FG := by
      rw [LinearMap.range_eq_map]
      exact Module.Finite.fg_top.map f
    have hnoeth : IsNoetherian ℤ (LinearMap.range f) := isNoetherian_of_fg_of_noetherian _ hfg
    refine (AddSubgroup.fg_toIntSubmodule_iff _).mp (isNoetherian_submodule.mp hnoeth _ ?_)
    intro o ho
    have ho' : κ o ∈ LamGTSub d hd.ne := ho
    have hX : κ o ∈ Lam d := ((mem_LamGTSub hd.ne _).mp ho').1
    refine ⟨intMat (latMat d (κ o)), ?_⟩
    show κ.symm _ = o
    rw [RingHom.mapMatrix_apply, map_intMat (latMat_int hsf hX)]
    apply κ.injective
    rw [AlgEquiv.apply_symm_apply]
    refine LinearMap.ext fun s => ?_
    simp [latMat]
  · rw [eq_top_iff]
    intro o _
    obtain ⟨n, hn, hX⟩ := exists_nsmul_mem_LamGT hsf (κ o)
    have hmem : (n : ℚ) • o ∈ OGTEven (hd := hd) ha ha0 := by
      show κ ((n : ℚ) • o) ∈ LamGTSub d hd.ne
      rw [map_smul]
      exact hX
    have e : o = (n : ℚ)⁻¹ • ((n : ℚ) • o) := by
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn), one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  [IsIntegralClosure R ℤ ℚ]

/-- **`K_{𝒪_GT}(N)` is open, compact and neat** (Pink §0.6, hence `IsNeatLevel ℂ`) for `N ≥ 3`:
Proposition 1.2 for the `e`-stable order `𝒪_GT`. -/
theorem KGT_level (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d)
    {N : ℕ} (hN : 3 ≤ N) :
    IsOpen (KGT (hd := hd) R ha ha0 N : Set (GAf (D0 d hd) a R)) ∧
      IsCompact (KGT (hd := hd) R ha ha0 N : Set (GAf (D0 d hd) a R)) ∧
      IsPinkNeat (KGT (hd := hd) R ha ha0 N) ∧ IsNeatLevel ℂ (KGT (hd := hd) R ha ha0 N) := by
  obtain ⟨-, ho, hc, -, -, hp, hn⟩ := prop_KN_neat_isOrder (R := R) ha0
    (isOrder_OGTEven (hd := hd) ha ha0 hsf) (fun _ ho => adEC_mem_OGTSub ha ha0 ho) hN
  exact ⟨ho, hc, hp, hn⟩

end Order

/-! ### Rohlfs pieces of the trivial class and connected components -/

namespace Rohlfs'

open RealLocus.Rohlfs.RohlfsData

variable {Δ X : Type*} [Group Δ] [MulAction Δ X] (S : RohlfsData Δ X)

theorem twistedFixed_one : S.twistedFixed 1 = {x | S.τ x = x} := by
  ext x
  simp [RohlfsData.twistedFixed]

theorem piece_one : S.piece 1 = qmk Δ '' {x | S.τ x = x} := by
  rw [RohlfsData.piece, twistedFixed_one]

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ContinuousConstSMul Δ X]
  [ProperlyDiscontinuousSMul Δ X]

/-- A connected piece is a connected component of `Fix(τ̄)`. -/
theorem preimage_piece_eq_connectedComponent
    (hfree : ∀ (δ : Δ) (x : X), δ • x = x → δ = 1) (hτ : Continuous S.τ) (γ : Δ)
    (hconn : IsConnected (S.piece γ)) (z : Function.fixedPoints S.tauBar)
    (hz : (z : Quot' Δ X) ∈ S.piece γ) :
    ((↑) ⁻¹' S.piece γ : Set (Function.fixedPoints S.tauBar)) = connectedComponent z := by
  have hcl := S.isClopen_piece hfree hτ γ
  have hpc : IsPreconnected ((↑) ⁻¹' S.piece γ : Set (Function.fixedPoints S.tauBar)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Set.image_preimage_eq_inter_range,
      Subtype.range_val, Set.inter_eq_left.mpr (S.piece_subset_fixedPoints γ)]
    exact hconn.isPreconnected
  exact Set.Subset.antisymm (hpc.subset_connectedComponent hz) (hcl.connectedComponent_subset hz)

end Rohlfs'

/-! ### The component at the quotient level -/

section Quotient

variable {d : ℤ} {hd : d < 0} {γ : Kd d} {a : ℚ} [hpos : Fact (0 < a)] [hsf : Fact (Squarefree d)]

theorem descentBiholomorph_apply (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ)
    [hN : Fact (3 ≤ N)] (q : RohlfsData.Quot' (GammaKSub (hd := hd) ha ha0 N)
      (domainPlusOpens (D0 d hd) a)) :
    descentBiholomorph ha ha0 N q =
      descentHomeomorph ha ha0 hsf.out (by have := hN.out; omega) q :=
  rfl

/-- `descentHomeomorph` maps the piece of the trivial cocycle onto the piece of the trivial
cocycle. -/
theorem image_descentHomeomorph_piece_one (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    {N : ℕ} (hN : N ≠ 0) :
    descentHomeomorph ha ha0 hsf.out hN '' (rohlfsKPlus (hd := hd) ha ha0 N).piece 1 =
      (rohlfsNPlus (hd := hd) ha ha0 hsf.out hN).piece 1 := by
  have h := RohlfsData.image_piece (kappaGamma ha ha0 hsf.out hN)
    (periodHomeomorphPlus hd ha hpos.out) (periodHomeomorphPlus_smul ha ha0)
    (rohlfsKPlus (hd := hd) ha ha0 N) (rohlfsNPlus (hd := hd) ha ha0 hsf.out hN)
    (kappaGamma_conjE ha ha0 hsf.out hN) (periodHomeomorphPlus_sigmaPlus ha hpos.out) 1
  rw [map_one] at h
  exact h

/-- **Theorem 1.4(3), the fixed locus**: `descentBiholomorph` maps the image of
`Fix(σ_𝒟) ∩ 𝒟⁺ = ℋ_e` in `Γ_K \ 𝒟⁺` onto the image of `𝔥₂^{τ_GT}` in `Γ_N \ 𝔥₂`. -/
theorem image_descentBiholomorph_fixed (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (N : ℕ) [hN : Fact (3 ≤ N)] :
    descentBiholomorph (hd := hd) ha ha0 N ''
        (RohlfsData.qmk (GammaKSub (hd := hd) ha ha0 N) ''
          {x : domainPlusOpens (D0 d hd) a | sigmaPlus x = x}) =
      RohlfsData.qmk (GammaNSub d hd.ne N) ''
        {Ω : TauCeti.SiegelUpperHalfSpace 2 | tauGTMat d Ω = Ω} := by
  have h := image_descentHomeomorph_piece_one (hd := hd) ha ha0 (N := N)
    (by have := hN.out; omega)
  rw [Rohlfs'.piece_one, Rohlfs'.piece_one] at h
  have hset : {Ω : TauCeti.SiegelUpperHalfSpace 2 | tauGTMat d Ω = Ω} =
      {Ω | (rohlfsNPlus (hd := hd) ha ha0 hsf.out (by have := hN.out; omega : N ≠ 0)).τ Ω = Ω} := by
    ext Ω
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [hset]
  exact h

/-- The map `ℋ_M → Γ_K \ 𝒟⁺`, `w ↦ [x_w]`; its image is the component `Γ \ ℋ_M`. -/
def hypToQuotK (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ)
    (w : UpperHyperboloid (D0 d hd)) :
    RohlfsData.Quot' (GammaKSub (hd := hd) ha ha0 N) (domainPlusOpens (D0 d hd) a) :=
  RohlfsData.qmk _ ⟨planeOfHyperboloid _ a hpos.out w,
    planeOfHyperboloid_mem_domainPlus _ a hpos.out w⟩

omit hsf in
theorem continuous_hypToQuotK (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) :
    Continuous (hypToQuotK (hd := hd) ha ha0 N) :=
  continuous_quotient_mk'.comp
    ((MainTheorem.continuous_planeOfHyperboloid (D := D0 d hd) (a := a)).subtype_mk _)


omit hsf in
/-- **The component `Γ \ ℋ_M` in `Γ_K \ 𝒟⁺` is the image of `Fix(σ_𝒟) ∩ 𝒟⁺`.** -/
theorem range_hyperboloid_eq (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) :
    Set.range (hypToQuotK (hd := hd) ha ha0 N) =
      RohlfsData.qmk (GammaKSub (hd := hd) ha ha0 N) ''
        {x : domainPlusOpens (D0 d hd) a | sigmaPlus x = x} := by
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    have hw : planeOfHyperboloid _ a hpos.out w ∈
        {x | sigmaD (D0 d hd) a x = x} ∩ domainPlus (D0 d hd) a := by
      rw [fix_sigmaD_inter_domainPlus _ a hpos.out]
      exact ⟨w, rfl⟩
    exact ⟨⟨_, planeOfHyperboloid_mem_domainPlus _ a hpos.out w⟩,
      Subtype.ext (show sigmaD (D0 d hd) a _ = _ from hw.1), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : x.1 ∈ {x | sigmaD (D0 d hd) a x = x} ∩ domainPlus (D0 d hd) a :=
      ⟨congrArg Subtype.val hx, x.2⟩
    rw [fix_sigmaD_inter_domainPlus _ a hpos.out] at hx'
    obtain ⟨w, hw⟩ := hx'
    refine ⟨w, ?_⟩
    show RohlfsData.qmk _ _ = RohlfsData.qmk _ x
    congr 1
    exact Subtype.ext hw

/-- **Theorem 1.4(3), the component**: `descentBiholomorph` carries the component
`Γ \ ℋ_M` (the image of `w ↦ [x_w]`) onto the image of `Γ(N) \ 𝔥₂^{τ_GT}` in `Γ_N \ 𝔥₂`. -/
theorem image_descentBiholomorph_component (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (N : ℕ) [Fact (3 ≤ N)] :
    descentBiholomorph (hd := hd) ha ha0 N '' Set.range (hypToQuotK (hd := hd) ha ha0 N) =
      RohlfsData.qmk (GammaNSub d hd.ne N) ''
        {Ω : TauCeti.SiegelUpperHalfSpace 2 | tauGTMat d Ω = Ω} := by
  rw [range_hyperboloid_eq, image_descentBiholomorph_fixed]

omit hpos hsf in
theorem continuous_sigmaPlus :
    Continuous (sigmaPlus : domainPlusOpens (D0 d hd) a → domainPlusOpens (D0 d hd) a) :=
  ((continuous_sigmaD (D0 d hd) a).comp continuous_subtypeVal).subtype_mk _

omit hsf in
theorem continuous_tauPlus (ha : a = γ.re ^ 2 - d * γ.im ^ 2) :
    Continuous (tauPlus (hd := hd) ha hpos.out) := by
  have e : tauPlus (hd := hd) ha hpos.out = periodHomeomorphPlus hd ha hpos.out ∘ sigmaPlus ∘
      (periodHomeomorphPlus hd ha hpos.out).symm := by
    funext Ω
    simp only [Function.comp_apply, periodHomeomorphPlus_sigmaPlus, Homeomorph.apply_symm_apply]
  rw [e]
  exact (periodHomeomorphPlus hd ha hpos.out).continuous.comp
    (continuous_sigmaPlus.comp (periodHomeomorphPlus hd ha hpos.out).symm.continuous)

/-- **The component `Γ \ ℋ_M` is a connected component of `Fix(σ̄) ⊆ Γ_K \ 𝒟⁺`** (`N ≥ 3`). -/
theorem preimage_componentK_eq_connectedComponent (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) (N : ℕ) [hN : Fact (3 ≤ N)]
    (z : Function.fixedPoints (rohlfsKPlus (hd := hd) ha ha0 N).tauBar)
    (hz : (z : RohlfsData.Quot' _ _) ∈ Set.range (hypToQuotK (hd := hd) ha ha0 N)) :
    ((↑) ⁻¹' Set.range (hypToQuotK (hd := hd) ha ha0 N) :
      Set (Function.fixedPoints (rohlfsKPlus (hd := hd) ha ha0 N).tauBar)) =
      connectedComponent z := by
  have hpiece : Set.range (hypToQuotK (hd := hd) ha ha0 N) =
      (rohlfsKPlus (hd := hd) ha ha0 N).piece 1 := by
    rw [Rohlfs'.piece_one, range_hyperboloid_eq]
    rfl
  rw [hpiece] at hz ⊢
  refine Rohlfs'.preimage_piece_eq_connectedComponent _
    (fun _ _ h => gammaK_eq_one_of_smul_eq ha ha0 hN.out h) continuous_sigmaPlus 1 ?_ z hz
  rw [← hpiece]
  exact isConnected_range (continuous_hypToQuotK ha ha0 N)

/-- **The image of `Γ(N) \ 𝔥₂^{τ_GT}` is a connected component of `Fix(τ̄_GT) ⊆ Γ_N \ 𝔥₂`**
(`N ≥ 3`). -/
theorem preimage_componentN_eq_connectedComponent (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) (N : ℕ) [hN : Fact (3 ≤ N)]
    (z : Function.fixedPoints
      (rohlfsNPlus (hd := hd) ha ha0 hsf.out (by have := hN.out; omega : N ≠ 0)).tauBar)
    (hz : (z : RohlfsData.Quot' _ _) ∈ RohlfsData.qmk (GammaNSub d hd.ne N) ''
        {Ω : TauCeti.SiegelUpperHalfSpace 2 | tauGTMat d Ω = Ω}) :
    ((↑) ⁻¹' (RohlfsData.qmk (GammaNSub d hd.ne N) ''
        {Ω : TauCeti.SiegelUpperHalfSpace 2 | tauGTMat d Ω = Ω}) :
      Set (Function.fixedPoints
        (rohlfsNPlus (hd := hd) ha ha0 hsf.out (by have := hN.out; omega : N ≠ 0)).tauBar)) =
      connectedComponent z := by
  have hN0 : N ≠ 0 := by have := hN.out; omega
  have hpiece : RohlfsData.qmk (GammaNSub d hd.ne N) ''
      {Ω : TauCeti.SiegelUpperHalfSpace 2 | tauGTMat d Ω = Ω} =
      (rohlfsNPlus (hd := hd) ha ha0 hsf.out hN0).piece 1 := by
    rw [← image_descentHomeomorph_piece_one ha ha0 hN0, ← image_descentBiholomorph_fixed ha ha0 N,
      Rohlfs'.piece_one]
    rfl
  rw [hpiece] at hz ⊢
  refine Rohlfs'.preimage_piece_eq_connectedComponent _
    (fun _ _ h => gammaN_eq_one_of_smul_eq hd.ne hN.out h) (continuous_tauPlus (hd := hd) ha) 1 ?_ z hz
  rw [← image_descentHomeomorph_piece_one ha ha0 hN0, Rohlfs'.piece_one,
    show {x | (rohlfsKPlus (hd := hd) ha ha0 N).τ x = x} = {x | sigmaPlus x = x} from rfl,
    ← range_hyperboloid_eq]
  exact (isConnected_range (continuous_hypToQuotK ha ha0 N)).image _
    (descentHomeomorph ha ha0 hsf.out hN0).continuous.continuousOn

end Quotient

/-! ### Theorem 1.1(3) for `K = K_{𝒪_GT}(N)`: the class pieces -/

section Pieces

variable {d : ℤ} {hd : d < 0} {γ : Kd d} {a : ℚ} [hpos : Fact (0 < a)]

/-- `MainTheorem.instMulActionG` for `D0 d hd`; instance search does not find the general
instance at `D = D0 d hd`. -/
noncomputable local instance instMulActionG_D0 :
    MulAction (G (D0 d hd) a) (RealDomain (D0 d hd) a) :=
  MainTheorem.instMulActionG _ _

/-- `MainTheorem.instMulActionGammaG` for `D0 d hd`. -/
noncomputable local instance instMulActionGammaG_D0 (K : Subgroup (GAf (D0 d hd) a (𝓞 ℚ)))
    (g : GAf (D0 d hd) a (𝓞 ℚ)) :
    MulAction (MainTheorem.gammaG (D0 d hd) a (𝓞 ℚ) K g) (DPlus (D0 d hd) a) :=
  MainTheorem.instMulActionGammaG _ _ _ _ _

/-- `K = K_{𝒪_GT}(N) ≤ G(𝔸_f)` over `R = 𝓞 ℚ`. -/
abbrev KG (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (N : ℕ) : Subgroup (GAf (D0 d hd) a (𝓞 ℚ)) :=
  KGT (𝓞 ℚ) ha hpos.out.ne' N

theorem KG_adE (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (N : ℕ) :
    ∀ k ∈ KG (hd := hd) ha N, adEAdelic (D0 d hd) a (𝓞 ℚ) (MainTheorem.ha0 a).ne' k ∈ KG ha N :=
  fun _ hk => adEAdelic_mem_KN_OGT (𝓞 ℚ) ha _ hk

/-- **`Γ_1 = G(ℚ)₊ ∩ K_{𝒪_GT}(N)` is `Γ_K`.** -/
theorem gammaG_one_eq (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : N ≠ 0) :
    GammaKSub (hd := hd) ha hpos.out.ne' N = MainTheorem.gammaG (D0 d hd) a (𝓞 ℚ) (KG ha N) 1 := by
  rw [GammaKSub_eq_adelic (𝓞 ℚ) ha _ hsf hN]
  ext g
  rw [MainTheorem.mem_gammaG_iff, MainTheorem.mem_levelGroup_iff, mem_GammaKAdelic]
  simp

/-- `Γ_K ≃* Γ_1`. -/
def gammaKEquiv (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) :
    GammaKSub (hd := hd) ha hpos.out.ne' N ≃* MainTheorem.gammaG (D0 d hd) a (𝓞 ℚ) (KG ha N) 1 :=
  MulEquiv.subgroupCongr (gammaG_one_eq ha hsf hN)

/-- `𝒟⁺` as an open set and as a subtype. -/
def plusHomeomorph : domainPlusOpens (D0 d hd) a ≃ₜ DPlus (D0 d hd) a where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

theorem plusHomeomorph_smul (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : N ≠ 0) (g : GammaKSub (hd := hd) ha hpos.out.ne' N) (x : domainPlusOpens (D0 d hd) a) :
    plusHomeomorph (g • x) = gammaKEquiv ha hsf hN g • plusHomeomorph x :=
  rfl

/-- The trivial twist datum's Rohlfs data on `(Γ_1, 𝒟⁺)`. -/
abbrev trivRohlfs (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (N : ℕ) :=
  (MainTheorem.trivialDatum (D0 d hd) a (𝓞 ℚ) (KG ha N)).rohlfs (KG_adE ha N)

/-- `θ_1 = Ad e` on `Γ_1` corresponds to `Ad e` on `Γ_K`. -/
theorem gammaKEquiv_theta (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : N ≠ 0) (g : GammaKSub (hd := hd) ha hpos.out.ne' N) :
    gammaKEquiv ha hsf hN ((rohlfsKPlus (hd := hd) ha hpos.out.ne' N).θ g) =
      (trivRohlfs ha N).θ (gammaKEquiv ha hsf hN g) := by
  apply Subtype.ext
  show conjEG hpos.out.ne' (g : G (D0 d hd) a) =
    (1 : G (D0 d hd) a)⁻¹ * ShimuraComplex.conjEG (D0 d hd) (MainTheorem.ha0 a).ne' g * 1
  rw [inv_one, one_mul, mul_one]
  rfl

/-- `σ_1 = σ_𝒟` on `𝒟⁺`. -/
theorem plusHomeomorph_sigmaPlus (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (N : ℕ)
    (x : domainPlusOpens (D0 d hd) a) :
    plusHomeomorph (sigmaPlus x) = (trivRohlfs (hd := hd) ha N).τ (plusHomeomorph x) := by
  apply Subtype.ext
  show sigmaD (D0 d hd) a x.1 = (1 : G (D0 d hd) a)⁻¹ • sigmaD (D0 d hd) a x.1
  rw [inv_one, one_smul]

/-- `Γ_K \ 𝒟⁺ ≃ₜ Γ_1 \ 𝒟⁺`, the source of the chart `[x] ↦ [x, 1]`. -/
def quotKHomeomorph (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : N ≠ 0) :
    RohlfsData.Quot' (GammaKSub (hd := hd) ha hpos.out.ne' N) (domainPlusOpens (D0 d hd) a) ≃ₜ
      MainTheorem.QuotG (D0 d hd) a (𝓞 ℚ) (KG ha N) 1 :=
  RohlfsData.quotHomeomorph (gammaKEquiv ha hsf hN) plusHomeomorph (plusHomeomorph_smul ha hsf hN)

/-- `H¹(⟨τ_GT⟩, Γ_N) ≃ H¹(θ_1, Γ_1)`. -/
def gtH1Equiv (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) :
    (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf hN).H1 ≃ (trivRohlfs (hd := hd) ha N).H1 :=
  (kappaH1Plus ha hpos.out.ne' hsf hN).symm.trans
    (RohlfsData.H1Equiv _ _ (gammaKEquiv ha hsf hN) (gammaKEquiv_theta ha hsf hN))

/-- **The Goresky–Tai chart** `Γ_N \ 𝔥₂ → Sh_K(ℂ)`, `[Φ x] ↦ [x, 1]`. -/
def gtChart (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) :
    RohlfsData.Quot' (GammaNSub d hd.ne N) (TauCeti.SiegelUpperHalfSpace 2) →
      Sh (D0 d hd) a (𝓞 ℚ) (MainTheorem.ha0 a) (KG ha N) :=
  MainTheorem.chart (D0 d hd) a (𝓞 ℚ) (KG ha N) 1 ∘ quotKHomeomorph ha hsf hN ∘
    (descentHomeomorph ha hpos.out.ne' hsf hN).symm

theorem gtChart_qmk (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : N ≠ 0) (x : domainPlusOpens (D0 d hd) a) :
    gtChart (hd := hd) ha hsf hN (RohlfsData.qmk _ (periodHomeomorphPlus hd ha hpos.out x)) =
      Sh.mk (D0 d hd) a (𝓞 ℚ) (MainTheorem.ha0 a) (KG ha N) x.1 1 := by
  simp only [gtChart, Function.comp_apply]
  rw [show RohlfsData.qmk _ (periodHomeomorphPlus hd ha hpos.out x) =
      descentHomeomorph (hd := hd) ha hpos.out.ne' hsf hN (RohlfsData.qmk _ x) from rfl,
    Homeomorph.symm_apply_apply]
  rfl

/-- **Theorem 1.4(3), class by class, for Theorem 1.1(3)'s pieces.** For every class
`c ∈ H¹(⟨τ_GT⟩, Γ_N)`, the piece `fixPiece trivialDatum` of `Sh_K(ℂ)^σ` attached to the
corresponding class of `H¹(θ_1, Γ_1)` is the image under `gtChart` of the Goresky–Tai piece
`Γ_{N,γ} \ {Z ∈ 𝔥₂ : τ_GT Z = γ Z}`. -/
theorem fixPiece_trivialDatum_eq (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : N ≠ 0) (c : (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf hN).H1) :
    MainTheorem.fixPiece (D0 d hd) a (𝓞 ℚ) (KG ha N) (KG_adE ha N)
        (MainTheorem.trivialDatum (D0 d hd) a (𝓞 ℚ) (KG ha N)) (gtH1Equiv (hd := hd) ha hsf hN c) =
      gtChart (hd := hd) ha hsf hN '' (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf hN).classPiece c := by
  set c' := (kappaH1Plus ha hpos.out.ne' hsf hN).symm c
  have hN' : (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf hN).classPiece c =
      descentHomeomorph ha hpos.out.ne' hsf hN '' (rohlfsKPlus (hd := hd) ha hpos.out.ne' N).classPiece c' := by
    rw [descentHomeomorph_image_classPiece, Equiv.apply_symm_apply]
  have hK := RohlfsData.image_classPiece (gammaKEquiv ha hsf hN) plusHomeomorph
    (plusHomeomorph_smul ha hsf hN) (rohlfsKPlus (hd := hd) ha hpos.out.ne' N) (trivRohlfs ha N)
    (gammaKEquiv_theta ha hsf hN) (plusHomeomorph_sigmaPlus ha N) c'
  rw [hN']
  simp only [gtChart, Function.comp_apply, Set.image_image, Homeomorph.symm_apply_apply]
  show MainTheorem.chart (D0 d hd) a (𝓞 ℚ) (KG ha N) 1 '' (trivRohlfs ha N).classPiece
    (RohlfsData.H1Equiv _ _ (gammaKEquiv ha hsf hN) (gammaKEquiv_theta ha hsf hN) c') = _
  rw [← hK, Set.image_image]
  rfl

/-- `gtChart` carries `τ̄_GT` to `σ`. -/
theorem gtChart_tauBar (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : N ≠ 0) (q : RohlfsData.Quot' (GammaNSub d hd.ne N) (TauCeti.SiegelUpperHalfSpace 2)) :
    gtChart (hd := hd) ha hsf hN ((rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf hN).tauBar q) =
      sigmaSh (D0 d hd) a (𝓞 ℚ) (MainTheorem.ha0 a) (KG ha N) (KG_adE ha N)
        (gtChart (hd := hd) ha hsf hN q) := by
  obtain ⟨p, rfl⟩ := (descentHomeomorph (hd := hd) ha hpos.out.ne' hsf hN).surjective q
  simp only [gtChart, Function.comp_apply]
  rw [← descentHomeomorph_tauBar, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
    MainTheorem.TwistDatum.sigmaSh_chart (MainTheorem.trivialDatum (D0 d hd) a (𝓞 ℚ) (KG ha N))
      (KG_adE ha N)]
  congr 1
  exact RohlfsData.quotHomeomorph_tauBar _ _ _ (rohlfsKPlus (hd := hd) ha hpos.out.ne' N)
    (trivRohlfs ha N) (plusHomeomorph_sigmaPlus ha N) p

/-- `gtChart` is onto the component `[𝒟⁺ × 1]` of `Sh_K(ℂ)`. -/
theorem range_gtChart (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : N ≠ 0) :
    Set.range (gtChart (hd := hd) ha hsf hN) =
      Set.range (MainTheorem.chart (D0 d hd) a (𝓞 ℚ) (KG ha N) 1) := by
  rw [gtChart, Set.range_comp, Set.range_comp, Homeomorph.range_coe, Set.image_univ,
    Homeomorph.range_coe, Set.image_univ]

/-- With the level properties (`KGT_level`), `gtChart` is an open embedding. -/
theorem isOpenEmbedding_gtChart (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : 3 ≤ N) :
    Topology.IsOpenEmbedding (gtChart (hd := hd) ha hsf (by omega : N ≠ 0)) :=
  ((MainTheorem.isOpenEmbedding_chart (D0 d hd) a (𝓞 ℚ) (KG ha N)
    (KGT_level (𝓞 ℚ) ha hpos.out.ne' hsf hN).1 1).comp
      (quotKHomeomorph ha hsf _).isOpenEmbedding).comp
    (descentHomeomorph ha hpos.out.ne' hsf _).symm.isOpenEmbedding

/-- **`Sh_K(ℂ)^σ ∩ [𝒟⁺ × 1] = gtChart '' (Γ_N \ 𝔥₂)^{τ_GT}`.** -/
theorem fixSh_inter_range_gtChart (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d)
    {N : ℕ} (hN : N ≠ 0) :
    MainTheorem.fixSh (D0 d hd) a (𝓞 ℚ) (KG ha N) (KG_adE ha N) ∩
        Set.range (MainTheorem.chart (D0 d hd) a (𝓞 ℚ) (KG ha N) 1) =
      gtChart (hd := hd) ha hsf hN '' Function.fixedPoints (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf hN).tauBar := by
  have hinj : Function.Injective (gtChart (hd := hd) ha hsf hN) :=
    (MainTheorem.chart_injective (D0 d hd) a (𝓞 ℚ) (KG ha N) 1).comp
      ((quotKHomeomorph ha hsf hN).injective.comp (descentHomeomorph ha hpos.out.ne' hsf hN).symm.injective)
  rw [← range_gtChart (hd := hd) ha hsf hN]
  ext z
  constructor
  · rintro ⟨hz, q, rfl⟩
    refine ⟨q, hinj ?_, rfl⟩
    rw [gtChart_tauBar]
    exact hz
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, q, rfl⟩
    show sigmaSh _ _ _ _ _ _ _ = _
    rw [← gtChart_tauBar]
    exact congrArg _ hq

/-- **Theorem 1.1(2)'s component is `gtChart '' (image of 𝔥₂^{τ_GT})`.** -/
theorem range_componentMap_eq_gtChart (ha : a = γ.re ^ 2 - d * γ.im ^ 2) [hsf : Fact (Squarefree d)]
    (N : ℕ) [hN : Fact (3 ≤ N)] :
    Set.range (MainTheorem.componentMap (D0 d hd) a (𝓞 ℚ) (KG ha N) (KG_adE ha N)) =
      gtChart (hd := hd) ha hsf.out (by have := hN.out; omega : N ≠ 0) ''
        (RohlfsData.qmk (GammaNSub d hd.ne N) ''
          {Ω : TauCeti.SiegelUpperHalfSpace 2 | tauGTMat d Ω = Ω}) := by
  have hN0 : N ≠ 0 := by have := hN.out; omega
  rw [MainTheorem.range_componentMap_eq_fixPiece]
  show MainTheorem.chart (D0 d hd) a (𝓞 ℚ) (KG ha N) 1 '' (trivRohlfs ha N).piece 1 = _
  rw [← image_descentBiholomorph_fixed (hd := hd) ha hpos.out.ne' N]
  have h1 := RohlfsData.image_piece (gammaKEquiv ha hsf.out hN0) plusHomeomorph
    (plusHomeomorph_smul ha hsf.out hN0) (rohlfsKPlus (hd := hd) ha hpos.out.ne' N)
    (trivRohlfs ha N) (gammaKEquiv_theta ha hsf.out hN0) (plusHomeomorph_sigmaPlus ha N) 1
  rw [map_one] at h1
  rw [Rohlfs'.piece_one (rohlfsKPlus (hd := hd) ha hpos.out.ne' N)] at h1
  rw [show ⇑(descentBiholomorph (hd := hd) ha hpos.out.ne' N) =
      ⇑(descentHomeomorph ha hpos.out.ne' hsf.out hN0) from rfl]
  simp only [gtChart, Function.comp_apply, Set.image_image, Homeomorph.symm_apply_apply]
  rw [← h1, Set.image_image, Set.image_image]
  rfl

/-- **The component of Theorem 1.1(2), `gtChart '' (image of 𝔥₂^{τ_GT})`, is a connected
component of `Sh_K(ℂ)^σ`** for `K = K_{𝒪_GT}(N)`, `N ≥ 3`. -/
theorem gt_component_connectedComponent (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    [hsf : Fact (Squarefree d)] (N : ℕ) [hN : Fact (3 ≤ N)]
    (z : MainTheorem.fixSh (D0 d hd) a (𝓞 ℚ) (KG ha N) (KG_adE ha N))
    (hz : (z : Sh (D0 d hd) a (𝓞 ℚ) (MainTheorem.ha0 a) (KG ha N)) ∈
      gtChart (hd := hd) ha hsf.out (by have := hN.out; omega : N ≠ 0) ''
        (RohlfsData.qmk (GammaNSub d hd.ne N) ''
          {Ω : TauCeti.SiegelUpperHalfSpace 2 | tauGTMat d Ω = Ω})) :
    ((↑) ⁻¹' (gtChart (hd := hd) ha hsf.out (by have := hN.out; omega : N ≠ 0) ''
        (RohlfsData.qmk (GammaNSub d hd.ne N) ''
          {Ω : TauCeti.SiegelUpperHalfSpace 2 | tauGTMat d Ω = Ω})) :
        Set (MainTheorem.fixSh (D0 d hd) a (𝓞 ℚ) (KG ha N) (KG_adE ha N))) =
      connectedComponent z := by
  obtain ⟨ho, hc, -, hneat⟩ := KGT_level (𝓞 ℚ) ha hpos.out.ne' hsf.out hN.out
  have hP := ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers (D0 d hd) a
    (KG ha N) hc
  rw [← range_componentMap_eq_gtChart] at hz ⊢
  exact MainTheorem.preimage_range_componentMap_eq_connectedComponent (KG_adE ha N) hneat hP ho z hz

/-- **Theorem 1.1(3) for `K = K_{𝒪_GT}(N)`, `N ≥ 3`, in Goresky–Tai's terms**: the GT pieces
`gtChart '' (Γ_{N,γ} \ {Z : τ_GT Z = γ Z})` are open and closed in `Sh_K(ℂ)^σ`. -/
theorem isClopen_gtPiece (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : 3 ≤ N) (c : (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf (by omega : N ≠ 0)).H1) :
    IsClopen ((↑) ⁻¹' (gtChart (hd := hd) ha hsf (by omega : N ≠ 0) ''
        (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf (by omega : N ≠ 0)).classPiece c) :
      Set (MainTheorem.fixSh (D0 d hd) a (𝓞 ℚ) (KG ha N) (KG_adE ha N))) := by
  obtain ⟨ho, hc, -, hneat⟩ := KGT_level (𝓞 ℚ) ha hpos.out.ne' hsf hN
  have hP := ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers (D0 d hd) a
    (KG ha N) hc
  rw [← fixPiece_trivialDatum_eq]
  exact MainTheorem.isClopen_fixPiece (KG_adE ha N) hneat hP ho _ _

/-- The GT pieces of distinct classes are disjoint. -/
theorem disjoint_gtPiece (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : 3 ≤ N) {c c' : (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf (by omega : N ≠ 0)).H1}
    (hcc' : c ≠ c') :
    Disjoint (gtChart (hd := hd) ha hsf (by omega : N ≠ 0) ''
        (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf (by omega : N ≠ 0)).classPiece c)
      (gtChart (hd := hd) ha hsf (by omega : N ≠ 0) ''
        (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf (by omega : N ≠ 0)).classPiece c') := by
  obtain ⟨-, hc, -, hneat⟩ := KGT_level (𝓞 ℚ) ha hpos.out.ne' hsf hN
  have hP := ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers (D0 d hd) a
    (KG ha N) hc
  rw [← fixPiece_trivialDatum_eq, ← fixPiece_trivialDatum_eq]
  exact MainTheorem.disjoint_fixPiece (KG_adE ha N) hneat hP _
    ((gtH1Equiv (hd := hd) ha hsf (by omega)).injective.ne hcc')

/-- **Theorem 1.4(3) for Theorem 1.1(3), bundled** (`d < 0` squarefree, `a = N(γ) > 0`,
`N ≥ 3`, `K = K_{𝒪_GT}(N)` over `𝓞 ℚ`):

1. `K` is open, compact and neat (`IsNeatLevel ℂ`), and `e`-stable;
2. `gtChart : Γ_N \ 𝔥₂ → Sh_K(ℂ)` is an open embedding carrying `τ̄_GT` to `σ`;
3. `Sh_K(ℂ)^σ ∩ [𝒟⁺ × 1] = gtChart '' (Γ_N \ 𝔥₂)^{τ_GT}`;
4. for every class `c ∈ H¹(⟨τ_GT⟩, Γ_N)`, Theorem 1.1(3)'s piece `fixPiece trivialDatum`
   of the corresponding class is `gtChart` of the Goresky–Tai piece of `c`;
5. Theorem 1.1(2)'s component is `gtChart` of the image of `𝔥₂^{τ_GT}`. -/
theorem thm_gt_components (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d) {N : ℕ}
    (hN : 3 ≤ N) :
    IsOpen (KG (hd := hd) ha N : Set (GAf (D0 d hd) a (𝓞 ℚ))) ∧
    IsCompact (KG (hd := hd) ha N : Set (GAf (D0 d hd) a (𝓞 ℚ))) ∧
    IsNeatLevel ℂ (KG (hd := hd) ha N) ∧
    (∀ k ∈ KG (hd := hd) ha N, adEAdelic (D0 d hd) a (𝓞 ℚ) (MainTheorem.ha0 a).ne' k ∈ KG ha N) ∧
    Topology.IsOpenEmbedding (gtChart (hd := hd) ha hsf (by omega : N ≠ 0)) ∧
    (∀ q, gtChart (hd := hd) ha hsf (by omega : N ≠ 0)
        ((rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf (by omega : N ≠ 0)).tauBar q) =
      sigmaSh (D0 d hd) a (𝓞 ℚ) (MainTheorem.ha0 a) (KG ha N) (KG_adE ha N)
        (gtChart (hd := hd) ha hsf (by omega : N ≠ 0) q)) ∧
    MainTheorem.fixSh (D0 d hd) a (𝓞 ℚ) (KG ha N) (KG_adE ha N) ∩
        Set.range (MainTheorem.chart (D0 d hd) a (𝓞 ℚ) (KG ha N) 1) =
      gtChart (hd := hd) ha hsf (by omega : N ≠ 0) '' Function.fixedPoints
        (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf (by omega : N ≠ 0)).tauBar ∧
    (∀ c : (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf (by omega : N ≠ 0)).H1,
      MainTheorem.fixPiece (D0 d hd) a (𝓞 ℚ) (KG ha N) (KG_adE ha N)
        (MainTheorem.trivialDatum (D0 d hd) a (𝓞 ℚ) (KG ha N))
        (gtH1Equiv (hd := hd) ha hsf (by omega : N ≠ 0) c) =
      gtChart (hd := hd) ha hsf (by omega : N ≠ 0) ''
        (rohlfsNPlus (hd := hd) ha hpos.out.ne' hsf (by omega : N ≠ 0)).classPiece c) ∧
    Set.range (MainTheorem.componentMap (D0 d hd) a (𝓞 ℚ) (KG ha N) (KG_adE ha N)) =
      gtChart (hd := hd) ha hsf (by omega : N ≠ 0) ''
        (RohlfsData.qmk (GammaNSub d hd.ne N) ''
          {Ω : TauCeti.SiegelUpperHalfSpace 2 | tauGTMat d Ω = Ω}) := by
  have : Fact (Squarefree d) := ⟨hsf⟩
  have : Fact (3 ≤ N) := ⟨hN⟩
  obtain ⟨ho, hc, -, hneat⟩ := KGT_level (hd := hd) (𝓞 ℚ) ha hpos.out.ne' hsf hN
  exact ⟨ho, hc, hneat, KG_adE ha N, isOpenEmbedding_gtChart ha hsf hN,
    gtChart_tauBar ha hsf _, fixSh_inter_range_gtChart ha hsf _,
    fun c => fixPiece_trivialDatum_eq ha hsf _ c, range_componentMap_eq_gtChart ha N⟩

end Pieces

end RealLocus.GT

end

#print axioms RealLocus.GT.isOrder_OGTEven
#print axioms RealLocus.GT.KGT_level
#print axioms RealLocus.GT.image_descentBiholomorph_fixed
#print axioms RealLocus.GT.range_hyperboloid_eq
#print axioms RealLocus.GT.image_descentBiholomorph_component
#print axioms RealLocus.GT.preimage_componentK_eq_connectedComponent
#print axioms RealLocus.GT.preimage_componentN_eq_connectedComponent
#print axioms RealLocus.GT.gammaG_one_eq
#print axioms RealLocus.GT.fixPiece_trivialDatum_eq
#print axioms RealLocus.GT.gtChart_tauBar
#print axioms RealLocus.GT.isOpenEmbedding_gtChart
#print axioms RealLocus.GT.fixSh_inter_range_gtChart
#print axioms RealLocus.GT.range_componentMap_eq_gtChart
#print axioms RealLocus.GT.gt_component_connectedComponent
#print axioms RealLocus.GT.isClopen_gtPiece
#print axioms RealLocus.GT.disjoint_gtPiece
#print axioms RealLocus.GT.thm_gt_components
