import GTDomain
import LevelN

/-!
# Goresky–Tai: the adelic level `K_{𝒪_GT}(N)` and the split form of Theorem 1.4

`latex/real-locus/gt-short.tex`, Theorem 1.4 (`thm:gt`) and §7. This file closes two of the
recorded divergences (D9 of `REVIEW-2026-12-21.md`) of `GTComparison.lean` / `GTDomain.lean`.

## `Γ_K` is `G(ℚ)₊ ∩ K_{𝒪_GT}(N)` for the adelic level

`GTComparison.GammaK` is defined on rational points: `Ns g > 0`, `g^{±1} ∈ 𝒪_GT`,
`g - 1 ∈ N 𝒪_GT`. Here `𝒪_GT` becomes a subring of `C(M̃_a)` (`OGTSub`, contained in `C⁺`), the
adelic level is LevelN.lean's `K_{𝒪_GT}(N) = {g ∈ G(𝔸_f) : g, g⁻¹ ∈ 𝒪̂_GT, g - 1 ∈ N 𝒪̂_GT}`
(`LevelN.KN`), and

* `mem_GammaK_iff_adelic`, `GammaK_eq_adelic`: **`Γ_K = G(ℚ)₊ ∩ K_{𝒪_GT}(N)`**
  (`GammaKAdelic`, inside `G(ℚ)` through the diagonal `diagQ`), for `N ≠ 0`, `d` squarefree and
  any `R` with fraction field `ℚ` that is the integral closure of `ℤ` (`R = ℤ`, `𝓞 ℚ`);
* `GammaKSub_eq_adelic`: the same as subgroups.

The proof reads `𝒪_GT` through integer-valued linear tests: `X ∈ End_ℤ L` iff
`b₀(s, X t) ∈ ℤ` for all `s, t ∈ L` (self-duality of `L`, `GTDomain.InL_of_b0_int`), so
`𝒪_GT = {o ∈ C⁺ : f(o) ∈ ℤ}` for a family of `ℚ`-linear forms `f` (`testA`, `testB`). Base
change of such a form maps `𝒪̂_GT` into `Ẑ`, and `ℚ ∩ Ẑ = ℤ` (Tau Ceti
`algebraMap_mem_integralAdeles_iff`), so `1 ⊗ o ∈ 𝒪̂_GT` iff `o ∈ 𝒪_GT` for even `o`
(`one_tmul_mem_hatO_OGT_iff`). The level is `e`-stable (`adEAdelic_mem_KN_OGT`).

## Theorem 1.4 restated

* `kappaG_GammaKAdelic` (`κ(G(ℚ)₊ ∩ K_{𝒪_GT}(N)) = Γ_N`) and `kappaG_GammaAdelic`
  (`κ(Spin_M(ℚ) ∩ K_{𝒪_GT}(N)) = Γ(N)`): Theorem 1.4(2) with the adelic group. The rational
  versions `GTComparison.kappaG_GammaK`, `kappaG_Gamma` are recovered through
  `GammaK_eq_adelic`.
* `thm_gt`: the statement bundled, with `Φ : 𝒟⁺ ≅ 𝔥₂` the biholomorphism
  `GTDomain.periodBiholomorphPlus`, `κ`-equivariant for `Γ_K = G(ℚ)₊ ∩ K_{𝒪_GT}(N)`.
* `thm_gt_of_split`: the same under the manuscript's hypothesis "`(d, a)_ℚ` split"
  (`ℍ[ℚ, d, a] ≅ M₂(ℚ)`), which produces `γ ∈ ℚ(√d)` with `a = N(γ)`
  (`WittIndex.wittIndex_quadDatum_eq_two_iff_norm`, `_split`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CliffordAlgebra IsDedekindDomain TensorProduct NumberField
open scoped Quaternion

noncomputable section

namespace RealLocus.GT

open QuadraticAlgebra RealLocus.Concrete RealLocus.LevelN RealLocus.ShimuraComplex
  RealLocus.GSpinScheme RealLocus.GSpinIntegral FiniteAdeleRing

/-! ### Rational elements of `𝒪̂'` -/

section General

attribute [-instance] DivisionRing.toRatAlgebra

variable {D : Datum} {a : ℚ} {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ]
  [IsFractionRing R ℚ]

/-- The diagonal image of `δ ∈ G(ℚ)` in `𝔸_f ⊗ C(M̃)` is `1 ⊗ δ`. (The same statement is
`MainTheorem.toUnits_diagQ_coe`, which is not imported here.) -/
theorem toUnits_diagQ_coe' (δ : G D a) :
    ((toUnits D a R (diagQ D a R δ) : (AfC D a R)ˣ) : AfC D a R) =
      (1 : FiniteAdeleRing R ℚ) ⊗ₜ[ℚ] ((δ : (CliffordAlgebra (formMtilde D a))ˣ) :
        CliffordAlgebra (formMtilde D a)) := by
  obtain ⟨y, rfl⟩ := (gspinHopfRationalPointsMulEquiv D a).surjective δ
  rw [← finiteDiagonal_eq_diagQ, TauCeti.AdelicPoints.finiteDiagonal_def]
  have h := map_pointsMulEquiv (Q := formMtilde D a)
    (CommAlgCat.ofHom (Algebra.ofId ℚ (FiniteAdeleRing R ℚ)) :
      CommAlgCat.of ℚ ℚ ⟶ CommAlgCat.of ℚ (FiniteAdeleRing R ℚ)) y
  simp only [CommAlgCat.hom_ofHom] at h
  change ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ))
    (AlgHom.mapValue (Algebra.ofId ℚ _) y) : (AfC D a R)ˣ) : AfC D a R) = _
  rw [← h, GSpinScheme.coe_pointsMap]
  set z := ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℚ) y :
    (ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) : ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a))
  have hz : z = (1 : ℚ) ⊗ₜ[ℚ] (Algebra.TensorProduct.lid ℚ _ z) := by
    conv_lhs =>
      rw [← (Algebra.TensorProduct.lid ℚ (CliffordAlgebra (formMtilde D a))).symm_apply_apply z]
    rfl
  rw [hz, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  rfl

variable [IsIntegralClosure R ℤ ℚ]

/-- **Integer-valued linear tests survive base change.** If a `ℚ`-linear form `f` on `C(M̃)` is
integer-valued on `𝒪'`, and `1 ⊗ o ∈ 𝒪̂' = Ẑ ⊗ 𝒪'`, then `f(o) ∈ ℤ`: `id ⊗ f` maps `𝒪̂'` into
`Ẑ`, and `ℚ ∩ Ẑ = ℤ`. -/
theorem int_of_one_tmul_mem_hatO {O : Subring (CliffordAlgebra (formMtilde D a))}
    (f : CliffordAlgebra (formMtilde D a) →ₗ[ℚ] ℚ) (hf : ∀ o ∈ O, ∃ n : ℤ, f o = n)
    {o : CliffordAlgebra (formMtilde D a)}
    (ho : (1 : FiniteAdeleRing R ℚ) ⊗ₜ[ℚ] o ∈ hatO D a R O) : ∃ n : ℤ, f o = n := by
  set F : AfC D a R →ₗ[ℚ] FiniteAdeleRing R ℚ :=
    (TensorProduct.rid ℚ (FiniteAdeleRing R ℚ)).toLinearMap ∘ₗ f.lTensor (FiniteAdeleRing R ℚ)
  have hF : ∀ (x : FiniteAdeleRing R ℚ) (o : CliffordAlgebra (formMtilde D a)),
      F (x ⊗ₜ[ℚ] o) = f o • x := fun x o => by
    simp [F]
  have key : F ((1 : FiniteAdeleRing R ℚ) ⊗ₜ[ℚ] o) ∈ integralAdeles R ℚ := by
    refine hatO_induction (P := fun z => F z ∈ integralAdeles R ℚ) ?_ ?_ ?_ ho
    · rw [map_zero]; exact zero_mem _
    · intro x hx o' ho'
      obtain ⟨n, hn⟩ := hf o' ho'
      rw [hF, hn, Int.cast_smul_eq_zsmul]
      exact zsmul_mem hx n
    · intro z w hz hw
      rw [map_add]
      exact add_mem hz hw
  rw [hF, ← Algebra.algebraMap_eq_smul_one, algebraMap_mem_integralAdeles_iff] at key
  obtain ⟨r, hr⟩ := key
  have hint : IsIntegral ℤ (f o) := hr ▸ (IsIntegralClosure.isIntegral ℤ ℚ r).algebraMap
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨n, by rw [← hn]; simp⟩

end General

/-! ### The real spinor norm of a rational point -/

section SpinorNorm

variable {D : Datum} {a : ℚ}

theorem cliffToReal_reverse (x : CliffordAlgebra (formMtilde D a)) :
    cliffToReal D a (reverse x) = reverse (cliffToReal D a x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [reverse.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℚ ℝ (CliffordAlgebra (realFormMtilde D a)), reverse.commutes]
  | ι m => rw [reverse_ι, cliffToReal_ι, reverse_ι]
  | mul x y hx hy => rw [reverse.map_mul, map_mul, map_mul, hx, hy, reverse.map_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- If the rational spinor norm `g g^*` of `g ∈ G(ℚ)` is the scalar `c`, then the real spinor
norm of `g ⊗ 1 ∈ G(ℝ)` is `c`. -/
theorem Ns_toReal_eq (ha0 : a ≠ 0) (g : G D a) {c : ℚ}
    (hc : Grading.Ns (formMtilde D a) ((g : (CliffordAlgebra (formMtilde D a))ˣ) :
      CliffordAlgebra (formMtilde D a)) = algebraMap ℚ _ c) :
    ((Concrete.Ns ha0 (toReal D a ha0 g) : ℝˣ) : ℝ) = c := by
  apply CliffordAlgebra.algebraMap_injective (realFormMtilde D a)
  rw [← Ns_spec, coe_toReal, Grading.Ns, ← cliffToReal_reverse, ← map_mul]
  change cliffToReal D a (Grading.Ns (formMtilde D a) _) = _
  rw [hc, AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ ℝ (CliffordAlgebra (realFormMtilde D a))]
  simp

end SpinorNorm

/-! ### `Λ`, `Λ ∩ J Λ J⁻¹` and `𝒪_GT` as subrings -/

section Subrings

variable {d : ℤ}

variable (d) in
/-- `Λ = End_ℤ L` as a subring of `End_ℚ(S₀)`. -/
def LamSub : Subring (Module.End ℚ (Sd d)) where
  carrier := Lam d
  mul_mem' {X Y} hX hY := by
    intro s hs
    exact hX _ (hY s hs)
  one_mem' := by
    intro s hs
    exact hs
  add_mem' {X Y} hX hY := by
    intro s hs
    exact InL_add (hX s hs) (hY s hs)
  zero_mem' := by
    intro s _
    exact InL_zero
  neg_mem' {X} hX := by
    intro s hs
    exact InL_neg (hX s hs)

variable (d) in
/-- `X ↦ J⁻¹ X J`, a ring endomorphism of `End_ℚ(S₀)`. -/
def conjJ (hd0 : d ≠ 0) : Module.End ℚ (Sd d) →+* Module.End ℚ (Sd d) where
  toFun X := Jinv d * X * J d
  map_one' := by rw [mul_one, Jinv_mul_J hd0]
  map_mul' X Y := by
    show Jinv d * (X * Y) * J d = Jinv d * X * J d * (Jinv d * Y * J d)
    simp only [mul_assoc]
    rw [← mul_assoc (J d) (Jinv d), J_mul_Jinv hd0, one_mul]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' X Y := by rw [mul_add, add_mul]

variable (d) in
/-- `Λ ∩ J Λ J⁻¹` as a subring. -/
def LamGTSub (hd0 : d ≠ 0) : Subring (Module.End ℚ (Sd d)) :=
  LamSub d ⊓ (LamSub d).comap (conjJ d hd0)

theorem mem_LamGTSub (hd0 : d ≠ 0) (X : Module.End ℚ (Sd d)) :
    X ∈ LamGTSub d hd0 ↔ X ∈ LamGT d := Iff.rfl

variable {hd : d < 0} {γ : Kd d} {a : ℚ}

/-- **`𝒪_GT = κ⁻¹(End_ℤ L ∩ J End_ℤ(L) J⁻¹)`** as a subring of `C(M̃_a)` (contained in
`C⁺(M̃_a)`). -/
def OGTSub (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    Subring (CliffordAlgebra (formMtilde (D0 d hd) a)) :=
  ((LamGTSub d hd.ne).comap
      ((kappa (hd := hd) hd.ne ha ha0).toRingEquiv.toRingHom)).map
    (even (formMtilde (D0 d hd) a)).val.toRingHom

theorem mem_OGTSub (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (o : CliffordAlgebra (formMtilde (D0 d hd) a)) :
    o ∈ OGTSub ha ha0 ↔ ∃ ho : o ∈ even (formMtilde (D0 d hd) a), ⟨o, ho⟩ ∈ OGT ha ha0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨ho, h⟩
    exact ⟨⟨o, ho⟩, h, rfl⟩

theorem coe_mem_OGTSub_iff (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (x : even (formMtilde (D0 d hd) a)) :
    (x : CliffordAlgebra (formMtilde (D0 d hd) a)) ∈ OGTSub ha ha0 ↔ x ∈ OGT ha ha0 := by
  rw [mem_OGTSub]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩

theorem OGTSub_le_even (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    {o : CliffordAlgebra (formMtilde (D0 d hd) a)} (ho : o ∈ OGTSub ha ha0) :
    o ∈ even (formMtilde (D0 d hd) a) :=
  ((mem_OGTSub ha ha0 o).1 ho).1

/-- `𝒪_GT` is `e`-stable, as a subring of `C(M̃_a)`. -/
theorem adEC_mem_OGTSub (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    {o : CliffordAlgebra (formMtilde (D0 d hd) a)} (ho : o ∈ OGTSub ha ha0) :
    adEC (D0 d hd) ha0 o ∈ OGTSub ha ha0 := by
  obtain ⟨he, hx⟩ := (mem_OGTSub ha ha0 o).1 ho
  rw [adEC_apply, ← coe_adEven ha0 ⟨o, he⟩]
  exact (coe_mem_OGTSub_iff ha ha0 _).2 (OGT_eStable ha ha0 hx)

end Subrings

/-! ### Linear tests for `𝒪_GT` -/

section Tests

variable {d : ℤ} {hd : d < 0} {γ : Kd d} {a : ℚ}

variable (hd a) in
/-- The even-monomial projection `C(M̃_a) → C⁺(M̃_a)`. -/
def evenPartL : CliffordAlgebra (formMtilde (D0 d hd) a) →ₗ[ℚ] even (formMtilde (D0 d hd) a) where
  toFun o := ⟨evenProjLat (D0 d hd) a o, evenProjM_mem _ _ o⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' c x := Subtype.ext (map_smul _ c x)

theorem evenPartL_of_mem {o : CliffordAlgebra (formMtilde (D0 d hd) a)}
    (ho : o ∈ even (formMtilde (D0 d hd) a)) : evenPartL hd a o = ⟨o, ho⟩ :=
  Subtype.ext (evenProjM_of_mem _ _ ho)

variable (d) in
/-- `X ↦ b₀(s, X t)`. -/
def evalB (s t : Sd d) : Module.End ℚ (Sd d) →ₗ[ℚ] ℚ where
  toFun X := b0 d s (X t)
  map_add' X Y := by simp only [LinearMap.add_apply, map_add]
  map_smul' c X := by simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]

variable (d) in
/-- `X ↦ J⁻¹ X J`, as a `ℚ`-linear map. -/
def conjJL : Module.End ℚ (Sd d) →ₗ[ℚ] Module.End ℚ (Sd d) where
  toFun X := Jinv d * X * J d
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by rw [mul_smul_comm, smul_mul_assoc]; rfl

/-- The test `o ↦ b₀(s, κ(o⁺) t)`. -/
def testA (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (s t : Sd d) :
    CliffordAlgebra (formMtilde (D0 d hd) a) →ₗ[ℚ] ℚ :=
  evalB d s t ∘ₗ (kappa (hd := hd) hd.ne ha ha0).toLinearMap ∘ₗ evenPartL hd a

/-- The test `o ↦ b₀(s, J⁻¹ κ(o⁺) J t)`. -/
def testB (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (s t : Sd d) :
    CliffordAlgebra (formMtilde (D0 d hd) a) →ₗ[ℚ] ℚ :=
  evalB d s t ∘ₗ conjJL d ∘ₗ (kappa (hd := hd) hd.ne ha ha0).toLinearMap ∘ₗ evenPartL hd a

theorem testA_of_mem (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (s t : Sd d)
    {o : CliffordAlgebra (formMtilde (D0 d hd) a)} (ho : o ∈ even (formMtilde (D0 d hd) a)) :
    testA ha ha0 s t o = b0 d s (kappa (hd := hd) hd.ne ha ha0 ⟨o, ho⟩ t) := by
  simp only [testA, LinearMap.coe_comp, Function.comp_apply, evenPartL_of_mem ho]
  rfl

theorem testB_of_mem (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (s t : Sd d)
    {o : CliffordAlgebra (formMtilde (D0 d hd) a)} (ho : o ∈ even (formMtilde (D0 d hd) a)) :
    testB ha ha0 s t o =
      b0 d s ((Jinv d * kappa (hd := hd) hd.ne ha ha0 ⟨o, ho⟩ * J d) t) := by
  simp only [testB, LinearMap.coe_comp, Function.comp_apply, evenPartL_of_mem ho]
  rfl

/-- `X ∈ End_ℤ L` iff `b₀(s, X t) ∈ ℤ` for all `s, t ∈ L` (self-duality of `L`). -/
theorem mem_Lam_iff_b0 (hd0 : d ≠ 0) (hsf : Squarefree d) (X : Module.End ℚ (Sd d)) :
    X ∈ Lam d ↔ ∀ s t, InL d s → InL d t → ∃ n : ℤ, b0 d s (X t) = n :=
  ⟨fun hX _ t hs ht => b0_int hd0 hsf hs (hX t ht),
    fun h t ht => InL_of_b0_int hd0 fun s hs => h s t hs ht⟩

/-- **`𝒪_GT` is cut out by integer-valued linear tests** inside `C⁺(M̃_a)`. -/
theorem mem_OGTSub_iff_test (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {o : CliffordAlgebra (formMtilde (D0 d hd) a)}
    (ho : o ∈ even (formMtilde (D0 d hd) a)) :
    o ∈ OGTSub ha ha0 ↔ ∀ s t, InL d s → InL d t →
      (∃ n : ℤ, testA ha ha0 s t o = n) ∧ ∃ n : ℤ, testB ha ha0 s t o = n := by
  rw [mem_OGTSub]
  constructor
  · rintro ⟨h, hx⟩ s t hs ht
    rw [testA_of_mem ha ha0 s t h, testB_of_mem ha ha0 s t h]
    exact ⟨(mem_Lam_iff_b0 hd.ne hsf _).1 hx.1 s t hs ht,
      (mem_Lam_iff_b0 hd.ne hsf _).1 hx.2 s t hs ht⟩
  · intro H
    refine ⟨ho, (mem_Lam_iff_b0 hd.ne hsf _).2 fun s t hs ht => ?_,
      (mem_Lam_iff_b0 hd.ne hsf _).2 fun s t hs ht => ?_⟩
    · have := (H s t hs ht).1
      rwa [testA_of_mem ha ha0 s t ho] at this
    · have := (H s t hs ht).2
      rwa [testB_of_mem ha ha0 s t ho] at this

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  [IsIntegralClosure R ℤ ℚ]

variable (R) in
/-- **`𝒪̂_GT ∩ C⁺(M̃_a) = 𝒪_GT`** on rational elements: for even `o`, `1 ⊗ o ∈ 𝒪̂_GT` iff
`o ∈ 𝒪_GT`. -/
theorem one_tmul_mem_hatO_OGT_iff (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {o : CliffordAlgebra (formMtilde (D0 d hd) a)}
    (ho : o ∈ even (formMtilde (D0 d hd) a)) :
    (1 : FiniteAdeleRing R ℚ) ⊗ₜ[ℚ] o ∈ hatO (D0 d hd) a R (OGTSub ha ha0) ↔
      o ∈ OGTSub ha ha0 := by
  refine ⟨fun h => ?_, fun h => tmul_mem_hatO (one_mem _) h⟩
  rw [mem_OGTSub_iff_test ha ha0 hsf ho]
  intro s t hs ht
  have hA : ∀ o' ∈ OGTSub (hd := hd) ha ha0, ∃ n : ℤ, testA ha ha0 s t o' = n := fun o' ho' =>
    (((mem_OGTSub_iff_test ha ha0 hsf (OGTSub_le_even ha ha0 ho')).1 ho') s t hs ht).1
  have hB : ∀ o' ∈ OGTSub (hd := hd) ha ha0, ∃ n : ℤ, testB ha ha0 s t o' = n := fun o' ho' =>
    (((mem_OGTSub_iff_test ha ha0 hsf (OGTSub_le_even ha ha0 ho')).1 ho') s t hs ht).2
  exact ⟨int_of_one_tmul_mem_hatO _ hA h, int_of_one_tmul_mem_hatO _ hB h⟩

end Tests

/-! ### `Γ_K = G(ℚ)₊ ∩ K_{𝒪_GT}(N)` -/

section Adelic

variable {d : ℤ} {hd : d < 0} {γ : Kd d} {a : ℚ}
  (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]

/-- **The adelic level `K_{𝒪_GT}(N) ≤ G(𝔸_f)`** (LevelN.lean's `K_{𝒪'}(N)` for `𝒪' = 𝒪_GT`). -/
abbrev KGT (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) : Subgroup (GAf (D0 d hd) a R) :=
  KN (D0 d hd) a R (OGTSub ha ha0) N

/-- `K_{𝒪_GT}(N)` is `e`-stable. -/
theorem adEAdelic_mem_KN_OGT (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) {N : ℕ}
    {k : GAf (D0 d hd) a R} (hk : k ∈ KGT R ha ha0 N) :
    adEAdelic (D0 d hd) a R ha0 k ∈ KGT R ha ha0 N :=
  adEAdelic_mem_KN ha0 (fun _ ho => adEC_mem_OGTSub ha ha0 ho) hk

/-- **`Γ_K = G(ℚ)₊ ∩ K_{𝒪_GT}(N)`**, as a subgroup of `G(ℚ)` (through the diagonal
`G(ℚ) → G(𝔸_f)`). -/
def GammaKAdelic (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) :
    Subgroup (G (D0 d hd) a) :=
  GPlusQ (D0 d hd) a ha0 ⊓ (KGT R ha ha0 N).comap (diagQ (D0 d hd) a R)

theorem mem_GammaKAdelic (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ)
    (g : G (D0 d hd) a) :
    g ∈ GammaKAdelic R ha ha0 N ↔
      g ∈ GPlusQ (D0 d hd) a ha0 ∧ diagQ (D0 d hd) a R g ∈ KGT R ha ha0 N :=
  Iff.rfl

/-- `g ∈ G(ℚ)₊` iff the rational spinor norm `g g^*` is a positive scalar. -/
theorem mem_GPlusQ_iff_Ns (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    g ∈ GPlusQ (D0 d hd) a ha0 ↔
      ∃ c : ℚ, 0 < c ∧ Grading.Ns (formMtilde (D0 d hd) a)
        ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
          CliffordAlgebra (formMtilde (D0 d hd) a)) = algebraMap ℚ _ c := by
  rw [mem_GPlusQ_iff]
  constructor
  · intro h
    obtain ⟨c, -, -, hc⟩ := exists_Ns ha0 g
    refine ⟨c, ?_, hc⟩
    rw [Ns_toReal_eq ha0 g hc] at h
    exact_mod_cast h
  · rintro ⟨c, hc0, hc⟩
    rw [Ns_toReal_eq ha0 g hc]
    exact_mod_cast hc0

variable [IsIntegralClosure R ℤ ℚ]

/-- The diagonal image of `g ∈ G(ℚ)` lies in `K_{𝒪_GT}(N)` iff `g, g⁻¹ ∈ 𝒪_GT` and
`N⁻¹ (g - 1) ∈ 𝒪_GT`. -/
theorem diagQ_mem_KGT_iff (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d)
    {N : ℕ} (hN : N ≠ 0) (g : G (D0 d hd) a) :
    diagQ (D0 d hd) a R g ∈ KGT R ha ha0 N ↔
      ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
          CliffordAlgebra (formMtilde (D0 d hd) a)) ∈ OGTSub ha ha0 ∧
        (((g⁻¹ : G (D0 d hd) a) : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
          CliffordAlgebra (formMtilde (D0 d hd) a)) ∈ OGTSub ha ha0 ∧
        (N : ℚ)⁻¹ • (((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
          CliffordAlgebra (formMtilde (D0 d hd) a)) - 1) ∈ OGTSub ha ha0 := by
  have hg : ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
      CliffordAlgebra (formMtilde (D0 d hd) a)) ∈ even (formMtilde (D0 d hd) a) := g.2.1
  have hgi : (((g⁻¹ : G (D0 d hd) a) : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
      CliffordAlgebra (formMtilde (D0 d hd) a)) ∈ even (formMtilde (D0 d hd) a) := (g⁻¹).2.1
  have hg1 : (N : ℚ)⁻¹ • (((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
      CliffordAlgebra (formMtilde (D0 d hd) a)) - 1) ∈ even (formMtilde (D0 d hd) a) :=
    Subalgebra.smul_mem _ (sub_mem hg (one_mem _)) _
  have hinv : (((toUnits (D0 d hd) a R (diagQ (D0 d hd) a R g))⁻¹ :
      (AfC (D0 d hd) a R)ˣ) : AfC (D0 d hd) a R) =
      (1 : FiniteAdeleRing R ℚ) ⊗ₜ[ℚ] (((g⁻¹ : G (D0 d hd) a) :
        (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) : CliffordAlgebra (formMtilde (D0 d hd) a)) := by
    rw [← map_inv, ← map_inv, toUnits_diagQ_coe']
  have hsub : algebraMap ℚ (AfC (D0 d hd) a R) (N : ℚ)⁻¹ *
      (((toUnits (D0 d hd) a R (diagQ (D0 d hd) a R g) : (AfC (D0 d hd) a R)ˣ) :
        AfC (D0 d hd) a R) - 1) =
      (1 : FiniteAdeleRing R ℚ) ⊗ₜ[ℚ] ((N : ℚ)⁻¹ • (((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
        CliffordAlgebra (formMtilde (D0 d hd) a)) - 1)) := by
    rw [← Algebra.smul_def, toUnits_diagQ_coe', Algebra.TensorProduct.one_def, ← tmul_sub,
      tmul_smul]
  rw [mem_KN_iff, exists_mem_eq_natCast_mul_iff hN, hinv, hsub, toUnits_diagQ_coe',
    one_tmul_mem_hatO_OGT_iff R ha ha0 hsf hg, one_tmul_mem_hatO_OGT_iff R ha ha0 hsf hgi,
    one_tmul_mem_hatO_OGT_iff R ha ha0 hsf hg1]

/-- **`Γ_K = G(ℚ)₊ ∩ K_{𝒪_GT}(N)`**: the rational definition `GammaK` of `GTComparison.lean`
agrees with the adelic one, for `N ≠ 0` and `d` squarefree. -/
theorem mem_GammaK_iff_adelic (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) (g : G (D0 d hd) a) :
    g ∈ GammaK (hd := hd) ha ha0 N ↔ g ∈ GammaKAdelic R ha ha0 N := by
  rw [mem_GammaKAdelic, diagQ_mem_KGT_iff R ha ha0 hsf hN, mem_GPlusQ_iff_Ns]
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have e3 : (∃ y ∈ OGT ha ha0, ((evenUnit g : (even (formMtilde (D0 d hd) a))ˣ) :
        even (formMtilde (D0 d hd) a)) - 1 = (N : ℚ) • y) ↔
      (N : ℚ)⁻¹ • (((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
        CliffordAlgebra (formMtilde (D0 d hd) a)) - 1) ∈ OGTSub ha ha0 := by
    constructor
    · rintro ⟨y, hy, hxy⟩
      have h1 : ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
          CliffordAlgebra (formMtilde (D0 d hd) a)) - 1 =
          (N : ℚ) • (y : CliffordAlgebra (formMtilde (D0 d hd) a)) :=
        congrArg Subtype.val hxy
      rw [h1, smul_smul, inv_mul_cancel₀ hNQ, one_smul]
      exact (coe_mem_OGTSub_iff ha ha0 y).2 hy
    · intro h
      refine ⟨⟨_, OGTSub_le_even ha ha0 h⟩, (coe_mem_OGTSub_iff ha ha0 ⟨_, _⟩).1 h, ?_⟩
      apply Subtype.ext
      show ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
          CliffordAlgebra (formMtilde (D0 d hd) a)) - 1 = (N : ℚ) • ((N : ℚ)⁻¹ •
          (((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
            CliffordAlgebra (formMtilde (D0 d hd) a)) - 1))
      rw [smul_smul, mul_inv_cancel₀ hNQ, one_smul]
  show (_ ∧ _ ∧ _ ∧ _) ↔ _
  rw [← coe_mem_OGTSub_iff ha ha0 (evenUnit g : even (formMtilde (D0 d hd) a)),
    ← coe_mem_OGTSub_iff ha ha0 ((evenUnit g)⁻¹ : (even (formMtilde (D0 d hd) a))ˣ), e3]
  rfl

theorem GammaK_eq_adelic (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) :
    GammaK (hd := hd) ha ha0 N = (GammaKAdelic R ha ha0 N : Set (G (D0 d hd) a)) :=
  Set.ext fun g => mem_GammaK_iff_adelic R ha ha0 hsf hN g

/-- `GTDomain.GammaKSub` (`κ⁻¹ Γ_N`) is the adelic `G(ℚ)₊ ∩ K_{𝒪_GT}(N)`. -/
theorem GammaKSub_eq_adelic (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) :
    GammaKSub (hd := hd) ha ha0 N = GammaKAdelic R ha ha0 N :=
  Subgroup.ext fun g =>
    (mem_GammaKSub ha ha0 hsf hN g).trans (mem_GammaK_iff_adelic R ha ha0 hsf hN g)

/-! ### Theorem 1.4(2) with the adelic group -/

/-- **Theorem 1.4(2), first part, adelic form**: `κ(G(ℚ)₊ ∩ K_{𝒪_GT}(N)) = Γ_N`. -/
theorem kappaG_GammaKAdelic (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) (X : (Module.End ℚ (Sd d))ˣ) :
    X ∈ GammaN d hd.ne N ↔
      ∃ g ∈ GammaKAdelic (hd := hd) R ha ha0 N,
        ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X := by
  rw [kappaG_GammaK (hd := hd) ha ha0 hsf hN X, GammaK_eq_adelic R ha ha0 hsf hN]
  rfl

/-- **Theorem 1.4(2), last part, adelic form**: `κ(Spin_M(ℚ) ∩ K_{𝒪_GT}(N)) = Γ(N)`. -/
theorem kappaG_GammaAdelic (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) (X : (Module.End ℚ (Sd d))ˣ) :
    X ∈ GammaPrinc d N ↔
      ∃ g ∈ SpinM (hd := hd) ha0 ∩ (GammaKAdelic (hd := hd) R ha ha0 N : Set (G (D0 d hd) a)),
        ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X := by
  rw [kappaG_Gamma (hd := hd) ha ha0 hsf hN X, GammaK_eq_adelic R ha ha0 hsf hN]

/-- The rational form `GTComparison.kappaG_GammaK` as a corollary of the adelic one. -/
theorem kappaG_GammaK_of_adelic (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) (X : (Module.End ℚ (Sd d))ˣ) :
    X ∈ GammaN d hd.ne N ↔
      ∃ g ∈ GammaK (hd := hd) ha ha0 N, ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X := by
  rw [kappaG_GammaKAdelic (𝓞 ℚ) ha ha0 hsf hN X, GammaK_eq_adelic (𝓞 ℚ) ha ha0 hsf hN]
  rfl

/-! ### Theorem 1.4, bundled -/

/-- **Theorem 1.4 (gt-short.tex, `thm:gt`)** for `n = 2`, `C = ℚ(√d)` (`d < 0` squarefree),
`a = N(γ) > 0`, the level `K = K_{𝒪_GT}(N)` (`N ≠ 0`) and `Γ_K = G(ℚ)₊ ∩ K`:

1. `κ : G(ℚ) ≃* GSp(S₀, b₀)` (`kappaG`) has similitude factor the spinor norm, sends `ω` to `J`
   and intertwines `Ad(e)` with `Ad(J)`; `Φ : 𝒟⁺ ≅ 𝔥₂` is a biholomorphism
   (`periodBiholomorphPlus`, a `Diffeomorph` of class `ω` over `ℂ`);
2. `κ(Γ_K) = Γ_N`, `κ(Spin_M(ℚ)) = SL₂(ℚ(√d))`, `κ(Spin_M(ℚ) ∩ K) = Γ(N)`, and `K` is
   `e`-stable;
3. `Φ(g x) = κ(g) Φ(x)` for `g ∈ Γ_K` (`GammaKSub` is `Γ_K`), and `Φ σ_𝒟 = τ_GT Φ`; the
   Rohlfs decompositions then correspond class by class (`descentHomeomorph_image_classPiece`,
   stated for `GammaKSub = G(ℚ)₊ ∩ K`). -/
theorem thm_gt [hpos : Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (hsf : Squarefree d)
    {N : ℕ} (hN : N ≠ 0) :
    -- (1) `κ` and the biholomorphism
    (∀ (g : G (D0 d hd) a) {c : ℚ}, Grading.Ns (formMtilde (D0 d hd) a)
        ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
          CliffordAlgebra (formMtilde (D0 d hd) a)) = algebraMap ℚ _ c →
      ∀ s t, b0 d ((((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) :
          Module.End ℚ (Sd d)) s)
        ((((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) :
          Module.End ℚ (Sd d)) t) = c * b0 d s t) ∧
    (∀ g : G (D0 d hd) a,
      (((kappaG ha hpos.out.ne' (conjEG hpos.out.ne' g) : GSp d) : (Module.End ℚ (Sd d))ˣ) :
        Module.End ℚ (Sd d)) * J d =
        J d * (((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) :
          Module.End ℚ (Sd d))) ∧
    (∀ x : domainPlusOpens (D0 d hd) a,
      ((periodBiholomorphPlus hd ha hpos.out x : TauCeti.SiegelUpperHalfSpace 2) :
        Matrix (Fin 2) (Fin 2) ℂ) = periodMap hd γ a x.1) ∧
    -- (2) the arithmetic groups, with the adelic level
    (∀ X, X ∈ GammaN d hd.ne N ↔ ∃ g ∈ GammaKAdelic (hd := hd) (𝓞 ℚ) ha hpos.out.ne' N,
      ((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X) ∧
    (∀ X, X ∈ SL2 d ↔ ∃ g ∈ SpinM (hd := hd) hpos.out.ne',
      ((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X) ∧
    (∀ X, X ∈ GammaPrinc d N ↔ ∃ g ∈ SpinM (hd := hd) hpos.out.ne' ∩
        (GammaKAdelic (hd := hd) (𝓞 ℚ) ha hpos.out.ne' N : Set (G (D0 d hd) a)),
      ((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X) ∧
    (∀ k ∈ KGT (hd := hd) (𝓞 ℚ) ha hpos.out.ne' N,
      adEAdelic (D0 d hd) a (𝓞 ℚ) hpos.out.ne' k ∈ KGT (hd := hd) (𝓞 ℚ) ha hpos.out.ne' N) ∧
    -- (3) equivariance on `𝒟⁺`
    GammaKSub (hd := hd) ha hpos.out.ne' N = GammaKAdelic (𝓞 ℚ) ha hpos.out.ne' N ∧
    (∀ (g : GammaKSub (hd := hd) ha hpos.out.ne' N) (x : domainPlusOpens (D0 d hd) a),
      periodBiholomorphPlus hd ha hpos.out (g • x) =
        kappaGammaHom ha hpos.out.ne' N g • periodBiholomorphPlus hd ha hpos.out x) ∧
    (∀ x : domainPlusOpens (D0 d hd) a,
      periodBiholomorphPlus hd ha hpos.out (sigmaPlus x) =
        tauPlus (hd := hd) ha hpos.out (periodBiholomorphPlus hd ha hpos.out x)) :=
  ⟨fun g _ hc s t => kappaG_nu ha hpos.out.ne' g hc s t,
    fun g => kappaG_conjE ha hpos.out.ne' g,
    fun x => coe_periodHomeomorphPlus hd ha hpos.out x,
    kappaG_GammaKAdelic (𝓞 ℚ) ha hpos.out.ne' hsf hN,
    kappaG_SpinM ha hpos.out.ne',
    kappaG_GammaAdelic (𝓞 ℚ) ha hpos.out.ne' hsf hN,
    fun _ hk => adEAdelic_mem_KN_OGT (𝓞 ℚ) ha hpos.out.ne' hk,
    GammaKSub_eq_adelic (𝓞 ℚ) ha hpos.out.ne' hsf hN,
    fun g x => periodHomeomorphPlus_smul ha hpos.out.ne' g x,
    fun x => periodHomeomorphPlus_sigmaPlus ha hpos.out x⟩

/-! ### The split hypothesis -/

/-- "`(d, a)_ℚ` split" produces `γ ∈ ℚ(√d)` with `a = N(γ)`. -/
theorem exists_norm_of_split (hd : d < 0) {a : ℚ} (ha0 : a ≠ 0)
    (hsplit : Nonempty (ℍ[ℚ, (d : ℚ), a] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)) :
    ∃ γ : Kd d, a = γ.re ^ 2 - d * γ.im ^ 2 := by
  have hdQ : (d : ℚ) < 0 := by exact_mod_cast hd
  obtain ⟨u, v, huv⟩ := ((wittIndex_quadDatum_eq_two_iff_norm (d : ℚ) hdQ ha0).symm.trans
    (wittIndex_quadDatum_eq_two_iff_split (d : ℚ) hdQ ha0)).2 hsplit
  exact ⟨⟨u, v⟩, huv⟩

/-- **Theorem 1.4 under the manuscript's hypothesis "`(d, a)_ℚ` split"**: if
`ℍ[ℚ, d, a] ≅ M₂(ℚ)`, then there is `γ ∈ ℚ(√d)` with `a = N(γ)` for which all of `thm_gt` holds
(the Goresky–Tai data `κ`, `Φ`, `𝒪_GT` depend on this choice of `γ`). -/
theorem thm_gt_of_split [hpos : Fact (0 < a)] (hd : d < 0) (hsf : Squarefree d)
    (hsplit : Nonempty (ℍ[ℚ, (d : ℚ), a] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)) {N : ℕ} (hN : N ≠ 0) :
    ∃ γ : Kd d, ∃ ha : a = γ.re ^ 2 - d * γ.im ^ 2,
    (∀ (g : G (D0 d hd) a) {c : ℚ}, Grading.Ns (formMtilde (D0 d hd) a)
        ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
          CliffordAlgebra (formMtilde (D0 d hd) a)) = algebraMap ℚ _ c →
      ∀ s t, b0 d ((((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) :
          Module.End ℚ (Sd d)) s)
        ((((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) :
          Module.End ℚ (Sd d)) t) = c * b0 d s t) ∧
    (∀ g : G (D0 d hd) a,
      (((kappaG ha hpos.out.ne' (conjEG hpos.out.ne' g) : GSp d) : (Module.End ℚ (Sd d))ˣ) :
        Module.End ℚ (Sd d)) * J d =
        J d * (((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) :
          Module.End ℚ (Sd d))) ∧
    (∀ x : domainPlusOpens (D0 d hd) a,
      ((periodBiholomorphPlus hd ha hpos.out x : TauCeti.SiegelUpperHalfSpace 2) :
        Matrix (Fin 2) (Fin 2) ℂ) = periodMap hd γ a x.1) ∧
    (∀ X, X ∈ GammaN d hd.ne N ↔ ∃ g ∈ GammaKAdelic (hd := hd) (𝓞 ℚ) ha hpos.out.ne' N,
      ((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X) ∧
    (∀ X, X ∈ SL2 d ↔ ∃ g ∈ SpinM (hd := hd) hpos.out.ne',
      ((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X) ∧
    (∀ X, X ∈ GammaPrinc d N ↔ ∃ g ∈ SpinM (hd := hd) hpos.out.ne' ∩
        (GammaKAdelic (hd := hd) (𝓞 ℚ) ha hpos.out.ne' N : Set (G (D0 d hd) a)),
      ((kappaG ha hpos.out.ne' g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X) ∧
    (∀ k ∈ KGT (hd := hd) (𝓞 ℚ) ha hpos.out.ne' N,
      adEAdelic (D0 d hd) a (𝓞 ℚ) hpos.out.ne' k ∈ KGT (hd := hd) (𝓞 ℚ) ha hpos.out.ne' N) ∧
    GammaKSub (hd := hd) ha hpos.out.ne' N = GammaKAdelic (𝓞 ℚ) ha hpos.out.ne' N ∧
    (∀ (g : GammaKSub (hd := hd) ha hpos.out.ne' N) (x : domainPlusOpens (D0 d hd) a),
      periodBiholomorphPlus hd ha hpos.out (g • x) =
        kappaGammaHom ha hpos.out.ne' N g • periodBiholomorphPlus hd ha hpos.out x) ∧
    (∀ x : domainPlusOpens (D0 d hd) a,
      periodBiholomorphPlus hd ha hpos.out (sigmaPlus x) =
        tauPlus (hd := hd) ha hpos.out (periodBiholomorphPlus hd ha hpos.out x)) := by
  obtain ⟨γ, ha⟩ := exists_norm_of_split hd hpos.out.ne' hsplit
  exact ⟨γ, ha, thm_gt (hd := hd) ha hsf hN⟩

end Adelic

end RealLocus.GT

end

#print axioms RealLocus.GT.int_of_one_tmul_mem_hatO
#print axioms RealLocus.GT.one_tmul_mem_hatO_OGT_iff
#print axioms RealLocus.GT.mem_GammaK_iff_adelic
#print axioms RealLocus.GT.GammaKSub_eq_adelic
#print axioms RealLocus.GT.kappaG_GammaKAdelic
#print axioms RealLocus.GT.kappaG_GammaAdelic
#print axioms RealLocus.GT.thm_gt
#print axioms RealLocus.GT.thm_gt_of_split
