import Similarity
import GSpinScheme
import ShimuraDatum
import Holomorphy

/-!
# Theorem 1.3(2) of `gt-short.tex` at the level of group schemes

Let `a' = λ c² a` with `c ∈ ℚˣ`, `λ ∈ ℚ_{>0}` and `φ : (M, Q) → (M, Q)` a similitude of factor
`λ`. Similarity.lean builds `Φ = φ ⊕ c⁻¹ : M̃_a → M̃_{a'}` (a similitude of factor `λ`) and, from
`CliffordAlgebra.even.lift`, the isomorphism of even Clifford algebras
`Ψ : C⁺(M̃_a) ≃ₐ C⁺(M̃_{a'})`, `Ψ(u v) = λ⁻¹ Φ(u) Φ(v)`. It then proves
`GSpin_a(ℚ) ≃* GSpin_{a'}(ℚ)` (`Concrete.gSimilarityEquiv`) and the domain compatibility for
rational `g`. This file upgrades the group part to an isomorphism of affine group schemes over
`ℚ`, and the domain compatibility to all real `g`.

## Construction

Over a field `K` (here `ℚ`), for a similitude `Φ : (V, Q) → (V', Q')` of factor `λ` and a vector
`v₀` with `Q v₀` a unit:

* `evenLin Φ : C(Q) →ₗ[K] C(Q')`, `c ↦ Ψ(p₀ c)` for the `K`-linear projection `p₀` onto `C₀(Q)`
  of GSpinScheme.lean; on `C₀(Q)` it is `Ψ` (`evenLin_of_mem`).
* `tensorEvenMap Φ A = id_A ⊗ evenLin Φ : A ⊗ C(Q) → A ⊗ C(Q')`, for every commutative
  `K`-algebra `A`. On `A ⊗ C₀(Q)` it is `id_A ⊗ Ψ`, the `A`-version of the even-Clifford
  isomorphism. It is multiplicative there (`tensorEvenMap_mul`) and satisfies the sandwich identity
  `T(w x u) = λ⁻¹ Φ_A(w) T(x) Φ_A(u)` for vectors `w, u ∈ A ⊗ V` and even `x`
  (`tensorEvenMap_sandwich`, from `Similitude.coe_evenMap_sandwich` by linearity).
* `ι_mul_tensorEvenMap_eq`: if `w x = x v` in `A ⊗ C(Q)` with `x` even and `w, v ∈ A ⊗ V`, then
  `Φ_A(w) T(x) = T(x) Φ_A(v)`. This is the base-changed form of `Similitude.ι_mul_evenMap_eq` (the
  unit `Q v₀` is used to cancel), and it is what transports the normaliser condition.
* `pointsEquiv Φ hv₀ A : GSpin(Q)(A) ≃* GSpin(Q')(A)`, natural in `A` (`pointsMap_pointsHom`),
  hence `pointsIso : pointsFunctor Q ≅ pointsFunctor Q'`, and by Yoneda (Tau Ceti's
  `NatTrans.homFromCommHopfAlgCatOfCorepresentableBy`, as for `ShimuraComplex.adEHopf`) the
  isomorphism of Hopf algebras `hopfIso Φ hv₀ : hopf Q' ≅ hopf Q`, whose `hom` acts on `A`-points
  by `pointsEquiv Φ hv₀ A` (`pointsMulEquiv_mapDomain_hopfIso_hom`).

## The concrete statement

* `Concrete.gSimilarityCoordIso : gspinHopf D a' ≅ gspinHopf D a` (coordinate rings; this is the
  isomorphism of group schemes `G_a ≅ G_{a'}`), and its inverse
  `Concrete.gSimilarityHopfIso : gspinHopf D a ≅ gspinHopf D a'`.
* `Concrete.pointsMulEquiv_gSimilarityCoordIso`: over every commutative `ℚ`-algebra `A` its
  points map is `Concrete.gSimilarityPoints D … A`, whose underlying map on `A ⊗ C(M̃_a)` is
  `id_A ⊗ Ψ` on even elements (`Concrete.coe_gSimilarityPoints`, `evenLin_of_mem`).
* `Concrete.ratEquiv_gSimilarityCoordIso`: on `ℚ`-points it is `Concrete.gSimilarityEquiv`.
* `Concrete.realSimilarity : G_a(ℝ) ≃* G_{a'}(ℝ)` (the `ℝ`-points map, transported to the
  workspace's `RealG = GSpin(Q̃_{a,ℝ})` through `realPointsMulEquiv`),
  `Concrete.realSimilarity_adjoint` (`Φ_ℝ ∘ Ad(g) = Ad(Ψ_ℝ g) ∘ Φ_ℝ` for every real `g`), and
  `Concrete.domainSimilarityHomeomorph_realSmul` / `Concrete.domainSimilarityBiholomorph_realSmul`:
  the domain map `𝒟_a ≅ 𝒟_{a'}` intertwines every `g ∈ G_a(ℝ)` with its image. The Hopf-points
  form is `Concrete.domainSimilarityHomeomorph_hopfRealSmul`. Compatibility with `σ` is
  `Concrete.domainSimilarityHomeomorph_sigmaD` (Similarity.lean).

The domain map is `Similarity.lean`'s `domainSimilarityHomeomorph`, induced by
`Φ_ℝ = (φ ⊕ c⁻¹) ⊗ ℝ`, the real base change of the same rational `Φ` that defines the group
scheme isomorphism (`realTensorEquiv_lTensor`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel; they
have not been reviewed by a human.
-/

open CategoryTheory TensorProduct CliffordAlgebra

noncomputable section

namespace RealLocus.SimilarityHopf

open RealLocus.GSpinScheme

universe u

variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
  {V' : Type u} [AddCommGroup V'] [Module K V']
  {Q : QuadraticForm K V} {Q' : QuadraticForm K V'}

/-! ### The linear extension of `Ψ` to `C(Q)` -/

section EvenLin

theorem evenProj_mem (c : CliffordAlgebra Q) : evenProj Q c ∈ even Q :=
  Submodule.projection_apply_mem _ c

theorem evenProj_of_mem {c : CliffordAlgebra Q} (hc : c ∈ even Q) : evenProj Q c = c :=
  Submodule.projection_apply_of_mem_left _ hc

theorem mem_even_of_mem_evenOdd {c : CliffordAlgebra Q} (hc : c ∈ evenOdd Q 0) : c ∈ even Q := by
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
  exact hc

variable (Φ : Similitude Q Q')

/-- `c ↦ Ψ(p₀ c)`: a `K`-linear map `C(Q) → C(Q')` that is `Ψ` on `C₀(Q)`. -/
def evenLin : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q' where
  toFun c := (Φ.evenMap ⟨evenProj Q c, evenProj_mem c⟩ : CliffordAlgebra Q')
  map_add' x y := by
    have : (⟨evenProj Q (x + y), evenProj_mem _⟩ : even Q) =
        ⟨evenProj Q x, evenProj_mem x⟩ + ⟨evenProj Q y, evenProj_mem y⟩ :=
      Subtype.ext (map_add _ x y)
    rw [this, map_add]
    rfl
  map_smul' k x := by
    have : (⟨evenProj Q (k • x), evenProj_mem _⟩ : even Q) = k • ⟨evenProj Q x, evenProj_mem x⟩ :=
      Subtype.ext (map_smul _ k x)
    rw [this, map_smul]
    rfl

theorem evenLin_of_mem {c : CliffordAlgebra Q} (hc : c ∈ even Q) :
    evenLin Φ c = Φ.evenMap ⟨c, hc⟩ := by
  have : (⟨evenProj Q c, evenProj_mem c⟩ : even Q) = ⟨c, hc⟩ := Subtype.ext (evenProj_of_mem hc)
  change ((Φ.evenMap ⟨evenProj Q c, evenProj_mem c⟩ : even Q') : CliffordAlgebra Q') = _
  rw [this]

/-- On even elements, `evenLin Φ` is the even-Clifford isomorphism `Ψ = Φ.evenEquiv`. -/
theorem evenLin_eq_evenEquiv {c : CliffordAlgebra Q} (hc : c ∈ even Q) :
    evenLin Φ c = Φ.evenEquiv ⟨c, hc⟩ :=
  evenLin_of_mem Φ hc

theorem evenLin_mem (c : CliffordAlgebra Q) : evenLin Φ c ∈ even Q' :=
  (Φ.evenMap ⟨evenProj Q c, evenProj_mem c⟩).2

theorem evenLin_one : evenLin Φ 1 = 1 := by
  rw [evenLin_of_mem Φ (even Q).one_mem]
  exact congrArg Subtype.val (map_one Φ.evenMap)

theorem evenLin_mul {x y : CliffordAlgebra Q} (hx : x ∈ even Q) (hy : y ∈ even Q) :
    evenLin Φ (x * y) = evenLin Φ x * evenLin Φ y := by
  rw [evenLin_of_mem Φ ((even Q).mul_mem hx hy), evenLin_of_mem Φ hx, evenLin_of_mem Φ hy]
  exact congrArg Subtype.val (map_mul Φ.evenMap ⟨x, hx⟩ ⟨y, hy⟩)

theorem evenLin_ι_mul_ι (w u : V) :
    evenLin Φ (ι Q w * ι Q u) =
      ((Φ.factor⁻¹ : Kˣ) : K) • (ι Q' (Φ.toLinearEquiv w) * ι Q' (Φ.toLinearEquiv u)) := by
  rw [evenLin_of_mem Φ (mem_even_of_mem_evenOdd (ι_mul_ι_mem_evenOdd_zero Q w u))]
  exact Φ.coe_evenMap_ι w u

theorem evenLin_sandwich {c : CliffordAlgebra Q} (hc : c ∈ even Q) (w u : V) :
    evenLin Φ (ι Q w * c * ι Q u) =
      ((Φ.factor⁻¹ : Kˣ) : K) •
        (ι Q' (Φ.toLinearEquiv w) * evenLin Φ c * ι Q' (Φ.toLinearEquiv u)) := by
  have hc' : c ∈ evenOdd Q 0 := by
    rw [← even_toSubmodule]
    exact hc
  rw [evenLin_of_mem Φ (mem_even_of_mem_evenOdd (Similitude.sandwich_mem w u hc')),
    evenLin_of_mem Φ hc]
  exact Φ.coe_evenMap_sandwich c hc' w u

theorem evenLin_symm_evenLin {c : CliffordAlgebra Q} (hc : c ∈ even Q) :
    evenLin Φ.symm (evenLin Φ c) = c := by
  rw [evenLin_of_mem Φ hc, evenLin_of_mem Φ.symm (Φ.evenMap ⟨c, hc⟩).2]
  exact congrArg Subtype.val (Φ.symm_evenMap_evenMap ⟨c, hc⟩)

theorem evenLin_evenLin_symm {c : CliffordAlgebra Q'} (hc : c ∈ even Q') :
    evenLin Φ (evenLin Φ.symm c) = c := by
  rw [evenLin_of_mem Φ.symm hc, evenLin_of_mem Φ (Φ.symm.evenMap ⟨c, hc⟩).2]
  exact congrArg Subtype.val (Φ.evenMap_symm_evenMap ⟨c, hc⟩)

end EvenLin

/-! ### `id_A ⊗ Ψ` on `A ⊗ C(Q)` -/

section Tensor

variable (Φ : Similitude Q Q') (A : Type u) [CommRing A] [Algebra K A]

/-- `id_A ⊗ evenLin Φ : A ⊗ C(Q) → A ⊗ C(Q')`; on `A ⊗ C₀(Q)` it is `id_A ⊗ Ψ`. -/
def tensorEvenMap : A ⊗[K] CliffordAlgebra Q →ₗ[K] A ⊗[K] CliffordAlgebra Q' :=
  (evenLin Φ).lTensor A

/-- `Φ_A = id_A ⊗ Φ : A ⊗ V → A ⊗ V'`. -/
abbrev simA : A ⊗[K] V →ₗ[K] A ⊗[K] V' := (Φ.toLinearEquiv : V →ₗ[K] V').lTensor A

variable {A}

@[simp]
theorem tensorEvenMap_tmul (a : A) (c : CliffordAlgebra Q) :
    tensorEvenMap Φ A (a ⊗ₜ c) = a ⊗ₜ evenLin Φ c := rfl

theorem tensorEvenMap_mem (z : A ⊗[K] CliffordAlgebra Q) :
    tensorEvenMap Φ A z ∈ tensorEven Q' A := by
  induction z with
  | tmul a c => exact ⟨a ⊗ₜ ⟨evenLin Φ c, evenLin_mem Φ c⟩, rfl⟩
  | add z₁ z₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂

theorem tensorEvenMap_one : tensorEvenMap Φ A 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, tensorEvenMap_tmul, evenLin_one]
  rfl

theorem tensorEvenMap_mul {x y : A ⊗[K] CliffordAlgebra Q} (hx : x ∈ tensorEven Q A)
    (hy : y ∈ tensorEven Q A) :
    tensorEvenMap Φ A (x * y) = tensorEvenMap Φ A x * tensorEvenMap Φ A y := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨r', rfl⟩ := hy
  induction r with
  | add r₁ r₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  | tmul a c =>
    induction r' with
    | add r₁ r₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | tmul a' c' =>
      simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply,
        Algebra.TensorProduct.tmul_mul_tmul, tensorEvenMap_tmul]
      rw [evenLin_mul Φ c.2 c'.2]

theorem tensorEvenMap_symm_tensorEvenMap {x : A ⊗[K] CliffordAlgebra Q}
    (hx : x ∈ tensorEven Q A) : tensorEvenMap Φ.symm A (tensorEvenMap Φ A x) = x := by
  obtain ⟨r, rfl⟩ := hx
  induction r with
  | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a c =>
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, tensorEvenMap_tmul]
    rw [evenLin_symm_evenLin Φ c.2]

theorem tensorEvenMap_tensorEvenMap_symm {x : A ⊗[K] CliffordAlgebra Q'}
    (hx : x ∈ tensorEven Q' A) : tensorEvenMap Φ A (tensorEvenMap Φ.symm A x) = x := by
  obtain ⟨r, rfl⟩ := hx
  induction r with
  | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a c =>
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, tensorEvenMap_tmul]
    rw [evenLin_evenLin_symm Φ c.2]

/-- `id ⊗ Ψ` commutes with base change `φ ⊗ id` along `φ : A → B`. -/
theorem tmap_tensorEvenMap {B : Type u} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (z : A ⊗[K] CliffordAlgebra Q) :
    tmap Q' φ (tensorEvenMap Φ A z) = tensorEvenMap Φ B (tmap Q φ z) := by
  induction z with
  | tmul a c => simp only [tensorEvenMap_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- Over `A = K`, `id ⊗ evenLin` is `evenLin` under `K ⊗ C ≅ C`. -/
theorem lid_tensorEvenMap (z : K ⊗[K] CliffordAlgebra Q) :
    Algebra.TensorProduct.lid K (CliffordAlgebra Q') (tensorEvenMap Φ K z) =
      evenLin Φ (Algebra.TensorProduct.lid K (CliffordAlgebra Q) z) := by
  induction z with
  | tmul k c =>
    rw [tensorEvenMap_tmul, Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.lid_tmul,
      map_smul]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-! #### Vectors in `A ⊗ C(Q)` -/

theorem lTensor_ι_mem_tensorVectors (t : A ⊗[K] V) :
    (ι Q).lTensor A t ∈ tensorVectors Q A := by
  induction t with
  | tmul a m => exact ⟨a ⊗ₜ ⟨ι Q m, m, rfl⟩, rfl⟩
  | add t₁ t₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂

theorem exists_lTensor_ι_eq {z : A ⊗[K] CliffordAlgebra Q} (hz : z ∈ tensorVectors Q A) :
    ∃ t : A ⊗[K] V, (ι Q).lTensor A t = z := by
  obtain ⟨s, rfl⟩ := hz
  induction s with
  | tmul a w =>
    obtain ⟨_, m, rfl⟩ := w
    exact ⟨a ⊗ₜ m, rfl⟩
  | add s₁ s₂ h₁ h₂ =>
    obtain ⟨t₁, e₁⟩ := h₁
    obtain ⟨t₂, e₂⟩ := h₂
    exact ⟨t₁ + t₂, by rw [map_add, e₁, e₂, map_add]⟩

theorem lTensor_ι_mul_mem_tensorEven (s u : A ⊗[K] V) :
    (ι Q).lTensor A s * (ι Q).lTensor A u ∈ tensorEven Q A := by
  induction s with
  | add s₁ s₂ h₁ h₂ => rw [map_add, add_mul]; exact add_mem h₁ h₂
  | tmul a w =>
    induction u with
    | add u₁ u₂ h₁ h₂ => rw [map_add, mul_add]; exact add_mem h₁ h₂
    | tmul b v =>
      refine ⟨(a * b) ⊗ₜ ⟨ι Q w * ι Q v,
        mem_even_of_mem_evenOdd (ι_mul_ι_mem_evenOdd_zero Q w v)⟩, ?_⟩
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      rfl

theorem tensorEvenMap_lTensor_ι_mul (s u : A ⊗[K] V) :
    tensorEvenMap Φ A ((ι Q).lTensor A s * (ι Q).lTensor A u) =
      ((Φ.factor⁻¹ : Kˣ) : K) •
        ((ι Q').lTensor A (simA Φ A s) * (ι Q').lTensor A (simA Φ A u)) := by
  induction s with
  | add s₁ s₂ h₁ h₂ => simp only [map_add, add_mul, smul_add, h₁, h₂]
  | tmul a w =>
    induction u with
    | add u₁ u₂ h₁ h₂ => simp only [map_add, mul_add, smul_add, h₁, h₂]
    | tmul b v =>
      simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        tensorEvenMap_tmul, LinearEquiv.coe_toLinearMap]
      rw [evenLin_ι_mul_ι, TensorProduct.tmul_smul]

/-- **The sandwich identity over `A`**: `T(w x u) = λ⁻¹ Φ_A(w) T(x) Φ_A(u)` for vectors `w, u` and
even `x`. -/
theorem tensorEvenMap_sandwich {x : A ⊗[K] CliffordAlgebra Q} (hx : x ∈ tensorEven Q A)
    (t s : A ⊗[K] V) :
    tensorEvenMap Φ A ((ι Q).lTensor A t * x * (ι Q).lTensor A s) =
      ((Φ.factor⁻¹ : Kˣ) : K) •
        ((ι Q').lTensor A (simA Φ A t) * tensorEvenMap Φ A x *
          (ι Q').lTensor A (simA Φ A s)) := by
  obtain ⟨r, rfl⟩ := hx
  induction t with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, add_mul, smul_add, h₁, h₂]
  | tmul a w =>
    induction s with
    | add s₁ s₂ h₁ h₂ => simp only [map_add, mul_add, smul_add, h₁, h₂]
    | tmul d v =>
      induction r with
      | add r₁ r₂ h₁ h₂ => simp only [map_add, mul_add, add_mul, smul_add, h₁, h₂]
      | tmul b c =>
        simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply,
          Algebra.TensorProduct.tmul_mul_tmul, tensorEvenMap_tmul, LinearEquiv.coe_toLinearMap]
        rw [evenLin_sandwich Φ c.2, TensorProduct.tmul_smul]

theorem one_tmul_algebraMap (r : K) :
    (1 : A) ⊗ₜ[K] algebraMap K (CliffordAlgebra Q') r =
      algebraMap K (A ⊗[K] CliffordAlgebra Q') r := by
  rw [Algebra.algebraMap_eq_smul_one (A := CliffordAlgebra Q') r, TensorProduct.tmul_smul,
    Algebra.algebraMap_eq_smul_one (A := A ⊗[K] CliffordAlgebra Q') r,
    Algebra.TensorProduct.one_def]

/-- **Transport of the normaliser condition over `A`**: if `w x = x v` with `x ∈ A ⊗ C₀(Q)` and
`w, v ∈ A ⊗ V`, then `Φ_A(w) T(x) = T(x) Φ_A(v)`. -/
theorem ι_mul_tensorEvenMap_eq {v₀ : V} (hv₀ : IsUnit (Q v₀)) {x : A ⊗[K] CliffordAlgebra Q}
    (hx : x ∈ tensorEven Q A) (t s : A ⊗[K] V)
    (h : (ι Q).lTensor A t * x = x * (ι Q).lTensor A s) :
    (ι Q').lTensor A (simA Φ A t) * tensorEvenMap Φ A x =
      tensorEvenMap Φ A x * (ι Q').lTensor A (simA Φ A s) := by
  have h1 : (ι Q).lTensor A t * x * (ι Q).lTensor A ((1 : A) ⊗ₜ v₀) =
      x * ((ι Q).lTensor A s * (ι Q).lTensor A ((1 : A) ⊗ₜ v₀)) := by
    rw [h, mul_assoc]
  have h2 := congrArg (tensorEvenMap Φ A) h1
  rw [tensorEvenMap_sandwich Φ hx, tensorEvenMap_mul Φ hx (lTensor_ι_mul_mem_tensorEven s _),
    tensorEvenMap_lTensor_ι_mul, mul_smul_comm] at h2
  have hu : (ι Q').lTensor A (simA Φ A ((1 : A) ⊗ₜ v₀)) =
      (1 : A) ⊗ₜ ι Q' (Φ.toLinearEquiv v₀) := by
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap]
  rw [hu] at h2
  set y := (1 : A) ⊗ₜ[K] ι Q' (Φ.toLinearEquiv v₀)
  have h3 : (ι Q').lTensor A (simA Φ A t) * tensorEvenMap Φ A x * y =
      tensorEvenMap Φ A x * (ι Q').lTensor A (simA Φ A s) * y := by
    have := congrArg (fun z => ((Φ.factor : Kˣ) : K) • z) h2
    simp only [smul_smul, Units.mul_inv, one_smul] at this
    rw [this, mul_assoc]
  have hsq : y * y = algebraMap K (A ⊗[K] CliffordAlgebra Q') ((Φ.factor : K) * Q v₀) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ι_sq_scalar, Φ.map_app,
      one_tmul_algebraMap]
  have hunit : IsUnit (algebraMap K (A ⊗[K] CliffordAlgebra Q') ((Φ.factor : K) * Q v₀)) :=
    ((Φ.factor.isUnit).mul hv₀).map _
  have := congrArg (fun z => z * y) h3
  simp only [mul_assoc, hsq] at this
  simp only [← mul_assoc] at this
  exact hunit.mul_left_inj.mp this

end Tensor

/-! ### The isomorphism on `A`-points -/

section Points

variable (Φ : Similitude Q Q') {v₀ : V} (hv₀ : IsUnit (Q v₀))
  (A : Type u) [CommRing A] [Algebra K A]

include hv₀ in
theorem tensorEvenMap_conj_mem {g : (A ⊗[K] CliffordAlgebra Q)ˣ} (hg : g ∈ pointsGroup Q A)
    (m' : V') :
    tensorEvenMap Φ A (g : A ⊗[K] CliffordAlgebra Q) * ((1 : A) ⊗ₜ ι Q' m') *
        tensorEvenMap Φ A ((g⁻¹ : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) ∈
      tensorVectors Q' A := by
  obtain ⟨h1, h2, h3, -⟩ := (mem_pointsGroup_iff g).mp hg
  obtain ⟨t, ht⟩ := exists_lTensor_ι_eq (h3 (Φ.toLinearEquiv.symm m'))
  have hc : (ι Q).lTensor A t * (g : A ⊗[K] CliffordAlgebra Q) =
      (g : A ⊗[K] CliffordAlgebra Q) * (ι Q).lTensor A ((1 : A) ⊗ₜ Φ.toLinearEquiv.symm m') := by
    rw [ht, LinearMap.lTensor_tmul, mul_assoc, Units.inv_mul, mul_one]
  have key := ι_mul_tensorEvenMap_eq Φ hv₀ h1 t _ hc
  have e1 : (ι Q').lTensor A (simA Φ A ((1 : A) ⊗ₜ Φ.toLinearEquiv.symm m')) =
      (1 : A) ⊗ₜ ι Q' m' := by
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have hinv : tensorEvenMap Φ A (g : A ⊗[K] CliffordAlgebra Q) *
      tensorEvenMap Φ A ((g⁻¹ : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) = 1 := by
    rw [← tensorEvenMap_mul Φ h1 h2, Units.mul_inv, tensorEvenMap_one]
  rw [← e1, ← key, mul_assoc, hinv, mul_one]
  exact lTensor_ι_mem_tensorVectors _

/-- The unit `(id ⊗ Ψ)(g)` of `A ⊗ C(Q')`, for `g ∈ GSpin(Q)(A)`. -/
def pointsUnit (g : pointsGroup Q A) : (A ⊗[K] CliffordAlgebra Q')ˣ where
  val := tensorEvenMap Φ A ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q)
  inv := tensorEvenMap Φ A (((g : (A ⊗[K] CliffordAlgebra Q)ˣ)⁻¹ :
    (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q)
  val_inv := by
    obtain ⟨h1, h2, -, -⟩ := (mem_pointsGroup_iff _).mp g.2
    rw [← tensorEvenMap_mul Φ h1 h2, Units.mul_inv, tensorEvenMap_one]
  inv_val := by
    obtain ⟨h1, h2, -, -⟩ := (mem_pointsGroup_iff _).mp g.2
    rw [← tensorEvenMap_mul Φ h2 h1, Units.inv_mul, tensorEvenMap_one]

include hv₀ in
theorem pointsUnit_mem (g : pointsGroup Q A) : pointsUnit Φ A g ∈ pointsGroup Q' A := by
  rw [mem_pointsGroup_iff]
  refine ⟨tensorEvenMap_mem Φ _, tensorEvenMap_mem Φ _,
    fun m' => tensorEvenMap_conj_mem Φ hv₀ A g.2 m', fun m' => ?_⟩
  have := tensorEvenMap_conj_mem Φ hv₀ A (inv_mem g.2) m'
  rw [inv_inv] at this
  exact this

/-- **`Ψ` on `A`-points**: `GSpin(Q)(A) →* GSpin(Q')(A)`, `g ↦ (id_A ⊗ Ψ)(g)`. -/
def pointsHom : pointsGroup Q A →* pointsGroup Q' A where
  toFun g := ⟨pointsUnit Φ A g, pointsUnit_mem Φ hv₀ A g⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact tensorEvenMap_one Φ
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    exact tensorEvenMap_mul Φ ((mem_pointsGroup_iff _).mp g.2).1 ((mem_pointsGroup_iff _).mp h.2).1

@[simp]
theorem coe_pointsHom (g : pointsGroup Q A) :
    (((pointsHom Φ hv₀ A g : pointsGroup Q' A) : (A ⊗[K] CliffordAlgebra Q')ˣ) :
      A ⊗[K] CliffordAlgebra Q') =
      tensorEvenMap Φ A ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) := rfl

include hv₀ in
theorem isUnit_symm : IsUnit (Q' (Φ.toLinearEquiv v₀)) := by
  rw [Φ.map_app]
  exact Φ.factor.isUnit.mul hv₀

/-- **`Ψ_A : GSpin(Q)(A) ≃* GSpin(Q')(A)`**, with inverse built from `Φ⁻¹`. -/
def pointsEquiv : pointsGroup Q A ≃* pointsGroup Q' A where
  toFun := pointsHom Φ hv₀ A
  invFun := pointsHom Φ.symm (isUnit_symm Φ hv₀) A
  left_inv g := Subtype.ext (Units.ext
    (tensorEvenMap_symm_tensorEvenMap Φ ((mem_pointsGroup_iff _).mp g.2).1))
  right_inv g := Subtype.ext (Units.ext
    (tensorEvenMap_tensorEvenMap_symm Φ ((mem_pointsGroup_iff _).mp g.2).1))
  map_mul' := (pointsHom Φ hv₀ A).map_mul

@[simp]
theorem coe_pointsEquiv (g : pointsGroup Q A) :
    (((pointsEquiv Φ hv₀ A g : pointsGroup Q' A) : (A ⊗[K] CliffordAlgebra Q')ˣ) :
      A ⊗[K] CliffordAlgebra Q') =
      tensorEvenMap Φ A ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) := rfl

variable {A} in
/-- `Ψ_A` is natural in `A`. -/
theorem pointsMap_pointsHom {B : Type u} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (g : pointsGroup Q A) :
    pointsMap Q' φ (pointsHom Φ hv₀ A g) = pointsHom Φ hv₀ B (pointsMap Q φ g) := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_pointsMap, coe_pointsHom, coe_pointsHom, coe_pointsMap]
  exact tmap_tensorEvenMap Φ φ _

/-- **Rational points**: over `A = K`, `Ψ_K` is Similarity.lean's `Similitude.gspinHom`. -/
theorem pointsGroupSelfMulEquiv_pointsHom (g : pointsGroup Q K) :
    pointsGroupSelfMulEquiv Q' (pointsHom Φ hv₀ K g) =
      Φ.gspinHom hv₀ (pointsGroupSelfMulEquiv Q g) := by
  apply Subtype.ext
  apply Units.ext
  change Algebra.TensorProduct.lid K (CliffordAlgebra Q')
      (tensorEvenMap Φ K ((g : (K ⊗[K] CliffordAlgebra Q)ˣ) : K ⊗[K] CliffordAlgebra Q)) =
    ((Φ.evenMap ⟨_, (pointsGroupSelfMulEquiv Q g).2.1⟩ : even Q') : CliffordAlgebra Q')
  rw [lid_tensorEvenMap]
  exact evenLin_of_mem Φ (pointsGroupSelfMulEquiv Q g).2.1

/-- `Ψ` as an isomorphism of functors of points `pointsFunctor Q ≅ pointsFunctor Q'`. -/
def pointsIso : pointsFunctor Q ≅ pointsFunctor Q' :=
  NatIso.ofComponents (fun A => (pointsEquiv Φ hv₀ A).toGrpIso) (fun {A B} φ => by
    ext g
    exact (pointsMap_pointsHom Φ hv₀ φ.hom g).symm)

end Points

/-! ### The isomorphism of Hopf algebras -/

section Hopf

variable [FiniteDimensional K V] [FiniteDimensional K V']
  (Φ : Similitude Q Q') {v₀ : V} (hv₀ : IsUnit (Q v₀))

/-- The Hopf morphism `hopf Q' ⟶ hopf Q` corresponding (Yoneda) to `Ψ` on points. -/
def hopfHom : hopf Q' ⟶ hopf Q :=
  NatTrans.homFromCommHopfAlgCatOfCorepresentableBy (e := corepresentableBy Q')
    ((Functor.commHopfAlgCatOfCorepresentableByPointsIso (pointsFunctor Q)
      (corepresentableBy Q)).hom ≫ (pointsIso Φ hv₀).hom)

/-- On `A`-points, `hopfHom Φ hv₀` is `Ψ_A`. -/
theorem pointsMulEquiv_mapDomain_hopfHom (A : CommAlgCat.{u} K)
    (x : WithConv (hopf Q →ₐ[K] A)) :
    pointsMulEquiv Q' A (BialgHom.mapDomain (hopfHom Φ hv₀).hom x) =
      pointsEquiv Φ hv₀ A (pointsMulEquiv Q A x) := by
  have h := NatTrans.mapDomain_homFromCommHopfAlgCatOfCorepresentableBy
    (e := corepresentableBy Q') (K := hopf Q)
    ((Functor.commHopfAlgCatOfCorepresentableByPointsIso (pointsFunctor Q)
      (corepresentableBy Q)).hom ≫ (pointsIso Φ hv₀).hom) A x
  exact (congrArg (pointsMulEquiv Q' A) h).trans (MulEquiv.apply_symm_apply _ _)

omit [FiniteDimensional K V] in
/-- A Hopf endomorphism is determined by its action on the universal point. -/
theorem hom_ext_of_mapDomain {H : CommHopfAlgCat.{u} K} {f g : H ⟶ H}
    (h : ∀ x : WithConv (H →ₐ[K] H),
      BialgHom.mapDomain f.hom x = BialgHom.mapDomain g.hom x) : f = g := by
  apply CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  have := congrArg WithConv.ofConv (h (WithConv.toConv (AlgHom.id K H)))
  simpa using this

omit [FiniteDimensional K V] in
theorem mapDomain_comp_apply {H H' H'' : CommHopfAlgCat.{u} K} (f : H ⟶ H') (g : H' ⟶ H'')
    {B : Type u} [CommRing B] [Algebra K B] (x : WithConv (H'' →ₐ[K] B)) :
    BialgHom.mapDomain (f ≫ g).hom x = BialgHom.mapDomain f.hom (BialgHom.mapDomain g.hom x) :=
  rfl

omit [FiniteDimensional K V] in
theorem mapDomain_id_apply {H : CommHopfAlgCat.{u} K} {B : Type u} [CommRing B] [Algebra K B]
    (x : WithConv (H →ₐ[K] B)) : BialgHom.mapDomain (𝟙 H : H ⟶ H).hom x = x :=
  rfl

theorem hopfHom_comp_hopfHom_symm :
    hopfHom Φ hv₀ ≫ hopfHom Φ.symm (isUnit_symm Φ hv₀) = 𝟙 (hopf Q') := by
  apply hom_ext_of_mapDomain
  intro x
  apply (pointsMulEquiv Q' (CommAlgCat.of K (hopf Q'))).injective
  rw [mapDomain_comp_apply, mapDomain_id_apply, pointsMulEquiv_mapDomain_hopfHom,
    pointsMulEquiv_mapDomain_hopfHom]
  exact Subtype.ext (Units.ext (tensorEvenMap_tensorEvenMap_symm Φ
    ((mem_pointsGroup_iff _).mp (pointsMulEquiv Q' (CommAlgCat.of K (hopf Q')) x).2).1))

theorem hopfHom_symm_comp_hopfHom :
    hopfHom Φ.symm (isUnit_symm Φ hv₀) ≫ hopfHom Φ hv₀ = 𝟙 (hopf Q) := by
  apply hom_ext_of_mapDomain
  intro x
  apply (pointsMulEquiv Q (CommAlgCat.of K (hopf Q))).injective
  rw [mapDomain_comp_apply, mapDomain_id_apply, pointsMulEquiv_mapDomain_hopfHom,
    pointsMulEquiv_mapDomain_hopfHom]
  exact Subtype.ext (Units.ext (tensorEvenMap_symm_tensorEvenMap Φ
    ((mem_pointsGroup_iff _).mp (pointsMulEquiv Q (CommAlgCat.of K (hopf Q)) x).2).1))

/-- **The isomorphism of Hopf algebras `hopf Q' ≅ hopf Q`**, i.e. of group schemes
`GSpin(Q) ≅ GSpin(Q')`; its `hom` acts on points by `Ψ_A` and its `inv` by `Ψ_A⁻¹`. -/
def hopfIso : hopf Q' ≅ hopf Q where
  hom := hopfHom Φ hv₀
  inv := hopfHom Φ.symm (isUnit_symm Φ hv₀)
  hom_inv_id := hopfHom_comp_hopfHom_symm Φ hv₀
  inv_hom_id := hopfHom_symm_comp_hopfHom Φ hv₀

theorem pointsMulEquiv_mapDomain_hopfIso_hom (A : CommAlgCat.{u} K)
    (x : WithConv (hopf Q →ₐ[K] A)) :
    pointsMulEquiv Q' A (BialgHom.mapDomain (hopfIso Φ hv₀).hom.hom x) =
      pointsEquiv Φ hv₀ A (pointsMulEquiv Q A x) :=
  pointsMulEquiv_mapDomain_hopfHom Φ hv₀ A x

/-- On rational points, the Hopf isomorphism is `Similitude.gspinEquiv`. -/
theorem rationalPointsMulEquiv_mapDomain_hopfIso_hom (x : WithConv (hopf Q →ₐ[K] K)) :
    rationalPointsMulEquiv Q' (BialgHom.mapDomain (hopfIso Φ hv₀).hom.hom x) =
      Φ.gspinEquiv hv₀ (rationalPointsMulEquiv Q x) := by
  rw [rationalPointsMulEquiv, rationalPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    pointsMulEquiv_mapDomain_hopfIso_hom]
  exact pointsGroupSelfMulEquiv_pointsHom Φ hv₀ _

end Hopf

end RealLocus.SimilarityHopf

/-! ### The concrete statement: `G_a ≅ G_{a'}` as group schemes over `ℚ` -/

namespace RealLocus.Concrete

open RealLocus.GSpinScheme RealLocus.SimilarityHopf

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (D : Datum) (a c lam : ℚ) (hc : c ≠ 0)

theorem isUnit_formMtilde_unitVector : IsUnit (formMtilde D a (unitVector D)) := by
  rw [formMtilde_unitVector]
  exact isUnit_one

/-- **`Ψ_A : G_a(A) ≃* G_{a'}(A)`** for every commutative `ℚ`-algebra `A`, `a' = λ c² a`: the
base change `id_A ⊗ Ψ` of the even-Clifford isomorphism. -/
def gSimilarityPoints (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) (A : Type) [CommRing A] [Algebra ℚ A] :
    pointsGroup (formMtilde D a) A ≃* pointsGroup (formMtilde D (lam * c ^ 2 * a)) A :=
  pointsEquiv (mtildeSimilitude D a c lam hc hlam φ hφ) (isUnit_formMtilde_unitVector D a) A

theorem coe_gSimilarityPoints (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) (A : Type) [CommRing A] [Algebra ℚ A]
    (g : pointsGroup (formMtilde D a) A) :
    (((gSimilarityPoints D a c lam hc hlam φ hφ A g : pointsGroup _ A) :
      (A ⊗[ℚ] CliffordAlgebra (formMtilde D (lam * c ^ 2 * a)))ˣ) :
        A ⊗[ℚ] CliffordAlgebra (formMtilde D (lam * c ^ 2 * a))) =
      (evenLin (mtildeSimilitude D a c lam hc hlam φ hφ)).lTensor A
        ((g : (A ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
          A ⊗[ℚ] CliffordAlgebra (formMtilde D a)) := rfl

/-- **Theorem 1.3(2), group-scheme part**: the isomorphism of coordinate Hopf algebras
`𝒪(G_{a'}) ≅ 𝒪(G_a)`, i.e. the isomorphism of affine group schemes `G_a ≅ G_{a'}` over `ℚ`,
for `a' = λ c² a`. Its `hom` acts on `A`-points by `gSimilarityPoints … A`. -/
def gSimilarityCoordIso (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) :
    gspinHopf D (lam * c ^ 2 * a) ≅ gspinHopf D a :=
  hopfIso (mtildeSimilitude D a c lam hc hlam φ hφ) (isUnit_formMtilde_unitVector D a)

/-- The same isomorphism, written `gspinHopf D a ≅ gspinHopf D a'`; its `inv` acts on points by
`gSimilarityPoints`. -/
def gSimilarityHopfIso (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) :
    gspinHopf D a ≅ gspinHopf D (lam * c ^ 2 * a) :=
  (gSimilarityCoordIso D a c lam hc hlam φ hφ).symm

/-- On `A`-points, for every commutative `ℚ`-algebra `A`, the Hopf isomorphism is
`gSimilarityPoints`, i.e. `id_A ⊗ Ψ`. -/
theorem pointsMulEquiv_gSimilarityCoordIso (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) (A : CommAlgCat.{0} ℚ)
    (x : WithConv (gspinHopf D a →ₐ[ℚ] A)) :
    pointsMulEquiv (formMtilde D (lam * c ^ 2 * a)) A
        (BialgHom.mapDomain (gSimilarityCoordIso D a c lam hc hlam φ hφ).hom.hom x) =
      gSimilarityPoints D a c lam hc hlam φ hφ A (pointsMulEquiv (formMtilde D a) A x) :=
  pointsMulEquiv_mapDomain_hopfIso_hom _ _ A x

theorem pointsMulEquiv_gSimilarityHopfIso_inv (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) (A : CommAlgCat.{0} ℚ)
    (x : WithConv (gspinHopf D a →ₐ[ℚ] A)) :
    pointsMulEquiv (formMtilde D (lam * c ^ 2 * a)) A
        (BialgHom.mapDomain (gSimilarityHopfIso D a c lam hc hlam φ hφ).inv.hom x) =
      gSimilarityPoints D a c lam hc hlam φ hφ A (pointsMulEquiv (formMtilde D a) A x) :=
  pointsMulEquiv_gSimilarityCoordIso D a c lam hc hlam φ hφ A x

/-- **On `ℚ`-points the Hopf isomorphism is `gSimilarityEquiv`.** -/
theorem ratEquiv_gSimilarityCoordIso (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) (x : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :
    gspinHopfRationalPointsMulEquiv D (lam * c ^ 2 * a)
        (BialgHom.mapDomain (gSimilarityCoordIso D a c lam hc hlam φ hφ).hom.hom x) =
      gSimilarityEquiv D a c lam hc hlam φ hφ (gspinHopfRationalPointsMulEquiv D a x) :=
  rationalPointsMulEquiv_mapDomain_hopfIso_hom _ _ x

/-! ### Real points and the domain -/

theorem cliffBridgeEquiv_ι (a : ℚ) (x : RealMtilde D) :
    cliffBridgeEquiv D a (ι _ x) =
      (ι (formMtilde D a)).lTensor ℝ ((realTensorEquiv D).symm x) := by
  rw [cliffBridgeEquiv_apply, cliffBridge, AlgHom.comp_apply, CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.toBaseChange ℝ (formMtilde D a)
    (ι _ ((realTensorEquiv D).symm x)) = _
  generalize (realTensorEquiv D).symm x = t
  induction t with
  | tmul r m => rw [CliffordAlgebra.toBaseChange_ι, LinearMap.lTensor_tmul]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

/-- `Φ_ℝ = realExt Φ` is `id_ℝ ⊗ Φ` under `ℝ ⊗[ℚ] M̃ ≃ M̃_ℝ`. -/
theorem realTensorEquiv_lTensor (f : Mtilde D →ₗ[ℚ] Mtilde D) (y : RealMtilde D) :
    f.lTensor ℝ ((realTensorEquiv D).symm y) = (realTensorEquiv D).symm (realExt D f y) := by
  have key : ∀ t : ℝ ⊗[ℚ] Mtilde D,
      realTensorEquiv D (f.lTensor ℝ t) = realExt D f (realTensorEquiv D t) := by
    intro t
    induction t with
    | tmul r m =>
      rw [LinearMap.lTensor_tmul, realTensorEquiv_tmul, realTensorEquiv_tmul, map_smul,
        realExt_rat]
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, map_add]
  rw [LinearEquiv.eq_symm_apply, key, LinearEquiv.apply_symm_apply]

/-- **The `ℝ`-points map** `G_a(ℝ) ≃* G_{a'}(ℝ)`, on the workspace's `G(ℝ) = GSpin(Q̃_{a,ℝ})`
(`realPointsMulEquiv`). -/
def realSimilarity (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) :
    RealG D a ≃* RealG D (lam * c ^ 2 * a) :=
  ((realPointsMulEquiv D a).symm.trans (gSimilarityPoints D a c lam hc hlam φ hφ ℝ)).trans
    (realPointsMulEquiv D _)

/-- **`Φ_ℝ ∘ Ad(g) = Ad(Ψ_ℝ g) ∘ Φ_ℝ` for every real `g ∈ G_a(ℝ)`.** -/
theorem realSimilarity_adjoint (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) (g : RealG D a) (v : RealMtilde D) :
    (realBaseChangeSimilitude D a c lam hc hlam φ hφ).toLinearEquiv
        (vectorAdjointLinear _ g v) =
      vectorAdjointLinear _ (realSimilarity D a c lam hc hlam φ hφ g)
        ((realBaseChangeSimilitude D a c lam hc hlam φ hφ).toLinearEquiv v) := by
  set Φ := mtildeSimilitude D a c lam hc hlam φ hφ
  set f : Mtilde D →ₗ[ℚ] Mtilde D := (Φ.toLinearEquiv : Mtilde D →ₗ[ℚ] Mtilde D)
  set B := cliffBridgeEquiv D a
  set B' := cliffBridgeEquiv D (lam * c ^ 2 * a)
  set p := (realPointsMulEquiv D a).symm g
  set g' := realSimilarity D a c lam hc hlam φ hφ g
  set w := vectorAdjointLinear _ g v
  have hp : ((p : (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
      ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) = B ((g : (CliffordAlgebra (realFormMtilde D a))ˣ) : CliffordAlgebra (realFormMtilde D a)) :=
    rfl
  have hpm := ((mem_pointsGroup_iff _).mp p.2).1
  have hw : ι _ w * ((g : (CliffordAlgebra (realFormMtilde D a))ˣ) : CliffordAlgebra (realFormMtilde D a)) =
      ((g : (CliffordAlgebra (realFormMtilde D a))ˣ) : CliffordAlgebra (realFormMtilde D a)) * ι _ v := by
    rw [ι_vectorAdjointLinear, cliffordAdjoint, mul_assoc, Units.inv_mul, mul_one]
  have hB : (ι (formMtilde D a)).lTensor ℝ ((realTensorEquiv D).symm w) *
      ((p : (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
        ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) =
      ((p : (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
        ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) *
        (ι (formMtilde D a)).lTensor ℝ ((realTensorEquiv D).symm v) := by
    have := congrArg B hw
    rw [map_mul, map_mul, cliffBridgeEquiv_ι, cliffBridgeEquiv_ι] at this
    rw [hp]
    exact this
  have key := ι_mul_tensorEvenMap_eq Φ (isUnit_formMtilde_unitVector D a) hpm _ _ hB
  simp only [simA, realTensorEquiv_lTensor] at key
  rw [← cliffBridgeEquiv_ι, ← cliffBridgeEquiv_ι] at key
  -- `B' g' = T p` and `B' g'⁻¹ = T p⁻¹`.
  have e1 : B' ((g' : (CliffordAlgebra (realFormMtilde D (lam * c ^ 2 * a)))ˣ) :
      CliffordAlgebra (realFormMtilde D (lam * c ^ 2 * a))) =
      tensorEvenMap Φ ℝ ((p : (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
        ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) :=
    B'.apply_symm_apply _
  have e2 : B' (((g' : (CliffordAlgebra (realFormMtilde D (lam * c ^ 2 * a)))ˣ)⁻¹ :
      (CliffordAlgebra (realFormMtilde D (lam * c ^ 2 * a)))ˣ) :
        CliffordAlgebra (realFormMtilde D (lam * c ^ 2 * a))) =
      tensorEvenMap Φ ℝ (((p : (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ)⁻¹ :
        (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
          ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) :=
    B'.apply_symm_apply _
  have hinv : tensorEvenMap Φ ℝ ((p : (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
        ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) *
      tensorEvenMap Φ ℝ (((p : (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ)⁻¹ :
        (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
          ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) = 1 :=
    (pointsUnit Φ ℝ p).val_inv
  apply ι_injective (realFormMtilde D (lam * c ^ 2 * a))
  rw [ι_vectorAdjointLinear, cliffordAdjoint]
  have hR : ∀ y, (realBaseChangeSimilitude D a c lam hc hlam φ hφ).toLinearEquiv y =
      realExt D (Φ.toLinearEquiv : Mtilde D →ₗ[ℚ] Mtilde D) y := fun _ => rfl
  apply B'.injective
  rw [hR, hR, map_mul, map_mul, e1, e2, ← key,
    mul_assoc _ (tensorEvenMap Φ ℝ ((p : (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
      ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))), hinv, mul_one]

/-- **Theorem 1.3(2), domain part, for every real `g`**: the homeomorphism `𝒟_a ≃ₜ 𝒟_{a'}`
intertwines the action of every `g ∈ G_a(ℝ)` with that of `Ψ_ℝ(g) ∈ G_{a'}(ℝ)`. -/
theorem domainSimilarityHomeomorph_realSmul (hlam : 0 < lam) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) (g : RealG D a) (x : RealDomain D a) :
    domainSimilarityHomeomorph D a c lam hc hlam φ hφ (adIso _ g • x) =
      adIso _ (realSimilarity D a c lam hc hlam.ne' φ hφ g) •
        domainSimilarityHomeomorph D a c lam hc hlam φ hφ x := by
  change Similitude.planeMap _ _ = _ • Similitude.planeMap _ x
  refine Similitude.planeMap_smul _ _ _ (fun v => ?_) x
  rw [adIso_apply, adIso_apply]
  exact realSimilarity_adjoint D a c lam hc hlam.ne' φ hφ g v

/-- The same for the biholomorphism `domainSimilarityBiholomorph` of Holomorphy.lean. -/
theorem domainSimilarityBiholomorph_realSmul (hlam : 0 < lam) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) [Fact (0 < a)] [Fact (0 < lam * c ^ 2 * a)]
    (g : RealG D a) (x : RealDomain D a) :
    domainSimilarityBiholomorph D a c lam hc hlam φ hφ (adIso _ g • x) =
      adIso _ (realSimilarity D a c lam hc hlam.ne' φ hφ g) •
        domainSimilarityBiholomorph D a c lam hc hlam φ hφ x := by
  rw [coe_domainSimilarityBiholomorph]
  exact domainSimilarityHomeomorph_realSmul D a c lam hc hlam φ hφ g x

/-- **The `ℝ`-points of the Hopf isomorphism are `realSimilarity`.** -/
theorem realPointsMulEquiv_gSimilarityCoordIso (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m)
    (x : WithConv (gspinHopf D a →ₐ[ℚ] CommAlgCat.of ℚ ℝ)) :
    realPointsMulEquiv D (lam * c ^ 2 * a) (pointsMulEquiv (formMtilde D (lam * c ^ 2 * a))
        (CommAlgCat.of ℚ ℝ)
        (BialgHom.mapDomain (gSimilarityCoordIso D a c lam hc hlam φ hφ).hom.hom x)) =
      realSimilarity D a c lam hc hlam φ hφ
        (realPointsMulEquiv D a (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℝ) x)) := by
  rw [pointsMulEquiv_gSimilarityCoordIso]
  simp only [realSimilarity, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- **Domain compatibility for every real point of the group scheme**: for an `ℝ`-point `x` of
`G_a` with image `x'` under the Hopf isomorphism, the domain map intertwines the actions of `x`
and `x'` on `𝒟_a` and `𝒟_{a'}`. -/
theorem domainSimilarityHomeomorph_hopfRealSmul (hlam : 0 < lam) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m)
    (x : WithConv (gspinHopf D a →ₐ[ℚ] CommAlgCat.of ℚ ℝ)) (y : RealDomain D a) :
    domainSimilarityHomeomorph D a c lam hc hlam φ hφ
        (adIso _ (realPointsMulEquiv D a (pointsMulEquiv (formMtilde D a)
          (CommAlgCat.of ℚ ℝ) x)) • y) =
      adIso _ (realPointsMulEquiv D (lam * c ^ 2 * a)
        (pointsMulEquiv (formMtilde D (lam * c ^ 2 * a)) (CommAlgCat.of ℚ ℝ)
          (BialgHom.mapDomain (gSimilarityCoordIso D a c lam hc hlam.ne' φ hφ).hom.hom x))) •
        domainSimilarityHomeomorph D a c lam hc hlam φ hφ y := by
  rw [realPointsMulEquiv_gSimilarityCoordIso]
  exact domainSimilarityHomeomorph_realSmul D a c lam hc hlam φ hφ _ y

end RealLocus.Concrete

#print axioms RealLocus.SimilarityHopf.hopfIso
#print axioms RealLocus.SimilarityHopf.pointsMulEquiv_mapDomain_hopfIso_hom
#print axioms RealLocus.SimilarityHopf.rationalPointsMulEquiv_mapDomain_hopfIso_hom
#print axioms RealLocus.Concrete.gSimilarityCoordIso
#print axioms RealLocus.Concrete.gSimilarityHopfIso
#print axioms RealLocus.Concrete.pointsMulEquiv_gSimilarityCoordIso
#print axioms RealLocus.Concrete.ratEquiv_gSimilarityCoordIso
#print axioms RealLocus.Concrete.realSimilarity_adjoint
#print axioms RealLocus.Concrete.domainSimilarityHomeomorph_realSmul
#print axioms RealLocus.Concrete.domainSimilarityBiholomorph_realSmul
#print axioms RealLocus.Concrete.realPointsMulEquiv_gSimilarityCoordIso
#print axioms RealLocus.Concrete.domainSimilarityHomeomorph_hopfRealSmul
