import GSpinScheme
import Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Even
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic

/-!
# The spinor norm `Ns : GSpin(Q) → 𝔾_m`

Let `Q` be a nondegenerate quadratic form on a finite-dimensional vector space `M` over a field
`K` of characteristic not two, and `C = C(Q)` its Clifford algebra, with reversal `x ↦ x^*`
(the anti-involution fixing `ι(M)`). For a commutative `K`-algebra `A` and
`g ∈ GSpin(Q)(A) ⊆ (A ⊗ C)ˣ` (`RealLocus.GSpinScheme.pointsGroup`), the spinor norm is

`Ns(g) = g g^* ∈ Aˣ ⊆ (A ⊗ C)ˣ`

(`spinorNorm`, `algebraMap_spinorNorm`). This file proves that `g g^*` is a scalar for every `A`
and packages `Ns` as a character of the group scheme `GSpin(Q)`.

## Proof

* `g g^*` commutes with every `1 ⊗ ι(m)` (`commute_mul_revT`): write `w = g⁻¹ (1 ⊗ ι m) g`,
  which is a vector, so `(1 ⊗ ι m) g = g w`; reversing gives `g^* (1 ⊗ ι m) = w g^*`, whence
  `g g^* (1 ⊗ ι m) = g w g^* = (1 ⊗ ι m) g g^*`. It is even since `g` and `g^*` are.
* Over `K`, an even element commuting with `ι(M)` is central in `C` (`ι(M)` generates), hence
  a scalar (`exists_eq_algebraMap_of_mem_even_of_commute`): in even dimension `C` is central
  (Tau Ceti `CliffordAlgebra.isCentral_of_even_finrank`), in odd dimension `C₀` is central
  (Tau Ceti `TauCeti.CliffordAlgebra.isCentral_even_of_odd_finrank`).
* Base change to `A` (`eq_algebraMap_scalarPart`). The `K`-linear map
  `G : C → C × C^n`, `c ↦ (c - p₀ c, (D_i (p₀ c))_i)`, with `p₀` a projection onto `C₀` and
  `D_i c = c ι(b_i) - ι(b_i) c` for a basis `(b_i)` of `M`, has kernel `K · 1`. Over a field
  such a map has a "left inverse modulo `K · 1`": `id = (λ(·) • 1) ∘ (id - S ∘ G) + S ∘ G` for
  some `S` and a functional `λ` with `λ 1 = 1` (`exists_sub_mem_span_of_ker_le`). Tensoring this
  identity with `A` shows that every `z ∈ A ⊗ C` with `(id ⊗ G) z = 0`, that is every even `z`
  commuting with all `1 ⊗ ι(b_i)`, equals `a ⊗ 1` (`lTensor_eq_tmul_of_ker_le`). No flatness
  argument is needed beyond this splitting.

## Main results

* `RealLocus.GSpinNorm.eq_algebraMap_scalarPart`: the even centraliser of `1 ⊗ ι(M)` in
  `A ⊗ C(Q)` is `A`.
* `RealLocus.GSpinNorm.spinorNorm`, `algebraMap_spinorNorm`: `Ns : GSpin(Q)(A) →* Aˣ` with
  `Ns(g) ⊗ 1 = g g^*`.
* `RealLocus.GSpinNorm.spinorNorm_pointsMap`: naturality in `A`.
* `RealLocus.GSpinNorm.spinorNormNatTrans`: `Ns` as a natural transformation from the functor
  of points of `GSpin(Q)` to the unit-group functor `A ↦ Aˣ`.
* `RealLocus.GSpinNorm.spinorNormHopf`, `mapDomain_spinorNormHopf`: the corresponding morphism
  of commutative Hopf `K`-algebras `K[T, T⁻¹] → 𝒪(GSpin(Q))`, i.e. the character
  `Ns : GSpin(Q) → 𝔾_m` of the group scheme, which is `Ns` on points.
* `RealLocus.GSpinNorm.exists_Ns_eq_algebraMap` (over `K`): `Ns(g) ∈ K` for `g ∈ GSpin(Q)`.
* `RealLocus.GSpinNorm.Ns_adE_of_mem_GSpin`: `lem:grading`(2) without the scalar hypothesis of
  `RealLocus.Grading.Ns_adE_of_scalar`: `Ns(e g e⁻¹) = Ns(g)` for `g ∈ GSpin(M̃)`; and its
  concrete form `RealLocus.Concrete.Ns_adE_of_mem_G` for `G = GSpin(M̃_a)`.

Over `A = K` the norm agrees with Tau Ceti's `CliffordAlgebra.gSpinNorm` up to the
identification `G(K) = gSpinGroup` of `GSpinScheme.lean`; that comparison is not stated here.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory TensorProduct CliffordAlgebra

noncomputable section

namespace RealLocus.GSpinNorm

universe u

/-! ### Linear algebra over a field -/

section LinearAlgebra

variable {K : Type*} [Field K] {C : Type*} [AddCommGroup C] [Module K C]
  {N : Type*} [AddCommGroup N] [Module K N]

/-- If `ker G ⊆ K u`, there is `S` with `c - S (G c) ∈ K u` for every `c`. -/
theorem exists_sub_mem_span_of_ker_le (G : C →ₗ[K] N) (u : C)
    (hG : LinearMap.ker G ≤ K ∙ u) :
    ∃ S : N →ₗ[K] C, ∀ c, c - S (G c) ∈ K ∙ u := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    ((LinearMap.ker G).liftQ G le_rfl) (Submodule.ker_liftQ_eq_bot _ _ le_rfl le_rfl)
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective (LinearMap.ker G).mkQ
    (Submodule.range_mkQ _)
  refine ⟨σ ∘ₗ g, fun c => hG ?_⟩
  rw [LinearMap.comp_apply, ← Submodule.Quotient.mk_eq_zero]
  have h1 : ∀ y, Submodule.Quotient.mk (p := LinearMap.ker G) (σ y) = y :=
    fun y => LinearMap.congr_fun hσ y
  have h2 : g (G c) = Submodule.Quotient.mk c := by
    have := LinearMap.congr_fun hg (Submodule.Quotient.mk c)
    simpa using this
  rw [Submodule.Quotient.mk_sub, h1, h2, sub_self]

theorem lTensor_sum_apply {A : Type*} [AddCommGroup A] [Module K A] {ι : Type*}
    (s : Finset ι) (f : ι → (C →ₗ[K] N)) (z : A ⊗[K] C) :
    (∑ i ∈ s, f i).lTensor A z = ∑ i ∈ s, (f i).lTensor A z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LinearMap.lTensor_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, LinearMap.lTensor_add, LinearMap.add_apply,
      ih]

/-- `(id ⊗ (λ(·) • u)) w = (rid w) ⊗ u`. -/
theorem lTensor_toSpanSingleton {A : Type*} [AddCommGroup A] [Module K A] (u : C)
    (w : A ⊗[K] K) :
    (LinearMap.toSpanSingleton K C u).lTensor A w = (TensorProduct.rid K A w) ⊗ₜ u := by
  induction w with
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_tmul]
  | tmul a t =>
    simp only [LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, TensorProduct.rid_tmul]
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- **Tensoring a map whose kernel is a line.** If `ker G ⊆ K u` and `λ u = 1`, then every
`z ∈ A ⊗ C` with `(id ⊗ G) z = 0` is `a ⊗ u` with `a = (id ⊗ λ) z`. -/
theorem lTensor_eq_tmul_of_ker_le {A : Type*} [AddCommGroup A] [Module K A]
    (G : C →ₗ[K] N) (u : C) (l : C →ₗ[K] K) (hl : l u = 1) (hG : LinearMap.ker G ≤ K ∙ u)
    (z : A ⊗[K] C) (hz : G.lTensor A z = 0) :
    z = (TensorProduct.rid K A (l.lTensor A z)) ⊗ₜ u := by
  obtain ⟨S, hS⟩ := exists_sub_mem_span_of_ker_le G u hG
  set T : C →ₗ[K] C := LinearMap.toSpanSingleton K C u ∘ₗ (l ∘ₗ (LinearMap.id - S ∘ₗ G))
  have hid : T + S ∘ₗ G = LinearMap.id := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hS c)
    simp only [T, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.toSpanSingleton_apply]
    rw [← ht, map_smul, hl, smul_eq_mul, mul_one, ht, sub_add_cancel]
  have h1 : z = T.lTensor A z := by
    have := congrArg (fun f : C →ₗ[K] C => f.lTensor A z) hid
    simp only [LinearMap.lTensor_id, LinearMap.id_apply, LinearMap.lTensor_add,
      LinearMap.add_apply, LinearMap.lTensor_comp, LinearMap.comp_apply, hz, map_zero,
      add_zero] at this
    exact this.symm
  refine h1.trans ?_
  simp only [T, LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.lTensor_sub,
    LinearMap.sub_apply, LinearMap.lTensor_id, LinearMap.id_apply, hz, map_zero, sub_zero]
  exact lTensor_toSpanSingleton u _

end LinearAlgebra

/-! ### Even elements commuting with the vectors, over `K` -/

section Field

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

theorem commute_of_forall_commute_ι {x : CliffordAlgebra Q} (h : ∀ m, Commute x (ι Q m))
    (y : CliffordAlgebra Q) : Commute x y := by
  refine CliffordAlgebra.induction (fun r => Algebra.commute_algebraMap_right r x) h
    (fun _ _ ha hb => ha.mul_right hb) (fun _ _ ha hb => ha.add_right hb) y

theorem mem_evenOdd_zero_of_mem_even {c : CliffordAlgebra Q} (hc : c ∈ even Q) :
    c ∈ evenOdd Q 0 := by
  rw [← even_toSubmodule]; exact hc

theorem reverse_mem_even {c : CliffordAlgebra Q} (hc : c ∈ even Q) : reverse c ∈ even Q := by
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hc ⊢
  have : c ∈ (evenOdd Q 0).comap (reverse (Q := Q)) := by rw [evenOdd_comap_reverse]; exact hc
  exact this

/-- **The even centraliser of the vectors is `K`.** For `Q` nondegenerate on a
finite-dimensional space over a field of characteristic not two, an even element of `C(Q)`
commuting with every `ι(m)` is a scalar. -/
theorem exists_eq_algebraMap_of_mem_even_of_commute [Invertible (2 : K)] [FiniteDimensional K V]
    (hQ : Q.Nondegenerate) {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0)
    (h : ∀ m, Commute x (ι Q m)) : ∃ r : K, x = algebraMap K (CliffordAlgebra Q) r := by
  have : NeZero (2 : K) := ⟨Invertible.ne_zero (2 : K)⟩
  have hc := commute_of_forall_commute_ι h
  rcases Nat.even_or_odd (Module.finrank K V) with he | ho
  · have := CliffordAlgebra.isCentral_of_even_finrank hQ he
    exact (Algebra.IsCentral.mem_center_iff K).mp
      (Subalgebra.mem_center_iff.mpr fun y => (hc y).eq.symm)
  · have := TauCeti.CliffordAlgebra.isCentral_even_of_odd_finrank hQ ho
    let xE : even Q := ⟨x, by rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]; exact hx⟩
    have hxE : xE ∈ Subalgebra.center K (even Q) :=
      Subalgebra.mem_center_iff.mpr fun y => Subtype.ext (hc y).eq.symm
    obtain ⟨r, hr⟩ := (Algebra.IsCentral.mem_center_iff K).mp hxE
    exact ⟨r, by simpa only [Subalgebra.coe_algebraMap] using congrArg Subtype.val hr⟩

end Field

/-! ### Reversal on `A ⊗ C(Q)` -/

section Reverse

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} (A : Type u) [CommRing A] [Algebra K A]

open GSpinScheme

variable (Q) in
/-- The reversal `id ⊗ (·)^*` on `A ⊗ C(Q)`. -/
abbrev revT : A ⊗[K] CliffordAlgebra Q →ₗ[K] A ⊗[K] CliffordAlgebra Q :=
  (reverse (Q := Q)).lTensor A

variable {A}

theorem revT_mul (x y : A ⊗[K] CliffordAlgebra Q) :
    revT Q A (x * y) = revT Q A y * revT Q A x := by
  induction x with
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, mul_add]
  | tmul a c =>
    induction y with
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, add_mul]
    | tmul b d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, reverse.map_mul, mul_comm a b]

theorem revT_one : revT Q A 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, reverse.map_one]

theorem revT_of_mem_tensorVectors {v : A ⊗[K] CliffordAlgebra Q} (hv : v ∈ tensorVectors Q A) :
    revT Q A v = v := by
  obtain ⟨t, rfl⟩ := hv
  induction t with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul a w =>
    obtain ⟨_, m, rfl⟩ := w
    simp [reverse_ι]

theorem revT_mem_tensorEven {z : A ⊗[K] CliffordAlgebra Q} (hz : z ∈ tensorEven Q A) :
    revT Q A z ∈ tensorEven Q A := by
  obtain ⟨t, rfl⟩ := hz
  induction t with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
  | tmul a e =>
    refine ⟨a ⊗ₜ ⟨reverse (e : CliffordAlgebra Q), reverse_mem_even e.2⟩, ?_⟩
    rfl

theorem tmap_revT {B : Type u} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (z : A ⊗[K] CliffordAlgebra Q) : tmap Q φ (revT Q A z) = revT Q B (tmap Q φ z) := by
  induction z with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a c => simp

/-- `(id ⊗ (c ↦ c x - x c)) z = z (1 ⊗ x) - (1 ⊗ x) z`. -/
theorem lTensor_commutator (x : CliffordAlgebra Q) (z : A ⊗[K] CliffordAlgebra Q) :
    (LinearMap.mulRight K x - LinearMap.mulLeft K x).lTensor A z =
      z * ((1 : A) ⊗ₜ x) - ((1 : A) ⊗ₜ x) * z := by
  induction z with
  | add z₁ z₂ h₁ h₂ => rw [map_add, h₁, h₂, add_mul, mul_add]; abel
  | tmul a c =>
    simp [Algebra.TensorProduct.tmul_mul_tmul]

end Reverse

/-! ### The scalar part and the even centraliser over `A` -/

section Scalar

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} [Invertible (2 : K)]

open GSpinScheme

variable (Q) in
theorem exists_functional_one : ∃ l : CliffordAlgebra Q →ₗ[K] K, l 1 = 1 := by
  have h1 : (1 : CliffordAlgebra Q) ≠ 0 := one_ne_zero
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton K _ (1 : CliffordAlgebra Q))
    (LinearMap.ker_eq_bot'.mpr fun t ht => by simpa [h1] using ht)
  exact ⟨g, by simpa using LinearMap.congr_fun hg 1⟩

variable (Q) in
/-- A fixed `K`-linear functional on `C(Q)` with value `1` at `1`. -/
def scalarFunctional : CliffordAlgebra Q →ₗ[K] K := (exists_functional_one Q).choose

theorem scalarFunctional_one : scalarFunctional Q 1 = 1 := (exists_functional_one Q).choose_spec

variable (Q) in
/-- The scalar part `A ⊗ C(Q) → A`, a left inverse of `algebraMap A (A ⊗ C(Q))`. -/
def scalarPart (A : Type u) [CommRing A] [Algebra K A] : A ⊗[K] CliffordAlgebra Q →ₗ[K] A :=
  (TensorProduct.rid K A).toLinearMap ∘ₗ (scalarFunctional Q).lTensor A

variable {A : Type u} [CommRing A] [Algebra K A]

omit [Invertible (2 : K)] in
theorem algebraMap_tensor_apply (r : A) :
    algebraMap A (A ⊗[K] CliffordAlgebra Q) r = r ⊗ₜ 1 := by
  simp [Algebra.TensorProduct.algebraMap_apply]

theorem scalarPart_algebraMap (r : A) :
    scalarPart Q A (algebraMap A (A ⊗[K] CliffordAlgebra Q) r) = r := by
  rw [algebraMap_tensor_apply, scalarPart, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    scalarFunctional_one]
  simp

theorem algebraMap_tensor_injective :
    Function.Injective (algebraMap A (A ⊗[K] CliffordAlgebra Q)) := fun x y h => by
  rw [← scalarPart_algebraMap (Q := Q) x, h, scalarPart_algebraMap]

variable [FiniteDimensional K M]

/-- **The even centraliser of `1 ⊗ ι(M)` in `A ⊗ C(Q)` is `A`.** For `Q` nondegenerate, an
element of `A ⊗ C₀(Q)` commuting with every `1 ⊗ ι(m)` is `a ⊗ 1`, with `a` its scalar
part. -/
theorem eq_algebraMap_scalarPart (hQ : Q.Nondegenerate) {z : A ⊗[K] CliffordAlgebra Q}
    (hz : z ∈ tensorEven Q A) (hc : ∀ m, Commute z ((1 : A) ⊗ₜ[K] ι Q m)) :
    z = algebraMap A (A ⊗[K] CliffordAlgebra Q) (scalarPart Q A z) := by
  classical
  set n := Module.finrank K M
  let b : Module.Basis (Fin n) K M := Module.finBasis K M
  let p : (CliffordAlgebra Q) →ₗ[K] (CliffordAlgebra Q) := evenProj Q
  let D : Fin n → ((CliffordAlgebra Q) →ₗ[K] (CliffordAlgebra Q)) := fun i =>
    LinearMap.mulRight K (ι Q (b i)) - LinearMap.mulLeft K (ι Q (b i))
  let G : (CliffordAlgebra Q) →ₗ[K] (CliffordAlgebra Q) × (Fin n → (CliffordAlgebra Q)) :=
    (LinearMap.id - p).prod (LinearMap.pi fun i => D i ∘ₗ p)
  -- The kernel of `G` is the line of scalars.
  have hker : LinearMap.ker G ≤ K ∙ (1 : (CliffordAlgebra Q)) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have h1 : c - p c = 0 := congrArg Prod.fst hc
    have h2 : ∀ i, D i (p c) = 0 := fun i => congrFun (congrArg Prod.snd hc) i
    have hpc : p c = c := (sub_eq_zero.mp h1).symm
    have heven : c ∈ evenOdd Q 0 := by
      have : p c ∈ Subalgebra.toSubmodule (even Q) := Submodule.projection_apply_mem _ c
      rw [hpc, even_toSubmodule] at this
      exact this
    have hci : ∀ i, Commute c (ι Q (b i)) := fun i => by
      have := h2 i
      rw [hpc] at this
      simp only [D, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        sub_eq_zero] at this
      exact this
    have hcm : ∀ m, Commute c (ι Q m) := fun m => by
      rw [← b.sum_repr m, map_sum]
      exact Commute.sum_right _ _ _ fun i _ => by rw [map_smul]; exact (hci i).smul_right _
    obtain ⟨r, hr⟩ := exists_eq_algebraMap_of_mem_even_of_commute hQ heven hcm
    exact Submodule.mem_span_singleton.mpr ⟨r, by rw [hr, Algebra.algebraMap_eq_smul_one]⟩
  -- `z` is killed by `id ⊗ G`.
  have hpz : p.lTensor A z = z := (mem_tensorEven_iff z).mp hz
  have hDz : ∀ i, (D i).lTensor A z = 0 := fun i => by
    rw [lTensor_commutator, (hc (b i)).eq, sub_self]
  have hG : G = LinearMap.inl K (CliffordAlgebra Q) (Fin n → (CliffordAlgebra Q)) ∘ₗ
        (LinearMap.id - p) +
      LinearMap.inr K (CliffordAlgebra Q) (Fin n → (CliffordAlgebra Q)) ∘ₗ
        ∑ i, LinearMap.single K (fun _ : Fin n => (CliffordAlgebra Q)) i ∘ₗ (D i ∘ₗ p) := by
    refine LinearMap.ext fun c => Prod.ext (by simp [G]) ?_
    funext i
    simp [G, Finset.sum_apply, Pi.single_apply]
  have hGz : G.lTensor A z = 0 := by
    rw [hG, LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.lTensor_comp,
      LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_sub,
      LinearMap.sub_apply, LinearMap.lTensor_id, LinearMap.id_apply, hpz, sub_self, map_zero,
      zero_add, lTensor_sum_apply]
    simp only [LinearMap.lTensor_comp, LinearMap.comp_apply, hpz, hDz, map_zero,
      Finset.sum_const_zero]
  have := lTensor_eq_tmul_of_ker_le G 1 (scalarFunctional Q) scalarFunctional_one hker z hGz
  rw [algebraMap_tensor_apply]
  exact this

end Scalar

/-! ### The spinor norm on points -/

section Norm

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} [Invertible (2 : K)] [FiniteDimensional K M]
  {A : Type u} [CommRing A] [Algebra K A]

open GSpinScheme

omit [Invertible (2 : K)] [FiniteDimensional K M] in
/-- `g g^*` commutes with every `1 ⊗ ι(m)`, for `g ∈ GSpin(Q)(A)`. -/
theorem commute_mul_revT {g : (A ⊗[K] CliffordAlgebra Q)ˣ} (hg : g ∈ pointsGroup Q A) (m : M) :
    Commute ((g : A ⊗[K] CliffordAlgebra Q) * revT Q A g) ((1 : A) ⊗ₜ[K] ι Q m) := by
  obtain ⟨-, -, -, h₄⟩ := (mem_pointsGroup_iff g).mp hg
  have hv : revT Q A ((1 : A) ⊗ₜ[K] ι Q m) = (1 : A) ⊗ₜ[K] ι Q m :=
    revT_of_mem_tensorVectors (one_tmul_ι_mem_tensorVectors m)
  have h1 : (1 : A) ⊗ₜ[K] ι Q m * (g : A ⊗[K] CliffordAlgebra Q) =
      (g : A ⊗[K] CliffordAlgebra Q) * (((g⁻¹ : (A ⊗[K] CliffordAlgebra Q)ˣ) :
        A ⊗[K] CliffordAlgebra Q) * ((1 : A) ⊗ₜ[K] ι Q m) *
          (g : A ⊗[K] CliffordAlgebra Q)) := by
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have h2 : revT Q A (g : A ⊗[K] CliffordAlgebra Q) * ((1 : A) ⊗ₜ[K] ι Q m) =
      (((g⁻¹ : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) *
        ((1 : A) ⊗ₜ[K] ι Q m) * (g : A ⊗[K] CliffordAlgebra Q)) *
          revT Q A (g : A ⊗[K] CliffordAlgebra Q) := by
    have := congrArg (revT Q A) h1
    rwa [revT_mul, revT_mul, hv, revT_of_mem_tensorVectors (h₄ m)] at this
  change (g : A ⊗[K] CliffordAlgebra Q) * revT Q A (g : A ⊗[K] CliffordAlgebra Q) *
      ((1 : A) ⊗ₜ[K] ι Q m) = ((1 : A) ⊗ₜ[K] ι Q m) *
        ((g : A ⊗[K] CliffordAlgebra Q) * revT Q A (g : A ⊗[K] CliffordAlgebra Q))
  rw [mul_assoc, h2, ← mul_assoc, ← h1, mul_assoc]

omit [Invertible (2 : K)] [FiniteDimensional K M] in
theorem mul_revT_mem_tensorEven {g : (A ⊗[K] CliffordAlgebra Q)ˣ} (hg : g ∈ pointsGroup Q A) :
    (g : A ⊗[K] CliffordAlgebra Q) * revT Q A g ∈ tensorEven Q A :=
  mul_mem_tensorEven ((mem_pointsGroup_iff g).mp hg).1
    (revT_mem_tensorEven ((mem_pointsGroup_iff g).mp hg).1)

/-- **`g g^*` is a scalar** for `g ∈ GSpin(Q)(A)`. -/
theorem mul_revT_eq_algebraMap (hQ : Q.Nondegenerate) (g : pointsGroup Q A) :
    ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) *
        revT Q A ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) =
      algebraMap A (A ⊗[K] CliffordAlgebra Q)
        (scalarPart Q A (((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) *
          revT Q A ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q))) :=
  eq_algebraMap_scalarPart hQ (mul_revT_mem_tensorEven g.2) (commute_mul_revT g.2)

variable (A) in
/-- The spinor norm `g ↦ g g^*` as a monoid map `GSpin(Q)(A) →* A`. -/
def spinorNormVal (hQ : Q.Nondegenerate) : pointsGroup Q A →* A where
  toFun g := scalarPart Q A (((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) *
    revT Q A ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q))
  map_one' := by
    simp only [OneMemClass.coe_one, Units.val_one, revT_one, mul_one]
    rw [← map_one (algebraMap A (A ⊗[K] CliffordAlgebra Q)), scalarPart_algebraMap]
  map_mul' g h := by
    apply algebraMap_tensor_injective (Q := Q)
    rw [← mul_revT_eq_algebraMap hQ (g * h), RingHom.map_mul, ← mul_revT_eq_algebraMap hQ g,
      ← mul_revT_eq_algebraMap hQ h]
    have hh := mul_revT_eq_algebraMap hQ h
    simp only [Subgroup.coe_mul, Units.val_mul, revT_mul, mul_assoc]
    rw [← mul_assoc (((h : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q)), hh,
      Algebra.commutes]

variable (A) in
/-- **The spinor norm** `Ns : GSpin(Q)(A) →* Aˣ`, `Ns(g) = g g^*`. -/
def spinorNorm (hQ : Q.Nondegenerate) : pointsGroup Q A →* Aˣ :=
  (spinorNormVal A hQ).toHomUnits

/-- **`Ns(g) = g g^*`** in `A ⊗ C(Q)`. -/
theorem algebraMap_spinorNorm (hQ : Q.Nondegenerate) (g : pointsGroup Q A) :
    algebraMap A (A ⊗[K] CliffordAlgebra Q) (spinorNorm A hQ g : A) =
      ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) *
        revT Q A ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) :=
  (mul_revT_eq_algebraMap hQ g).symm

/-- **Naturality of the spinor norm** under base change `φ : A → B`. -/
theorem spinorNorm_pointsMap (hQ : Q.Nondegenerate) {B : Type u} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (g : pointsGroup Q A) :
    spinorNorm B hQ (pointsMap Q φ g) = Units.map (φ : A →* B) (spinorNorm A hQ g) := by
  apply Units.ext
  apply algebraMap_tensor_injective (Q := Q)
  rw [algebraMap_spinorNorm hQ, coe_pointsMap, ← tmap_revT, ← map_mul, ← algebraMap_spinorNorm hQ,
    Units.coe_map, algebraMap_tensor_apply, algebraMap_tensor_apply]
  simp

end Norm

/-! ### The spinor norm as a character of the group scheme -/

section Character

variable (K : Type u) [Field K]

/-- The unit-group functor `A ↦ Aˣ` on commutative `K`-algebras (the functor of points of
`𝔾_m`). -/
def unitsFunctor : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj A := GrpCat.of Aˣ
  map {A B} φ := GrpCat.ofHom (Units.map (φ.hom : A →* B))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)

/-- `𝔾_m = Spec K[T, T⁻¹]` as a commutative Hopf `K`-algebra. -/
abbrev gmHopf : CommHopfAlgCat.{u} K := CommHopfAlgCat.of K (LaurentPolynomial K)

/-- Units of `A` are the `A`-points of `K[T, T⁻¹]` (Tau Ceti
`TauCeti.MultiplicativeGroup.pointsMulEquiv`), naturally in `A`. -/
def unitsToGmPoints :
    unitsFunctor K ⟶ TauCeti.HopfAlgebra.pointsFunctor (R := K) (H := gmHopf K) where
  app A := GrpCat.ofHom
    (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := K) (A := A)).symm.toMonoidHom
  naturality _ _ φ := GrpCat.hom_ext (MonoidHom.ext fun u =>
    (TauCeti.MultiplicativeGroup.mapValue_pointsMulEquiv_symm_apply φ.hom u).symm)

variable {K} {M : Type u} [AddCommGroup M] [Module K M] {Q : QuadraticForm K M}
  [Invertible (2 : K)] [FiniteDimensional K M]

open GSpinScheme

/-- **The spinor norm as a natural transformation** `GSpin(Q)(-) ⟶ (-)ˣ`. -/
def spinorNormNatTrans (hQ : Q.Nondegenerate) : pointsFunctor Q ⟶ unitsFunctor K where
  app A := GrpCat.ofHom (spinorNorm A hQ)
  naturality _ _ φ := GrpCat.hom_ext (MonoidHom.ext fun g => spinorNorm_pointsMap hQ φ.hom g)

/-- **The spinor norm as a character `GSpin(Q) → 𝔾_m`**: the morphism of commutative Hopf
`K`-algebras `K[T, T⁻¹] → 𝒪(GSpin(Q))` corresponding to `spinorNormNatTrans`. -/
def spinorNormHopf (hQ : Q.Nondegenerate) : gmHopf K ⟶ hopf Q :=
  NatTrans.homToCommHopfAlgCatOfCorepresentableBy (e := corepresentableBy Q)
    (spinorNormNatTrans hQ ≫ unitsToGmPoints K)

/-- On points, `spinorNormHopf` is the spinor norm. -/
theorem mapDomain_spinorNormHopf (hQ : Q.Nondegenerate) (A : CommAlgCat.{u} K)
    (x : WithConv (hopf Q →ₐ[K] A)) :
    BialgHom.mapDomain (spinorNormHopf hQ).hom x =
      (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := K) (A := A)).symm
        (spinorNorm A hQ (pointsMulEquiv Q A x)) :=
  NatTrans.mapDomain_homToCommHopfAlgCatOfCorepresentableBy _ A x

end Character

/-! ### Over `K`: `Ns(g)` is a scalar and `Ns ∘ Ad(e) = Ns` on `GSpin(M̃)` -/

section Grading

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

open Grading

/-- For `g ∈ GSpin(Q)` over `K` (`Q` nondegenerate), `Ns(g) = g g^*` is a scalar. -/
theorem exists_Ns_eq_algebraMap [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {g : (CliffordAlgebra Q)ˣ}
    (hg : g ∈ GSpin Q) : ∃ c : K, Ns Q g = algebraMap K _ c := by
  obtain ⟨he, -, -, hpres⟩ := hg
  refine exists_eq_algebraMap_of_mem_even_of_commute hQ ?_ fun m => ?_
  · exact mem_evenOdd_zero_of_mem_even ((even Q).mul_mem he (reverse_mem_even he))
  · obtain ⟨m', hm'⟩ := hpres (ι Q m) ⟨m, rfl⟩
    have hw : ((g⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q m *
        (g : CliffordAlgebra Q) = ι Q m' := by
      rw [hm']; simp [cliffordAdjoint]
    have h1 : ι Q m * (g : CliffordAlgebra Q) = (g : CliffordAlgebra Q) * ι Q m' := by
      rw [← hw, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    have h2 : reverse (g : CliffordAlgebra Q) * ι Q m =
        ι Q m' * reverse (g : CliffordAlgebra Q) := by
      have := congrArg reverse h1
      rwa [reverse.map_mul, reverse.map_mul, reverse_ι, reverse_ι] at this
    change (g : CliffordAlgebra Q) * reverse (g : CliffordAlgebra Q) * ι Q m =
      ι Q m * ((g : CliffordAlgebra Q) * reverse (g : CliffordAlgebra Q))
    rw [mul_assoc, h2, ← mul_assoc, ← h1, mul_assoc]

/-- **`lem:grading`(2): `Ns(e g e⁻¹) = Ns(g)` for `g ∈ GSpin(M̃)`**, with no scalar hypothesis
(compare `RealLocus.Grading.Ns_adE_of_scalar`). -/
theorem Ns_adE_of_mem_GSpin [Invertible (2 : K)] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {a : K} (ha : a ≠ 0)
    {g : (CliffordAlgebra (Qt Q a))ˣ} (hg : g ∈ GSpin (Qt Q a)) :
    Ns (Qt Q a) (adE Q ha g) = Ns (Qt Q a) g := by
  obtain ⟨c, hc⟩ := exists_Ns_eq_algebraMap (hQ.prod (QuadraticMap.nondegenerate_smul_sq ha)) hg
  rw [Ns_adE_of_scalar Q ha _ c hc, hc]

end Grading

end RealLocus.GSpinNorm

namespace RealLocus.Concrete

open CliffordAlgebra Grading

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

/-- `lem:grading`(2) for the manuscript's `G = GSpin(M̃_a)`: `Ns ∘ Ad(e) = Ns`. -/
theorem Ns_adE_of_mem_G (D : Datum) {a : ℚ} (ha : a ≠ 0)
    {g : (CliffordAlgebra (Qt (formM D) a))ˣ} (hg : g ∈ G D a) :
    Ns (Qt (formM D) a) (adE (formM D) ha g) = Ns (Qt (formM D) a) g :=
  GSpinNorm.Ns_adE_of_mem_GSpin (formM_nondegenerate D) ha hg

end RealLocus.Concrete
