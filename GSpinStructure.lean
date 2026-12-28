import LevelN
import GSpinNorm
import TauCeti.Algebra.AlgebraicGroup.Reductive.Faithful
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.RingTheory.Semisimple.Trace.Form
import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Radical
import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Generators
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.SpecialOrthogonal
import TauCeti.Algebra.AlgebraicGroup.SpecialOrthogonal.Connected

/-!
# Structure of `G = GSpin(M̃_a)`: adjoint action, centre, reductivity

Let `Q` be a quadratic form on a finite-dimensional space `M` over a field `K` with `2`
invertible, `C = C(Q)`, and `G = GSpin(Q)` the affine group scheme of `GSpinScheme.lean`
(`hopf Q`), with `A`-points `pointsGroup Q A ⊆ (A ⊗ C)ˣ`.

## Results

* **Points are `GSpin(Q_A)`** (`pointsGroupEquiv`): Mathlib's `A ⊗ C(Q) ≃ C(Q_A)`
  (`CliffordAlgebra.equivBaseChange`) carries `A ⊗ C₀` to `C₀(Q_A)` and `A ⊗ ι(M)` to `ι(A ⊗ M)`,
  so `G(A) ≃* RealLocus.GSpin (Q.baseChange A)` for every commutative `K`-algebra `A`.
* **The adjoint action** `adPoints Q A : G(A) →* O(Q_A)` (conjugation on vectors, `ι_adPoints`),
  natural in `A` (`adPoints_pointsMap`). **Its kernel is the central `𝔾_m`** on points over every
  `A` (`ker_adPoints`, `scalarPoints`), for nondegenerate `Q`: the even centraliser of
  `1 ⊗ ι(M)` is `A` (`RealLocus.GSpinNorm.eq_algebraMap_scalarPart`).
* **Over a field `L ⊇ K`**: `adSO Q L : G(L) →* SO(Q_L)` is onto (`adSO_surjective`, Tau Ceti's
  Cartan–Dieudonné `gSpinToSpecialOrthogonal_surjective`), with kernel `Lˣ` (`ker_adSO`), so
  `G(L)/Lˣ ≅ SO(Q_L)` (`quotientKerAdSOEquiv`).
* **`P1`: `G` is reductive** (`reductive`; concretely `RealLocus.Concrete.gspinHopf_reductive`
  for `a ≠ 0`), via Tau Ceti's `reductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible`
  (characteristic zero) applied to the faithful left-multiplication comodule `C(Q)` of
  `LevelN.lean`:
  - *complete reducibility* (`isCompletelyReducible_left`): a subcomodule is stable under
    `G(K)`, hence under every `ι u ι w` (anisotropic vectors span, `mem_span_anisotropic`), hence
    a left `C₀`-submodule (`mul_mem_of_mem_even`); `C₀` is a semisimple ring
    (`isSemisimpleRing_even`: its trace form on `C` is `2ⁿ` times the scalar-trace pairing, which
    is nondegenerate on `C₀` by Tau Ceti `forall_even_scalarTrace_mul_eq_zero_iff`); and every
    left `C₀`-submodule is a subcomodule (`subcomoduleOfEven`: the universal point lies in
    `𝒪(G) ⊗ C₀`);
  - *geometric connectedness* (`geometricallyConnected`): over an algebraically closed `L`,
    right translation by a point fixes every idempotent of `L ⊗ 𝒪(G)` as soon as the point is
    joined to `1` by a path over a domain (Tau Ceti
    `HopfAlgebra.rightTranslationAlgHom_eq_self_of_path`). Scalars `c` are joined to `1` over
    `L[X, X⁻¹]` (`scalarPoints_mem_stab`), and a pair `ι u ι w` of anisotropic vectors, up to
    the scalar `Q(u)`, over `L[X][1/f]` with `f = Q((1 - X) u + X w)` (`pairPoint_mem_stab`). By
    Lipschitz (`mem_lipschitzGroup_iff_exists_list`) and a parity count every point of `G(L)` is a
    product of such pairs (`stab_eq_top`).

No `sorry`, no axioms, no black boxes.

## Not done here

* `Ad` as a morphism of Hopf algebras into an orthogonal group scheme: Tau Ceti's
  `QuadraticOrthogonal.groupScheme` lives on `Fin n → R`, and no group scheme `SO(V, Q)` for an
  abstract `(V, Q)` exists; `Ad` is given on points, naturally in `A`.
* `P2` (SV3).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. `mem_span_anisotropic` follows the proof of Tau Ceti's private
`CliffordAlgebra.mem_span_anisotropic` (`ReflectionLift.lean`); the connectedness argument
follows the pattern of Tau Ceti's `SpecialOrthogonal/Connected.lean`. All Lean statements and
proofs are AI-generated and checked by the Lean kernel; they have not been reviewed by a human.
-/

open CategoryTheory TensorProduct CliffordAlgebra

noncomputable section

namespace RealLocus.GSpinStructure

open RealLocus.GSpinScheme

universe u

/-! ### Points of `GSpin(Q)` over `A` are `GSpin(Q_A)` -/

section Transport

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} {A : Type u} [CommRing A] [Algebra K A]

/-- The image of `A ⊗ W → A ⊗ N` is the base change `W_A` of `W`. -/
theorem mem_range_lTensor_iff_mem_baseChange {N : Type u} [AddCommGroup N] [Module K N]
    (W : Submodule K N) (z : A ⊗[K] N) :
    z ∈ LinearMap.range (W.subtype.lTensor A) ↔ z ∈ W.baseChange A := by
  constructor
  · rintro ⟨t, rfl⟩
    induction t with
    | tmul a w => simpa using Submodule.tmul_mem_baseChange_of_mem a w.2
    | add t₁ t₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  · intro hz
    have hle : W.baseChange A ≤ LinearMap.range (W.subtype.baseChange A) := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨1 ⊗ₜ ⟨w, hw⟩, by simp⟩
    obtain ⟨t, ht⟩ := hle hz
    exact ⟨t, by rw [← ht, LinearMap.baseChange_eq_lTensor]⟩

variable [Invertible (2 : K)]

variable (Q) in
/-- `A ⊗ C(Q) ≃ C(Q_A)`, Mathlib's `CliffordAlgebra.ofBaseChange` as an algebra isomorphism. -/
abbrev cliffEquiv (A : Type u) [CommRing A] [Algebra K A] :
    A ⊗[K] CliffordAlgebra Q ≃ₐ[A] CliffordAlgebra (Q.baseChange A) :=
  (equivBaseChange A Q).symm

theorem cliffEquiv_apply (z : A ⊗[K] CliffordAlgebra Q) :
    cliffEquiv Q A z = ofBaseChange A Q z := rfl

/-- `ι` commutes with the base-change isomorphism. -/
theorem cliffEquiv_lTensor_ι (x : A ⊗[K] M) :
    cliffEquiv Q A ((ι Q).lTensor A x) = ι (Q.baseChange A) x := by
  induction x with
  | tmul a m =>
    rw [LinearMap.lTensor_tmul, cliffEquiv_apply, ofBaseChange_tmul,
      ← ι_baseChange_tmul_eq_smul_ofBaseChangeAux]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem mem_tensorEven_iff_cliffEquiv (z : A ⊗[K] CliffordAlgebra Q) :
    z ∈ tensorEven Q A ↔ cliffEquiv Q A z ∈ even (Q.baseChange A) := by
  rw [tensorEven, mem_range_lTensor_iff_mem_baseChange, even_toSubmodule, cliffEquiv_apply,
    ← Subalgebra.mem_toSubmodule, even_toSubmodule, ofBaseChange_mem_evenOdd_iff]

theorem mem_tensorVectors_iff_cliffEquiv (z : A ⊗[K] CliffordAlgebra Q) :
    z ∈ tensorVectors Q A ↔ cliffEquiv Q A z ∈ LinearMap.range (ι (Q.baseChange A)) := by
  constructor
  · rintro ⟨t, rfl⟩
    induction t with
    | tmul a w =>
      obtain ⟨_, m, rfl⟩ := w
      refine ⟨a ⊗ₜ m, ?_⟩
      rw [← cliffEquiv_lTensor_ι]
      rfl
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
  · rintro ⟨x, hx⟩
    have hz : z = (ι Q).lTensor A x := by
      apply (cliffEquiv Q A).injective
      rw [cliffEquiv_lTensor_ι, hx]
    refine ⟨(LinearMap.rangeRestrict (ι Q)).lTensor A x, ?_⟩
    rw [hz, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl

theorem conj_mem_tensorVectors_iff_cliffEquiv (x y : A ⊗[K] CliffordAlgebra Q) :
    (∀ v ∈ tensorVectors Q A, x * v * y ∈ tensorVectors Q A) ↔
      ∀ c ∈ LinearMap.range (ι (Q.baseChange A)),
        cliffEquiv Q A x * c * cliffEquiv Q A y ∈ LinearMap.range (ι (Q.baseChange A)) := by
  constructor
  · intro h c hc
    have hv : (cliffEquiv Q A).symm c ∈ tensorVectors Q A := by
      rw [mem_tensorVectors_iff_cliffEquiv, AlgEquiv.apply_symm_apply]; exact hc
    have := (mem_tensorVectors_iff_cliffEquiv _).mp (h _ hv)
    simpa using this
  · intro h v hv
    rw [mem_tensorVectors_iff_cliffEquiv, map_mul, map_mul]
    exact h _ ((mem_tensorVectors_iff_cliffEquiv v).mp hv)

variable (Q A) in
/-- Units of `A ⊗ C(Q)` are units of `C(Q_A)`. -/
abbrev unitsEquiv : (A ⊗[K] CliffordAlgebra Q)ˣ ≃* (CliffordAlgebra (Q.baseChange A))ˣ :=
  Units.mapEquiv (cliffEquiv Q A).toMulEquiv

theorem mem_pointsGroup_iff_GSpin (g : (A ⊗[K] CliffordAlgebra Q)ˣ) :
    g ∈ pointsGroup Q A ↔ unitsEquiv Q A g ∈ RealLocus.GSpin (Q.baseChange A) := by
  have hinv : (((unitsEquiv Q A g)⁻¹ : (CliffordAlgebra (Q.baseChange A))ˣ) :
      CliffordAlgebra (Q.baseChange A)) = ofBaseChange A Q ((g⁻¹ : (A ⊗[K] CliffordAlgebra Q)ˣ) :
        A ⊗[K] CliffordAlgebra Q) := by
    rw [← map_inv]; rfl
  change _ ∧ _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _ ∧ _
  rw [mem_tensorEven_iff_cliffEquiv, mem_tensorEven_iff_cliffEquiv,
    conj_mem_tensorVectors_iff_cliffEquiv, conj_mem_tensorVectors_iff_cliffEquiv]
  simp [RealLocus.PreservesVectors, RealLocus.cliffordAdjoint, hinv]

variable (Q A) in
/-- **`GSpin(Q)(A) ≃* GSpin(Q_A)`**: the `A`-points of the group scheme are the general spin group
of the base-changed form, through `A ⊗ C(Q) ≃ C(Q_A)`. -/
def pointsGroupEquiv : pointsGroup Q A ≃* RealLocus.GSpin (Q.baseChange A) where
  toFun g := ⟨unitsEquiv Q A g, (mem_pointsGroup_iff_GSpin _).mp g.2⟩
  invFun x := ⟨(unitsEquiv Q A).symm x, (mem_pointsGroup_iff_GSpin _).mpr (by rw [MulEquiv.apply_symm_apply]; exact x.2)⟩
  left_inv g := by ext; simp
  right_inv x := by ext; simp
  map_mul' g h := by ext; simp

theorem coe_pointsGroupEquiv (g : pointsGroup Q A) :
    ((pointsGroupEquiv Q A g : (CliffordAlgebra (Q.baseChange A))ˣ) :
      CliffordAlgebra (Q.baseChange A)) =
      cliffEquiv Q A ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) := rfl

end Transport

/-! ### The adjoint action `Ad : G → O(Q)` on points and its kernel -/

section Adjoint

variable {K : Type u} [Field K] [Invertible (2 : K)] {M : Type u} [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} {A : Type u} [CommRing A] [Algebra K A]

variable (K) in
/-- `2` is invertible in every `K`-algebra. -/
abbrev invertibleTwo (A : Type u) [CommRing A] [Algebra K A] : Invertible (2 : A) :=
  (Invertible.map (algebraMap K A) 2).copy 2 (map_ofNat _ _).symm

variable (Q A) in
/-- **The adjoint action `Ad : G(A) → O(Q_A)`**: conjugation on `ι(A ⊗ M) ⊆ C(Q_A)`, natural
in `A` (`ι_adPoints`). -/
def adPoints : pointsGroup Q A →* TauCeti.QuadraticMap.orthogonalGroup (Q.baseChange A) :=
  letI := invertibleTwo K A
  (RealLocus.gspinToOrthogonal (Q.baseChange A)).comp (pointsGroupEquiv Q A).toMonoidHom

theorem coe_inv_pointsGroupEquiv (g : pointsGroup Q A) :
    ((((pointsGroupEquiv Q A g : (CliffordAlgebra (Q.baseChange A))ˣ))⁻¹ :
      (CliffordAlgebra (Q.baseChange A))ˣ) : CliffordAlgebra (Q.baseChange A)) =
      cliffEquiv Q A (((g : (A ⊗[K] CliffordAlgebra Q)ˣ)⁻¹ : (A ⊗[K] CliffordAlgebra Q)ˣ) :
        A ⊗[K] CliffordAlgebra Q) := by
  rw [← Subgroup.coe_inv, ← map_inv]
  rfl

/-- `Ad(g)` is conjugation by `g` on the vectors of `C(Q_A) = A ⊗ C(Q)`. -/
theorem ι_adPoints (g : pointsGroup Q A) (x : A ⊗[K] M) :
    ι (Q.baseChange A) (((adPoints Q A g : TauCeti.QuadraticMap.orthogonalGroup _) :
      (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) x) =
      cliffEquiv Q A ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) *
        ι (Q.baseChange A) x *
        cliffEquiv Q A (((g : (A ⊗[K] CliffordAlgebra Q)ˣ)⁻¹ : (A ⊗[K] CliffordAlgebra Q)ˣ) :
          A ⊗[K] CliffordAlgebra Q) := by
  letI := invertibleTwo K A
  change ι _ (RealLocus.vectorAdjointLinear _ (pointsGroupEquiv Q A g) x) = _
  rw [RealLocus.ι_vectorAdjointLinear, RealLocus.cliffordAdjoint, ← coe_inv_pointsGroupEquiv]
  rfl

theorem algebraMap_mem_pointsGroup (c : Aˣ) :
    Units.map (algebraMap A (A ⊗[K] CliffordAlgebra Q) : A →* A ⊗[K] CliffordAlgebra Q) c ∈
      pointsGroup Q A := by
  have hE (a : A) : algebraMap A (A ⊗[K] CliffordAlgebra Q) a ∈ tensorEven Q A :=
    ⟨a ⊗ₜ ⟨1, (even Q).one_mem⟩, by
      rw [LinearMap.lTensor_tmul]; simp [Algebra.TensorProduct.algebraMap_apply]; rfl⟩
  have hconj (a b : A) (hab : a * b = 1) : ∀ v ∈ tensorVectors Q A,
      algebraMap A (A ⊗[K] CliffordAlgebra Q) a * v * algebraMap A _ b ∈ tensorVectors Q A := by
    intro v hv
    rw [Algebra.commutes, mul_assoc, ← map_mul, hab, map_one, mul_one]
    exact hv
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨hE _, ?_, ?_, ?_⟩
  · simpa [Units.coe_map_inv] using hE ((c⁻¹ : Aˣ) : A)
  · simpa [Units.coe_map_inv] using hconj c (c⁻¹ : Aˣ) (by simp)
  · simpa [Units.coe_map_inv] using hconj (c⁻¹ : Aˣ) c (by simp)

variable (Q A) in
/-- **The central `𝔾_m ⊆ G`** on `A`-points: `c ↦ c ⊗ 1`. -/
def scalarPoints : Aˣ →* pointsGroup Q A where
  toFun c := ⟨_, algebraMap_mem_pointsGroup c⟩
  map_one' := by ext; simp
  map_mul' c d := by ext; simp

theorem coe_scalarPoints (c : Aˣ) :
    (((scalarPoints Q A c : pointsGroup Q A) : (A ⊗[K] CliffordAlgebra Q)ˣ) :
      A ⊗[K] CliffordAlgebra Q) = algebraMap A _ (c : A) := rfl

/-- **The kernel of `Ad` on `A`-points is the central `𝔾_m`**, for every commutative
`K`-algebra `A`: an element of `G(A)` acting trivially on `A ⊗ M` commutes with `1 ⊗ ι(M)`, and
the even centraliser of `1 ⊗ ι(M)` in `A ⊗ C(Q)` is `A` (`RealLocus.GSpinNorm`). -/
theorem ker_adPoints [FiniteDimensional K M] (hQ : Q.Nondegenerate) :
    (adPoints Q A).ker = (scalarPoints Q A).range := by
  letI := invertibleTwo K A
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  set z : A ⊗[K] CliffordAlgebra Q :=
    ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q)
  set z' : A ⊗[K] CliffordAlgebra Q := (((g : (A ⊗[K] CliffordAlgebra Q)ˣ)⁻¹ :
    (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q)
  have hzz' : z * z' = 1 := Units.mul_inv _
  have hz'z : z' * z = 1 := Units.inv_mul _
  constructor
  · intro h
    -- `z` commutes with every `1 ⊗ ι m`
    have hc : ∀ m : M, Commute z ((1 : A) ⊗ₜ[K] ι Q m) := by
      intro m
      have h1 := ι_adPoints g ((1 : A) ⊗ₜ[K] m)
      rw [h] at h1
      have hι : ι (Q.baseChange A) ((1 : A) ⊗ₜ[K] m) = cliffEquiv Q A ((1 : A) ⊗ₜ[K] ι Q m) := by
        rw [← cliffEquiv_lTensor_ι, LinearMap.lTensor_tmul]
      change ι _ ((1 : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) _) = _ at h1
      rw [show ((1 : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) ((1 : A) ⊗ₜ[K] m)) = (1 : A) ⊗ₜ[K] m from rfl,
        hι, ← map_mul, ← map_mul] at h1
      have h2 := (cliffEquiv Q A).injective h1
      change _ = z * _ * z' at h2
      calc z * ((1 : A) ⊗ₜ[K] ι Q m) = z * ((1 : A) ⊗ₜ[K] ι Q m) * (z' * z) := by
            rw [hz'z, mul_one]
        _ = (z * ((1 : A) ⊗ₜ[K] ι Q m) * z') * z := by simp only [mul_assoc]
        _ = ((1 : A) ⊗ₜ[K] ι Q m) * z := by rw [← h2]
    have hc' : ∀ m : M, Commute z' ((1 : A) ⊗ₜ[K] ι Q m) := fun m =>
      (Commute.units_inv_left (hc m) :)
    have hz := RealLocus.GSpinNorm.eq_algebraMap_scalarPart hQ g.2.1 hc
    have hz' := RealLocus.GSpinNorm.eq_algebraMap_scalarPart hQ g.2.2.1 hc'
    set a := RealLocus.GSpinNorm.scalarPart Q A z
    set b := RealLocus.GSpinNorm.scalarPart Q A z'
    have hab : a * b = 1 := by
      have h0 : algebraMap A (A ⊗[K] CliffordAlgebra Q) a * algebraMap A _ b = 1 := by
        rw [← hz, ← hz']; exact Units.mul_inv _
      have := congrArg (RealLocus.GSpinNorm.scalarPart Q A) h0
      rwa [← map_mul, RealLocus.GSpinNorm.scalarPart_algebraMap, ← map_one
        (algebraMap A (A ⊗[K] CliffordAlgebra Q)), RealLocus.GSpinNorm.scalarPart_algebraMap] at this
    refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ?_⟩
    ext
    rw [coe_scalarPoints]
    exact hz.symm
  · rintro ⟨c, rfl⟩
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply CliffordAlgebra.ι_injective (Q.baseChange A)
    rw [ι_adPoints]
    change _ = ι _ x
    have hinv : (((scalarPoints Q A c : (A ⊗[K] CliffordAlgebra Q)ˣ))⁻¹ :
        (A ⊗[K] CliffordAlgebra Q)ˣ) = (scalarPoints Q A c⁻¹ : (A ⊗[K] CliffordAlgebra Q)ˣ) := by
      rw [map_inv]; rfl
    rw [hinv, coe_scalarPoints, coe_scalarPoints, AlgEquiv.commutes, AlgEquiv.commutes,
      ← Algebra.commutes, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

end Adjoint


/-! ### Generators: products of two anisotropic vectors -/

section Pairs

variable {R : Type u} [CommRing R] [Invertible (2 : R)] {V : Type u} [AddCommGroup V]
  [Module R V] {Q : QuadraticForm R V}

/-- `ι u ι w ∈ GSpin(Q)` when `Q u` and `Q w` are units, over any commutative ring with `2`
invertible. -/
theorem pairUnit_mem_GSpin {u w : V} (hu : IsUnit (Q u)) (hw : IsUnit (Q w)) :
    (isUnit_ι_of_isUnit (Q := Q) hu).unit * (isUnit_ι_of_isUnit (Q := Q) hw).unit ∈
      RealLocus.GSpin Q := by
  set g : (CliffordAlgebra Q)ˣ :=
    (isUnit_ι_of_isUnit (Q := Q) hu).unit * (isUnit_ι_of_isUnit (Q := Q) hw).unit
  have hg : (g : CliffordAlgebra Q) = ι Q u * ι Q w := rfl
  have hlip : g ∈ lipschitzGroup Q :=
    mem_lipschitzGroup_of_coe_eq_prod_map_ι [u, w] (by simp [hu, hw]) (by simp [hg])
  have hcl := lipschitzGroup_le_cliffordGroup Q hlip
  rw [cliffordGroup_def, Subgroup.mem_inf] at hcl
  rw [RealLocus.GSpinScheme.gSpin_eq_specialCliffordGroup, specialCliffordGroup_def,
    Subgroup.mem_inf, mem_evenUnits_iff]
  refine ⟨hcl.1, ?_⟩
  rw [hg, ← Subalgebra.mem_toSubmodule, even_toSubmodule]
  exact ι_mul_ι_mem_evenOdd_zero Q u w

theorem exists_mem_GSpin_coe_eq_ι_mul_ι {u w : V} (hu : IsUnit (Q u)) (hw : IsUnit (Q w)) :
    ∃ g ∈ RealLocus.GSpin Q, ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q u * ι Q w :=
  ⟨_, pairUnit_mem_GSpin hu hw, rfl⟩

end Pairs

/-! ### `P1`: complete reducibility of `C(Q)` and reductivity -/

section Reductive

open TauCeti

variable {K : Type} [Field K] [CharZero K] {M : Type} [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {Q : QuadraticForm K M}

local instance invertibleTwoField : Invertible (2 : K) := invertibleOfNonzero two_ne_zero

/-- Anisotropic vectors span a nondegenerate quadratic space (char `≠ 2`). Proof as in Tau Ceti's
private `CliffordAlgebra.mem_span_anisotropic` (`ReflectionLift.lean`). -/
theorem mem_span_anisotropic (hQ : Q.Nondegenerate) (x : M) :
    x ∈ Submodule.span K {v | Q v ≠ 0} := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · exact Submodule.zero_mem _
  by_cases hxQ : Q x = 0
  · have hxrad : x ∉ Q.radical := by
      rw [hQ.radical_eq_bot, Submodule.mem_bot]
      exact hx
    have hxker : x ∉ Q.polarBilin.ker := by
      rw [← Q.radical_eq_ker_polarBilin]
      exact hxrad
    obtain ⟨y, hxy⟩ : ∃ y, QuadraticMap.polar Q x y ≠ 0 := by
      rw [LinearMap.mem_ker, LinearMap.ext_iff] at hxker
      push Not at hxker
      simpa only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] using hxker
    let y' := if _hy : Q y = 0 then x + y else y
    have hy'Q : Q y' ≠ 0 := by
      dsimp only [y']
      split_ifs with hyQ
      · simpa only [QuadraticMap.polar, hxQ, hyQ, sub_zero, sub_self] using hxy
      · exact hyQ
    have hxy' : QuadraticMap.polar Q x y' ≠ 0 := by
      dsimp only [y']
      split_ifs with hyQ
      · simpa only [QuadraticMap.polar_add_right, QuadraticMap.polar_self, hxQ, smul_zero,
          zero_add] using hxy
      · exact hxy
    let a := QuadraticMap.polar Q x y' / Q y'
    let z := x + a • y'
    have hzQ_eq : Q z = 2 * (QuadraticMap.polar Q x y') ^ 2 / Q y' := by
      dsimp only [z, a]
      rw [QuadraticMap.map_add Q, Q.map_smul, QuadraticMap.polar_smul_right, hxQ, zero_add]
      simp only [smul_eq_mul]
      field_simp [hy'Q]
      ring
    have hzQ : Q z ≠ 0 := by
      rw [hzQ_eq]
      exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hxy')) hy'Q
    have hy'mem : y' ∈ Submodule.span K {v | Q v ≠ 0} := Submodule.subset_span hy'Q
    have hzmem : z ∈ Submodule.span K {v | Q v ≠ 0} := Submodule.subset_span hzQ
    have hsub := Submodule.sub_mem _ hzmem (Submodule.smul_mem _ a hy'mem)
    simpa only [z, add_sub_cancel_right] using hsub
  · exact Submodule.subset_span hxQ

/-- The left-multiplication comodule of `LevelN.lean`, as a local instance. -/
local instance leftComoduleInst : Comodule K (hopf Q) (CliffordAlgebra Q) :=
  LevelN.leftComoduleStr Q

/-- A rational point acts on `C(Q)` by left multiplication by the corresponding element of
`GSpin(Q)(K)`. -/
theorem basePointsRepresentation_left (x : WithConv (hopf Q →ₐ[K] K)) (c : CliffordAlgebra Q) :
    Comodule.basePointsRepresentation (H := hopf Q) (CliffordAlgebra Q) x c =
      (((rationalPointsMulEquiv Q x : RealLocus.GSpin Q) : (CliffordAlgebra Q)ˣ) :
        CliffordAlgebra Q) * c := by
  rw [Comodule.basePointsRepresentation_apply]
  erw [LevelN.endOfPoint_left (CommAlgCat.of K K) x ((1 : K) ⊗ₜ c)]
  change Algebra.TensorProduct.lid K (CliffordAlgebra Q) (_ * _) = _
  rw [map_mul]
  simp [rationalPointsMulEquiv, pointsGroupSelfMulEquiv]

/-- Subcomodules of `C(Q)` are stable under left multiplication by `GSpin(Q)(K)`. -/
theorem mul_mem_of_mem_GSpin (W : Subcomodule K (hopf Q) (CliffordAlgebra Q))
    {g : (CliffordAlgebra Q)ˣ} (hg : g ∈ RealLocus.GSpin Q) {c : CliffordAlgebra Q}
    (hc : c ∈ W) : (g : CliffordAlgebra Q) * c ∈ W := by
  have h := Comodule.basePointsRepresentation_mem W ((rationalPointsMulEquiv Q).symm ⟨g, hg⟩) hc
  rwa [basePointsRepresentation_left, MulEquiv.apply_symm_apply] at h

/-- Subcomodules of `C(Q)` are stable under left multiplication by `ι u ι w`. -/
theorem ι_mul_ι_mul_mem (hQ : Q.Nondegenerate) (W : Subcomodule K (hopf Q) (CliffordAlgebra Q))
    (u w : M) {c : CliffordAlgebra Q} (hc : c ∈ W) : ι Q u * ι Q w * c ∈ W := by
  have hu : u ∈ Submodule.span K {v | Q v ≠ 0} := mem_span_anisotropic hQ u
  have hw : w ∈ Submodule.span K {v | Q v ≠ 0} := mem_span_anisotropic hQ w
  induction hu, hw using Submodule.span_induction₂ with
  | mem_mem v w hv hw =>
    obtain ⟨g, hg, hgc⟩ := exists_mem_GSpin_coe_eq_ι_mul_ι (Ne.isUnit hv) (Ne.isUnit hw)
    rw [← hgc]
    exact mul_mem_of_mem_GSpin W hg hc
  | zero_left => simp only [map_zero, zero_mul]; exact W.toSubmodule.zero_mem
  | zero_right => simp only [map_zero, mul_zero, zero_mul]; exact W.toSubmodule.zero_mem
  | add_left x y z _ _ _ hx hy =>
    simp only [map_add, add_mul]; exact W.toSubmodule.add_mem hx hy
  | add_right x y z _ _ _ hx hy =>
    simp only [map_add, mul_add, add_mul]; exact W.toSubmodule.add_mem hx hy
  | smul_left r x y _ _ h =>
    simp only [map_smul, smul_mul_assoc]; exact W.toSubmodule.smul_mem r h
  | smul_right r x y _ _ h =>
    simp only [map_smul, mul_smul_comm, smul_mul_assoc]; exact W.toSubmodule.smul_mem r h

/-- Subcomodules of `C(Q)` are left `C⁺(Q)`-submodules. -/
theorem mul_mem_of_mem_even (hQ : Q.Nondegenerate) (W : Subcomodule K (hopf Q) (CliffordAlgebra Q))
    {x : CliffordAlgebra Q} (hx : x ∈ even Q) {c : CliffordAlgebra Q} (hc : c ∈ W) :
    x * c ∈ W := by
  have hx' : x ∈ evenOdd Q 0 := by rw [← even_toSubmodule Q]; exact hx
  clear hx
  induction x, hx' using even_induction generalizing c with
  | algebraMap r =>
    rw [← Algebra.smul_def]; exact W.toSubmodule.smul_mem r hc
  | add x y _ _ ihx ihy => rw [add_mul]; exact W.toSubmodule.add_mem (ihx hc) (ihy hc)
  | ι_mul_ι_mul v w x _ ih =>
    rw [mul_assoc]; exact ι_mul_ι_mul_mem hQ W v w (ih hc)

/-- **`C⁺(Q)` is a semisimple ring** for nondegenerate `Q` in characteristic zero: the trace form
of `C⁺` acting on `C` is `2^n` times the scalar-trace pairing, which is nondegenerate on `C⁺`
(Tau Ceti `CliffordAlgebra.forall_even_scalarTrace_mul_eq_zero_iff`). -/
theorem isSemisimpleRing_even (hQ : Q.Nondegenerate) : IsSemisimpleRing (even Q) := by
  refine isSemisimpleRing_of_forall_trace_lsmul_mul_eq_zero_imp_eq_zero (K := K)
    (CliffordAlgebra Q) fun x hx => ?_
  have hl (a : even Q) : Algebra.lsmul K K (CliffordAlgebra Q) a =
      LinearMap.mulLeft K (a : CliffordAlgebra Q) := LinearMap.ext fun c => rfl
  rw [← forall_even_scalarTrace_mul_eq_zero_iff hQ]
  intro y
  have h := hx y
  rw [hl, Subalgebra.coe_mul, LinearMap.mulLeft_mul, ← Module.End.mul_eq_comp,
    LinearMap.trace_mul_comm, Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul,
    trace_mulLeft_eq_two_pow_mul_scalarTrace] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ two_ne_zero)

/-- The universal point of `GSpin(Q)`, an element of `𝒪(G) ⊗ C(Q)`. -/
abbrev univPoint (Q : QuadraticForm K M) : hopf Q ⊗[K] CliffordAlgebra Q :=
  (((pointsMulEquiv Q (CommAlgCat.of K (hopf Q)) (WithConv.toConv (AlgHom.id K _)) :
    pointsGroup Q _) : (hopf Q ⊗[K] CliffordAlgebra Q)ˣ) : hopf Q ⊗[K] CliffordAlgebra Q)

theorem coact_eq (m : CliffordAlgebra Q) :
    Comodule.coact (R := K) (C := hopf Q) m =
      TensorProduct.comm K (hopf Q) (CliffordAlgebra Q) (univPoint Q * (1 ⊗ₜ m)) := by
  set x : WithConv (hopf Q →ₐ[K] CommAlgCat.of K (hopf Q)) := WithConv.toConv (AlgHom.id K _)
  have h := LevelN.endOfPoint_left (CommAlgCat.of K (hopf Q)) x (1 ⊗ₜ m)
  rw [Comodule.endOfPoint_tmul, one_smul] at h
  rw [univPoint, ← h]
  simp [x]

/-- A left `C⁺(Q)`-submodule of `C(Q)` is a subcomodule. -/
def subcomoduleOfEven (P : Submodule (even Q) (CliffordAlgebra Q)) :
    Subcomodule K (hopf Q) (CliffordAlgebra Q) where
  carrier := P.restrictScalars K
  coact_mem' := by
    intro m hm
    obtain ⟨t, ht⟩ := (pointsMulEquiv Q (CommAlgCat.of K (hopf Q))
      (WithConv.toConv (AlgHom.id K _))).2.1
    let f : Subalgebra.toSubmodule (even Q) →ₗ[K] P.restrictScalars K :=
      { toFun := fun e => ⟨(e : CliffordAlgebra Q) * m, P.smul_mem ⟨e, e.2⟩ hm⟩
        map_add' := fun e₁ e₂ => Subtype.ext (by
          simp only [Submodule.coe_add]; exact add_mul _ _ _)
        map_smul' := fun r e => Subtype.ext (by
          simp only [Submodule.coe_smul, RingHom.id_apply]; exact smul_mul_assoc _ _ _) }
    have hG : univPoint Q * (1 ⊗ₜ m) = (P.restrictScalars K).subtype.lTensor (hopf Q)
        (f.lTensor (hopf Q) t) := by
      rw [univPoint, ← ht]
      clear ht
      induction t with
      | tmul h e =>
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rfl
      | add t₁ t₂ h₁ h₂ => rw [map_add, add_mul, h₁, h₂, map_add, map_add]
    refine ⟨TensorProduct.comm K _ _ (f.lTensor (hopf Q) t), ?_⟩
    rw [coact_eq, hG]
    generalize f.lTensor (hopf Q) t = s
    induction s with
    | tmul h p => simp
    | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- **The left-multiplication comodule `C(Q)` is completely reducible**, for nondegenerate `Q`
over a field of characteristic zero: subcomodules are left `C⁺(Q)`-submodules
(`mul_mem_of_mem_even`), `C⁺(Q)` is semisimple (`isSemisimpleRing_even`), and every left
`C⁺(Q)`-submodule is a subcomodule (`subcomoduleOfEven`). -/
theorem isCompletelyReducible_left (hQ : Q.Nondegenerate) :
    Comodule.IsCompletelyReducible K (hopf Q) (CliffordAlgebra Q) := by
  intro W
  haveI := isSemisimpleRing_even hQ
  let W' : Submodule (even Q) (CliffordAlgebra Q) :=
    { carrier := (W : Set (CliffordAlgebra Q))
      add_mem' := fun ha hb => W.toSubmodule.add_mem ha hb
      zero_mem' := W.toSubmodule.zero_mem
      smul_mem' := fun x c hc => mul_mem_of_mem_even hQ W x.2 hc }
  obtain ⟨P', hP'⟩ := exists_isCompl W'
  refine ⟨subcomoduleOfEven P', ?_⟩
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    exact Submodule.disjoint_def.mp hP'.disjoint x hx hy
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    have hz : z ∈ W' ⊔ P' := by rw [hP'.sup_eq_top]; trivial
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    exact Submodule.mem_sup.mpr ⟨x, hx, y, hy, rfl⟩

variable (Q) in
/-- `𝒪(GSpin(Q))` as a finite-type commutative Hopf algebra. -/
abbrev hopfFT : FiniteTypeCommHopfAlgCat.{0, 0} K := ⟨hopf Q, inferInstanceAs (Algebra.FiniteType K (hopf Q))⟩

/-- **Reductivity of `GSpin(Q)` from geometric connectedness** (`P1`, modulo connectedness):
over a field of characteristic zero, for nondegenerate `Q`, the faithful completely reducible
representation `C(Q)` makes the geometrically connected group `GSpin(Q)` reductive (Tau Ceti
`reductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible`). -/
theorem reductive_of_geometricallyConnected (hQ : Q.Nondegenerate)
    (hconn : geometricallyConnectedCommHopfAlgProperty K (hopf Q)) :
    reductiveCommHopfAlgProperty K (hopfFT Q) :=
  letI : Comodule K (hopfFT Q).obj (CliffordAlgebra Q) := LevelN.leftComoduleStr Q
  reductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible (hopfFT Q) hconn
    (M := CliffordAlgebra Q) (by exact LevelN.isFaithful_leftComodule (Q := Q))
    (by exact isCompletelyReducible_left hQ)

end Reductive

/-! ### Geometric connectedness of `GSpin(Q)` -/

section Connected

open TauCeti Polynomial

variable {K : Type} [Field K] [CharZero K] {M : Type} [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {Q : QuadraticForm K M}

local instance invertibleTwoField' : Invertible (2 : K) := invertibleOfNonzero two_ne_zero

section Naturality

variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

theorem polar_baseChange_rTensor (φ : A →ₐ[K] B) (x y : A ⊗[K] M) :
    QuadraticMap.polar (Q.baseChange B) (φ.toLinearMap.rTensor M x)
        (φ.toLinearMap.rTensor M y) =
      φ (QuadraticMap.polar (Q.baseChange A) x y) := by
  induction x with
  | tmul a m =>
    induction y with
    | tmul b n => simp [QuadraticForm.polar_baseChange_tmul]
    | add y₁ y₂ h₁ h₂ => simp only [map_add, QuadraticMap.polar_add_right, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, QuadraticMap.polar_add_left, h₁, h₂]

/-- Base change of `Q` is natural in the coefficient algebra. -/
theorem baseChange_rTensor (φ : A →ₐ[K] B) (x : A ⊗[K] M) :
    Q.baseChange B (φ.toLinearMap.rTensor M x) = φ (Q.baseChange A x) := by
  induction x with
  | tmul a m => simp [QuadraticForm.baseChange_tmul]
  | add x y hx hy =>
    rw [map_add, QuadraticMap.map_add (Q.baseChange B), QuadraticMap.map_add (Q.baseChange A),
      polar_baseChange_rTensor, hx, hy, map_add, map_add]

theorem rTensor_smul (φ : A →ₐ[K] B) (a : A) (z : A ⊗[K] M) :
    φ.toLinearMap.rTensor M (a • z) = φ a • φ.toLinearMap.rTensor M z := by
  induction z with
  | tmul b m => simp [TensorProduct.smul_tmul']
  | add z₁ z₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]

theorem rTensor_rTensor {E : Type} [CommRing E] [Algebra K E] (φ : A →ₐ[K] B) (ψ : B →ₐ[K] E)
    (z : A ⊗[K] M) :
    ψ.toLinearMap.rTensor M (φ.toLinearMap.rTensor M z) =
      (ψ.comp φ).toLinearMap.rTensor M z := by
  rw [← LinearMap.rTensor_comp_apply]; rfl

theorem rTensor_eq_self_of_comp_eq_id (φ : A →ₐ[K] A) (hφ : φ = AlgHom.id K A) (z : A ⊗[K] M) :
    φ.toLinearMap.rTensor M z = z := by
  subst hφ; simp

theorem pointsMap_scalarPoints (φ : A →ₐ[K] B) (c : Aˣ) :
    pointsMap Q φ (scalarPoints Q A c) = scalarPoints Q B (Units.map φ c) := by
  apply Subtype.ext; apply Units.ext
  rw [coe_pointsMap, coe_scalarPoints, coe_scalarPoints, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.algebraMap_apply]
  simp

variable (Q A) in
/-- The point `ι x ι y ∈ G(A)` for `x, y ∈ A ⊗ M` with `Q_A(x)`, `Q_A(y)` units. -/
def pairPoint (x y : A ⊗[K] M) (hx : IsUnit (Q.baseChange A x)) (hy : IsUnit (Q.baseChange A y)) :
    pointsGroup Q A :=
  letI := invertibleTwo K A
  (pointsGroupEquiv Q A).symm ⟨_, pairUnit_mem_GSpin hx hy⟩

theorem coe_pairPoint (x y : A ⊗[K] M) (hx : IsUnit (Q.baseChange A x))
    (hy : IsUnit (Q.baseChange A y)) :
    (((pairPoint Q A x y hx hy : pointsGroup Q A) : (A ⊗[K] CliffordAlgebra Q)ˣ) :
      A ⊗[K] CliffordAlgebra Q) = (ι Q).lTensor A x * (ι Q).lTensor A y := by
  apply (cliffEquiv Q A).injective
  rw [map_mul, cliffEquiv_lTensor_ι, cliffEquiv_lTensor_ι, ← coe_pointsGroupEquiv, pairPoint,
    MulEquiv.apply_symm_apply]
  rfl

theorem pairPoint_ext {x y x' y' : A ⊗[K] M} (hx : IsUnit (Q.baseChange A x))
    (hy : IsUnit (Q.baseChange A y)) (hx' : IsUnit (Q.baseChange A x'))
    (hy' : IsUnit (Q.baseChange A y')) (h₁ : x = x') (h₂ : y = y') :
    pairPoint Q A x y hx hy = pairPoint Q A x' y' hx' hy' := by
  subst h₁ h₂; rfl

theorem pointsMap_pairPoint (φ : A →ₐ[K] B) (x y : A ⊗[K] M) (hx : IsUnit (Q.baseChange A x))
    (hy : IsUnit (Q.baseChange A y)) :
    pointsMap Q φ (pairPoint Q A x y hx hy) =
      pairPoint Q B (φ.toLinearMap.rTensor M x) (φ.toLinearMap.rTensor M y)
        (by rw [baseChange_rTensor]; exact hx.map φ)
        (by rw [baseChange_rTensor]; exact hy.map φ) := by
  apply Subtype.ext; apply Units.ext
  rw [coe_pointsMap, coe_pairPoint, coe_pairPoint, map_mul, tmap_lTensor, tmap_lTensor]

theorem pairPoint_self (x : A ⊗[K] M) (hx : IsUnit (Q.baseChange A x)) :
    pairPoint Q A x x hx hx = scalarPoints Q A hx.unit := by
  apply Subtype.ext; apply Units.ext
  apply (cliffEquiv Q A).injective
  rw [coe_pairPoint, coe_scalarPoints, map_mul, cliffEquiv_lTensor_ι, ι_sq_scalar,
    AlgEquiv.commutes]
  rfl

end Naturality

variable {L : Type} [Field L] [Algebra K L]

variable (Q L) in
/-- `L`-points of `L ⊗ 𝒪(G)` with values in an `L`-algebra `D` are `G(D)`. -/
abbrev bcPoints (D : Type) [CommRing D] [Algebra L D] [Algebra K D] [IsScalarTower K L D] :
    WithConv (L ⊗[K] hopf Q →ₐ[L] D) ≃* pointsGroup Q D :=
  (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := hopf Q) (R := D)).symm.trans
    (pointsMulEquiv Q (CommAlgCat.of K D))

theorem bcPoints_mapValue {D₁ D₂ : Type} [CommRing D₁] [Algebra L D₁] [Algebra K D₁]
    [IsScalarTower K L D₁] [CommRing D₂] [Algebra L D₂] [Algebra K D₂] [IsScalarTower K L D₂]
    (φ : D₁ →ₐ[L] D₂) (f : WithConv (L ⊗[K] hopf Q →ₐ[L] D₁)) :
    bcPoints Q L D₂ (AlgHom.mapValue φ f) = pointsMap Q (φ.restrictScalars K) (bcPoints Q L D₁ f) := by
  simp only [bcPoints, MulEquiv.trans_apply, AlgHom.baseChangePointsMulEquiv_symm_mapValue]
  exact (map_pointsMulEquiv (CommAlgCat.ofHom (φ.restrictScalars K)) _).symm

variable (Q) in
/-- The points of `G(L)` whose right translation fixes the idempotent `e`. -/
def stab (e : L ⊗[K] hopf Q) : Subgroup (pointsGroup Q L) :=
  (MulAction.stabilizer (L ⊗[K] hopf Q ≃ₐ[L] L ⊗[K] hopf Q) e).comap
    (HopfAlgebra.rightTranslationAlgAut.comp (bcPoints Q L L).symm.toMonoidHom)

theorem mem_stab {e : L ⊗[K] hopf Q} {g : pointsGroup Q L} :
    g ∈ stab Q e ↔ HopfAlgebra.rightTranslationAlgHom ((bcPoints Q L L).symm g) e = e := by
  simp [stab, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]

/-- A point joined to `1` by a path over a domain lies in `stab Q e`. -/
theorem mem_stab_of_path [IsAlgClosed L] {e : L ⊗[K] hopf Q} (he : IsIdempotentElem e)
    {D : Type} [CommRing D] [IsDomain D] [Algebra L D] [Algebra K D] [IsScalarTower K L D]
    (x : pointsGroup Q D) (phi psi : D →ₐ[L] L) (g : pointsGroup Q L)
    (hphi : pointsMap Q (phi.restrictScalars K) x = g)
    (hpsi : pointsMap Q (psi.restrictScalars K) x = 1) : g ∈ stab Q e := by
  rw [mem_stab]
  apply HopfAlgebra.rightTranslationAlgHom_eq_self_of_path e he ((bcPoints Q L L).symm g)
    ((bcPoints Q L D).symm x) phi psi
  · apply (bcPoints Q L L).injective
    rw [bcPoints_mapValue, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hphi]
  · apply (bcPoints Q L L).injective
    rw [bcPoints_mapValue, MulEquiv.apply_symm_apply, map_one, hpsi]

/-- Evaluation of `L[X][1/f]` at a point `a` with `f(a) ≠ 0`. -/
def evalAway (f : L[X]) (a : L) (ha : f.eval a ≠ 0) : Localization.Away f →ₐ[L] L :=
  IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := Polynomial.aeval a) (by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow, Polynomial.coe_aeval_eq_eval]
    exact (Ne.isUnit ha).pow n)

theorem evalAway_algebraMap (f : L[X]) (a : L) (ha : f.eval a ≠ 0) (p : L[X]) :
    evalAway f a ha (algebraMap L[X] (Localization.Away f) p) = p.eval a := by
  simp only [evalAway, IsLocalization.liftAlgHom_apply]
  rw [IsLocalization.lift_eq]
  simp

/-- A path over `L[X][1/f]` between two points where `f` does not vanish. -/
theorem mem_stab_of_polyPath [IsAlgClosed L] {e : L ⊗[K] hopf Q} (he : IsIdempotentElem e)
    (f : L[X]) (a b : L) (ha : f.eval a ≠ 0) (hb : f.eval b ≠ 0)
    (x : pointsGroup Q (Localization.Away f)) (g : pointsGroup Q L)
    (hphi : pointsMap Q ((evalAway f a ha).restrictScalars K) x = g)
    (hpsi : pointsMap Q ((evalAway f b hb).restrictScalars K) x = 1) : g ∈ stab Q e := by
  have hf : f ≠ 0 := fun h => ha (by simp [h])
  haveI : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  exact mem_stab_of_path he x _ _ g hphi hpsi

/-- **Scalars lie in `stab Q e`**: `t ↦ t` on `L[X][1/X]` joins `c` to `1`. -/
theorem scalarPoints_mem_stab [IsAlgClosed L] {e : L ⊗[K] hopf Q} (he : IsIdempotentElem e)
    (c : Lˣ) : scalarPoints Q L c ∈ stab Q e := by
  set D := Localization.Away (X : L[X])
  have hX : IsUnit (algebraMap L[X] D X) := IsLocalization.Away.algebraMap_isUnit X
  have hc : (X : L[X]).eval (c : L) ≠ 0 := by simp
  have h1 : (X : L[X]).eval (1 : L) ≠ 0 := by simp
  refine mem_stab_of_polyPath he X c 1 hc h1 (scalarPoints Q D hX.unit) _ ?_ ?_
  · rw [pointsMap_scalarPoints]
    congr 1
    ext
    simp
    erw [evalAway_algebraMap]
    simp
  · rw [pointsMap_scalarPoints]
    have : Units.map ((evalAway X 1 h1).restrictScalars K : D →* L) hX.unit = 1 := by
      ext; simp
      erw [evalAway_algebraMap]
      simp
    rw [this, map_one]

/-- **`ι u ι w` lies in `stab Q e`**, for anisotropic `u, w ∈ L ⊗ M`: over `L[X][1/f]`,
`f = Q((1 - X) u + X w)`, the point `ι u ι((1 - X) u + X w) · Q(u)⁻¹` joins `ι u ι w · Q(u)⁻¹`
(at `X = 1`) to `1` (at `X = 0`). -/
theorem pairPoint_mem_stab [IsAlgClosed L] {e : L ⊗[K] hopf Q} (he : IsIdempotentElem e)
    (u w : L ⊗[K] M) (hu : IsUnit (Q.baseChange L u)) (hw : IsUnit (Q.baseChange L w)) :
    pairPoint Q L u w hu hw ∈ stab Q e := by
  let iL : L →ₐ[K] L[X] := IsScalarTower.toAlgHom K L L[X]
  let v0 : L[X] ⊗[K] M := (1 - X : L[X]) • iL.toLinearMap.rTensor M u +
    (X : L[X]) • iL.toLinearMap.rTensor M w
  let f : L[X] := Q.baseChange L[X] v0
  let ev (a : L) : L[X] →ₐ[K] L := (Polynomial.aeval a).restrictScalars K
  have hev_iL (a : L) : (ev a).comp iL = AlgHom.id K L := by
    ext c; simp [ev, iL]
  have hev_v0 (a : L) : (ev a).toLinearMap.rTensor M v0 =
      (1 - a) • u + a • w := by
    simp only [v0, map_add, rTensor_smul, rTensor_rTensor, hev_iL]
    simp [ev]
  have hf_eval (a : L) : f.eval a = Q.baseChange L ((1 - a) • u + a • w) := by
    rw [← hev_v0, baseChange_rTensor]
    simp [ev, f]
  have hf1 : f.eval 1 ≠ 0 := by rw [hf_eval]; simpa using hw.ne_zero
  have hf0 : f.eval 0 ≠ 0 := by rw [hf_eval]; simpa using hu.ne_zero
  set D := Localization.Away f
  let ι0 : L[X] →ₐ[K] D := IsScalarTower.toAlgHom K L[X] D
  let uD : D ⊗[K] M := (ι0.comp iL).toLinearMap.rTensor M u
  let vD : D ⊗[K] M := ι0.toLinearMap.rTensor M v0
  have huD : IsUnit (Q.baseChange D uD) := by
    rw [baseChange_rTensor]; exact hu.map _
  have hvD : IsUnit (Q.baseChange D vD) := by
    rw [baseChange_rTensor]; exact IsLocalization.Away.algebraMap_isUnit f
  let s : Dˣ := Units.map (algebraMap L D : L →* D) hu.unit
  let x : pointsGroup Q D := pairPoint Q D uD vD huD hvD * (scalarPoints Q D s)⁻¹
  have hφι (a : L) (ha : f.eval a ≠ 0) :
      ((evalAway f a ha).restrictScalars K).comp ι0 = ev a := by
    apply AlgHom.ext; intro p; simp [ι0, ev]
    erw [evalAway_algebraMap]
  have hφs (a : L) (ha : f.eval a ≠ 0) :
      Units.map ((evalAway f a ha).restrictScalars K : D →* L) s = hu.unit := by
    ext; simp [s]
  have hmap (a : L) (ha : f.eval a ≠ 0) :
      pointsMap Q ((evalAway f a ha).restrictScalars K) x =
        pairPoint Q L u ((1 - a) • u + a • w) hu (by rw [← hf_eval]; exact Ne.isUnit ha) *
          (scalarPoints Q L hu.unit)⁻¹ := by
    rw [map_mul, map_inv, pointsMap_scalarPoints, hφs, pointsMap_pairPoint]
    congr 1
    apply pairPoint_ext
    · simp only [uD, rTensor_rTensor, ← AlgHom.comp_assoc, hφι, hev_iL]
      simp
    · simp only [vD, rTensor_rTensor, hφι, hev_v0]
  have hmem := mem_stab_of_polyPath he f 1 0 hf1 hf0 x _ (hmap 1 hf1) (by
    rw [hmap 0 hf0]
    have : pairPoint Q L u ((1 - 0 : L) • u + (0 : L) • w) hu
        (by rw [← hf_eval]; exact Ne.isUnit hf0) = pairPoint Q L u u hu hu :=
      pairPoint_ext _ _ _ _ rfl (by simp)
    rw [this, pairPoint_self, mul_inv_cancel])
  have h2 : pairPoint Q L u ((1 - 1 : L) • u + (1 : L) • w) hu
      (by rw [← hf_eval]; exact Ne.isUnit hf1) = pairPoint Q L u w hu hw :=
    pairPoint_ext _ _ _ _ rfl (by simp)
  rw [h2] at hmem
  have := (stab Q e).mul_mem hmem (scalarPoints_mem_stab he hu.unit)
  rwa [inv_mul_cancel_right] at this

/-- A product of `n` vectors has parity `n`. -/
theorem prod_map_ι_mem_evenOdd {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (Q' : QuadraticForm R V) (l : List V) :
    (l.map (ι Q')).prod ∈ evenOdd Q' (l.length : ZMod 2) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.cast_zero]
    rw [← even_toSubmodule]; exact (even Q').one_mem
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ]
    have := evenOdd_mul_le Q' 1 (l.length : ZMod 2) (Submodule.mul_mem_mul (ι_mem_evenOdd_one Q' v) ih)
    rwa [add_comm] at this

/-- **Every point of `G(L)` lies in `stab Q e`** (`L` algebraically closed): it is a product of
pairs `ι u ι w` of anisotropic vectors (Lipschitz). -/
theorem stab_eq_top [IsAlgClosed L] (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0)
    {e : L ⊗[K] hopf Q} (he : IsIdempotentElem e) (g : pointsGroup Q L) : g ∈ stab Q e := by
  letI := invertibleTwo K L
  set QL := Q.baseChange L
  let S : Subgroup (CliffordAlgebra QL)ˣ :=
    (stab Q e).map ((RealLocus.GSpin QL).subtype.comp (pointsGroupEquiv Q L).toMonoidHom)
  have hpair (u w : L ⊗[K] M) (hu : IsUnit (QL u)) (hw : IsUnit (QL w)) :
      (isUnit_ι_of_isUnit (Q := QL) hu).unit * (isUnit_ι_of_isUnit (Q := QL) hw).unit ∈ S :=
    ⟨pairPoint Q L u w hu hw, pairPoint_mem_stab he u w hu hw, by
      simp [pairPoint]⟩
  have key : ∀ n : ℕ, ∀ l : List (L ⊗[K] M), l.length = 2 * n → (∀ v ∈ l, IsUnit (QL v)) →
      ∀ y : (CliffordAlgebra QL)ˣ, (y : CliffordAlgebra QL) = (l.map (ι QL)).prod → y ∈ S := by
    intro n
    induction n with
    | zero =>
      intro l hl _ y hy
      have hl0 : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst hl0
      have : y = 1 := Units.ext (by simpa using hy)
      rw [this]; exact S.one_mem
    | succ n ih =>
      intro l hl hunit y hy
      match l, hl with
      | u :: w :: rest, hl =>
        have hu := hunit u (by simp)
        have hw := hunit w (by simp)
        set p := (isUnit_ι_of_isUnit (Q := QL) hu).unit * (isUnit_ι_of_isUnit (Q := QL) hw).unit
        have hp : (p : CliffordAlgebra QL) = ι QL u * ι QL w := rfl
        have hrest : ((p⁻¹ * y : (CliffordAlgebra QL)ˣ) : CliffordAlgebra QL) =
            (rest.map (ι QL)).prod := by
          rw [Units.val_mul, hy, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
            ← mul_assoc (ι QL u), ← hp, ← mul_assoc, Units.inv_mul, one_mul]
        have := S.mul_mem (hpair u w hu hw)
          (ih rest (by simp at hl; omega) (fun v hv => hunit v (by simp [hv])) _ hrest)
        rwa [mul_inv_cancel_left] at this
  -- `g` is a product of an even number of anisotropic vectors
  obtain ⟨v₀, hv₀⟩ := hv
  have hQL : QL.Nondegenerate := QuadraticForm.Nondegenerate.baseChange hQ
  have hvL : ∃ v, IsUnit (QL v) := ⟨1 ⊗ₜ v₀, by
    rw [QuadraticForm.baseChange_tmul]; simpa using hv₀⟩
  set g' := pointsGroupEquiv Q L g
  have hg' : (g' : (CliffordAlgebra QL)ˣ) ∈ gSpinGroup QL := by
    rw [← RealLocus.GSpinScheme.gSpin_eq_gSpinGroup hQL hvL]; exact g'.2
  obtain ⟨l, hl, hprod⟩ := mem_lipschitzGroup_iff_exists_list.mp (gSpinGroup_le_lipschitzGroup QL hg')
  have heven : Even l.length := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h1 := prod_map_ι_mem_evenOdd QL l
    obtain ⟨k, hk⟩ := hodd
    have h2 : ((l.length : ℕ) : ZMod 2) = 1 := by
      rw [hk]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
    rw [h2] at h1
    rw [← hprod] at h1
    have h0 : ((g' : (CliffordAlgebra QL)ˣ) : CliffordAlgebra QL) ∈ even QL := g'.2.1
    have hz := TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := L)
      ((involute_eq_of_mem_even h0).symm.trans (involute_eq_of_mem_odd h1))
    exact (Units.ne_zero _) hz
  obtain ⟨n, hn⟩ := heven
  have hS := key n l (by omega) hl _ hprod
  obtain ⟨h, hh, hhg⟩ := hS
  have : h = g := (pointsGroupEquiv Q L).injective (Subtype.ext hhg)
  rwa [← this]

/-- **`GSpin(Q)` is geometrically connected** (nondegenerate `Q` with an anisotropic vector, char
`0`): over an algebraically closed `L`, every point is joined to `1` by paths over domains, so
right translations fix every idempotent of `L ⊗ 𝒪(G)` (Tau Ceti
`HopfAlgebra.connectedSpace_primeSpectrum_of_forall_rightTranslationAlgHom_eq_self`). -/
theorem geometricallyConnected (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    geometricallyConnectedCommHopfAlgProperty K (hopf Q) := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_of_isAlgClosed]
  intro L _ _ _
  let H := hopf Q
  let _ : Nontrivial H := Bialgebra.nontrivial (A := H) K
  let _ : Nontrivial (L ⊗[K] H) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K L H
      (RingHom.injective (algebraMap K H))
  have hconnected : ConnectedSpace (PrimeSpectrum (L ⊗[K] H)) :=
    HopfAlgebra.connectedSpace_primeSpectrum_of_forall_rightTranslationAlgHom_eq_self
      fun e he γ ↦ by
        have := mem_stab.mp (stab_eq_top hQ hv he (bcPoints Q L L γ))
        rwa [MulEquiv.symm_apply_apply] at this
  let equiv : (H : Type) ⊗[K] L ≃+* L ⊗[K] H :=
    (Algebra.TensorProduct.comm K H L).toRingEquiv
  exact (PrimeSpectrum.homeomorphOfRingEquiv equiv).connectedSpace_iff.mpr hconnected

end Connected

/-! ### `P1`: `GSpin(Q)` is reductive -/

section P1

open TauCeti

variable {K : Type} [Field K] [CharZero K] {M : Type} [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {Q : QuadraticForm K M}

/-- **`P1`: `GSpin(Q)` is reductive** for a nondegenerate quadratic form with an anisotropic
vector over a field of characteristic zero. -/
theorem reductive (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    reductiveCommHopfAlgProperty K (hopfFT Q) :=
  reductive_of_geometricallyConnected hQ (geometricallyConnected hQ hv)

end P1

/-! ### `Ad` over fields: onto `SO(Q_L)` with kernel `𝔾_m`; naturality -/

section AdjointField

variable {K : Type u} [Field K] [Invertible (2 : K)] {M : Type u} [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M}

/-- `Ad` is natural in the coefficient algebra: `Ad(φ(g)) ∘ φ = φ ∘ Ad(g)` on `A ⊗ M`. -/
theorem adPoints_pointsMap {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (g : pointsGroup Q A) (x : A ⊗[K] M) :
    ((adPoints Q B (pointsMap Q φ g) : TauCeti.QuadraticMap.orthogonalGroup _) :
        (B ⊗[K] M) ≃ₗ[B] (B ⊗[K] M)) (φ.toLinearMap.rTensor M x) =
      φ.toLinearMap.rTensor M (((adPoints Q A g : TauCeti.QuadraticMap.orthogonalGroup _) :
        (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) x) := by
  letI := invertibleTwo K B
  set y := ((adPoints Q A g : TauCeti.QuadraticMap.orthogonalGroup _) :
    (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) x
  have hy : (ι Q).lTensor A y = ((g : (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) *
      (ι Q).lTensor A x * (((g : (A ⊗[K] CliffordAlgebra Q)ˣ)⁻¹ : (A ⊗[K] CliffordAlgebra Q)ˣ) :
        A ⊗[K] CliffordAlgebra Q) := by
    apply (cliffEquiv Q A).injective
    rw [cliffEquiv_lTensor_ι, ι_adPoints, map_mul, map_mul, cliffEquiv_lTensor_ι]
  have hinv : ((((pointsMap Q φ g : pointsGroup Q B) : (B ⊗[K] CliffordAlgebra Q)ˣ)⁻¹ :
      (B ⊗[K] CliffordAlgebra Q)ˣ) : B ⊗[K] CliffordAlgebra Q) =
      tmap Q φ (((g : (A ⊗[K] CliffordAlgebra Q)ˣ)⁻¹ : (A ⊗[K] CliffordAlgebra Q)ˣ) :
        A ⊗[K] CliffordAlgebra Q) := by
    rw [← Subgroup.coe_inv, ← map_inv, coe_pointsMap]; rfl
  apply CliffordAlgebra.ι_injective (Q.baseChange B)
  rw [ι_adPoints, ← cliffEquiv_lTensor_ι, ← cliffEquiv_lTensor_ι, ← tmap_lTensor,
    ← tmap_lTensor, hy, hinv, coe_pointsMap]
  simp only [map_mul]

variable [FiniteDimensional K M] {L : Type u} [Field L] [Algebra K L]

omit [Invertible (2 : K)] in
theorem GSpin_baseChange_eq_gSpinGroup [Invertible (2 : K)] (hQ : Q.Nondegenerate)
    (hv : ∃ v, Q v ≠ 0) :
    RealLocus.GSpin (Q.baseChange L) = gSpinGroup (Q.baseChange L) := by
  letI := invertibleTwo K L
  obtain ⟨v₀, hv₀⟩ := hv
  exact RealLocus.GSpinScheme.gSpin_eq_gSpinGroup (QuadraticForm.Nondegenerate.baseChange hQ)
    ⟨1 ⊗ₜ v₀, by rw [QuadraticForm.baseChange_tmul]; simpa using hv₀⟩

variable (Q L) in
/-- **`Ad : G(L) → SO(Q_L)`** over a field `L ⊇ K`, through Tau Ceti's
`CliffordAlgebra.gSpinToSpecialOrthogonal`. -/
def adSO (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    pointsGroup Q L →* TauCeti.QuadraticMap.specialOrthogonalGroup (Q.baseChange L) :=
  letI := invertibleTwo K L
  (gSpinToSpecialOrthogonal (Q.baseChange L)).comp
    ((MulEquiv.subgroupCongr (GSpin_baseChange_eq_gSpinGroup hQ hv)).toMonoidHom.comp
      (pointsGroupEquiv Q L).toMonoidHom)

/-- `adSO` is `adPoints` followed by `SO ⊆ O`. -/
theorem specialOrthogonalToOrthogonal_adSO (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0)
    (g : pointsGroup Q L) :
    _root_.QuadraticMap.specialOrthogonalToOrthogonal _ (adSO Q L hQ hv g) = adPoints Q L g := by
  letI := invertibleTwo K L
  apply Subtype.ext; apply LinearEquiv.ext; intro x
  apply CliffordAlgebra.ι_injective (Q.baseChange L)
  rw [ι_adPoints]
  change ι _ (((gSpinToSpecialOrthogonal (Q.baseChange L)
    ((MulEquiv.subgroupCongr (GSpin_baseChange_eq_gSpinGroup hQ hv)) (pointsGroupEquiv Q L g)) :
      TauCeti.QuadraticMap.specialOrthogonalGroup _) : (L ⊗[K] M) ≃ₗ[L] (L ⊗[K] M)) x) = _
  rw [ι_gSpinToSpecialOrthogonal_apply, ← coe_inv_pointsGroupEquiv]
  rfl

/-- **`Ad : G(L) → SO(Q_L)` is onto** for every field `L ⊇ K` (Cartan–Dieudonné, Tau Ceti
`CliffordAlgebra.gSpinToSpecialOrthogonal_surjective`). -/
theorem adSO_surjective (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    Function.Surjective (adSO Q L hQ hv) := by
  letI := invertibleTwo K L
  intro h
  obtain ⟨y, hy⟩ := gSpinToSpecialOrthogonal_surjective
    (QuadraticForm.Nondegenerate.baseChange (A := L) hQ) h
  refine ⟨(pointsGroupEquiv Q L).symm
    ((MulEquiv.subgroupCongr (GSpin_baseChange_eq_gSpinGroup hQ hv)).symm y), ?_⟩
  simp only [adSO, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact hy

/-- **The kernel of `Ad : G(L) → SO(Q_L)` is the central `𝔾_m(L) = Lˣ`.** -/
theorem ker_adSO (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    (adSO Q L hQ hv).ker = (scalarPoints Q L).range := by
  rw [← ker_adPoints hQ]
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← specialOrthogonalToOrthogonal_adSO hQ hv]
  exact ⟨fun h => by rw [h, map_one], fun h =>
    _root_.QuadraticMap.specialOrthogonalToOrthogonal_injective (by rw [h, map_one])⟩

variable (Q L) in
/-- **`G(L)/𝔾_m(L) ≅ SO(Q_L)`** for every field `L ⊇ K`; the kernel is `(scalarPoints Q L).range`
by `ker_adSO`. -/
def quotientKerAdSOEquiv (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    pointsGroup Q L ⧸ (adSO Q L hQ hv).ker ≃*
      TauCeti.QuadraticMap.specialOrthogonalGroup (Q.baseChange L) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (adSO_surjective hQ hv)

end AdjointField

end RealLocus.GSpinStructure

/-! ### The manuscript's group `G = GSpin(M̃_a)` -/

namespace RealLocus.Concrete

open RealLocus.GSpinStructure TauCeti

theorem formMtilde_anisotropic (D : Datum) {a : ℚ} (ha : a ≠ 0) : ∃ v, formMtilde D a v ≠ 0 :=
  ⟨e D, by rw [formMtilde_e]; exact ha⟩

/-- **`G = GSpin(M̃_a)` is geometrically connected** (`a ≠ 0`). -/
theorem gspinHopf_geometricallyConnected (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    geometricallyConnectedCommHopfAlgProperty ℚ (gspinHopf D a) :=
  GSpinStructure.geometricallyConnected (formMtilde_nondegenerate D ha)
    (formMtilde_anisotropic D ha)

/-- **`P1`: `G = GSpin(M̃_a)` is reductive** (`a ≠ 0`), in Tau Ceti's sense. -/
theorem gspinHopf_reductive (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    reductiveCommHopfAlgProperty ℚ (hopfFT (formMtilde D a)) :=
  GSpinStructure.reductive (formMtilde_nondegenerate D ha) (formMtilde_anisotropic D ha)

/-- **The centre `𝔾_m` is the kernel of `Ad`** on `A`-points of `G`, for every `ℚ`-algebra `A`. -/
theorem gspinHopf_ker_adPoints (D : Datum) {a : ℚ} (ha : a ≠ 0) (A : Type) [CommRing A]
    [Algebra ℚ A] :
    (adPoints (formMtilde D a) A).ker = (scalarPoints (formMtilde D a) A).range :=
  ker_adPoints (formMtilde_nondegenerate D ha)

end RealLocus.Concrete

#print axioms RealLocus.GSpinStructure.pointsGroupEquiv
#print axioms RealLocus.GSpinStructure.ker_adPoints
#print axioms RealLocus.GSpinStructure.adPoints_pointsMap
#print axioms RealLocus.GSpinStructure.adSO_surjective
#print axioms RealLocus.GSpinStructure.ker_adSO
#print axioms RealLocus.GSpinStructure.quotientKerAdSOEquiv
#print axioms RealLocus.GSpinStructure.isSemisimpleRing_even
#print axioms RealLocus.GSpinStructure.isCompletelyReducible_left
#print axioms RealLocus.GSpinStructure.geometricallyConnected
#print axioms RealLocus.GSpinStructure.reductive
#print axioms RealLocus.Concrete.gspinHopf_geometricallyConnected
#print axioms RealLocus.Concrete.gspinHopf_reductive
#print axioms RealLocus.Concrete.gspinHopf_ker_adPoints
