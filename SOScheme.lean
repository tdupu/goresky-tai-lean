import GSpinStructure
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Determinant
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
import TauCeti.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Even
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Center
import TauCeti.Geometry.Shimura.ShimuraData.Pure
import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Topology
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# `SO(V, Q)` as an affine group scheme, and `Ad : GSpin(Q) → SO(V, Q)` on Hopf algebras

Let `Q` be a quadratic form on a finite-dimensional space `M` over a field `K` with `2`
invertible, and `G = GSpin(Q)` the affine group scheme of `GSpinScheme.lean` (`hopf Q`).

## Results

* **`O(V, Q)` and `SO(V, Q)` for an abstract `(V, Q)`** (`oHopf`, `soHopf`): transport along the
  basis `vbasis = Module.finBasis K M` of Tau Ceti's group schemes `O(q)` and `ker(det) ⊆ O(q)` on
  `Kⁿ` (`QuadraticOrthogonal.coordinateHopfAlgebra`, `detKernelCoordinateHopfAlgebra`) for the
  coordinate form `q = coordForm Q`. The coordinates `eA : A ⊗ M ≃ Aⁿ` in the basis `1 ⊗ bᵢ` carry
  Mathlib's `Q.baseChange A` to Tau Ceti's `baseChangeForm q A` (`baseChangeForm_eA`, by
  `baseChange_ext`), so the `A`-points are `O(Q_A)` (`oPointsEquiv`) and `SO(Q_A)`
  (`soPointsEquiv`), the determinant-one isometries of `A ⊗ M`; `toGL` (matrices in `1 ⊗ bᵢ`)
  identifies them with Tau Ceti's matrix points (`toGL_soPointsEquiv`).
* **`Ad : G → O(V, Q)` as a Hopf morphism** `adO : 𝒪(O(V, Q)) ⟶ 𝒪(G)` via Tau Ceti's
  `CommHopfAlgCat.homOfPointsMap`, from `GSpinStructure.adPoints` and its naturality
  (`adMat_pointsMap`); on points it is `Ad` (`pointsMulEquiv_adO`).
* **`det ∘ Ad = 1` over every `K`-algebra** (`det_adMat_eq_one`, characteristic `0`, `Q`
  nondegenerate with an anisotropic vector): `detAd ∈ 𝒪(G)` squares to `1` (Tau Ceti
  `det_sq_eq_one_of_mem_pointsSubgroup`, with `isDiscrNondegenerate_coordForm`), so
  `(1 + detAd)/2` is idempotent with counit `1`, hence equal to `1` since `Spec 𝒪(G)` is
  connected (`GSpinStructure.geometricallyConnected`).
* **`Ad : G → SO(V, Q)` as a Hopf morphism** `adSOHom : 𝒪(SO(V, Q)) ⟶ 𝒪(G)`; on points it is `Ad`
  (`soPointsEquiv_adSO`); **its kernel on `A`-points is the central `𝔾_m(A) = Aˣ` for every
  `K`-algebra `A`** (`toConv_comp_adSO_eq_one_iff`, from `GSpinStructure.ker_adPoints`); **it is
  surjective on points over every field `L ⊇ K`** (`mapPointsFunctor_adSO_surjective`, from
  Cartan–Dieudonné via `GSpinStructure.adSO_surjective`), in particular over algebraically closed
  fields.
* **Smoothness of `SO(V, Q)` and faithful flatness of `Ad`** (characteristic `0`):
  `soHopf_smooth`, `soHopf_isReduced` (Tau Ceti's Cartier theorem
  `smoothCommHopfAlgProperty_of_charZero`; no base change to the standard form is needed);
  `adSOHom_injective` (a function on `SO` killed by `Ad` vanishes at every `K̄`-point, by
  surjectivity of `Ad` on `K̄`-points, hence is nilpotent by the Nullstellensatz, hence `0`), and
  `adSOHom_faithfullyFlat` (Tau Ceti `faithfullyFlat_of_injective`). So `Ad : G → SO(V, Q)` is a
  quotient map in Tau Ceti's sense.
* **`SO(V, Q) = G/𝔾_m` and the quotient map `SO(V, Q) → G^ad`**, in every dimension:
  `isCentral_kernelHopfIdeal_adSO` (scalars are universally central),
  `soCoinvariantsIso : 𝒪(SO) ≅ 𝒪(G)^{𝔾_m}`, `adQuotHom : 𝒪(G^ad) ⟶ 𝒪(SO)` with
  `adQuotHom ≫ adSOHom = centerQuotientι` (`adQuotHom_comp_adSOHom`), injective
  (`adQuotHom_injective`). Here `G^ad = (hopfFT Q).centerQuotient` is Tau Ceti's quotient by the
  scheme-theoretic centre, the group in `PureDatum.sv2`/`sv3`.
* **The centre of `G`.** `commute_of_mem_even_of_forall_GSpin` (an element commuting with
  `GSpin(P)` commutes with `C⁺(P)`), `exists_eq_algebraMap_of_commute_even` (odd dimension: the
  centre of `C⁺` is the scalars, via Tau Ceti `C⁺(P) ≅ C(P')`, `C(P')` central).
  - *odd `dim M`*: universally central `L`-points are scalars
    (`pointsMulEquiv_mem_range_scalarPoints_of_isCentralPoint`), so
    **`ker(Ad) = Z(G)` as Hopf ideals** (`kernelHopfIdeal_adSO_eq_centerDefiningIdeal`; the centre
    ideal is radical by Cartier, then the Nullstellensatz over `K̄`) and **`G^ad ≅ SO(V, Q)`**
    (`isIso_adQuotHom`).
  - *even `dim M`*: universally central `L`-points lie in `L + L ω`, `ω` the volume element of
    any anisotropic orthogonal basis of `L ⊗ M` (`exists_eq_add_smul_volume_of_isCentralPoint`,
    Tau Ceti's centre of `C⁺` in even dimension).
* **Reductions of SV2/SV3** (over `ℚ`, any `h : 𝕊 → G_ℝ`):
  `isCartanInvolutionAtI_centerQuotientι_iff` (odd `dim M`: SV2 on `G^ad` ⇔ the Cartan condition
  for `Ad ∘ h : 𝕊 → SO(V, Q)_ℝ`, via `G^ad ≅ SO`), and
  `isNontrivialOnRationalQuotients_centerQuotientι` (SV3 on `G^ad` follows from: `h` is
  nontrivial on every nontrivial rational quotient `F : 𝒪(Q') ↪ 𝒪(G)` of `G`).
* For `M̃_a`: `RealLocus.Concrete.soHopfMtilde`, `RealLocus.Concrete.adMtilde` (`a ≠ 0`),
  `adMtilde_faithfullyFlat`, `adQuotMtilde` (`SO(M̃_a) → G^ad`), `isIso_adQuotMtilde` (odd
  `dim M̃_a`, e.g. the GT case `dim = 5`).

* **SV2 core** (`SV2Core`, `SV2Hopf`). `gramMat q A = (C + Cᵀ)` (`C` the coefficient matrix),
  preserved by `O(q)(A)` (`transpose_mul_gramMat_mul`) and computing the polar form in coordinates
  (`dotProduct_gramMat_mulVec_eA`). `soMat Q A : SO(V, Q)_ℝ(A) →* GLₙ(A)` (matrices of real-algebra
  points, natural in `A`, injective; `soMat_mapPoints_adSO`: `Ad ∘ P` has the matrix of `Ad(P)`).
  `isCartanInvolution_innerConjugationIso_of_posDef`: **for a real point `g` of `SO(V, Q)_ℝ` with
  `g² = 1` and `-G S` positive definite (`S` its matrix), inner conjugation by `g` is a Cartan
  involution.** Proof: a twisted real point `T` (`T̄ = S T S`, `Tᵀ G T = G`) satisfies
  `Tᴴ (G S) T = G S` (`conjTranspose_mul_gram_mul_eq`); with `-G S = C Cᵀ` (Tau Ceti Cholesky) the
  conjugate `Cᵀ T C⁻ᵀ` is unitary (`exists_isCompact_of_posDef`), so the twisted points lie in the
  preimage of a compact set under the closed embedding `SO(ℂ) ↪ GLₙ(ℂ)` (Tau Ceti
  `isHomeomorph_hopfIdealPointsSubgroupMulEquiv`, `isClosed_hopfIdealPointsSubgroup`); the base
  change `SO(ℂ) → SO_ℝ(ℂ)` is continuous (`continuous_baseChangePointsMulEquiv`) and twisted points
  are closed (`isClosed_twistedRealPoints`). `posDef_neg_gramMat_mul_adMat` turns positivity of
  `w ↦ -B(w, Ad(g) w)` on `ℝ ⊗ V` into the matrix hypothesis.
* **SV3 core** (`SV3Generic`, any field with `2` invertible): `cv v w = (B(v,w)/Q v) v - w`
  (conjugation by `ι v` on vectors, `ι_mul_ι_mul_ι_eq_cv`), `exists_cv_eq` (one reflection moves a
  unit vector to `±` another, `-1` on their common orthogonal), `pair_conj_eq` (conjugating
  `ι f₁ ι f₂` by `ι v₂ ι v₁`), `exists_aniso_perp` (`dim V ≥ 5`: an anisotropic vector orthogonal
  to two given ones), `GSpin_le_of_pair_mem` (pairs `ι u ι w` generate `GSpin`, Lipschitz), and
  **`GSpin_le_of_conj`: if every element is a square and `dim V ≥ 5`, a subgroup of `C(Q)ˣ` stable
  under `GSpin`-conjugation and containing the scalars and one `ι f₁ ι f₂` (orthonormal) contains
  `GSpin(Q)`.** The `dim V ≥ 4` versions are `exists_aniso_perp_of_four` and
  `GSpin_le_of_conj_of_four` (`ShimuraDatumDim4.lean`).
* **Even dimension and SV2 on `G^ad` in every dimension `≥ 3`** (both parities, no box):
  `exists_eq_smul_of_commute` (a vector map `Z` induced by a Clifford unit commuting with every
  `ι u ι w` is a scalar: `ι(Z u)` anticommutes with `ι u ι w`, so `Z u ∈ span(u, w) ∩ span(u, w')`
  for pairwise orthogonal anisotropic `u, w, w'`; eigenvalues agree since some `u + s u'`,
  `s ∈ {1, 2, 3}`, is anisotropic); `adMat_eq_smul_of_isCentralPoint` (**`Ad` of a universally
  central point of `G` is `c • 1`, `c² = 1`**, so `ker(SO → G^ad) ⊆ {±1}`);
  `detKernel_eq_smul_of_comp_adQuotHom_eq` (two points of `SO` with the same image in `G^ad`
  differ by `±1`); `exists_comp_baseChangeMap_adQuotHom_eq` (`SO(ℂ) → G^ad(ℂ)` is onto, via
  `G(ℂ) ↠ G^ad(ℂ)`, Tau Ceti `mapPointsFunctor_app_surjective_of_faithfullyFlat`);
  `isCartanInvolution_centerQuotient_of_posDef` and **`isCartanInvolutionAtI_centerQuotientι_of_posDef`
  (SV2 on `G^ad` from `g² = 1` and positivity of `-G S` on `SO`)**: a twisted real point of `G^ad`
  lifts to `T ∈ SO(ℂ)` with `S T S = ± T̄`, the sign `-` gives `Tᴴ P T = -P` for positive definite
  `P = -G S` (`not_conjTranspose_mul_mul_eq_neg`), so twisted real points of `G^ad` are the
  continuous image of the compact twisted real points of `SO`. The identification `G^ad ≅ PSO`
  as group schemes is not needed and not stated.

No `sorry`, no axioms, no black boxes.

## Remaining gaps

* None for SV2. None for SV3: `GSpin_le_of_conj` here needs `dim V ≥ 5`, and its `dim V ≥ 4`
  version `GSpin_le_of_conj_of_four` (from `exists_aniso_perp_of_four`) is in
  `ShimuraDatumDim4.lean`, which covers `dim M̃_a = 4` (`n = 1` in `gt-short.tex`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. The natural-transformation/`homOfPointsMap` pattern follows Tau Ceti's
`QuadraticOrthogonal.scalarMulMap` (`Determinant.lean`). All Lean statements and proofs are
AI-generated and checked by the Lean kernel; they have not been reviewed by a human.
-/

open CategoryTheory TensorProduct CliffordAlgebra WithConv
open scoped Matrix

noncomputable section

namespace RealLocus.SOScheme

open RealLocus.GSpinScheme RealLocus.GSpinStructure

universe u

/-! ### Coordinates on `(V, Q)` -/

section Coordinates

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

variable (K M) in
/-- The dimension `n` of `M`. -/
abbrev dim : ℕ := Module.finrank K M

variable (K M) in
/-- The chosen basis of `M`, indexed by `Fin n`. -/
abbrev vbasis : Module.Basis (Fin (dim K M)) K M := Module.finBasis K M

variable (Q : QuadraticForm K M)

/-- The form `Q` in the coordinates of `vbasis`: a quadratic form on `Kⁿ`. -/
def coordForm : QuadraticForm K (Fin (dim K M) → K) :=
  Q.comp (vbasis K M).equivFun.symm.toLinearMap

theorem coordForm_apply (x : Fin (dim K M) → K) :
    coordForm Q x = Q ((vbasis K M).equivFun.symm x) := rfl

variable (A : Type u) [CommRing A] [Algebra K A]

variable (K M) in
/-- The base-changed basis `1 ⊗ bᵢ` of `A ⊗ M`. -/
abbrev bA : Module.Basis (Fin (dim K M)) A (A ⊗[K] M) :=
  Algebra.TensorProduct.basis A (vbasis K M)

variable (K M) in
/-- Coordinates on `A ⊗ M`. -/
abbrev eA : (A ⊗[K] M) ≃ₗ[A] (Fin (dim K M) → A) := (bA K M A).equivFun

variable {A}

theorem eA_tmul (a : A) (m : M) :
    eA K M A (a ⊗ₜ m) = fun i => a * algebraMap K A ((vbasis K M).repr m i) := by
  ext i
  simp [Module.Basis.equivFun_apply, Algebra.TensorProduct.basis_repr_tmul]

theorem eA_one_tmul (m : M) :
    eA K M A ((1 : A) ⊗ₜ m) = algebraMap K A ∘ (vbasis K M).equivFun m := by
  rw [eA_tmul]
  ext i
  simp

/-- Base change of coordinates along `φ : A → B` is entrywise `φ`. -/
theorem eA_rTensor {B : Type u} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (z : A ⊗[K] M) :
    eA K M B (φ.toLinearMap.rTensor M z) = φ ∘ eA K M A z := by
  induction z with
  | tmul a m =>
    rw [LinearMap.rTensor_tmul, eA_tmul, eA_tmul]
    ext i
    simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    ext i
    simp

variable [Invertible (2 : K)]

/-- **`Q_A` in coordinates is `q_A`**: the coordinates `eA` carry Mathlib's base change
`Q.baseChange A` to Tau Ceti's `baseChangeForm (coordForm Q) A` (same coefficients). -/
theorem baseChangeForm_eA (x : A ⊗[K] M) :
    QuadraticForm.baseChangeForm (coordForm Q) A (eA K M A x) = Q.baseChange A x := by
  have h : (QuadraticForm.baseChangeForm (coordForm Q) A).comp (eA K M A).toLinearMap =
      Q.baseChange A := by
    refine _root_.baseChange_ext fun m => ?_
    rw [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap, eA_one_tmul,
      QuadraticForm.baseChangeForm_algebraMap_comp, coordForm_apply,
      LinearEquiv.symm_apply_apply, QuadraticForm.baseChange_tmul, mul_one, Algebra.smul_def,
      mul_one]
  rw [← h]
  rfl

variable (A) in
/-- The coordinate isometry `(A ⊗ M, Q_A) ≅ (Aⁿ, q_A)`. -/
def isoA : (Q.baseChange A).IsometryEquiv (QuadraticForm.baseChangeForm (coordForm Q) A) :=
  { eA K M A with map_app' := baseChangeForm_eA Q }

end Coordinates

/-! ### The group schemes `O(V, Q)` and `SO(V, Q)` -/

section Schemes

open TauCeti

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (Q : QuadraticForm K M)

/-- **`O(V, Q)`** as a commutative Hopf `K`-algebra: Tau Ceti's orthogonal group scheme of the
coordinate form `coordForm Q` on `Kⁿ`. Its points are `O(Q_A)` (`oPointsEquiv`). -/
abbrev oHopf : CommHopfAlgCat.{u} K :=
  QuadraticOrthogonal.coordinateHopfAlgebra K (dim K M) (coordForm Q)

/-- **`SO(V, Q)`** as a commutative Hopf `K`-algebra: Tau Ceti's determinant-one subgroup scheme
of `O(coordForm Q)`. Its points are `SO(Q_A)` (`soPointsEquiv`). -/
abbrev soHopf : CommHopfAlgCat.{u} K :=
  QuadraticOrthogonal.detKernelCoordinateHopfAlgebra K (dim K M) (coordForm Q)

variable (A : Type u) [CommRing A] [Algebra K A]

variable (K M) in
/-- Matrices in the basis `1 ⊗ bᵢ`: `Aut_A(A ⊗ M) ≃* GLₙ(A)`. -/
abbrev toGL : ((A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) ≃* GL (Fin (dim K M)) A :=
  (bA K M A).matrixLinearEquiv.symm

variable {A}

theorem mulVec_toGL (f : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) (x : A ⊗[K] M) :
    ((toGL K M A f : GL (Fin (dim K M)) A) : Matrix (Fin (dim K M)) (Fin (dim K M)) A) *ᵥ eA K M A x = eA K M A (f x) := by
  conv_rhs => rw [← (toGL K M A).symm_apply_apply f]
  rw [MulEquiv.symm_symm, Module.Basis.matrixLinearEquiv_apply, Module.Basis.equivFun_apply,
    Module.Basis.equivFun_apply, Matrix.repr_toLin]

theorem det_toGL (f : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) :
    ((toGL K M A f : GL (Fin (dim K M)) A) : Matrix (Fin (dim K M)) (Fin (dim K M)) A).det =
      LinearMap.det (f : (A ⊗[K] M) →ₗ[A] (A ⊗[K] M)) := by
  have h : (f : (A ⊗[K] M) →ₗ[A] (A ⊗[K] M)) =
      Matrix.toLin (bA K M A) (bA K M A) ((toGL K M A f : GL (Fin (dim K M)) A) : Matrix (Fin (dim K M)) (Fin (dim K M)) A) := by
    refine LinearMap.ext fun x => ?_
    have := Module.Basis.matrixLinearEquiv_apply (bA K M A) (toGL K M A f) x
    rw [show (bA K M A).matrixLinearEquiv (toGL K M A f) = f from
      (toGL K M A).symm_apply_apply f] at this
    exact this
  rw [h, LinearMap.det_toLin]

theorem toGL_coe_subgroupMap_symm {H : Subgroup ((A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M))}
    (z : H.map (toGL K M A : _ →* GL (Fin (dim K M)) A)) :
    toGL K M A (((toGL K M A).subgroupMap H).symm z : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) = z := by
  have h := congrArg Subtype.val (((toGL K M A).subgroupMap H).apply_symm_apply z)
  rwa [MulEquiv.coe_subgroupMap_apply] at h

theorem toGL_mem_map_iff {S : Subgroup ((A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M))}
    {f : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)} :
    toGL K M A f ∈ S.map (toGL K M A : _ →* GL (Fin (dim K M)) A) ↔ f ∈ S := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨f', hf', he⟩
    rwa [(toGL K M A).injective he] at hf'
  · exact fun h => ⟨f, h, rfl⟩

variable [Invertible (2 : K)]

theorem toGL_mem_pointsSubgroup_iff (f : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) :
    toGL K M A f ∈ QuadraticOrthogonal.pointsSubgroup K (dim K M) (coordForm Q) A ↔
      f ∈ TauCeti.QuadraticMap.orthogonalGroup (Q.baseChange A) := by
  rw [QuadraticOrthogonal.mem_pointsSubgroup_iff, TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
  constructor
  · intro h x
    have := h (eA K M A x)
    rwa [mulVec_toGL, baseChangeForm_eA, baseChangeForm_eA] at this
  · intro h y
    obtain ⟨x, rfl⟩ := (eA K M A).surjective y
    rw [mulVec_toGL, baseChangeForm_eA, baseChangeForm_eA, h]

theorem map_toGL_orthogonalGroup :
    (TauCeti.QuadraticMap.orthogonalGroup (Q.baseChange A)).map (toGL K M A : _ →* GL (Fin (dim K M)) A) =
      QuadraticOrthogonal.pointsSubgroup K (dim K M) (coordForm Q) A := by
  ext g
  obtain ⟨f, rfl⟩ := (toGL K M A).surjective g
  rw [toGL_mem_map_iff, toGL_mem_pointsSubgroup_iff]

theorem map_toGL_specialOrthogonalGroup :
    (TauCeti.QuadraticMap.specialOrthogonalGroup (Q.baseChange A)).map (toGL K M A : _ →* GL (Fin (dim K M)) A) =
      QuadraticOrthogonal.detKernelPointsSubgroup K (dim K M) (coordForm Q) A := by
  ext g
  obtain ⟨f, rfl⟩ := (toGL K M A).surjective g
  rw [toGL_mem_map_iff, TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff,
    QuadraticOrthogonal.mem_detKernelPointsSubgroup_iff, toGL_mem_pointsSubgroup_iff, det_toGL,
    ← LinearEquiv.coe_det, Units.val_eq_one]

variable (A) in
/-- **Points of `O(V, Q)`**: the `A`-points of `oHopf Q` are `O(Q_A)`, for `Q_A` Mathlib's base
change on `A ⊗ M`. -/
def oPointsEquiv :
    HopfAlgebra.points (R := K) (H := oHopf Q) (CommAlgCat.of K A) ≃*
      TauCeti.QuadraticMap.orthogonalGroup (Q.baseChange A) :=
  (QuadraticOrthogonal.pointsMulEquiv K (dim K M) (coordForm Q) A).trans
    ((MulEquiv.subgroupCongr (map_toGL_orthogonalGroup Q (A := A))).symm.trans
      ((toGL K M A).subgroupMap _).symm)

variable (A) in
/-- **Points of `SO(V, Q)`**: the `A`-points of `soHopf Q` are `SO(Q_A)` (determinant-one
isometries of `Q_A`). -/
def soPointsEquiv :
    HopfAlgebra.points (R := K) (H := soHopf Q) (CommAlgCat.of K A) ≃*
      TauCeti.QuadraticMap.specialOrthogonalGroup (Q.baseChange A) :=
  (QuadraticOrthogonal.detKernelPointsMulEquiv K (dim K M) (coordForm Q) A).trans
    ((MulEquiv.subgroupCongr (map_toGL_specialOrthogonalGroup Q (A := A))).symm.trans
      ((toGL K M A).subgroupMap _).symm)

/-- The matrix of a point of `SO(V, Q)` is the matrix of the isometry `soPointsEquiv` gives. -/
theorem toGL_soPointsEquiv
    (p : HopfAlgebra.points (R := K) (H := soHopf Q) (CommAlgCat.of K A)) :
    toGL K M A (soPointsEquiv Q A p : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) =
      (QuadraticOrthogonal.detKernelPointsMulEquiv K (dim K M) (coordForm Q) A p :
        GL (Fin (dim K M)) A) := by
  rw [soPointsEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, toGL_coe_subgroupMap_symm]
  rfl

theorem toGL_oPointsEquiv
    (p : HopfAlgebra.points (R := K) (H := oHopf Q) (CommAlgCat.of K A)) :
    toGL K M A (oPointsEquiv Q A p : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) =
      (QuadraticOrthogonal.pointsMulEquiv K (dim K M) (coordForm Q) A p :
        GL (Fin (dim K M)) A) := by
  rw [oPointsEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, toGL_coe_subgroupMap_symm]
  rfl

end Schemes

/-! ### The adjoint action `Ad : G → O(V, Q)` as a morphism of Hopf algebras -/

section AdjointO

open TauCeti

variable {K : Type u} [Field K] [Invertible (2 : K)] {M : Type u} [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] (Q : QuadraticForm K M)

variable (A : Type u) [CommRing A] [Algebra K A]

/-- The matrix of `Ad(g)` in the basis `1 ⊗ bᵢ` of `A ⊗ M`. -/
def adMat : pointsGroup Q A →* GL (Fin (dim K M)) A :=
  (toGL K M A : _ →* GL (Fin (dim K M)) A).comp
    ((TauCeti.QuadraticMap.orthogonalGroup (Q.baseChange A)).subtype.comp (adPoints Q A))

variable {Q A}

theorem adMat_apply (g : pointsGroup Q A) :
    adMat Q A g = toGL K M A (adPoints Q A g : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) := rfl

theorem mulVec_adMat (g : pointsGroup Q A) (x : A ⊗[K] M) :
    ((adMat Q A g : GL (Fin (dim K M)) A) : Matrix (Fin (dim K M)) (Fin (dim K M)) A) *ᵥ
        eA K M A x =
      eA K M A ((adPoints Q A g : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) x) :=
  mulVec_toGL _ x

theorem adMat_mem (g : pointsGroup Q A) :
    adMat Q A g ∈ QuadraticOrthogonal.pointsSubgroup K (dim K M) (coordForm Q) A :=
  (toGL_mem_pointsSubgroup_iff Q _).2 (adPoints Q A g).2

omit [Invertible (2 : K)] in
theorem eA_one_tmul_basis (j : Fin (dim K M)) :
    eA K M A ((1 : A) ⊗ₜ vbasis K M j) = Pi.single j 1 := by
  rw [eA_one_tmul]
  ext i
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- **`Ad` in matrices is natural**: `Ad(φ(g))` has matrix `φ(Ad(g))`. -/
theorem adMat_pointsMap {B : Type u} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (g : pointsGroup Q A) :
    adMat Q B (pointsMap Q φ g) = Matrix.GeneralLinearGroup.map (φ : A →+* B) (adMat Q A g) := by
  apply Units.ext
  ext i j
  have hrt : φ.toLinearMap.rTensor M ((1 : A) ⊗ₜ vbasis K M j) = (1 : B) ⊗ₜ vbasis K M j := by
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  have hs : (⇑φ ∘ (Pi.single j (1 : A) : Fin (dim K M) → A)) = Pi.single j (1 : B) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have h1 := mulVec_adMat (pointsMap Q φ g) (φ.toLinearMap.rTensor M ((1 : A) ⊗ₜ vbasis K M j))
  rw [adPoints_pointsMap] at h1
  simp only [eA_rTensor, ← mulVec_adMat, eA_one_tmul_basis, hs] at h1
  have h2 := congrFun h1 i
  simp only [Matrix.mulVec_single_one, Function.comp_apply] at h2
  exact h2

variable (Q) in
/-- `Ad` on Hopf-algebra points: `G(A) → O(V, Q)(A)`. -/
def adOPointsHom (A : Type u) [CommRing A] [Algebra K A] :
    HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A) →*
      HopfAlgebra.points (R := K) (H := oHopf Q) (CommAlgCat.of K A) :=
  (QuadraticOrthogonal.pointsMulEquiv K (dim K M) (coordForm Q) A).symm.toMonoidHom.comp
    (((adMat Q A).codRestrict _ adMat_mem).comp
      (pointsMulEquiv Q (CommAlgCat.of K A)).toMonoidHom)

theorem pointsMulEquiv_adOPointsHom
    (p : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A)) :
    (QuadraticOrthogonal.pointsMulEquiv K (dim K M) (coordForm Q) A (adOPointsHom Q A p) :
      GL (Fin (dim K M)) A) = adMat Q A (pointsMulEquiv Q (CommAlgCat.of K A) p) := by
  simp [adOPointsHom]

theorem mapValue_adOPointsHom {B : Type u} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (p : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A)) :
    AlgHom.mapValue (H := oHopf Q) φ (adOPointsHom Q A p) =
      adOPointsHom Q B (AlgHom.mapValue (H := hopf Q) φ p) := by
  apply (QuadraticOrthogonal.pointsMulEquiv K (dim K M) (coordForm Q) B).injective
  apply Subtype.ext
  rw [QuadraticOrthogonal.coe_pointsMulEquiv_mapValue, pointsMulEquiv_adOPointsHom,
    pointsMulEquiv_adOPointsHom]
  have h := map_pointsMulEquiv (Q := Q) (CommAlgCat.ofHom φ) p
  rw [CommAlgCat.hom_ofHom] at h
  rw [← h, adMat_pointsMap]

set_option maxRecDepth 8000 in
variable (Q) in
/-- `Ad`, naturally on functors of points. -/
def adOPointsMap :
    HopfAlgebra.pointsFunctor.{u, u, u} (R := K) (H := hopf Q) ⟶
      HopfAlgebra.pointsFunctor (R := K) (H := oHopf Q) where
  app A := GrpCat.ofHom (adOPointsHom Q A)
  naturality {A B} f := by
    ext p
    change adOPointsHom Q B ((HopfAlgebra.pointsFunctor.map f) p) =
      (HopfAlgebra.pointsFunctor.map f) (adOPointsHom Q A p)
    exact (congrArg (adOPointsHom Q B) (HopfAlgebra.pointsFunctor_map_eq_mapValue f p)).trans
      ((mapValue_adOPointsHom f.hom p).symm.trans
        (HopfAlgebra.pointsFunctor_map_eq_mapValue f (adOPointsHom Q A p)).symm)

variable (Q) in
/-- **`Ad : G → O(V, Q)` as a morphism of commutative Hopf `K`-algebras**
`𝒪(O(V, Q)) ⟶ 𝒪(G)`, recovered from its natural action on points (Tau Ceti
`CommHopfAlgCat.homOfPointsMap`). -/
def adO : oHopf Q ⟶ hopf Q :=
  CommHopfAlgCat.homOfPointsMap (adOPointsMap Q)

set_option maxRecDepth 8000 in
/-- **`adO` on points is `Ad`**: precomposing a point `p` of `G` with `adO` gives the point of
`O(V, Q)` whose matrix is that of `Ad(p)`. -/
theorem pointsMulEquiv_adO
    (p : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A)) :
    (QuadraticOrthogonal.pointsMulEquiv K (dim K M) (coordForm Q) A
        (toConv (p.ofConv.comp ((adO Q).hom : oHopf Q →ₐ[K] hopf Q))) :
      GL (Fin (dim K M)) A) = adMat Q A (pointsMulEquiv Q (CommAlgCat.of K A) p) := by
  have h := CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app (adOPointsMap Q)
    (CommAlgCat.of K A) p
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  have happ : (adOPointsMap Q).app (CommAlgCat.of K (hopf Q)) (toConv (AlgHom.id K (hopf Q))) =
      adOPointsHom Q (hopf Q) (toConv (AlgHom.id K (hopf Q))) := rfl
  rw [adO, h, happ, mapValue_adOPointsHom, pointsMulEquiv_adOPointsHom,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

end AdjointO

/-! ### `det ∘ Ad = 1` on points over every algebra, and `Ad : G → SO(V, Q)` -/

section DetOne

open TauCeti

variable {K : Type} [Field K] [CharZero K] {M : Type} [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {Q : QuadraticForm K M}

local instance invertibleTwoFieldSO : Invertible (2 : K) := invertibleOfNonzero two_ne_zero

/-- A nondegenerate form over a field of characteristic `≠ 2` is discriminant-nondegenerate in the
sense of Conrad (Tau Ceti `IsDiscrNondegenerate`), in coordinates. -/
theorem isDiscrNondegenerate_coordForm (hQ : Q.Nondegenerate) :
    QuadraticForm.IsDiscrNondegenerate (coordForm Q) := by
  rw [QuadraticForm.isDiscrNondegenerate_iff (Pi.basisFun K (Fin (dim K M))), coordForm,
    QuadraticForm.normalizedDiscr_comp Q (Pi.basisFun K _) (vbasis K M)]
  refine IsUnit.mul (IsUnit.pow _ ?_) (isUnit_iff_ne_zero.mpr ?_)
  · exact LinearEquiv.isUnit_det (vbasis K M).equivFun.symm _ _
  · have hpol : (LinearMap.BilinForm.toMatrix (vbasis K M) (QuadraticMap.polarBilin Q)).det ≠ 0 :=
      (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (vbasis K M)).mp
        (QuadraticMap.nondegenerate_polar_iff.mpr hQ)
    rcases Nat.even_or_odd (Fintype.card (Fin (dim K M))) with h | h
    · rw [QuadraticForm.normalizedDiscr_of_even h, QuadraticForm.polarDiscr_def]
      exact hpol
    · rw [QuadraticForm.normalizedDiscr_of_odd h]
      intro h0
      apply hpol
      rw [← QuadraticForm.polarDiscr_def, ← QuadraticForm.two_mul_halfDiscr h, h0, mul_zero]

variable (Q) in
/-- The generic point of `G`: the identity of `𝒪(G)`. -/
abbrev genericPoint : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K (hopf Q)) :=
  toConv (AlgHom.id K (hopf Q))

variable (Q) in
/-- The function `g ↦ det Ad(g)` in `𝒪(G)`: the determinant of `Ad` of the generic point. -/
def detAd : hopf Q :=
  ((adMat Q (hopf Q) (pointsMulEquiv Q (CommAlgCat.of K (hopf Q)) (genericPoint Q)) :
    GL (Fin (dim K M)) (hopf Q)) : Matrix (Fin (dim K M)) (Fin (dim K M)) (hopf Q)).det

/-- `det Ad(p)` is the value of `detAd Q` at the point `p`. -/
theorem det_adMat_eq {A : Type} [CommRing A] [Algebra K A]
    (p : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A)) :
    ((adMat Q A (pointsMulEquiv Q (CommAlgCat.of K A) p) : GL (Fin (dim K M)) A) :
      Matrix (Fin (dim K M)) (Fin (dim K M)) A).det = p.ofConv (detAd Q) := by
  have hp : AlgHom.mapValue (H := hopf Q) p.ofConv (genericPoint Q) = p := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
  have h := map_pointsMulEquiv (Q := Q) (CommAlgCat.ofHom p.ofConv) (genericPoint Q)
  rw [CommAlgCat.hom_ofHom, hp] at h
  rw [← h, adMat_pointsMap, detAd]
  exact (RingHom.map_det (p.ofConv : hopf Q →+* A) _).symm

theorem detAd_sq (hQ : Q.Nondegenerate) : detAd Q ^ 2 = 1 :=
  QuadraticOrthogonal.det_sq_eq_one_of_mem_pointsSubgroup (isDiscrNondegenerate_coordForm hQ)
    (adMat_mem _)

theorem counit_detAd :
    (1 : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K K)).ofConv (detAd Q) = 1 := by
  rw [← det_adMat_eq, map_one, map_one, Units.val_one, Matrix.det_one]

/-- **`det ∘ Ad = 1` scheme-theoretically**: the character `det ∘ Ad : G → μ₂` is trivial, since
`G` is connected. Precisely: `e = (1 + det Ad)/2` is an idempotent of `𝒪(G)` with counit `1`, and
the spectrum of `𝒪(G)` is connected (`GSpinStructure.geometricallyConnected`). -/
theorem detAd_eq_one (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) : detAd Q = 1 := by
  set c := detAd Q
  let H := hopf Q
  let _ : Nontrivial H := Bialgebra.nontrivial (A := H) K
  have hc2 : c * c - 1 = 0 := by rw [← sq, detAd_sq hQ, sub_self]
  have h2 : algebraMap K H (1 / 2) * 2 - 1 = 0 := by
    rw [← map_ofNat (algebraMap K H) 2, ← map_mul, div_mul_cancel₀ _ two_ne_zero, map_one,
      sub_self]
  have he : IsIdempotentElem (algebraMap K H (1 / 2) * (1 + c)) := by
    unfold IsIdempotentElem
    linear_combination (algebraMap K H (1 / 2)) ^ 2 * hc2 +
      algebraMap K H (1 / 2) * (1 + c) * h2
  have hconn : ConnectedSpace (PrimeSpectrum H) :=
    (geometricallyConnected hQ hv).connectedSpace
  rcases TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mp hconn _ he with
    h0 | h1
  · exfalso
    have hε := congrArg (1 : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K K)).ofConv h0
    rw [map_mul, map_add, map_one, counit_detAd, map_zero, AlgHom.commutes] at hε
    norm_num at hε
  · linear_combination 2 * h1 - (1 + c) * h2

/-- **`Ad(g)` has determinant one** for every point `g` of `G` over every `K`-algebra. -/
theorem det_adMat_eq_one (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) {A : Type} [CommRing A]
    [Algebra K A] (g : pointsGroup Q A) :
    ((adMat Q A g : GL (Fin (dim K M)) A) : Matrix (Fin (dim K M)) (Fin (dim K M)) A).det = 1 := by
  obtain ⟨p, rfl⟩ := (pointsMulEquiv Q (CommAlgCat.of K A)).surjective g
  rw [det_adMat_eq, detAd_eq_one hQ hv, map_one]

/-- **`Ad(g) ∈ SO(Q_A)`** for every point `g` of `G` over every `K`-algebra `A`. -/
theorem adPoints_mem_specialOrthogonalGroup (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0)
    {A : Type} [CommRing A] [Algebra K A] (g : pointsGroup Q A) :
    (adPoints Q A g : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) ∈
      TauCeti.QuadraticMap.specialOrthogonalGroup (Q.baseChange A) := by
  refine TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mpr ⟨(adPoints Q A g).2, ?_⟩
  rw [← Units.val_eq_one, LinearEquiv.coe_det, ← det_toGL, ← adMat_apply]
  exact det_adMat_eq_one hQ hv g

theorem adMat_mem_detKernel (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) {A : Type} [CommRing A]
    [Algebra K A] (g : pointsGroup Q A) :
    adMat Q A g ∈ QuadraticOrthogonal.detKernelPointsSubgroup K (dim K M) (coordForm Q) A :=
  (QuadraticOrthogonal.mem_detKernelPointsSubgroup_iff _).2
    ⟨adMat_mem g, det_adMat_eq_one hQ hv g⟩

variable (Q) in
/-- `Ad` on Hopf-algebra points: `G(A) → SO(V, Q)(A)`. -/
def adSOPointsHom (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) (A : Type) [CommRing A]
    [Algebra K A] :
    HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A) →*
      HopfAlgebra.points (R := K) (H := soHopf Q) (CommAlgCat.of K A) :=
  (QuadraticOrthogonal.detKernelPointsMulEquiv K (dim K M) (coordForm Q) A).symm.toMonoidHom.comp
    (((adMat Q A).codRestrict _ (adMat_mem_detKernel hQ hv)).comp
      (pointsMulEquiv Q (CommAlgCat.of K A)).toMonoidHom)

theorem detKernelPointsMulEquiv_adSOPointsHom (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0)
    {A : Type} [CommRing A] [Algebra K A]
    (p : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A)) :
    (QuadraticOrthogonal.detKernelPointsMulEquiv K (dim K M) (coordForm Q) A
      (adSOPointsHom Q hQ hv A p) : GL (Fin (dim K M)) A) =
        adMat Q A (pointsMulEquiv Q (CommAlgCat.of K A) p) := by
  simp [adSOPointsHom]

theorem mapValue_adSOPointsHom (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) {A B : Type}
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (p : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A)) :
    AlgHom.mapValue (H := soHopf Q) φ (adSOPointsHom Q hQ hv A p) =
      adSOPointsHom Q hQ hv B (AlgHom.mapValue (H := hopf Q) φ p) := by
  apply (QuadraticOrthogonal.detKernelPointsMulEquiv K (dim K M) (coordForm Q) B).injective
  apply Subtype.ext
  rw [QuadraticOrthogonal.coe_detKernelPointsMulEquiv_mapValue,
    detKernelPointsMulEquiv_adSOPointsHom, detKernelPointsMulEquiv_adSOPointsHom]
  have h := map_pointsMulEquiv (Q := Q) (CommAlgCat.ofHom φ) p
  rw [CommAlgCat.hom_ofHom] at h
  rw [← h, adMat_pointsMap]

set_option maxRecDepth 8000 in
variable (Q) in
/-- `Ad : G → SO(V, Q)`, naturally on functors of points. -/
def adSOPointsMap (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    HopfAlgebra.pointsFunctor.{0, 0, 0} (R := K) (H := hopf Q) ⟶
      HopfAlgebra.pointsFunctor (R := K) (H := soHopf Q) where
  app A := GrpCat.ofHom (adSOPointsHom Q hQ hv A)
  naturality {A B} f := by
    ext p
    change adSOPointsHom Q hQ hv B ((HopfAlgebra.pointsFunctor.map f) p) =
      (HopfAlgebra.pointsFunctor.map f) (adSOPointsHom Q hQ hv A p)
    exact (congrArg (adSOPointsHom Q hQ hv B)
        (HopfAlgebra.pointsFunctor_map_eq_mapValue f p)).trans
      ((mapValue_adSOPointsHom hQ hv f.hom p).symm.trans
        (HopfAlgebra.pointsFunctor_map_eq_mapValue f (adSOPointsHom Q hQ hv A p)).symm)

variable (Q) in
/-- **`Ad : G → SO(V, Q)` as a morphism of commutative Hopf `K`-algebras**
`𝒪(SO(V, Q)) ⟶ 𝒪(G)` (nondegenerate `Q` with an anisotropic vector, characteristic `0`). -/
def adSOHom (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) : soHopf Q ⟶ hopf Q :=
  CommHopfAlgCat.homOfPointsMap (adSOPointsMap Q hQ hv)

set_option maxRecDepth 8000 in
/-- **`adSOHom` on points is `Ad`** in matrices: precomposing a point `p` of `G` with `adSOHom` gives the
point of `SO(V, Q)` computed by `adSOPointsHom`. -/
theorem toConv_comp_adSO (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) {A : Type} [CommRing A]
    [Algebra K A] (p : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A)) :
    toConv (p.ofConv.comp ((adSOHom Q hQ hv).hom : soHopf Q →ₐ[K] hopf Q)) =
      adSOPointsHom Q hQ hv A p := by
  have h := CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app (adSOPointsMap Q hQ hv)
    (CommAlgCat.of K A) p
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  have happ : (adSOPointsMap Q hQ hv).app (CommAlgCat.of K (hopf Q))
      (toConv (AlgHom.id K (hopf Q))) =
      adSOPointsHom Q hQ hv (hopf Q) (toConv (AlgHom.id K (hopf Q))) := rfl
  rw [adSOHom, h, happ, mapValue_adSOPointsHom, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_id, toConv_ofConv]

/-- **`adSOHom` on points is `Ad`**: as an element of `SO(Q_A)`, the image of a point `p` of `G` is
`Ad(p)`, conjugation on `A ⊗ M ⊆ A ⊗ C(Q)`. -/
theorem soPointsEquiv_adSO (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) {A : Type} [CommRing A]
    [Algebra K A] (p : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A)) :
    (soPointsEquiv Q A (toConv (p.ofConv.comp ((adSOHom Q hQ hv).hom : soHopf Q →ₐ[K] hopf Q))) :
        (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) =
      (adPoints Q A (pointsMulEquiv Q (CommAlgCat.of K A) p) : (A ⊗[K] M) ≃ₗ[A] (A ⊗[K] M)) := by
  apply (toGL K M A).injective
  rw [toConv_comp_adSO, toGL_soPointsEquiv, detKernelPointsMulEquiv_adSOPointsHom, adMat_apply]

/-- **The kernel of `Ad : G → SO(V, Q)` is the central `𝔾_m`**, on points over every
`K`-algebra `A` (`GSpinStructure.ker_adPoints`). -/
theorem toConv_comp_adSO_eq_one_iff (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) {A : Type}
    [CommRing A] [Algebra K A]
    (p : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A)) :
    toConv (p.ofConv.comp ((adSOHom Q hQ hv).hom : soHopf Q →ₐ[K] hopf Q)) = 1 ↔
      pointsMulEquiv Q (CommAlgCat.of K A) p ∈ (scalarPoints Q A).range := by
  rw [← ker_adPoints hQ, MonoidHom.mem_ker, ← (soPointsEquiv Q A).injective.eq_iff, map_one,
    ← Subtype.coe_inj, soPointsEquiv_adSO, ← Subtype.coe_inj]
  rfl

/-- **`Ad : G → SO(V, Q)` is surjective on points over every field `L ⊇ K`** (Cartan–Dieudonné,
`GSpinStructure.adSO_surjective`); in particular over every algebraically closed field. -/
theorem mapPointsFunctor_adSO_surjective (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0)
    (L : Type) [Field L] [Algebra K L] :
    Function.Surjective
      ((CommHopfAlgCat.Hom.mapPointsFunctor (adSOHom Q hQ hv)).app (CommAlgCat.of K L)) := by
  intro s
  obtain ⟨g, hg⟩ := GSpinStructure.adSO_surjective (Q := Q) (L := L) hQ hv (soPointsEquiv Q L s)
  refine ⟨(pointsMulEquiv Q (CommAlgCat.of K L)).symm g, ?_⟩
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  apply (soPointsEquiv Q L).injective
  apply Subtype.ext
  rw [soPointsEquiv_adSO, MulEquiv.apply_symm_apply, ← specialOrthogonalToOrthogonal_adSO hQ hv,
    hg]
  rfl

end DetOne

/-! ### Smoothness of `SO(V, Q)`, faithful flatness of `Ad`, and the centre of `G` -/

section FaithfullyFlat

open TauCeti

variable {K : Type} [Field K] [CharZero K] {M : Type} [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {Q : QuadraticForm K M}

theorem soHopf_smooth (Q : QuadraticForm K M) : Algebra.Smooth K (soHopf Q) :=
  (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero K (soHopf Q))

theorem soHopf_isReduced (Q : QuadraticForm K M) : IsReduced (soHopf Q) :=
  HopfAlgebra.isReduced_of_charZero K (soHopf Q)

local instance invertibleTwoFieldFF : Invertible (2 : K) := invertibleOfNonzero two_ne_zero

theorem adSOHom_injective (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    Function.Injective (adSOHom Q hQ hv).hom := by
  have := soHopf_isReduced Q
  intro x y hxy
  apply eq_of_forall_algHom_apply_eq (k := K) (K := AlgebraicClosure K)
  intro f
  obtain ⟨p, hp⟩ := mapPointsFunctor_adSO_surjective hQ hv (AlgebraicClosure K) (toConv f)
  have key : ∀ z, f z = p.ofConv ((adSOHom Q hQ hv).hom z) := fun z => by
    have h1 := CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply (adSOHom Q hQ hv)
      (CommAlgCat.of K (AlgebraicClosure K)) p z
    have h2 := congrArg (fun q => q.ofConv z) hp
    exact h2.symm.trans h1
  rw [key, key, hxy]

theorem adSOHom_faithfullyFlat (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    (adSOHom Q hQ hv).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  (adSOHom Q hQ hv).faithfullyFlat_of_injective (adSOHom_injective hQ hv)


/-- Scalar points of `G` are universally central. -/
theorem isCentralPoint_of_pointsMulEquiv_mem_range {A : Type} [CommRing A] [Algebra K A]
    (g : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K A))
    (hg : pointsMulEquiv Q (CommAlgCat.of K A) g ∈ (scalarPoints Q A).range) :
    HopfAlgebra.IsCentralPoint g := by
  obtain ⟨c, hc⟩ := hg
  intro B _ _ φ h
  have h1 := map_pointsMulEquiv (Q := Q) (CommAlgCat.ofHom φ) g
  rw [CommAlgCat.hom_ofHom] at h1
  change _ * _ = _ * _
  apply (pointsMulEquiv Q (CommAlgCat.of K B)).injective
  rw [map_mul, map_mul]
  change pointsMulEquiv Q (CommAlgCat.of K B) (AlgHom.mapValue φ g) * _ = _ * pointsMulEquiv Q (CommAlgCat.of K B) (AlgHom.mapValue φ g)
  rw [← h1, ← hc, pointsMap_scalarPoints]
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul, coe_scalarPoints]
  exact Algebra.commutes _ _


/-- The kernel `𝔾_m` of `Ad : G → SO(V, Q)` is central in `G`. -/
theorem isCentral_kernelHopfIdeal_adSO (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    (CommHopfAlgCat.kernelHopfIdeal (adSOHom Q hQ hv)).IsCentral := by
  rw [CommHopfAlgCat.isCentral_iff_forall_isCentralPoint]
  intro A g hg
  rw [← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff] at hg
  exact isCentralPoint_of_pointsMulEquiv_mem_range (A := A) g
    ((toConv_comp_adSO_eq_one_iff hQ hv (A := A) g).mp hg)

/-- The centre of `G` contains the kernel `𝔾_m` of `Ad` (as Hopf ideals: reversed inclusion). -/
theorem centerDefiningIdeal_le_kernelHopfIdeal_adSO (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    CommHopfAlgCat.centerDefiningIdeal (hopf Q) ≤
      CommHopfAlgCat.kernelHopfIdeal (adSOHom Q hQ hv) :=
  (CommHopfAlgCat.centerDefiningIdeal_le_iff _ _).mpr (isCentral_kernelHopfIdeal_adSO hQ hv)

variable (Q) in
/-- `𝒪(SO(V, Q))` is the ring of `𝔾_m`-coinvariants of `𝒪(G)`: `SO(V, Q) = G / 𝔾_m`. -/
noncomputable def soCoinvariantsIso (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    soHopf Q ≅ CommHopfAlgCat.coinvariants
      (CommHopfAlgCat.isNormal_kernelHopfIdeal (adSOHom Q hQ hv)) :=
  have hb := CommHopfAlgCat.bijective_liftCoinvariants_of_faithfullyFlat
    (CommHopfAlgCat.isNormal_kernelHopfIdeal (adSOHom Q hQ hv)) (adSOHom Q hQ hv)
    (adSOHom_faithfullyFlat hQ hv) rfl
  have : IsIso (CommHopfAlgCat.liftCoinvariants
      (CommHopfAlgCat.isNormal_kernelHopfIdeal (adSOHom Q hQ hv)) (adSOHom Q hQ hv) le_rfl) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  asIso (CommHopfAlgCat.liftCoinvariants
      (CommHopfAlgCat.isNormal_kernelHopfIdeal (adSOHom Q hQ hv)) (adSOHom Q hQ hv) le_rfl)

variable (Q) in
/-- **The quotient map `SO(V, Q) → G^ad`** (`G^ad = (hopfFT Q).centerQuotient`, Tau Ceti's
quotient of `G` by its scheme-theoretic centre), in coordinates `𝒪(G^ad) ⟶ 𝒪(SO(V, Q))`. It
exists because `ker(Ad) = 𝔾_m` is central and `SO(V, Q) = G/𝔾_m`. -/
noncomputable def adQuotHom (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    (hopfFT Q).centerQuotient.obj ⟶ soHopf Q :=
  CommHopfAlgCat.liftCoinvariants (CommHopfAlgCat.isNormal_kernelHopfIdeal (adSOHom Q hQ hv))
      (hopfFT Q).centerQuotientι
      (((hopfFT Q).kernelHopfIdeal_centerQuotientι_eq).trans_le
        (centerDefiningIdeal_le_kernelHopfIdeal_adSO hQ hv)) ≫
    (soCoinvariantsIso Q hQ hv).inv

/-- **`G → SO(V, Q) → G^ad` is the centre-quotient projection.** -/
@[reassoc]
theorem adQuotHom_comp_adSOHom (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    adQuotHom Q hQ hv ≫ adSOHom Q hQ hv = (hopfFT Q).centerQuotientι := by
  have h : (soCoinvariantsIso Q hQ hv).hom ≫ CommHopfAlgCat.coinvariantsι _ = adSOHom Q hQ hv :=
    CommHopfAlgCat.liftCoinvariants_comp_coinvariantsι _ _ le_rfl
  have h2 : (soCoinvariantsIso Q hQ hv).inv ≫ adSOHom Q hQ hv = CommHopfAlgCat.coinvariantsι _ := by
    rw [Iso.inv_comp_eq, h]
  rw [adQuotHom, Category.assoc, h2, CommHopfAlgCat.liftCoinvariants_comp_coinvariantsι]

/-- `SO(V, Q) → G^ad` is faithfully flat (its coordinate map is injective). -/
theorem adQuotHom_injective (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) :
    Function.Injective (adQuotHom Q hQ hv).hom := by
  intro x y hxy
  apply (hopfFT Q).faithfullyFlat_centerQuotientι.injective
  have := congrArg (adSOHom Q hQ hv).hom hxy
  rw [← CommHopfAlgCat.comp_apply, ← CommHopfAlgCat.comp_apply, adQuotHom_comp_adSOHom] at this
  exact this

/-! ### The centre of `G` in odd dimension -/

section OddCenter

variable {L : Type} [Field L] [CharZero L] {V : Type} [AddCommGroup V] [Module L V]
  {P : QuadraticForm L V}

/-- An element of `C(P)` commuting with `GSpin(P)` commutes with all of `C⁺(P)` (nondegenerate
`P`, characteristic `0`): `C⁺` is spanned by products `ι u ι w` of anisotropic vectors. -/
theorem commute_of_mem_even_of_forall_GSpin [FiniteDimensional L V] (hP : P.Nondegenerate) {z : CliffordAlgebra P}
    (hz : ∀ g ∈ RealLocus.GSpin P, Commute z ((g : (CliffordAlgebra P)ˣ) : CliffordAlgebra P))
    {x : CliffordAlgebra P} (hx : x ∈ CliffordAlgebra.even P) : Commute z x := by
  let _ : Invertible (2 : L) := invertibleOfNonzero two_ne_zero
  have hpair (u w : V) : Commute z (CliffordAlgebra.ι P u * CliffordAlgebra.ι P w) := by
    have hu : u ∈ Submodule.span L {v | P v ≠ 0} := mem_span_anisotropic hP u
    have hw : w ∈ Submodule.span L {v | P v ≠ 0} := mem_span_anisotropic hP w
    induction hu, hw using Submodule.span_induction₂ with
    | mem_mem v w hv hw =>
      obtain ⟨g, hg, hgc⟩ := exists_mem_GSpin_coe_eq_ι_mul_ι (Ne.isUnit hv) (Ne.isUnit hw)
      rw [← hgc]
      exact hz g hg
    | zero_left => simp
    | zero_right => simp
    | add_left x y z _ _ _ hx hy => simpa only [map_add, add_mul] using hx.add_right hy
    | add_right x y z _ _ _ hx hy => simpa only [map_add, mul_add] using hx.add_right hy
    | smul_left r x y _ _ h => simpa only [map_smul, smul_mul_assoc] using h.smul_right r
    | smul_right r x y _ _ h =>
      simpa only [map_smul, mul_smul_comm] using h.smul_right r
  have hx' : x ∈ CliffordAlgebra.evenOdd P 0 := by
    rw [← CliffordAlgebra.even_toSubmodule P]; exact hx
  clear hx
  induction x, hx' using CliffordAlgebra.even_induction with
  | algebraMap r => exact Algebra.commute_algebraMap_right r z
  | add x y _ _ ihx ihy => exact ihx.add_right ihy
  | ι_mul_ι_mul v w x _ ih => exact (hpair v w).mul_right ih

/-- **The centre of `C⁺(P)` is the scalars in odd dimension.** An even element commuting with all
of `C⁺(P)` is a scalar, for nondegenerate `P` with `dim V` odd (Tau Ceti:
`C⁺(P) ≅ C(P')` with `dim P' = dim V - 1` even, and `C(P')` is central). -/
theorem exists_eq_algebraMap_of_commute_even [FiniteDimensional L V] (hP : P.Nondegenerate)
    (hodd : Odd (Module.finrank L V)) {z : CliffordAlgebra P} (hz : z ∈ CliffordAlgebra.even P)
    (hc : ∀ x ∈ CliffordAlgebra.even P, Commute z x) :
    ∃ c : L, z = algebraMap L (CliffordAlgebra P) c := by
  obtain ⟨n, P', hP', hn, ⟨e⟩⟩ :=
    TauCeti.CliffordAlgebra.exists_nonempty_algEquiv_even_of_finrank_pos hP hodd.pos
  have hneven : Even (Module.finrank L (Fin n → L)) := by
    rw [Module.finrank_fin_fun]
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hcen := CliffordAlgebra.isCentral_of_even_finrank hP' hneven
  have hmem : e ⟨z, hz⟩ ∈ Subalgebra.center L (CliffordAlgebra P') := by
    rw [Subalgebra.mem_center_iff]
    intro y
    obtain ⟨y', rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul]
    exact congrArg e (Subtype.ext (hc y' y'.2).eq.symm)
  obtain ⟨c, hc'⟩ := Algebra.mem_bot.mp (hcen.out hmem)
  refine ⟨c, ?_⟩
  have h2 : (⟨z, hz⟩ : CliffordAlgebra.even P) = algebraMap L _ c :=
    e.injective (by rw [AlgEquiv.commutes, hc'])
  exact congrArg Subtype.val h2

end OddCenter

section OddCenterG

/-- **Universally central points of `G` over a field are scalars in odd dimension.** For
`L ⊇ K` a field and `g ∈ G(L)` universally central, `g ∈ Lˣ` when `dim M` is odd. -/
theorem pointsMulEquiv_mem_range_scalarPoints_of_isCentralPoint (hQ : Q.Nondegenerate)
    (hodd : Odd (Module.finrank K M)) {L : Type} [Field L] [Algebra K L]
    (g : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K L))
    (hg : HopfAlgebra.IsCentralPoint g) :
    pointsMulEquiv Q (CommAlgCat.of K L) g ∈ (scalarPoints Q L).range := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let e := (pointsMulEquiv Q (CommAlgCat.of K L)).trans (pointsGroupEquiv Q L)
  set y := e g with hy
  have hcomm : ∀ h ∈ RealLocus.GSpin (Q.baseChange L),
      Commute (((y : (CliffordAlgebra (Q.baseChange L))ˣ)) : CliffordAlgebra (Q.baseChange L))
        ((h : (CliffordAlgebra (Q.baseChange L))ˣ) : CliffordAlgebra (Q.baseChange L)) := by
    intro h hh
    obtain ⟨p, hp⟩ := e.surjective ⟨h, hh⟩
    have h1 := hg (AlgHom.id K L) p
    have hid : AlgHom.mapValue (H := hopf Q) (AlgHom.id K L) g = g := by
      rw [AlgHom.mapValue_apply, AlgHom.id_comp, toConv_ofConv]
    rw [hid] at h1
    have h2 := h1.map e
    rw [hp] at h2
    exact (h2.map (RealLocus.GSpin (Q.baseChange L)).subtype).units_val
  have hQL : (Q.baseChange L).Nondegenerate := QuadraticForm.Nondegenerate.baseChange hQ
  have hoddL : Odd (Module.finrank L (L ⊗[K] M)) := by
    rwa [Module.finrank_baseChange]
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_commute_even hQL hoddL y.2.1
    (fun x hx => commute_of_mem_even_of_forall_GSpin hQL hcomm hx)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := (y : (CliffordAlgebra (Q.baseChange L))ˣ).ne_zero
    rw [hc, map_zero] at this
    exact this rfl
  refine ⟨Units.mk0 c hc0, ?_⟩
  apply (pointsGroupEquiv Q L).injective
  apply Subtype.ext; apply Units.ext
  change ((pointsGroupEquiv Q L (scalarPoints Q L (Units.mk0 c hc0)) :
    (CliffordAlgebra (Q.baseChange L))ˣ) : CliffordAlgebra (Q.baseChange L)) =
      ((y : (CliffordAlgebra (Q.baseChange L))ˣ) : CliffordAlgebra (Q.baseChange L))
  rw [hc, coe_pointsGroupEquiv, coe_scalarPoints, Units.val_mk0, AlgEquiv.commutes]

end OddCenterG

section OddIso

/-- **`ker(Ad) = Z(G)` scheme-theoretically in odd dimension.** The centre ideal is radical
(Cartier: the centre is reduced in characteristic `0`), so it suffices to compare
`K̄`-points (Nullstellensatz), where universally central points are scalars. -/
theorem kernelHopfIdeal_adSO_eq_centerDefiningIdeal (hQ : Q.Nondegenerate)
    (hv : ∃ v, Q v ≠ 0) (hodd : Odd (Module.finrank K M)) :
    CommHopfAlgCat.kernelHopfIdeal (adSOHom Q hQ hv) =
      CommHopfAlgCat.centerDefiningIdeal (hopf Q) := by
  refine le_antisymm ?_ (centerDefiningIdeal_le_kernelHopfIdeal_adSO hQ hv)
  intro x hx
  let Z := CommHopfAlgCat.centerDefiningIdeal (hopf Q)
  have hred : IsReduced (CommHopfAlgCat.centerCoordinateHopfAlgebra (hopf Q)) :=
    HopfIdeal.isReduced_quotient_of_charZero Z
  have hrad : Z.toIdeal.IsRadical := (Ideal.isRadical_iff_quotient_reduced _).mpr hred
  suffices h : x ∈ Z.toIdeal.radical from HopfIdeal.mem_toIdeal.mp (hrad.radical ▸ h)
  rw [mem_radical_iff_forall_algHom_apply_eq_zero (k := K) (K := AlgebraicClosure K)]
  intro f hf
  have hcen : HopfAlgebra.IsCentralPoint (toConv f :
      HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K (AlgebraicClosure K))) := by
    rw [← CommHopfAlgCat.mem_centerPointsSubgroup_iff]
    exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _ _ _).mpr hf
  have hsc := pointsMulEquiv_mem_range_scalarPoints_of_isCentralPoint hQ hodd _ hcen
  have h1 := (toConv_comp_adSO_eq_one_iff hQ hv _).mpr hsc
  rw [CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker] at h1
  exact h1 (HopfIdeal.mem_toIdeal.mpr hx)

/-- **`G^ad ≅ SO(V, Q)` in odd dimension**: the quotient map `SO(V, Q) → G^ad` (`adQuotHom`) is
an isomorphism, i.e. Tau Ceti's `centerQuotient` of `G` is `SO(V, Q)`. -/
theorem isIso_adQuotHom (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0)
    (hodd : Odd (Module.finrank K M)) : IsIso (adQuotHom Q hQ hv) := by
  have hiso := (hopfFT Q).isIso_liftCenterQuotient_of_faithfullyFlat (adSOHom Q hQ hv)
    (adSOHom_faithfullyFlat hQ hv) (kernelHopfIdeal_adSO_eq_centerDefiningIdeal hQ hv hodd)
  set l := FiniteTypeCommHopfAlgCat.liftCenterQuotient (H := hopfFT Q) (adSOHom Q hQ hv)
    (kernelHopfIdeal_adSO_eq_centerDefiningIdeal hQ hv hodd).le
  have hl : l ≫ (hopfFT Q).centerQuotientι = adSOHom Q hQ hv :=
    FiniteTypeCommHopfAlgCat.liftCenterQuotient_comp_centerQuotientι _ _
  have hcomp : (adQuotHom Q hQ hv ≫ l) ≫ (hopfFT Q).centerQuotientι =
      𝟙 _ ≫ (hopfFT Q).centerQuotientι := by
    rw [Category.assoc, hl, adQuotHom_comp_adSOHom, Category.id_comp]
  have hinv : adQuotHom Q hQ hv ≫ l = 𝟙 _ := by
    ext x
    apply (hopfFT Q).faithfullyFlat_centerQuotientι.injective
    exact congrArg (fun φ => φ.hom x) hcomp
  refine ⟨⟨l, hinv, ?_⟩⟩
  rw [← cancel_mono l, Category.assoc, hinv, Category.comp_id, Category.id_comp]

end OddIso

section EvenCenter

/-- **Universally central points of `G` in even dimension: `Z(G)(L) ⊆ L + L ω`.** For `L ⊇ K` a
field, `g ∈ G(L)` universally central, and any anisotropic orthogonal basis `l` of `L ⊗ M` (as a
list) of even length with volume element `ω = ∏ ι(lᵢ)`, the image of `g` in `C(Q_L)` is
`a + b ω` (Tau Ceti: the centre of `C⁺` in even dimension is `L + L ω`). -/
theorem exists_eq_add_smul_volume_of_isCentralPoint (hQ : Q.Nondegenerate) {L : Type} [Field L]
    [Algebra K L] (g : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K L))
    (hg : HopfAlgebra.IsCentralPoint g) {l : List (L ⊗[K] M)}
    (hl : l.Pairwise (Q.baseChange L).IsOrtho) (hlen : Even l.length)
    (hspan : Submodule.span L {x | x ∈ l} = ⊤) (hQl : ∀ v ∈ l, Q.baseChange L v ≠ 0) :
    ∃ a b : L, (((pointsGroupEquiv Q L (pointsMulEquiv Q (CommAlgCat.of K L) g) :
        (CliffordAlgebra (Q.baseChange L))ˣ)) : CliffordAlgebra (Q.baseChange L)) =
      algebraMap L _ a + b • (l.map (CliffordAlgebra.ι (Q.baseChange L))).prod := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let e := (pointsMulEquiv Q (CommAlgCat.of K L)).trans (pointsGroupEquiv Q L)
  set y := e g with hy
  have hcomm : ∀ h ∈ RealLocus.GSpin (Q.baseChange L),
      Commute (((y : (CliffordAlgebra (Q.baseChange L))ˣ)) : CliffordAlgebra (Q.baseChange L))
        ((h : (CliffordAlgebra (Q.baseChange L))ˣ) : CliffordAlgebra (Q.baseChange L)) := by
    intro h hh
    obtain ⟨p, hp⟩ := e.surjective ⟨h, hh⟩
    have h1 := hg (AlgHom.id K L) p
    have hid : AlgHom.mapValue (H := hopf Q) (AlgHom.id K L) g = g := by
      rw [AlgHom.mapValue_apply, AlgHom.id_comp, toConv_ofConv]
    rw [hid] at h1
    have h2 := h1.map e
    rw [hp] at h2
    exact (h2.map (RealLocus.GSpin (Q.baseChange L)).subtype).units_val
  have hQL : (Q.baseChange L).Nondegenerate := QuadraticForm.Nondegenerate.baseChange hQ
  have hcen : (⟨_, y.2.1⟩ : CliffordAlgebra.even (Q.baseChange L)) ∈
      Subalgebra.center L (CliffordAlgebra.even (Q.baseChange L)) := by
    rw [Subalgebra.mem_center_iff]
    intro z
    exact Subtype.ext (commute_of_mem_even_of_forall_GSpin hQL hcomm z.2).eq.symm
  exact (CliffordAlgebra.mem_center_even_iff_exists_eq_add_smul_volume hl hlen hspan hQl).mp hcen

end EvenCenter


end FaithfullyFlat

/-! ### Reductions of SV2 and SV3 from `G^ad` to `SO(V, Q)` and to `G` -/

section ShimuraReductions

open TauCeti

local notation "S₀" => _root_.CommHopfAlgCat.of ℝ DeligneTorus.S

variable {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] {Q : QuadraticForm ℚ M}

/-- **SV2 for `G^ad` reduces to `SO(V, Q)` in odd dimension**: for any `h : 𝕊 → G_ℝ`, the Cartan
condition at `i` for `𝕊 → G_ℝ → G^ad_ℝ` is the one for `𝕊 → G_ℝ → SO(V, Q)_ℝ`. -/
theorem isCartanInvolutionAtI_centerQuotientι_iff (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0)
    (hodd : Odd (Module.finrank ℚ M))
    (h : CommHopfAlgCat.baseChange (K := ℝ) (hopf Q) ⟶ S₀) :
    DeligneTorus.IsCartanInvolutionAtI
        (CommHopfAlgCat.baseChangeMap (K := ℝ) (hopfFT Q).centerQuotientι ≫ h) ↔
      DeligneTorus.IsCartanInvolutionAtI
        (CommHopfAlgCat.baseChangeMap (K := ℝ) (adSOHom Q hQ hv) ≫ h) := by
  have := isIso_adQuotHom hQ hv hodd
  let e := (CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)).mapIso (asIso (adQuotHom Q hQ hv))
  have hcomp : CommHopfAlgCat.baseChangeMap (K := ℝ) (hopfFT Q).centerQuotientι =
      e.hom ≫ CommHopfAlgCat.baseChangeMap (K := ℝ) (adSOHom Q hQ hv) := by
    rw [← adQuotHom_comp_adSOHom hQ hv]
    exact (CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)).map_comp _ _
  rw [hcomp, Category.assoc, DeligneTorus.IsCartanInvolutionAtI.iso_hom_comp_iff]

/-- **SV3 for `G^ad` reduces to quotients of `G`**: `h` is nontrivial on every nontrivial rational
quotient of `G^ad` as soon as it is nontrivial on every nontrivial rational quotient of `G`
(a quotient of `G^ad` is a quotient of `G`, composing with the faithfully flat projection). -/
theorem isNontrivialOnRationalQuotients_centerQuotientι
    (h : CommHopfAlgCat.baseChange (K := ℝ) (hopf Q) ⟶ S₀)
    (H : ∀ (Q' : FiniteTypeCommHopfAlgCat.{0, 0} ℚ) (F : Q'.obj ⟶ hopf Q),
      Function.Injective F.hom → HopfIdeal.augmentation ℚ Q'.obj ≠ ⊥ →
      CommHopfAlgCat.baseChangeMap (K := ℝ) F ≫ h ≠
        _root_.CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom ℝ S₀).comp
          (Bialgebra.counitBialgHom ℝ (CommHopfAlgCat.baseChange (K := ℝ) Q'.obj)))) :
    Shimura.IsNontrivialOnRationalQuotients
      (CommHopfAlgCat.baseChangeMap (K := ℝ) (hopfFT Q).centerQuotientι ≫ h) := by
  constructor
  intro Q' f hf hQ'
  have hinj : Function.Injective (f ≫ (hopfFT Q).centerQuotientι).hom := by
    intro x y hxy
    exact hf.injective ((hopfFT Q).faithfullyFlat_centerQuotientι.injective hxy)
  have := H Q' (f ≫ (hopfFT Q).centerQuotientι) hinj hQ'
  rwa [show CommHopfAlgCat.baseChangeMap (K := ℝ) (f ≫ (hopfFT Q).centerQuotientι) =
      CommHopfAlgCat.baseChangeMap (K := ℝ) f ≫
        CommHopfAlgCat.baseChangeMap (K := ℝ) (hopfFT Q).centerQuotientι from
      (CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)).map_comp _ _, Category.assoc] at this

end ShimuraReductions

/-! ### SV2 core: compactness of the twisted real form of `SO(V, Q)` -/

section SV2Core

open Matrix

variable {n : ℕ}

/-- If `Mᴴ P M = P` with `P = C Cᵀ` real, `C` invertible, then `M` lies in the compact conjugate
of the unitary group. -/
theorem exists_isCompact_of_posDef (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) :
    ∃ K : Set (GL (Fin n) ℂ), IsCompact K ∧ ∀ M : GL (Fin n) ℂ,
      (M : Matrix (Fin n) (Fin n) ℂ)ᴴ * P.map (algebraMap ℝ ℂ) * M = P.map (algebraMap ℝ ℂ) →
        M ∈ K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Set.univ, ?_, fun _ _ => trivial⟩
    exact Set.Finite.isCompact (Set.toFinite _)
  obtain ⟨C, -, hC, -⟩ :=
    Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq_and_apply_eq_zero hP ⟨0, hn⟩
  let E : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) C
  let T : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.inverseTranspose E
  refine ⟨(fun U => T * U * T⁻¹) '' (unitarySubgroup (GL (Fin n) ℂ) : Set (GL (Fin n) ℂ)),
    Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.image (by fun_prop), fun M hM => ?_⟩
  refine ⟨T⁻¹ * M * T, ?_, by group⟩
  rw [SetLike.mem_coe, TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup,
    Matrix.mem_unitaryGroup_iff']
  have hE : (E : Matrix (Fin n) (Fin n) ℂ) = (C : Matrix (Fin n) (Fin n) ℝ).map (algebraMap ℝ ℂ) :=
    rfl
  have hEstar : (E : Matrix (Fin n) (Fin n) ℂ)ᴴ = (E : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
    ext i j
    simp [hE, Matrix.conjTranspose_apply]
  have hPE : P.map (algebraMap ℝ ℂ) = (E : Matrix (Fin n) (Fin n) ℂ) * (E : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
    rw [hE, ← hC, Matrix.map_mul, Matrix.transpose_map]
  set X : Matrix (Fin n) (Fin n) ℂ := ((T⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) with hXdef
  set Y : Matrix (Fin n) (Fin n) ℂ := ((T : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) with hYdef
  have hXY : X * Y = 1 := by rw [hXdef, hYdef, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hX : X = (E : Matrix (Fin n) (Fin n) ℂ)ᵀ := Matrix.GeneralLinearGroup.coe_inv_inverseTranspose E
  have hXX : Xᴴ * X = P.map (algebraMap ℝ ℂ) := by
    have hET : ((E : Matrix (Fin n) (Fin n) ℂ)ᵀ)ᴴ = E := by
      ext i j
      have := congrFun (congrFun hEstar j) i
      simpa [Matrix.conjTranspose_apply] using this
    rw [hX, hPE, hET]
  have hval : ((T⁻¹ * M * T : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = X * M * Y := rfl
  rw [hval, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc Yᴴ * ((M : Matrix (Fin n) (Fin n) ℂ)ᴴ * Xᴴ) * (X * M * Y)
      = Yᴴ * ((M : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Xᴴ * X) * M) * Y := by
        simp only [Matrix.mul_assoc]
    _ = Yᴴ * Xᴴ * (X * Y) := by rw [hXX, hM, ← hXX]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [← Matrix.conjTranspose_mul, hXY, Matrix.conjTranspose_one, Matrix.one_mul]


/-- The Gram matrix `C + Cᵀ` of the polar form of `q`, read in `A`. -/
noncomputable def gramMat {R : Type} [CommRing R] (q : QuadraticForm R (Fin n → R)) (A : Type)
    [CommRing A] [Algebra R A] : Matrix (Fin n) (Fin n) A :=
  (QuadraticForm.coefficientMatrix q (Pi.basisFun R (Fin n)) +
    (QuadraticForm.coefficientMatrix q (Pi.basisFun R (Fin n)))ᵀ).map (algebraMap R A)

/-- An isometry of `q_A` preserves the Gram matrix of the polar form. -/
theorem transpose_mul_gramMat_mul {R : Type} [CommRing R] {q : QuadraticForm R (Fin n → R)}
    {A : Type} [CommRing A] [Algebra R A] {g : GL (Fin n) A}
    (hg : g ∈ TauCeti.QuadraticOrthogonal.pointsSubgroup R n q A) :
    (g : Matrix (Fin n) (Fin n) A)ᵀ * gramMat q A * g = gramMat q A := by
  rw [TauCeti.QuadraticOrthogonal.mem_pointsSubgroup_iff_isAltMod, Matrix.isAltMod_iff] at hg
  set C' := (QuadraticForm.coefficientMatrix q (Pi.basisFun R (Fin n))).map (algebraMap R A)
  have hG : gramMat q A = C' + C'ᵀ := by
    rw [gramMat, Matrix.map_add _ (map_add _), Matrix.transpose_map]
  have key : (g : Matrix (Fin n) (Fin n) A)ᵀ * (C' + C'ᵀ) * (g : Matrix (Fin n) (Fin n) A) =
      (g : Matrix (Fin n) (Fin n) A)ᵀ * C' * (g : Matrix (Fin n) (Fin n) A) +
        ((g : Matrix (Fin n) (Fin n) A)ᵀ * C' * (g : Matrix (Fin n) (Fin n) A))ᵀ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [hG, key]
  ext i j
  have h := hg.2 i j
  rw [Ideal.mem_bot] at h
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply] at h ⊢
  linear_combination h

/-- **The twisted condition gives an invariant hermitian form.** If `M` preserves the symmetric
form `G`, and `M̄ = S M S` for a real isometry `S` of `G` with `S² = 1`, then `M` preserves the
hermitian form `G S`. -/
theorem conjTranspose_mul_gram_mul_eq (G S : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hS : Sᵀ * G * S = G) (hSS : S * S = 1)
    (hM : Mᵀ * G.map (algebraMap ℝ ℂ) * M = G.map (algebraMap ℝ ℂ))
    (htw : M.map star = S.map (algebraMap ℝ ℂ) * M * S.map (algebraMap ℝ ℂ)) :
    Mᴴ * (G.map (algebraMap ℝ ℂ) * S.map (algebraMap ℝ ℂ)) * M =
      G.map (algebraMap ℝ ℂ) * S.map (algebraMap ℝ ℂ) := by
  set Gc := G.map (algebraMap ℝ ℂ)
  set Sc := S.map (algebraMap ℝ ℂ)
  have hS' : Scᵀ * Gc * Sc = Gc := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hS]
  have hSS' : Sc * Sc = 1 := by
    rw [← Matrix.map_mul, hSS, Matrix.map_one _ (map_zero _) (map_one _)]
  have hMH : Mᴴ = Scᵀ * Mᵀ * Scᵀ := by
    have h1 : Mᴴ = (M.map star)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [h1, htw, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  calc Mᴴ * (Gc * Sc) * M = Scᵀ * (Mᵀ * (Scᵀ * Gc * Sc) * M) := by
        rw [hMH]; simp only [Matrix.mul_assoc]
    _ = Scᵀ * Gc * (Sc * Sc) := by rw [hS', hM, hSS', Matrix.mul_one]
    _ = Gc * Sc := by rw [← Matrix.mul_assoc, hS']


end SV2Core

section SV2Hopf

open CategoryTheory TauCeti WithConv
open scoped TauCeti.PointTopology TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (Q : QuadraticForm ℚ V)

local notation "soR" => TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (soHopf Q)

/-- The matrix of a point of `SO(V, Q)_ℝ` with values in a real algebra `A`. -/
noncomputable def soMat (A : Type) [CommRing A] [Algebra ℝ A] [Algebra ℚ A] [IsScalarTower ℚ ℝ A] :
    HopfAlgebra.points (R := ℝ) (H := soR) (CommAlgCat.of ℝ A) →* GL (Fin (dim ℚ V)) A :=
  (TauCeti.QuadraticOrthogonal.detKernelPointsSubgroup ℚ (dim ℚ V) (coordForm Q) A).subtype.comp
    ((TauCeti.QuadraticOrthogonal.detKernelPointsMulEquiv ℚ (dim ℚ V) (coordForm Q) A).toMonoidHom.comp
      ((TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := soHopf Q) (R := A)).symm.toMonoidHom :
        WithConv (ℝ ⊗[ℚ] soHopf Q →ₐ[ℝ] A) →* _))

theorem soMat_apply (A : Type) [CommRing A] [Algebra ℝ A] [Algebra ℚ A] [IsScalarTower ℚ ℝ A]
    (p : HopfAlgebra.points (R := ℝ) (H := soR) (CommAlgCat.of ℝ A)) :
    soMat Q A p = ((TauCeti.QuadraticOrthogonal.detKernelPointsMulEquiv ℚ (dim ℚ V) (coordForm Q) A
      ((TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := soHopf Q) (R := A)).symm p)) :
        GL (Fin (dim ℚ V)) A) := rfl

theorem soMat_mem (A : Type) [CommRing A] [Algebra ℝ A] [Algebra ℚ A] [IsScalarTower ℚ ℝ A]
    (p : HopfAlgebra.points (R := ℝ) (H := soR) (CommAlgCat.of ℝ A)) :
    soMat Q A p ∈ TauCeti.QuadraticOrthogonal.pointsSubgroup ℚ (dim ℚ V) (coordForm Q) A :=
  ((TauCeti.QuadraticOrthogonal.mem_detKernelPointsSubgroup_iff _).1 (Subtype.prop _)).1

/-- Naturality of `soMat` in the value algebra. -/
theorem soMat_mapValue {A B : Type} [CommRing A] [Algebra ℝ A] [Algebra ℚ A] [IsScalarTower ℚ ℝ A]
    [CommRing B] [Algebra ℝ B] [Algebra ℚ B] [IsScalarTower ℚ ℝ B] (φ : A →ₐ[ℝ] B)
    (p : HopfAlgebra.points (R := ℝ) (H := soR) (CommAlgCat.of ℝ A)) :
    soMat Q B (AlgHom.mapValue (H := soR) φ p) =
      Matrix.GeneralLinearGroup.map (φ : A →+* B) (soMat Q A p) := by
  rw [soMat_apply, soMat_apply]
  erw [AlgHom.baseChangePointsMulEquiv_symm_mapValue]
  rw [TauCeti.QuadraticOrthogonal.coe_detKernelPointsMulEquiv_mapValue]
  rfl

theorem continuous_baseChangePointsMulEquiv :
    Continuous fun y : WithConv (soHopf Q →ₐ[ℚ] ℂ) =>
      ((TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := soHopf Q) (R := ℂ)) y).ofConv := by
  refine PointTopology.continuous_iff.2 fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    simp only [AlgHom.baseChangePointsMulEquiv_apply_ofConv, AlgHom.liftEquiv_tmul]
    exact (PointTopology.continuous_eval_ofConv a).const_smul s
  | add x y hx hy => simp only [map_add]; exact hx.add hy

theorem isClosedEmbedding_detKernelPoints :
    Topology.IsClosedEmbedding fun y : WithConv (soHopf Q →ₐ[ℚ] ℂ) =>
      ((TauCeti.QuadraticOrthogonal.detKernelPointsMulEquiv ℚ (dim ℚ V) (coordForm Q) ℂ y :
        TauCeti.QuadraticOrthogonal.detKernelPointsSubgroup ℚ (dim ℚ V) (coordForm Q) ℂ) :
          GL (Fin (dim ℚ V)) ℂ) := by
  have h := TauCeti.GeneralLinear.isHomeomorph_hopfIdealPointsSubgroupMulEquiv (k := ℚ) (R := ℂ)
    (dim ℚ V) (TauCeti.QuadraticOrthogonal.detKernelHopfIdeal ℚ (dim ℚ V) (coordForm Q))
  have hc := TauCeti.GeneralLinear.isClosed_hopfIdealPointsSubgroup (k := ℚ) (R := ℂ)
    (dim ℚ V) (TauCeti.QuadraticOrthogonal.detKernelHopfIdeal ℚ (dim ℚ V) (coordForm Q))
  exact hc.isClosedEmbedding_subtypeVal.comp h.homeomorph.isClosedEmbedding

theorem isClosed_twistedRealPoints {H : _root_.CommHopfAlgCat ℝ} (θ : H ≅ H) :
    IsClosed (twistedRealPoints θ) := by
  have : twistedRealPoints θ = ⋂ h : H, {p : H →ₐ[ℝ] ℂ | p h = star (p (θ.hom.hom h))} := by
    ext p; simp
  rw [this]
  exact isClosed_iInter fun h =>
    isClosed_eq (PointTopology.continuous_eval h) (PointTopology.continuous_eval _).star


theorem soMat_injective (A : Type) [CommRing A] [Algebra ℝ A] [Algebra ℚ A] [IsScalarTower ℚ ℝ A] :
    Function.Injective (soMat Q A) := by
  intro p q h
  rw [soMat_apply, soMat_apply] at h
  exact (TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := soHopf Q) (R := A)).symm.injective
    ((TauCeti.QuadraticOrthogonal.detKernelPointsMulEquiv ℚ (dim ℚ V) (coordForm Q) A).injective
      (Subtype.ext h))

/-- **`soMat` of `Ad ∘ P` is the matrix of `Ad(P)`**, for a point `P` of `G_ℝ` (`Q` nondegenerate
with an anisotropic vector). -/
theorem soMat_mapPoints_adSO (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0) (A : Type) [CommRing A]
    [Algebra ℝ A] [Algebra ℚ A] [IsScalarTower ℚ ℝ A]
    (P : HopfAlgebra.points (R := ℝ) (H := TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (hopf Q))
      (CommAlgCat.of ℝ A)) :
    soMat Q A (toConv (P.ofConv.comp
        ((TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adSOHom Q hQ hv)).hom :
          TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (soHopf Q) →ₐ[ℝ]
            TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (hopf Q)))) =
      adMat Q A (pointsMulEquiv Q (CommAlgCat.of ℚ A)
        ((TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := hopf Q) (R := A)).symm P)) := by
  rw [soMat_apply, ← detKernelPointsMulEquiv_adSOPointsHom hQ hv, ← toConv_comp_adSO hQ hv]
  congr 3

/-- **The Gram matrix computes the polar form in coordinates**: `eA w ⬝ G (eA w') = B(w, w')` for
`B = polar (Q.baseChange A)`. -/
theorem dotProduct_gramMat_mulVec_eA (A : Type) [CommRing A] [Algebra ℚ A] (w w' : A ⊗[ℚ] V) :
    eA ℚ V A w ⬝ᵥ (gramMat (coordForm Q) A *ᵥ eA ℚ V A w') = QuadraticMap.polar (Q.baseChange A) w w' := by
  set C' := (QuadraticForm.coefficientMatrix (coordForm Q) (Pi.basisFun ℚ (Fin (dim ℚ V)))).map
    (algebraMap ℚ A)
  have hG : gramMat (coordForm Q) A = C' + C'ᵀ := by
    rw [gramMat, Matrix.map_add _ (map_add _), Matrix.transpose_map]
  have hpol : ∀ x y : Fin (dim ℚ V) → A, x ⬝ᵥ (gramMat (coordForm Q) A *ᵥ y) =
      QuadraticMap.polar (QuadraticForm.baseChangeForm (coordForm Q) A) x y := by
    intro x y
    have hT : x ⬝ᵥ (C'ᵀ *ᵥ y) = y ⬝ᵥ (C' *ᵥ x) := by
      rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
    simp only [QuadraticMap.polar, QuadraticForm.baseChangeForm_apply, hG, Matrix.add_mulVec,
      dotProduct_add, hT, Matrix.mulVec_add, add_dotProduct]
    ring
  rw [hpol, QuadraticMap.polar, QuadraticMap.polar, ← map_add, baseChangeForm_eA, baseChangeForm_eA,
    baseChangeForm_eA]

/-- **Positivity criterion for SV2.** If `Ad(g)² = 1` and `w ↦ -B(w, Ad(g) w)` is positive
definite on `ℝ ⊗ V`, then the real matrix `-G S` (`S` the matrix of `Ad(g)`) is positive
definite. -/
theorem posDef_neg_gramMat_mul_adMat (g : pointsGroup Q ℝ)
    (hSS : adMat Q ℝ g * adMat Q ℝ g = 1)
    (hpos : ∀ w : ℝ ⊗[ℚ] V, w ≠ 0 →
      0 < -QuadraticMap.polar (Q.baseChange ℝ) w
        (((adPoints Q ℝ g : TauCeti.QuadraticMap.orthogonalGroup (Q.baseChange ℝ)) :
          (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] (ℝ ⊗[ℚ] V)) w)) :
    (-(gramMat (coordForm Q) ℝ *
      ((adMat Q ℝ g : GL (Fin (dim ℚ V)) ℝ) : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ))).PosDef := by
  set S : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ :=
    ((adMat Q ℝ g : GL (Fin (dim ℚ V)) ℝ) : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ)
  set G := gramMat (coordForm Q) ℝ
  have hS : Sᵀ * G * S = G := transpose_mul_gramMat_mul (adMat_mem g)
  have hSS' : S * S = 1 := by
    simp only [S]; rw [← Units.val_mul, hSS, Units.val_one]
  have hGt : Gᵀ = G := by
    simp only [G, gramMat]
    rw [← Matrix.transpose_map, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hSG : Sᵀ * G = G * S := by
    calc Sᵀ * G = Sᵀ * G * (S * S) := by rw [hSS', Matrix.mul_one]
      _ = G * S := by rw [← Matrix.mul_assoc, hS]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
      Matrix.transpose_mul, hGt, hSG]
  · obtain ⟨w, rfl⟩ := (eA ℚ V ℝ).surjective x
    have hw : w ≠ 0 := by rintro rfl; exact hx (map_zero _)
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
      show S *ᵥ eA ℚ V ℝ w = eA ℚ V ℝ (((adPoints Q ℝ g : TauCeti.QuadraticMap.orthogonalGroup
        (Q.baseChange ℝ)) : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] (ℝ ⊗[ℚ] V)) w) from mulVec_adMat g w,
      dotProduct_gramMat_mulVec_eA]
    exact hpos w hw

theorem gramMat_complex {n : ℕ} {R : Type} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
    (q : QuadraticForm R (Fin n → R)) :
    gramMat q ℂ = (gramMat q ℝ).map (algebraMap ℝ ℂ) := by
  rw [gramMat, gramMat, Matrix.map_map, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]

/-- **SV2 core for `SO(V, Q)`.** Let `g` be a real point of `SO(V, Q)_ℝ` with `g² = 1` whose
matrix `S` makes `-G S` positive definite, for `G` the Gram matrix of the polar form. Then inner
conjugation by `g` is a Cartan involution: its twisted real points `{T : T̄ = S T S}` preserve the
positive definite hermitian form `-G S`, so they lie in a conjugate of the unitary group. -/
theorem isCartanInvolution_innerConjugationIso_of_posDef
    (g : HopfAlgebra.points (R := ℝ) (H := soR) (CommAlgCat.of ℝ ℝ)) (hg : g * g = 1)
    (hP : (-(gramMat (coordForm Q) ℝ * (soMat Q ℝ g : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ))).PosDef) :
    IsCartanInvolution ((soR).innerConjugationIso g) := by
  rw [isCartanInvolution_iff_isCompact]
  refine ⟨?_, ?_⟩
  · rw [← Iso.trans_hom, ← _root_.CommHopfAlgCat.innerConjugationIso_mul, hg,
      _root_.CommHopfAlgCat.innerConjugationIso_one, Iso.refl_hom]
  set S : GL (Fin (dim ℚ V)) ℝ := soMat Q ℝ g with hSdef
  set G := gramMat (coordForm Q) ℝ
  obtain ⟨K, hK, hKmem⟩ := exists_isCompact_of_posDef _ hP
  have hcpt := ((isClosedEmbedding_detKernelPoints Q).isCompact_preimage hK).image
    (continuous_baseChangePointsMulEquiv Q)
  refine hcpt.of_isClosed_subset (isClosed_twistedRealPoints _) ?_
  intro p hp
  refine ⟨(TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := soHopf Q)
    (R := ℂ)).symm (toConv p), ?_, by simp⟩
  apply hKmem
  change ((soMat Q ℂ (toConv p) : GL (Fin (dim ℚ V)) ℂ) : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ)ᴴ * _ *
    ((soMat Q ℂ (toConv p) : GL (Fin (dim ℚ V)) ℂ) : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ) = _
  set Mx := soMat Q ℂ (toConv p)
  -- The twisted-real equation `S Mx S⁻¹ = M̄x`.
  have key : toConv (p.comp (HopfAlgebra.pointConjugationAlgHom g)) =
      AlgHom.mapValue (H := soR) (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) (toConv p) := by
    rw [mem_twistedRealPoints_iff_comp_eq] at hp
    rw [AlgHom.mapValue_apply, ofConv_toConv, ← hp]
    congr 2
  rw [HopfAlgebra.comp_pointConjugationAlgHom] at key
  have key2 := congrArg (soMat Q ℂ) key
  set a := AlgHom.mapValue (H := soR) (Algebra.ofId ℝ ℂ) g with ha
  have hinv : soMat Q ℂ a⁻¹ = (soMat Q ℂ a)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
  rw [map_mul, map_mul, hinv, ha, soMat_mapValue, soMat_mapValue] at key2
  have hSS : (S : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ) * (S : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ) = 1 := by
    rw [← Units.val_mul, hSdef, ← map_mul, hg, map_one, Units.val_one]
  have hSinv : (Matrix.GeneralLinearGroup.map (Algebra.ofId ℝ ℂ : ℝ →+* ℂ) S)⁻¹ =
      Matrix.GeneralLinearGroup.map (Algebra.ofId ℝ ℂ : ℝ →+* ℂ) S := by
    rw [← map_inv, show S⁻¹ = S from inv_eq_of_mul_eq_one_left (Units.ext hSS)]
  rw [hSinv] at key2
  have htw := congrArg (fun T : GL (Fin (dim ℚ V)) ℂ => (T : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ)) key2
  simp only [Units.val_mul] at htw
  have hcore := conjTranspose_mul_gram_mul_eq G S (Mx : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ)
    (transpose_mul_gramMat_mul (soMat_mem Q ℝ g)) hSS
    (by rw [← gramMat_complex]; exact transpose_mul_gramMat_mul (soMat_mem Q ℂ _))
    (by
      have h1 : (Mx : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ).map star =
          ((Matrix.GeneralLinearGroup.map ((Complex.conjAe : ℂ →ₐ[ℝ] ℂ) : ℂ →+* ℂ) Mx :
            GL (Fin (dim ℚ V)) ℂ) : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ) := rfl
      rw [h1, ← htw]
      rfl)
  rw [Matrix.map_neg _ (map_neg _), Matrix.map_mul, Matrix.mul_neg, Matrix.neg_mul, hcore]


end SV2Hopf

/-! ### SV3 core: conjugates of `J` generate `GSpin` in dimension `≥ 5` -/

section SV3Generic

open QuadraticMap Module

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}

variable (Q) in
/-- `w ↦ -ρ_v(w) = (B(v,w)/Q(v)) v - w`: conjugation by the anisotropic vector `v` on vectors. -/
noncomputable def cv (v w : V) : V := (polar Q v w / Q v) • v - w

theorem ι_mul_ι_mul_ι_eq_cv {v : V} (hv : Q v ≠ 0) (w : V) :
    ι Q v * ι Q w * ι Q v = Q v • ι Q (cv Q v w) := by
  rw [ι_mul_ι_mul_ι, cv, ← map_smul, smul_sub, smul_smul, mul_div_cancel₀ _ hv]

theorem quad_add_eq (x y : V) : Q (x + y) = Q x + Q y + polar Q x y := by
  rw [polar]; ring

theorem quad_sub_eq (x y : V) : Q (x - y) = Q x + Q y - polar Q x y := by
  have h := quad_add_eq (Q := Q) x (-y)
  rw [← sub_eq_add_neg, QuadraticMap.map_neg, polar_neg_right] at h
  rw [h]; ring

theorem cv_apply_self_eq {v w : V} (hv : Q v ≠ 0) : Q (cv Q v w) = Q w := by
  rw [cv, quad_sub_eq, QuadraticMap.map_smul, polar_smul_left]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem polar_cv_cv {v : V} (hv : Q v ≠ 0) (w w' : V) :
    polar Q (cv Q v w) (cv Q v w') = polar Q w w' := by
  simp only [cv, polar_sub_left, polar_sub_right, polar_smul_left, polar_smul_right, polar_self,
    smul_eq_mul, nsmul_eq_mul, polar_comm Q w v]
  field_simp
  ring

theorem cv_neg (v w : V) : cv Q v (-w) = -cv Q v w := by
  rw [cv, cv, polar_neg_right, neg_div, neg_smul, neg_sub_neg, neg_sub]

theorem cv_of_polar_eq_zero {v z : V} (h : polar Q v z = 0) : cv Q v z = -z := by
  rw [cv, h, zero_div, zero_smul, zero_sub]

variable [Invertible (2 : F)]

/-- **One reflection moves a unit vector to `±` another**, fixing (up to sign) their common
orthogonal complement. -/
theorem exists_cv_eq {a b : V} (ha : Q a = 1) (hb : Q b = 1) :
    ∃ v, Q v ≠ 0 ∧ (cv Q v a = b ∨ cv Q v a = -b) ∧
      ∀ z, polar Q a z = 0 → polar Q b z = 0 → cv Q v z = -z := by
  have hpa : polar Q a a = 2 := by rw [polar_self, ha]; norm_num
  have h4 : Q (a + b) + Q (a - b) = 4 := by
    rw [quad_add_eq, quad_sub_eq, ha, hb]; ring
  have h2 : (2 : F) ≠ 0 := Invertible.ne_zero 2
  have h4' : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  by_cases hab : Q (a + b) = 0
  · have hv : Q (a - b) ≠ 0 := by rw [hab, zero_add] at h4; rw [h4]; exact h4'
    refine ⟨a - b, hv, Or.inr ?_, fun z hz1 hz2 => cv_of_polar_eq_zero (by
      rw [polar_sub_left, hz1, hz2, sub_zero])⟩
    have hp : polar Q (a - b) a = Q (a - b) := by
      rw [polar_sub_left, hpa, quad_sub_eq, ha, hb, polar_comm]; ring
    rw [cv, hp, div_self hv, one_smul]; abel
  · refine ⟨a + b, hab, Or.inl ?_, fun z hz1 hz2 => cv_of_polar_eq_zero (by
      rw [polar_add_left, hz1, hz2, add_zero])⟩
    have hp : polar Q (a + b) a = Q (a + b) := by
      rw [polar_add_left, hpa, quad_add_eq, ha, hb, polar_comm]; ring
    rw [cv, hp, div_self hab, one_smul]; abel


omit [Invertible (2 : F)] in
/-- **Conjugating `ι f₁ ι f₂` by the pair `ι v₂ ι v₁`** applies `cv v₂ ∘ cv v₁` to both vectors. -/
theorem pair_conj_eq {v₁ v₂ : V} (h₁ : Q v₁ ≠ 0) (h₂ : Q v₂ ≠ 0) (g : (CliffordAlgebra Q)ˣ)
    (hg : (g : CliffordAlgebra Q) = ι Q v₂ * ι Q v₁) (f₁ f₂ : V) :
    (g : CliffordAlgebra Q) * (ι Q f₁ * ι Q f₂) * ((g⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      ι Q (cv Q v₂ (cv Q v₁ f₁)) * ι Q (cv Q v₂ (cv Q v₁ f₂)) := by
  set c : F := Q v₁ * Q v₂
  have hc : c ≠ 0 := mul_ne_zero h₁ h₂
  set P := ι Q v₂ * ι Q v₁
  set P' := ι Q v₁ * ι Q v₂
  have hPP' : P * P' = algebraMap F _ c := by
    simp only [P, P', c]
    rw [mul_assoc, ← mul_assoc (ι Q v₁), ι_sq_scalar, Algebra.left_comm, ι_sq_scalar, ← map_mul,
      mul_comm]
  have hP'P : P' * P = algebraMap F _ c := by
    simp only [P, P', c]
    rw [mul_assoc, ← mul_assoc (ι Q v₂), ι_sq_scalar, Algebra.left_comm, ι_sq_scalar, ← map_mul,
      mul_comm]
  have hk (w : V) : P * ι Q w * P' = algebraMap F _ c * ι Q (cv Q v₂ (cv Q v₁ w)) := by
    simp only [P, P', c]
    calc ι Q v₂ * ι Q v₁ * ι Q w * (ι Q v₁ * ι Q v₂)
        = ι Q v₂ * (ι Q v₁ * ι Q w * ι Q v₁) * ι Q v₂ := by simp only [mul_assoc]
      _ = Q v₁ • (ι Q v₂ * ι Q (cv Q v₁ w) * ι Q v₂) := by
          rw [ι_mul_ι_mul_ι_eq_cv h₁, mul_smul_comm, smul_mul_assoc]
      _ = _ := by
          rw [ι_mul_ι_mul_ι_eq_cv h₂, smul_smul, Algebra.smul_def, mul_comm (Q v₁)]
  have hginv : ((g⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = algebraMap F _ c⁻¹ * P' := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hg, Algebra.left_comm, hPP', ← map_mul, inv_mul_cancel₀ hc, map_one]
  set X := P * (ι Q f₁ * ι Q f₂) * P'
  have hX : algebraMap F _ c * X = algebraMap F _ c *
      (algebraMap F _ c * (ι Q (cv Q v₂ (cv Q v₁ f₁)) * ι Q (cv Q v₂ (cv Q v₁ f₂)))) := by
    have e1 : (P * ι Q f₁ * P') * (P * ι Q f₂ * P') = algebraMap F _ c * X := by
      calc (P * ι Q f₁ * P') * (P * ι Q f₂ * P') = P * ι Q f₁ * (P' * P) * ι Q f₂ * P' := by
            simp only [mul_assoc]
        _ = algebraMap F _ c * X := by
            rw [hP'P]; simp only [X, mul_assoc, Algebra.commutes c]
    rw [← e1, hk, hk]
    rw [mul_assoc, ← mul_assoc (ι Q _), ← Algebra.commutes c, mul_assoc, ← mul_assoc]
  have hX' : X = algebraMap F _ c * (ι Q (cv Q v₂ (cv Q v₁ f₁)) * ι Q (cv Q v₂ (cv Q v₁ f₂))) := by
    have hu : IsUnit (algebraMap F (CliffordAlgebra Q) c) :=
      (isUnit_iff_ne_zero.mpr hc).map _
    exact hu.mul_left_cancel hX
  rw [hg, hginv, ← mul_assoc, ← Algebra.commutes, mul_assoc]
  rw [show P * (ι Q f₁ * ι Q f₂) * P' = X from rfl, hX', ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ hc, map_one, one_mul]


variable [FiniteDimensional F V]

/-- **An anisotropic vector orthogonal to two given vectors** when `dim V ≥ 5`: the common
orthogonal of `u, w` has dimension `≥ dim V - 2 > dim V / 2`, so it is not totally isotropic. -/
theorem exists_aniso_perp (hQ : Q.Nondegenerate) (hdim : 5 ≤ finrank F V) (u w : V) :
    ∃ f, Q f ≠ 0 ∧ polar Q u f = 0 ∧ polar Q w f = 0 := by
  let φ : V →ₗ[F] F × F := (polarBilin Q u).prod (polarBilin Q w)
  have hmem (f : V) : f ∈ LinearMap.ker φ ↔ polar Q u f = 0 ∧ polar Q w f = 0 := by
    simp [φ, polarBilin_apply_apply]
  have hW : finrank F V ≤ finrank F (LinearMap.ker φ) + 2 := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : finrank F (LinearMap.range φ) ≤ 2 := by
      calc _ ≤ finrank F (F × F) := Submodule.finrank_le _
        _ = 2 := by simp
    omega
  set W := LinearMap.ker φ
  by_contra hcon
  have hz : ∀ f ∈ W, Q f = 0 := by
    intro f hf
    by_contra hf0
    exact hcon ⟨f, hf0, ((hmem f).1 hf).1, ((hmem f).1 hf).2⟩
  have hle : W ≤ LinearMap.BilinForm.orthogonal (polarBilin Q) W := by
    intro g hg
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro f hf
    change polarBilin Q f g = 0
    rw [polarBilin_apply_apply, polar, hz _ (W.add_mem hf hg),
      hz f hf, hz g hg]
    simp
  have hB : (polarBilin Q).Nondegenerate := nondegenerate_polar_iff.2 hQ
  have h1 := LinearMap.BilinForm.finrank_orthogonal hB W
  have h2 := Submodule.finrank_mono hle
  have h3 : finrank F W ≤ finrank F V := Submodule.finrank_le W
  omega

/-- **`GSpin` is generated by pairs of anisotropic vectors.** A subgroup of `C(Q)ˣ` containing every
`ι u ι w` (`Q u`, `Q w` units) contains `GSpin(Q)` (Lipschitz: every element of `GSpin` is an even
product of anisotropic vectors). -/
theorem GSpin_le_of_pair_mem (hQ : Q.Nondegenerate) (hv : ∃ v, IsUnit (Q v))
    (S : Subgroup (CliffordAlgebra Q)ˣ)
    (hS : ∀ (u w : V) (x : (CliffordAlgebra Q)ˣ), IsUnit (Q u) → IsUnit (Q w) →
      (x : CliffordAlgebra Q) = ι Q u * ι Q w → x ∈ S) :
    RealLocus.GSpin Q ≤ S := by
  have key : ∀ n : ℕ, ∀ l : List V, l.length = 2 * n → (∀ v ∈ l, IsUnit (Q v)) →
      ∀ y : (CliffordAlgebra Q)ˣ, (y : CliffordAlgebra Q) = (l.map (ι Q)).prod → y ∈ S := by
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
        set p := (isUnit_ι_of_isUnit (Q := Q) hu).unit * (isUnit_ι_of_isUnit (Q := Q) hw).unit
        have hp : (p : CliffordAlgebra Q) = ι Q u * ι Q w := rfl
        have hrest : ((p⁻¹ * y : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
            (rest.map (ι Q)).prod := by
          rw [Units.val_mul, hy, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
            ← mul_assoc (ι Q u), ← hp, ← mul_assoc, Units.inv_mul, one_mul]
        have := S.mul_mem (hS u w p hu hw hp)
          (ih rest (by simp at hl; omega) (fun v hv => hunit v (by simp [hv])) _ hrest)
        rwa [mul_inv_cancel_left] at this
  intro g hg
  have hg' : g ∈ gSpinGroup Q := by
    rw [← RealLocus.GSpinScheme.gSpin_eq_gSpinGroup hQ hv]; exact hg
  obtain ⟨l, hl, hprod⟩ := mem_lipschitzGroup_iff_exists_list.mp (gSpinGroup_le_lipschitzGroup Q hg')
  have heven : Even l.length := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h1 := RealLocus.GSpinStructure.prod_map_ι_mem_evenOdd Q l
    obtain ⟨k, hk⟩ := hodd
    have h2 : ((l.length : ℕ) : ZMod 2) = 1 := by
      rw [hk]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring
    rw [h2, ← hprod] at h1
    have h0 : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q := hg.1
    have hz := TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := F)
      ((involute_eq_of_mem_even h0).symm.trans (involute_eq_of_mem_odd h1))
    exact (Units.ne_zero _) hz
  obtain ⟨n, hn⟩ := heven
  exact key n l (by omega) hl _ hprod

/-- **SV3 core (generation).** Let `dim V ≥ 5`, `Q` nondegenerate over a field in which every
element is a square. A subgroup `N` of `C(Q)ˣ`, stable under conjugation by `GSpin(Q)`, containing
the scalars and one `J = ι f₁ ι f₂` (`(f₁, f₂)` orthonormal), contains `GSpin(Q)`: the conjugates
of `J` are all `± ι u ι f` (`(u, f)` orthonormal, two reflections), and
`ι u ι w = (ι u ι f)(ι w ι f)⁻¹` for a unit `f ⊥ u, w`. -/
theorem GSpin_le_of_conj (hQ : Q.Nondegenerate) (hdim : 5 ≤ finrank F V)
    (hsq : ∀ c : F, ∃ d, d * d = c) (N : Subgroup (CliffordAlgebra Q)ˣ)
    (hconj : ∀ g ∈ RealLocus.GSpin Q, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (hscal : ∀ c : Fˣ, Units.map (algebraMap F (CliffordAlgebra Q)).toMonoidHom c ∈ N)
    {f₁ f₂ : V} (h1 : Q f₁ = 1) (h2 : Q f₂ = 1) (h12 : polar Q f₁ f₂ = 0)
    {J : (CliffordAlgebra Q)ˣ} (hJ : (J : CliffordAlgebra Q) = ι Q f₁ * ι Q f₂) (hJN : J ∈ N) :
    RealLocus.GSpin Q ≤ N := by
  -- scalar multiples
  have hsc : ∀ (c : F), c ≠ 0 → ∀ x y : (CliffordAlgebra Q)ˣ,
      (x : CliffordAlgebra Q) = algebraMap F _ c * y → y ∈ N → x ∈ N := by
    intro c hc x y hxy hy
    have : x = Units.map (algebraMap F (CliffordAlgebra Q)).toMonoidHom (Units.mk0 c hc) * y :=
      Units.ext (by rw [hxy, Units.val_mul]; rfl)
    rw [this]
    exact N.mul_mem (hscal _) hy
  have hone : (1 : F) ≠ 0 := one_ne_zero
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  -- Step A: products of orthonormal pairs.
  have stepA : ∀ u f : V, Q u = 1 → Q f = 1 → polar Q u f = 0 →
      ∀ x : (CliffordAlgebra Q)ˣ, (x : CliffordAlgebra Q) = ι Q u * ι Q f → x ∈ N := by
    intro u f hu hf huf x hx
    obtain ⟨v₁, hv₁, hc₁, hz₁⟩ := exists_cv_eq h1 hu
    have hf₂' : Q (cv Q v₁ f₂) = 1 := by rw [cv_apply_self_eq hv₁, h2]
    have hpol : polar Q (cv Q v₁ f₁) (cv Q v₁ f₂) = 0 := by rw [polar_cv_cv hv₁, h12]
    have hu₂ : polar Q (cv Q v₁ f₂) u = 0 := by
      rcases hc₁ with h | h
      · rw [h] at hpol; rw [polar_comm, hpol]
      · rw [h, polar_neg_left, neg_eq_zero] at hpol; rw [polar_comm, hpol]
    obtain ⟨v₂, hv₂, hc₂, hz₂⟩ := exists_cv_eq hf₂' hf
    have hfu : polar Q f u = 0 := by rw [polar_comm, huf]
    have hcu : cv Q v₂ u = -u := hz₂ u hu₂ hfu
    obtain ⟨g, hgG, hg⟩ := RealLocus.GSpinStructure.exists_mem_GSpin_coe_eq_ι_mul_ι (Q := Q)
      (isUnit_iff_ne_zero.mpr hv₂) (isUnit_iff_ne_zero.mpr hv₁)
    have hy := hconj g hgG J hJN
    have hval := pair_conj_eq hv₁ hv₂ g hg f₁ f₂
    rw [← hJ] at hval
    -- `g J g⁻¹ = ± ι u ι f`
    have hpm : ∃ c : F, c ≠ 0 ∧
        ι Q (cv Q v₂ (cv Q v₁ f₁)) * ι Q (cv Q v₂ (cv Q v₁ f₂)) =
          algebraMap F (CliffordAlgebra Q) c * (ι Q u * ι Q f) := by
      rcases hc₁ with h | h <;> rcases hc₂ with h' | h' <;> rw [h, h'] <;>
        simp only [cv_neg, hcu, neg_neg, map_neg, neg_mul, mul_neg] <;>
        first
        | (refine ⟨1, hone, ?_⟩; simp; done)
        | (refine ⟨-1, hm1, ?_⟩; simp; done)
    obtain ⟨c, hc, hce⟩ := hpm
    refine hsc c⁻¹ (inv_ne_zero hc) x (g * J * g⁻¹) ?_ hy
    rw [Units.val_mul, Units.val_mul, hval, hce, hx, ← mul_assoc (algebraMap F _ c⁻¹),
      ← map_mul (algebraMap F (CliffordAlgebra Q)), inv_mul_cancel₀ hc, map_one, one_mul]
  have hunit : ∀ {z : V}, Q z ≠ 0 → IsUnit (Q z) := fun h => isUnit_iff_ne_zero.mpr h
  -- Step B: unit vectors.
  have stepB : ∀ u w : V, Q u = 1 → Q w = 1 →
      ∀ x : (CliffordAlgebra Q)ˣ, (x : CliffordAlgebra Q) = ι Q u * ι Q w → x ∈ N := by
    intro u w hu hw x hx
    obtain ⟨f₀, hf₀, hu₀, hw₀⟩ := exists_aniso_perp hQ hdim u w
    obtain ⟨d, hd⟩ := hsq (Q f₀)
    have hd0 : d ≠ 0 := by rintro rfl; rw [zero_mul] at hd; exact hf₀ hd.symm
    set f := d⁻¹ • f₀
    have hf : Q f = 1 := by
      rw [QuadraticMap.map_smul, smul_eq_mul, ← hd]; field_simp
    have huf : polar Q u f = 0 := by rw [polar_smul_right, hu₀, smul_zero]
    have hwf : polar Q w f = 0 := by rw [polar_smul_right, hw₀, smul_zero]
    obtain ⟨y, -, hy⟩ := RealLocus.GSpinStructure.exists_mem_GSpin_coe_eq_ι_mul_ι (Q := Q)
      (hunit (by rw [hu]; exact one_ne_zero)) (hunit (by rw [hf]; exact one_ne_zero))
    obtain ⟨z, -, hz⟩ := RealLocus.GSpinStructure.exists_mem_GSpin_coe_eq_ι_mul_ι (Q := Q)
      (hunit (by rw [hw]; exact one_ne_zero)) (hunit (by rw [hf]; exact one_ne_zero))
    have hyN := stepA u f hu hf huf y hy
    have hzN := stepA w f hw hf hwf z hz
    have hzinv : ((z⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q f * ι Q w := by
      apply Units.inv_eq_of_mul_eq_one_right
      rw [hz, mul_assoc, ← mul_assoc (ι Q f), ι_sq_scalar, hf, map_one, one_mul, ι_sq_scalar, hw,
        map_one]
    have : x = y * z⁻¹ := Units.ext (by
      rw [Units.val_mul, hzinv, hy, hx, mul_assoc, ← mul_assoc (ι Q f), ι_sq_scalar, hf, map_one,
        one_mul])
    rw [this]
    exact N.mul_mem hyN (N.inv_mem hzN)
  -- Step C: anisotropic vectors.
  refine GSpin_le_of_pair_mem hQ ⟨f₁, by rw [h1]; exact isUnit_one⟩ N ?_
  intro u w x hu hw hx
  obtain ⟨α, hα⟩ := hsq (Q u)
  obtain ⟨β, hβ⟩ := hsq (Q w)
  have hα0 : α ≠ 0 := by rintro rfl; rw [zero_mul] at hα; exact hu.ne_zero hα.symm
  have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_mul] at hβ; exact hw.ne_zero hβ.symm
  have hu' : Q (α⁻¹ • u) = 1 := by rw [QuadraticMap.map_smul, smul_eq_mul, ← hα]; field_simp
  have hw' : Q (β⁻¹ • w) = 1 := by rw [QuadraticMap.map_smul, smul_eq_mul, ← hβ]; field_simp
  obtain ⟨y, -, hy⟩ := RealLocus.GSpinStructure.exists_mem_GSpin_coe_eq_ι_mul_ι (Q := Q)
    (hunit (by rw [hu']; exact one_ne_zero)) (hunit (by rw [hw']; exact one_ne_zero))
  refine hsc (α * β) (mul_ne_zero hα0 hβ0) x y ?_ (stepB _ _ hu' hw' y hy)
  rw [hx, hy, map_smul, map_smul, smul_mul_smul_comm, Algebra.smul_def, ← mul_assoc,
    ← map_mul (algebraMap F (CliffordAlgebra Q)),
    show α * β * (α⁻¹ * β⁻¹) = 1 by field_simp, map_one, one_mul]

end SV3Generic

/-! ### Even dimension: the kernel of `SO(V, Q) → G^ad`, and SV2 on `G^ad` in every dimension `≥ 3`

In even dimension the centre of `G` is bigger than `𝔾_m` (it contains the volume element `ω`, with
`Ad ω = -1`), so `G^ad = SO/μ₂ = PSO` and the odd-dimensional route `G^ad ≅ SO` is not available.
Instead (any parity, `dim ≥ 3`): a universally central point of `G` acts on vectors by a scalar
`c`, `c² = 1` (`adMat_eq_smul_of_isCentralPoint`: it commutes with every `ι u ι w`, so `Ad` of it
preserves each line spanned by an anisotropic vector); hence two points of `SO` with the same image
in `G^ad` differ by `±1` (`detKernel_eq_smul_of_comp_adQuotHom_eq`), and the twisted real points
of `G^ad` are the image of those of `SO` (`isCartanInvolution_centerQuotient_of_posDef`; the sign
`-1` contradicts positivity). -/

section EvenGeneric

open QuadraticMap Module

variable {F : Type} [Field F] [CharZero F] {V : Type} [AddCommGroup V] [Module F V]
  {Q : QuadraticForm F V}

local instance invertibleTwoEven : Invertible (2 : F) := invertibleOfNonzero two_ne_zero

/-- A vector anticommuting with `ι u ι w` (`u ⊥ w` anisotropic) lies in `span(u, w)`. -/
theorem two_smul_eq_of_anticomm {u w y : V} (hu : Q u ≠ 0) (hw : Q w ≠ 0)
    (huw : polar Q u w = 0)
    (hy : ι Q y * (ι Q u * ι Q w) = -(ι Q u * ι Q w * ι Q y)) :
    (2 : F) • y = (polar Q u y / Q u) • u + (polar Q w y / Q w) • w := by
  have hUW : ι Q u * ι Q w * (ι Q w * ι Q u) = algebraMap F _ (Q u * Q w) := by
    rw [show ι Q u * ι Q w * (ι Q w * ι Q u) = ι Q u * (ι Q w * ι Q w) * ι Q u by noncomm_ring,
      ι_sq_scalar, mul_assoc, Algebra.commutes, ← mul_assoc, ι_sq_scalar, ← map_mul, mul_comm]
  have h1 : ι Q y * (ι Q u * ι Q w) * (ι Q w * ι Q u) =
      algebraMap F _ (Q u * Q w) * ι Q y := by
    rw [mul_assoc, hUW, Algebra.commutes]
  have h2 : -(ι Q u * ι Q w * ι Q y) * (ι Q w * ι Q u) =
      -(Q w • (Q u • ι Q (cv Q u (cv Q w y)))) := by
    rw [neg_mul, show ι Q u * ι Q w * ι Q y * (ι Q w * ι Q u) = ι Q u * (ι Q w * ι Q y * ι Q w) * ι Q u by
      noncomm_ring, ι_mul_ι_mul_ι_eq_cv hw, mul_smul_comm, smul_mul_assoc,
      ι_mul_ι_mul_ι_eq_cv hu]
  rw [hy, h2, ← Algebra.smul_def, smul_smul, ← smul_neg, ← map_neg] at h1
  have h3 : y = -cv Q u (cv Q w y) := by
    have := smul_right_injective (CliffordAlgebra Q) (mul_ne_zero hw hu) (h1.trans (by
      rw [mul_comm]))
    exact (ι_injective Q this).symm
  have hp : polar Q u (cv Q w y) = -polar Q u y := by
    rw [cv, polar_sub_right, polar_smul_right, huw, smul_zero, zero_sub]
  rw [cv, hp, cv] at h3
  have hy2 : y + y = (polar Q u y / Q u) • u + (polar Q w y / Q w) • w := by
    nth_rewrite 1 [h3]
    rw [neg_div, neg_smul]
    abel
  rw [two_smul, hy2]


omit [CharZero F] in
theorem ι_mul_ι_swap_of_polar {u w : V} (huw : polar Q u w = 0) :
    ι Q w * ι Q u = -(ι Q u * ι Q w) := by
  have := ι_mul_ι_add_swap (Q := Q) u w
  rw [huw, map_zero] at this
  exact (neg_eq_of_add_eq_zero_right this).symm

omit [CharZero F] in
/-- If conjugation by a unit `t` acts on vectors by `Z` and `t` commutes with `ι u ι w`
(`u ⊥ w`), then `ι (Z u)` anticommutes with `ι u ι w`. -/
theorem anticomm_of_commute {Z : V →ₗ[F] V} {t : (CliffordAlgebra Q)ˣ}
    (hZ : ∀ v, ι Q (Z v) * t = t * ι Q v) {u w : V} (huw : polar Q u w = 0)
    (hc : Commute (t : CliffordAlgebra Q) (ι Q u * ι Q w)) :
    ι Q (Z u) * (ι Q u * ι Q w) = -(ι Q u * ι Q w * ι Q (Z u)) := by
  rw [← Units.mul_left_inj t]
  have hwu := ι_mul_ι_swap_of_polar huw
  calc ι Q (Z u) * (ι Q u * ι Q w) * t = ι Q (Z u) * t * (ι Q u * ι Q w) := by
        rw [mul_assoc, hc.eq.symm, ← mul_assoc]
    _ = t * (ι Q u * (ι Q u * ι Q w)) := by rw [hZ, mul_assoc]
    _ = -(t * (ι Q u * (ι Q w * ι Q u))) := by rw [hwu, mul_neg, mul_neg, neg_neg]
    _ = -(ι Q u * ι Q w * (t * ι Q u)) := by
        rw [show (t : CliffordAlgebra Q) * (ι Q u * (ι Q w * ι Q u)) =
          t * (ι Q u * ι Q w) * ι Q u by noncomm_ring, hc.eq]
        noncomm_ring
    _ = -(ι Q u * ι Q w * ι Q (Z u)) * t := by rw [← hZ]; noncomm_ring

/-- With three pairwise orthogonal anisotropic vectors `u, w, w'`, a vector map `Z` induced by
conjugation by a unit commuting with `ι u ι w` and `ι u ι w'` maps `u` to a multiple of `u`. -/
theorem eq_smul_of_commute {Z : V →ₗ[F] V} {t : (CliffordAlgebra Q)ˣ}
    (hZ : ∀ v, ι Q (Z v) * t = t * ι Q v) {u w w' : V} (hu : Q u ≠ 0) (hw : Q w ≠ 0)
    (huw : polar Q u w = 0) (huw' : polar Q u w' = 0) (hww' : polar Q w w' = 0)
    (hw' : Q w' ≠ 0)
    (hc : Commute (t : CliffordAlgebra Q) (ι Q u * ι Q w))
    (hc' : Commute (t : CliffordAlgebra Q) (ι Q u * ι Q w')) :
    Z u = (polar Q u (Z u) / (2 * Q u)) • u := by
  have e1 := two_smul_eq_of_anticomm hu hw huw (anticomm_of_commute hZ huw hc)
  have e2 := two_smul_eq_of_anticomm hu hw' huw' (anticomm_of_commute hZ huw' hc')
  have e3 : (polar Q w (Z u) / Q w) • w = (polar Q w' (Z u) / Q w') • w' :=
    add_left_cancel (e1.symm.trans e2)
  have e4 := congrArg (polar Q w) e3
  rw [polar_smul_right, polar_smul_right, hww', smul_zero, polar_self, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat] at e4
  have hb : polar Q w (Z u) = 0 := by
    rcases mul_eq_zero.mp e4 with h | h
    · rcases div_eq_zero_iff.mp h with h | h
      · exact h
      · exact absurd h hw
    · exact absurd h (mul_ne_zero two_ne_zero hw)
  rw [hb, zero_div, zero_smul, add_zero] at e1
  have h2 : Z u = (1 / 2 : F) • (2 : F) • Z u := by rw [smul_smul]; norm_num
  conv_lhs => rw [h2, e1, smul_smul]
  congr 1
  field_simp

variable [FiniteDimensional F V]

omit [FiniteDimensional F V] in
/-- A nonzero subspace `W` onto which every vector projects orthogonally (`polar z v = polar z y`
for some `y ∈ W` and all `z ∈ W`) contains an anisotropic vector, for nondegenerate `Q`. -/
theorem exists_aniso_mem (hQ : Q.Nondegenerate) {W : Submodule F V} (hW : W ≠ ⊥)
    (hproj : ∀ v, ∃ y ∈ W, ∀ z ∈ W, polar Q z v = polar Q z y) :
    ∃ f ∈ W, Q f ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hzW, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  apply hz0
  have hB : (polarBilin Q).Nondegenerate := nondegenerate_polar_iff.2 hQ
  refine hB.1 z fun v => ?_
  obtain ⟨y, hyW, hy⟩ := hproj v
  change polar Q z v = 0
  rw [hy z hzW, polar, hcon _ (W.add_mem hzW hyW), hcon z hzW, hcon y hyW]
  simp

/-- An anisotropic vector orthogonal to an anisotropic `u` (`dim V ≥ 2`). -/
theorem exists_aniso_perp_one (hQ : Q.Nondegenerate)
    (hdim : 2 ≤ finrank F V) {u : V} (hu : Q u ≠ 0) :
    ∃ f, Q f ≠ 0 ∧ polar Q u f = 0 := by
  have hW : LinearMap.ker (polarBilin Q u) ≠ ⊥ := by
    intro h
    have := LinearMap.finrank_range_add_finrank_ker (polarBilin Q u)
    have h2 : finrank F (LinearMap.range (polarBilin Q u)) ≤ 1 := by
      calc _ ≤ finrank F F := Submodule.finrank_le _
        _ = 1 := by simp
    rw [h, finrank_bot] at this
    omega
  have hpu : polar Q u u ≠ 0 := by
    rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat]; exact mul_ne_zero two_ne_zero hu
  obtain ⟨f, hfW, hf⟩ := exists_aniso_mem hQ hW fun v => by
    refine ⟨v - (polar Q u v / polar Q u u) • u, ?_, fun z hz => ?_⟩
    · change polarBilin Q u _ = 0
      rw [polarBilin_apply_apply, polar_sub_right, polar_smul_right, smul_eq_mul,
        div_mul_cancel₀ _ hpu, sub_self]
    · have hz' : polar Q u z = 0 := hz
      rw [polar_sub_right, polar_smul_right, polar_comm Q z u, hz', smul_zero, sub_zero]
  exact ⟨f, hf, hfW⟩

/-- An anisotropic vector orthogonal to two orthogonal anisotropic vectors (`dim V ≥ 3`). -/
theorem exists_aniso_perp_two (hQ : Q.Nondegenerate)
    (hdim : 3 ≤ finrank F V) {u w : V} (hu : Q u ≠ 0) (hw : Q w ≠ 0) (huw : polar Q u w = 0) :
    ∃ f, Q f ≠ 0 ∧ polar Q u f = 0 ∧ polar Q w f = 0 := by
  let φ : V →ₗ[F] F × F := (polarBilin Q u).prod (polarBilin Q w)
  have hmem (f : V) : f ∈ LinearMap.ker φ ↔ polar Q u f = 0 ∧ polar Q w f = 0 := by
    simp [φ, polarBilin_apply_apply]
  have hW : LinearMap.ker φ ≠ ⊥ := by
    intro h
    have := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : finrank F (LinearMap.range φ) ≤ 2 := by
      calc _ ≤ finrank F (F × F) := Submodule.finrank_le _
        _ = 2 := by simp
    rw [h, finrank_bot] at this
    omega
  have hpu : polar Q u u ≠ 0 := by
    rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat]; exact mul_ne_zero two_ne_zero hu
  have hpw : polar Q w w ≠ 0 := by
    rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat]; exact mul_ne_zero two_ne_zero hw
  obtain ⟨f, hfW, hf⟩ := exists_aniso_mem hQ hW fun v => by
    refine ⟨v - (polar Q u v / polar Q u u) • u - (polar Q w v / polar Q w w) • w,
      (hmem _).2 ⟨?_, ?_⟩, fun z hz => ?_⟩
    · rw [polar_sub_right, polar_sub_right, polar_smul_right, polar_smul_right, huw, smul_eq_mul,
        div_mul_cancel₀ _ hpu, smul_zero, sub_self, sub_zero]
    · rw [polar_sub_right, polar_sub_right, polar_smul_right, polar_smul_right, polar_comm Q w u,
        huw, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hpw, mul_zero, sub_zero, sub_self]
    · obtain ⟨hzu, hzw⟩ := (hmem z).1 hz
      rw [polar_sub_right, polar_sub_right, polar_smul_right, polar_smul_right, polar_comm Q z u,
        polar_comm Q z w, hzu, hzw, smul_zero, smul_zero, sub_zero, sub_zero]
  exact ⟨f, hf, ((hmem f).1 hfW).1, ((hmem f).1 hfW).2⟩

/-- An anisotropic vector, for nondegenerate `Q` on `V ≠ 0`. -/
theorem exists_aniso (hQ : Q.Nondegenerate) (hdim : 1 ≤ finrank F V) :
    ∃ f, Q f ≠ 0 := by
  obtain ⟨f, -, hf⟩ := exists_aniso_mem (W := ⊤) hQ (by
    intro h
    have := finrank_top F V
    rw [h, finrank_bot] at this
    omega) fun v => ⟨v, Submodule.mem_top, fun _ _ => rfl⟩
  exact ⟨f, hf⟩

omit [FiniteDimensional F V] in
/-- Two anisotropic eigenvectors of a linear map have the same eigenvalue (characteristic `0`;
no orthogonality needed: some `u + s u'`, `s ∈ {1, 2, 3}`, is anisotropic). -/
theorem smul_eq_of_aniso {Z : V →ₗ[F] V} (κ : V → F) (hκ : ∀ u, Q u ≠ 0 → Z u = κ u • u)
    {u u' : V} (hu : Q u ≠ 0) (hu' : Q u' ≠ 0) : κ u = κ u' := by
  have hQs (s : F) : Q (u + s • u') = Q u + s * polar Q u u' + s * s * Q u' := by
    rw [quad_add_eq, QuadraticMap.map_smul, polar_smul_right, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨s, hs, hx⟩ : ∃ s : F, s ≠ 0 ∧ Q (u + s • u') ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have e1 := hcon 1 one_ne_zero
    have e2 := hcon 2 two_ne_zero
    have e3 := hcon 3 three_ne_zero
    rw [hQs] at e1 e2 e3
    exact hu (by linear_combination 3 * e1 - 3 * e2 + e3)
  have e := hκ _ hx
  rw [map_add, map_smul, hκ u hu, hκ u' hu'] at e
  set k := κ (u + s • u')
  have e' : (k - κ u) • u = (s * (κ u' - k)) • u' := by
    linear_combination (norm := module) (-1 : F) • e
  have hu'0 : u' ≠ 0 := fun h => hu' (by rw [h, QuadraticMap.map_zero])
  have hu0 : u ≠ 0 := fun h => hu (by rw [h, QuadraticMap.map_zero])
  by_cases h1 : k = κ u
  · rw [h1, sub_self, zero_smul, eq_comm, smul_eq_zero] at e'
    rcases e' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hs
      · exact (sub_eq_zero.mp h).symm
    · exact absurd h hu'0
  · have hc : u = ((s * (κ u' - k)) / (k - κ u)) • u' := by
      rw [div_eq_inv_mul, ← smul_smul, ← e', smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h1),
        one_smul]
    have hZ : Z u = κ u' • u := by
      conv_lhs => rw [hc]
      rw [map_smul, hκ u' hu', smul_comm, ← hc]
    rw [hκ u hu] at hZ
    exact smul_left_injective F hu0 hZ

/-- **A vector map induced by a unit commuting with all `ι u ι w` is a scalar** (nondegenerate
`Q`, `dim V ≥ 3`, characteristic `0`). If conjugation by `t` acts on vectors by `Z`, and `t`
commutes with every `ι u ι w` (`u`, `w` anisotropic), then `Z = c • id`. -/
theorem exists_eq_smul_of_commute (hQ : Q.Nondegenerate) (hdim : 3 ≤ finrank F V)
    {Z : V →ₗ[F] V} {t : (CliffordAlgebra Q)ˣ} (hZ : ∀ v, ι Q (Z v) * t = t * ι Q v)
    (hc : ∀ u w, Q u ≠ 0 → Q w ≠ 0 → Commute (t : CliffordAlgebra Q) (ι Q u * ι Q w)) :
    ∃ c : F, ∀ v, Z v = c • v := by
  set κ : V → F := fun u => polar Q u (Z u) / (2 * Q u)
  have hκ : ∀ u, Q u ≠ 0 → Z u = κ u • u := by
    intro u hu
    obtain ⟨w, hw, huw⟩ := exists_aniso_perp_one hQ (by omega) hu
    obtain ⟨w', hw', huw', hww'⟩ := exists_aniso_perp_two hQ hdim hu hw huw
    exact eq_smul_of_commute hZ hu hw huw huw' hww' hw' (hc u w hu hw) (hc u w' hu hw')
  obtain ⟨u₀, hu₀⟩ := exists_aniso hQ (by omega)
  refine ⟨κ u₀, fun v => ?_⟩
  have hv := RealLocus.GSpinStructure.mem_span_anisotropic hQ v
  induction hv using Submodule.span_induction with
  | mem x hx => rw [hκ x hx, smul_eq_of_aniso κ hκ hx hu₀]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

end EvenGeneric

section EvenKernel

open TauCeti QuadraticMap Module

variable {K : Type} [Field K] [CharZero K] {M : Type} [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {Q : QuadraticForm K M}

local instance invertibleTwoFieldEK : Invertible (2 : K) := invertibleOfNonzero two_ne_zero

/-- **`Ad` of a universally central point is a scalar `±1`** (`dim M ≥ 3`, any parity): for `L ⊇ K`
a field and `g ∈ G(L)` universally central, the matrix of `Ad(g)` is `c • 1` with `c² = 1`. -/
theorem adMat_eq_smul_of_isCentralPoint (hQ : Q.Nondegenerate) (hdim : 3 ≤ Module.finrank K M)
    {L : Type} [Field L] [Algebra K L]
    (g : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K L))
    (hg : HopfAlgebra.IsCentralPoint g) :
    ∃ c : L, c * c = 1 ∧ ((adMat Q L (pointsMulEquiv Q (CommAlgCat.of K L) g) :
      GL (Fin (dim K M)) L) : Matrix (Fin (dim K M)) (Fin (dim K M)) L) = c • 1 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let e := (pointsMulEquiv Q (CommAlgCat.of K L)).trans (pointsGroupEquiv Q L)
  set y := e g with hy
  have hcomm : ∀ h ∈ RealLocus.GSpin (Q.baseChange L),
      Commute (((y : (CliffordAlgebra (Q.baseChange L))ˣ)) : CliffordAlgebra (Q.baseChange L))
        ((h : (CliffordAlgebra (Q.baseChange L))ˣ) : CliffordAlgebra (Q.baseChange L)) := by
    intro h hh
    obtain ⟨p, hp⟩ := e.surjective ⟨h, hh⟩
    have h1 := hg (AlgHom.id K L) p
    have hid : AlgHom.mapValue (H := hopf Q) (AlgHom.id K L) g = g := by
      rw [AlgHom.mapValue_apply, AlgHom.id_comp, toConv_ofConv]
    rw [hid] at h1
    have h2 := h1.map e
    rw [hp] at h2
    exact (h2.map (RealLocus.GSpin (Q.baseChange L)).subtype).units_val
  have hQL : (Q.baseChange L).Nondegenerate := QuadraticForm.Nondegenerate.baseChange hQ
  have hdimL : 3 ≤ Module.finrank L (L ⊗[K] M) := by rwa [Module.finrank_baseChange]
  set x := pointsMulEquiv Q (CommAlgCat.of K L) g
  set Z : (L ⊗[K] M) →ₗ[L] (L ⊗[K] M) :=
    ((adPoints Q L x : TauCeti.QuadraticMap.orthogonalGroup _) :
      (L ⊗[K] M) ≃ₗ[L] (L ⊗[K] M)).toLinearMap
  have hyx : ((y : (CliffordAlgebra (Q.baseChange L))ˣ) : CliffordAlgebra (Q.baseChange L)) =
      cliffEquiv Q L ((x : (L ⊗[K] CliffordAlgebra Q)ˣ) : L ⊗[K] CliffordAlgebra Q) :=
    coe_pointsGroupEquiv x
  have hZ : ∀ v, ι (Q.baseChange L) (Z v) * ((y : (CliffordAlgebra (Q.baseChange L))ˣ) :
      (CliffordAlgebra (Q.baseChange L))ˣ) = ((y : (CliffordAlgebra (Q.baseChange L))ˣ) :
        (CliffordAlgebra (Q.baseChange L))ˣ) * ι (Q.baseChange L) v := by
    intro v
    change ι _ (((adPoints Q L x : TauCeti.QuadraticMap.orthogonalGroup _) :
      (L ⊗[K] M) ≃ₗ[L] (L ⊗[K] M)) v) * _ = _
    rw [ι_adPoints, hyx, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_commute hQL hdimL hZ (fun u w hu hw => by
    obtain ⟨h, hh, hhc⟩ := exists_mem_GSpin_coe_eq_ι_mul_ι (Q := Q.baseChange L)
      (Ne.isUnit hu) (Ne.isUnit hw)
    rw [← hhc]
    exact hcomm h hh)
  obtain ⟨u₀, hu₀⟩ := exists_aniso hQL (by omega)
  refine ⟨c, ?_, ?_⟩
  · have hiso := (adPoints Q L x).2 u₀
    change Q.baseChange L (Z u₀) = _ at hiso
    rw [hc, QuadraticMap.map_smul, smul_eq_mul] at hiso
    exact mul_right_cancel₀ hu₀ (hiso.trans (one_mul _).symm)
  · have hM : ∀ w : Fin (dim K M) → L,
        ((adMat Q L x : GL (Fin (dim K M)) L) : Matrix (Fin (dim K M)) (Fin (dim K M)) L) *ᵥ w =
          c • w := by
      intro w
      obtain ⟨v, rfl⟩ := (eA K M L).surjective w
      rw [mulVec_adMat]
      change eA K M L (Z v) = _
      rw [hc, map_smul]
    ext i j
    have := congrFun (hM (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one] at this
    simp only [Matrix.col_apply] at this
    rw [this, Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply, Pi.single_apply]

/-- **Two points of `SO(V, Q)` with the same image in `G^ad` differ by a scalar `±1`**
(`dim M ≥ 3`, any parity): lift both to `G` (Cartan–Dieudonné over the field `L`); the quotient of
the lifts dies in `G^ad`, so it is universally central, and `Ad` of it is `c • 1`, `c² = 1`. -/
theorem detKernel_eq_smul_of_comp_adQuotHom_eq (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0)
    (hdim : 3 ≤ Module.finrank K M) {L : Type} [Field L] [Algebra K L]
    (y₁ y₂ : HopfAlgebra.points (R := K) (H := soHopf Q) (CommAlgCat.of K L))
    (h : toConv (y₁.ofConv.comp ((adQuotHom Q hQ hv).hom :
        (hopfFT Q).centerQuotient.obj →ₐ[K] soHopf Q)) =
      toConv (y₂.ofConv.comp ((adQuotHom Q hQ hv).hom :
        (hopfFT Q).centerQuotient.obj →ₐ[K] soHopf Q))) :
    ∃ c : L, c * c = 1 ∧
      ((QuadraticOrthogonal.detKernelPointsMulEquiv K (dim K M) (coordForm Q) L y₁ :
        GL (Fin (dim K M)) L) : Matrix (Fin (dim K M)) (Fin (dim K M)) L) =
        c • ((QuadraticOrthogonal.detKernelPointsMulEquiv K (dim K M) (coordForm Q) L y₂ :
          GL (Fin (dim K M)) L) : Matrix (Fin (dim K M)) (Fin (dim K M)) L) := by
  have hsurj : ∀ y : HopfAlgebra.points (R := K) (H := soHopf Q) (CommAlgCat.of K L),
      ∃ t : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K L),
        toConv (t.ofConv.comp ((adSOHom Q hQ hv).hom : soHopf Q →ₐ[K] hopf Q)) = y := by
    intro y
    obtain ⟨t, ht⟩ := mapPointsFunctor_adSO_surjective hQ hv L y
    exact ⟨t, (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply (adSOHom Q hQ hv)
      (CommAlgCat.of K L) t).symm.trans ht⟩
  obtain ⟨t₁, ht₁⟩ := hsurj y₁
  obtain ⟨t₂, ht₂⟩ := hsurj y₂
  have hmat (t : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K L)) :
      (QuadraticOrthogonal.detKernelPointsMulEquiv K (dim K M) (coordForm Q) L
        (toConv (t.ofConv.comp ((adSOHom Q hQ hv).hom : soHopf Q →ₐ[K] hopf Q))) :
          GL (Fin (dim K M)) L) = adMat Q L (pointsMulEquiv Q (CommAlgCat.of K L) t) := by
    rw [toConv_comp_adSO, detKernelPointsMulEquiv_adSOPointsHom]
  -- the image of `t_i` in `G^ad`
  have himg (t : HopfAlgebra.points (R := K) (H := hopf Q) (CommAlgCat.of K L)) :
      BialgHom.mapDomain (A := CommAlgCat.of K L) (hopfFT Q).centerQuotientι.hom t =
        toConv ((toConv (t.ofConv.comp ((adSOHom Q hQ hv).hom : soHopf Q →ₐ[K] hopf Q))).ofConv.comp
          ((adQuotHom Q hQ hv).hom : (hopfFT Q).centerQuotient.obj →ₐ[K] soHopf Q)) := by
    rw [BialgHom.mapDomain_apply, ← adQuotHom_comp_adSOHom hQ hv]
    rfl
  set t := t₂⁻¹ * t₁ with ht
  have hone : toConv (t.ofConv.comp ((hopfFT Q).centerQuotientι.hom :
      (hopfFT Q).centerQuotient.obj →ₐ[K] hopf Q)) = 1 := by
    rw [← BialgHom.mapDomain_apply, ht, map_mul, map_inv, himg, himg, ht₁, ht₂, h, inv_mul_cancel]
  rw [CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff,
    (hopfFT Q).kernelHopfIdeal_centerQuotientι_eq] at hone
  have hcen : HopfAlgebra.IsCentralPoint t :=
    (CommHopfAlgCat.mem_centerPointsSubgroup_iff _ _ _).mp hone
  obtain ⟨c, hc1, hc⟩ := adMat_eq_smul_of_isCentralPoint hQ hdim t hcen
  refine ⟨c, hc1, ?_⟩
  rw [← ht₁, ← ht₂, hmat, hmat]
  have ht₁' : t₁ = t₂ * t := by rw [ht, mul_inv_cancel_left]
  rw [ht₁', map_mul, map_mul, Units.val_mul, hc, Matrix.mul_smul, Matrix.mul_one]

end EvenKernel

section SV2Matrix

open TauCeti
open scoped ComplexOrder

variable {n : ℕ}

/-- The twisted condition with a sign: if `M̄ = -(S M S)` then `Mᴴ (G S) M = -(G S)`. -/
theorem conjTranspose_mul_gram_mul_eq_neg (G S : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℂ) (hS : Sᵀ * G * S = G) (hSS : S * S = 1)
    (hM : Mᵀ * G.map (algebraMap ℝ ℂ) * M = G.map (algebraMap ℝ ℂ))
    (htw : M.map star = -(S.map (algebraMap ℝ ℂ) * M * S.map (algebraMap ℝ ℂ))) :
    Mᴴ * (G.map (algebraMap ℝ ℂ) * S.map (algebraMap ℝ ℂ)) * M =
      -(G.map (algebraMap ℝ ℂ) * S.map (algebraMap ℝ ℂ)) := by
  set Gc := G.map (algebraMap ℝ ℂ)
  set Sc := S.map (algebraMap ℝ ℂ)
  have hS' : Scᵀ * Gc * Sc = Gc := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hS]
  have hSS' : Sc * Sc = 1 := by
    rw [← Matrix.map_mul, hSS, Matrix.map_one _ (map_zero _) (map_one _)]
  have hMH : Mᴴ = -(Scᵀ * Mᵀ * Scᵀ) := by
    have h1 : Mᴴ = (M.map star)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [h1, htw, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.mul_assoc]
  calc Mᴴ * (Gc * Sc) * M = -(Scᵀ * (Mᵀ * (Scᵀ * Gc * Sc) * M)) := by
        rw [hMH]; simp only [Matrix.mul_assoc, Matrix.neg_mul]
    _ = -(Scᵀ * Gc * (Sc * Sc)) := by rw [hS', hM, hSS', Matrix.mul_one]
    _ = -(Gc * Sc) := by rw [← Matrix.mul_assoc, hS']

/-- No complex matrix `M` satisfies `Mᴴ P M = -P` for a real positive definite `P` (`n > 0`). -/
theorem not_conjTranspose_mul_mul_eq_neg (hn : 0 < n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : Mᴴ * P.map (algebraMap ℝ ℂ) * M = -P.map (algebraMap ℝ ℂ)) : False := by
  have hPc : (P.map (algebraMap ℝ ℂ)).PosDef := by
    simpa only [Complex.coe_algebraMap] using hP.map_ofReal
  have h1 := hPc.posSemidef.conjTranspose_mul_mul_same M
  rw [hM] at h1
  set x : Fin n → ℂ := Pi.single ⟨0, hn⟩ 1
  have hx : x ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp [x] at this
  have h2 := hPc.dotProduct_mulVec_pos hx
  have h3 := h1.dotProduct_mulVec_nonneg x
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_nonneg] at h3
  exact lt_irrefl _ (h2.trans_le h3)

end SV2Matrix

section EvenSV2

open TauCeti QuadraticMap Module
open scoped TauCeti.PointTopology

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {Q : QuadraticForm ℚ V}

local notation "soR" => TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (soHopf Q)
set_option quotPrecheck false in
local notation "gadR" =>
  TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (GSpinStructure.hopfFT Q).centerQuotient.obj

/-- Restriction to `ℚ`-points commutes with base change of coordinate maps. -/
theorem baseChangePointsMulEquiv_symm_comp {A B : _root_.CommHopfAlgCat.{0} ℚ} (f : A ⟶ B)
    (q : TauCeti.CommHopfAlgCat.baseChange (K := ℝ) B →ₐ[ℝ] ℂ) :
    (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := A) (R := ℂ)).symm
        (toConv (q.comp ((TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) f).hom :
          TauCeti.CommHopfAlgCat.baseChange (K := ℝ) A →ₐ[ℝ]
            TauCeti.CommHopfAlgCat.baseChange (K := ℝ) B))) =
      toConv (((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := B) (R := ℂ)).symm
        (toConv q)).ofConv.comp (f.hom : A →ₐ[ℚ] B)) := by
  apply WithConv.ext
  ext a
  simp

variable (hQ : Q.Nondegenerate) (hv : ∃ v, Q v ≠ 0)

include hQ hv in
/-- **`SO(V, Q)(ℂ) → G^ad(ℂ)` is surjective** (over `ℝ`, after base change): every complex point
of `G^ad_ℝ` comes from `SO(V, Q)_ℝ`, through `G(ℂ) ↠ G^ad(ℂ)` (faithfully flat). -/
theorem exists_comp_baseChangeMap_adQuotHom_eq (p : gadR →ₐ[ℝ] ℂ) :
    ∃ q : soR →ₐ[ℝ] ℂ, q.comp ((TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ)
      (adQuotHom Q hQ hv)).hom : gadR →ₐ[ℝ] soR) = p := by
  set p₀ := (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
    (A := (GSpinStructure.hopfFT Q).centerQuotient.obj) (R := ℂ)).symm (toConv p)
  have hfin : ((GSpinStructure.hopfFT Q).centerQuotientι.hom.toAlgHom).FiniteType := by
    apply AlgHom.FiniteType.of_comp_finiteType (f := Algebra.ofId ℚ _)
    rw [show ((GSpinStructure.hopfFT Q).centerQuotientι.hom.toAlgHom).comp
      (Algebra.ofId ℚ (GSpinStructure.hopfFT Q).centerQuotient.obj) =
        Algebra.ofId ℚ (hopf Q) from Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨t, ht⟩ := CommHopfAlgCat.mapPointsFunctor_app_surjective_of_faithfullyFlat ℂ
    (GSpinStructure.hopfFT Q).centerQuotientι hfin
    (GSpinStructure.hopfFT Q).faithfullyFlat_centerQuotientι p₀
  set y : HopfAlgebra.points (R := ℚ) (H := soHopf Q) (CommAlgCat.of ℚ ℂ) :=
    toConv (t.ofConv.comp ((adSOHom Q hQ hv).hom : soHopf Q →ₐ[ℚ] hopf Q))
  refine ⟨(AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := soHopf Q) (R := ℂ) y).ofConv,
    ?_⟩
  have key : (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
      (A := (GSpinStructure.hopfFT Q).centerQuotient.obj) (R := ℂ)).symm
      (toConv (((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := soHopf Q) (R := ℂ)
        y).ofConv.comp ((TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ)
          (adQuotHom Q hQ hv)).hom : gadR →ₐ[ℝ] soR)))) = p₀ := by
    rw [baseChangePointsMulEquiv_symm_comp, toConv_ofConv, MulEquiv.symm_apply_apply, ← ht]
    refine (((CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ _ t).trans ?_)).symm
    rw [← adQuotHom_comp_adSOHom hQ hv]
    rfl
  exact WithConv.toConv_injective ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
      (A := (GSpinStructure.hopfFT Q).centerQuotient.obj) (R := ℂ)).symm.injective key)

include hQ hv in
/-- **SV2 core for `G^ad` in any dimension `≥ 3`.** Let `g` be a real point of `SO(V, Q)_ℝ` with
`g² = 1` and `-G S` positive definite (`S` its matrix). Then inner conjugation by the image of `g`
in `G^ad_ℝ` is a Cartan involution. A twisted real point of `G^ad` lifts to `T ∈ SO(ℂ)`
(`exists_comp_baseChangeMap_adQuotHom_eq`) with `S T S = c T̄`, `c = ±1`
(`detKernel_eq_smul_of_comp_adQuotHom_eq`); `c = -1` would give `Tᴴ P T = -P` for the positive
definite `P = -G S`, so `T` is twisted real for `SO`, whose twisted real points are compact
(`isCartanInvolution_innerConjugationIso_of_posDef`). -/
theorem isCartanInvolution_centerQuotient_of_posDef (hdim : 3 ≤ Module.finrank ℚ V)
    (g : HopfAlgebra.points (R := ℝ) (H := soR) (CommAlgCat.of ℝ ℝ)) (hg : g * g = 1)
    (hP : (-(gramMat (coordForm Q) ℝ *
      (soMat Q ℝ g : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ))).PosDef) :
    IsCartanInvolution ((gadR).innerConjugationIso
      (BialgHom.mapDomain (A := CommAlgCat.of ℝ ℝ)
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adQuotHom Q hQ hv)).hom g)) := by
  set π := TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adQuotHom Q hQ hv) with hπ
  have hθ := isCartanInvolution_innerConjugationIso_of_posDef Q g hg hP
  rw [isCartanInvolution_iff_isCompact] at hθ ⊢
  refine ⟨?_, ?_⟩
  · rw [← Iso.trans_hom, ← _root_.CommHopfAlgCat.innerConjugationIso_mul, ← map_mul, hg, map_one,
      _root_.CommHopfAlgCat.innerConjugationIso_one, Iso.refl_hom]
  refine (hθ.2.image (PointTopology.continuous_comap (π.hom : gadR →ₐ[ℝ] soR))).of_isClosed_subset
    (isClosed_twistedRealPoints _) ?_
  intro p hp
  obtain ⟨q, rfl⟩ := exists_comp_baseChangeMap_adQuotHom_eq hQ hv p
  refine ⟨q, ?_, rfl⟩
  rw [mem_twistedRealPoints_iff_comp_eq] at hp ⊢
  have hnat : (π.hom : gadR →ₐ[ℝ] soR).comp
      (((gadR).innerConjugationIso (BialgHom.mapDomain (A := CommAlgCat.of ℝ ℝ) π.hom g)).hom.hom :
        gadR →ₐ[ℝ] gadR) =
      (((soR).innerConjugationIso g).hom.hom : soR →ₐ[ℝ] soR).comp (π.hom : gadR →ₐ[ℝ] soR) := by
    have h := BialgHom.comp_pointConjugationAlgHom_mapDomain π.hom g
    rw [← _root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom,
      ← _root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom] at h
    exact h
  have h12 : (q.comp (((soR).innerConjugationIso g).hom.hom : soR →ₐ[ℝ] soR)).comp
      (π.hom : gadR →ₐ[ℝ] soR) =
      ((Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp q).comp (π.hom : gadR →ₐ[ℝ] soR) := by
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, ← hp, AlgHom.comp_assoc, ← hnat]
  obtain ⟨c, hc1, hc⟩ := detKernel_eq_smul_of_comp_adQuotHom_eq hQ hv hdim (L := ℂ)
    ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := soHopf Q) (R := ℂ)).symm
      (toConv (q.comp (((soR).innerConjugationIso g).hom.hom : soR →ₐ[ℝ] soR))))
    ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := soHopf Q) (R := ℂ)).symm
      (toConv ((Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp q)))
    (by rw [← baseChangePointsMulEquiv_symm_comp, ← baseChangePointsMulEquiv_symm_comp, h12])
  change (soMat Q ℂ (toConv (q.comp (((soR).innerConjugationIso g).hom.hom : soR →ₐ[ℝ] soR))) :
    Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ) =
      c • (soMat Q ℂ (toConv ((Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp q)) :
        Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ) at hc
  rcases mul_self_eq_one_iff.mp hc1 with rfl | rfl
  · rw [one_smul] at hc
    exact WithConv.toConv_injective (soMat_injective Q ℂ (Units.ext hc))
  exfalso
  have e1 : toConv (q.comp (((soR).innerConjugationIso g).hom.hom : soR →ₐ[ℝ] soR)) =
      AlgHom.mapValue (H := soR) (Algebra.ofId ℝ ℂ) g * toConv q *
        (AlgHom.mapValue (H := soR) (Algebra.ofId ℝ ℂ) g)⁻¹ := by
    rw [← HopfAlgebra.comp_pointConjugationAlgHom, ofConv_toConv,
      ← _root_.CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
  have e2 : toConv ((Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp q) =
      AlgHom.mapValue (H := soR) (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) (toConv q) := by
    rw [AlgHom.mapValue_apply, ofConv_toConv]
  set a := AlgHom.mapValue (H := soR) (Algebra.ofId ℝ ℂ) g with ha
  have hinv : soMat Q ℂ a⁻¹ = (soMat Q ℂ a)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
  set S : GL (Fin (dim ℚ V)) ℝ := soMat Q ℝ g with hSdef
  set G := gramMat (coordForm Q) ℝ
  have hSS : (S : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ) *
      (S : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ) = 1 := by
    rw [← Units.val_mul, hSdef, ← map_mul, hg, map_one, Units.val_one]
  have hSinv : (Matrix.GeneralLinearGroup.map (Algebra.ofId ℝ ℂ : ℝ →+* ℂ) S)⁻¹ =
      Matrix.GeneralLinearGroup.map (Algebra.ofId ℝ ℂ : ℝ →+* ℂ) S := by
    rw [← map_inv, show S⁻¹ = S from inv_eq_of_mul_eq_one_left (Units.ext hSS)]
  rw [e1, e2, map_mul, map_mul, hinv, ha, soMat_mapValue, soMat_mapValue, hSinv] at hc
  simp only [Units.val_mul, neg_one_smul] at hc
  set Mx := soMat Q ℂ (toConv q)
  have htw : (Mx : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ).map star =
      -((S : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ).map (algebraMap ℝ ℂ) *
        (Mx : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ) *
          (S : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ).map (algebraMap ℝ ℂ)) := by
    have h1 : (Mx : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ).map star =
        ((Matrix.GeneralLinearGroup.map ((Complex.conjAe : ℂ →ₐ[ℝ] ℂ) : ℂ →+* ℂ) Mx :
          GL (Fin (dim ℚ V)) ℂ) : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ) := rfl
    rw [h1, ← neg_neg (((Matrix.GeneralLinearGroup.map ((Complex.conjAe : ℂ →ₐ[ℝ] ℂ) : ℂ →+* ℂ)
      Mx : GL (Fin (dim ℚ V)) ℂ) : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ)), ← hc]
    rfl
  have hcore := conjTranspose_mul_gram_mul_eq_neg G S (Mx : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ)
    (transpose_mul_gramMat_mul (soMat_mem Q ℝ g)) hSS
    (by rw [← gramMat_complex]; exact transpose_mul_gramMat_mul (soMat_mem Q ℂ _)) htw
  have hn : 0 < dim ℚ V := by unfold dim; omega
  refine not_conjTranspose_mul_mul_eq_neg hn _ hP (Mx : Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℂ) ?_
  rw [Matrix.map_neg _ (map_neg _), Matrix.map_mul, Matrix.mul_neg, Matrix.neg_mul, hcore]

local notation "S₀" => _root_.CommHopfAlgCat.of ℝ DeligneTorus.S

include hQ hv in
/-- **SV2 for `G^ad` in every dimension `≥ 3`** (both parities): for `h : 𝕊 → G_ℝ`, if `Ad(h(i))`
squares to `1` in `SO(V, Q)_ℝ` and `-G S` is positive definite (`S` its matrix), then conjugation by
`h(i)` is a Cartan involution of `G^ad_ℝ`. In odd dimension `G^ad = SO`; in even dimension
`G^ad = PSO` and this is `isCartanInvolution_centerQuotient_of_posDef`. -/
theorem isCartanInvolutionAtI_centerQuotientι_of_posDef (hdim : 3 ≤ Module.finrank ℚ V)
    (h : TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (hopf Q) ⟶ S₀)
    (hg : (CommHopfAlgCat.Hom.mapPointsFunctor
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adSOHom Q hQ hv) ≫ h)).app
          (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint *
      (CommHopfAlgCat.Hom.mapPointsFunctor
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adSOHom Q hQ hv) ≫ h)).app
          (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint = 1)
    (hP : (-(gramMat (coordForm Q) ℝ * (soMat Q ℝ ((CommHopfAlgCat.Hom.mapPointsFunctor
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adSOHom Q hQ hv) ≫ h)).app
          (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint) :
            Matrix (Fin (dim ℚ V)) (Fin (dim ℚ V)) ℝ))).PosDef) :
    DeligneTorus.IsCartanInvolutionAtI
      (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (GSpinStructure.hopfFT Q).centerQuotientι ≫
        h) := by
  have hcomp : TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (GSpinStructure.hopfFT Q).centerQuotientι =
      TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adQuotHom Q hQ hv) ≫
        TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adSOHom Q hQ hv) := by
    rw [← adQuotHom_comp_adSOHom hQ hv]
    exact (TauCeti.CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)).map_comp _ _
  rw [DeligneTorus.IsCartanInvolutionAtI.iff_innerConjugationIso, hcomp, Category.assoc,
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply]
  exact isCartanInvolution_centerQuotient_of_posDef hQ hv hdim _ hg hP

end EvenSV2

end RealLocus.SOScheme

/-! ### The manuscript's `M̃_a` -/

namespace RealLocus.Concrete

open RealLocus.SOScheme RealLocus.GSpinStructure

/-- **`SO(M̃_a)`** as a commutative Hopf `ℚ`-algebra. -/
abbrev soHopfMtilde (D : Datum) (a : ℚ) : CommHopfAlgCat.{0} ℚ := soHopf (formMtilde D a)

/-- **`Ad : G = GSpin(M̃_a) → SO(M̃_a)`** as a morphism of Hopf `ℚ`-algebras (`a ≠ 0`). -/
def adMtilde (D : Datum) {a : ℚ} (ha : a ≠ 0) : soHopfMtilde D a ⟶ gspinHopf D a :=
  adSOHom (formMtilde D a) (formMtilde_nondegenerate D ha) (formMtilde_anisotropic D ha)

/-- `Ad : G → SO(M̃_a)` is surjective on points over every field `L ⊇ ℚ`. -/
theorem adMtilde_surjective (D : Datum) {a : ℚ} (ha : a ≠ 0) (L : Type) [Field L]
    [Algebra ℚ L] :
    Function.Surjective
      ((CommHopfAlgCat.Hom.mapPointsFunctor (adMtilde D ha)).app (CommAlgCat.of ℚ L)) :=
  mapPointsFunctor_adSO_surjective _ _ L

/-- `Ad : G → SO(M̃_a)` is faithfully flat (`a ≠ 0`). -/
theorem adMtilde_faithfullyFlat (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    (adMtilde D ha).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  adSOHom_faithfullyFlat _ _

/-- **`G^ad = SO(M̃_a)/μ` as a quotient of `SO(M̃_a)`**: the coordinate map of
`SO(M̃_a) → G^ad`, with `G → SO(M̃_a) → G^ad` the centre-quotient projection. -/
noncomputable def adQuotMtilde (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    (hopfFT (formMtilde D a)).centerQuotient.obj ⟶ soHopfMtilde D a :=
  adQuotHom _ (formMtilde_nondegenerate D ha) (formMtilde_anisotropic D ha)

theorem adQuotMtilde_comp_adMtilde (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    adQuotMtilde D ha ≫ adMtilde D ha = (hopfFT (formMtilde D a)).centerQuotientι :=
  adQuotHom_comp_adSOHom _ _

/-- **`G^ad ≅ SO(M̃_a)` when `dim M̃_a` is odd.** -/
theorem isIso_adQuotMtilde (D : Datum) {a : ℚ} (ha : a ≠ 0)
    (hodd : Odd (Module.finrank ℚ (Mtilde D))) : IsIso (adQuotMtilde D ha) :=
  isIso_adQuotHom _ _ hodd

end RealLocus.Concrete

#print axioms RealLocus.SOScheme.soPointsEquiv
#print axioms RealLocus.SOScheme.adO
#print axioms RealLocus.SOScheme.pointsMulEquiv_adO
#print axioms RealLocus.SOScheme.det_adMat_eq_one
#print axioms RealLocus.SOScheme.adSOHom
#print axioms RealLocus.SOScheme.soPointsEquiv_adSO
#print axioms RealLocus.SOScheme.toConv_comp_adSO_eq_one_iff
#print axioms RealLocus.SOScheme.mapPointsFunctor_adSO_surjective
#print axioms RealLocus.Concrete.adMtilde_surjective
#print axioms RealLocus.SOScheme.soHopf_smooth
#print axioms RealLocus.SOScheme.adSOHom_faithfullyFlat
#print axioms RealLocus.SOScheme.adQuotHom_comp_adSOHom
#print axioms RealLocus.SOScheme.adQuotHom_injective
#print axioms RealLocus.SOScheme.kernelHopfIdeal_adSO_eq_centerDefiningIdeal
#print axioms RealLocus.SOScheme.isIso_adQuotHom
#print axioms RealLocus.SOScheme.exists_eq_add_smul_volume_of_isCentralPoint
#print axioms RealLocus.Concrete.isIso_adQuotMtilde
#print axioms RealLocus.SOScheme.isCartanInvolutionAtI_centerQuotientι_iff
#print axioms RealLocus.SOScheme.isNontrivialOnRationalQuotients_centerQuotientι
#print axioms RealLocus.SOScheme.isCartanInvolution_innerConjugationIso_of_posDef
#print axioms RealLocus.SOScheme.soMat_mapPoints_adSO
#print axioms RealLocus.SOScheme.GSpin_le_of_conj
#print axioms RealLocus.SOScheme.exists_eq_smul_of_commute
#print axioms RealLocus.SOScheme.adMat_eq_smul_of_isCentralPoint
#print axioms RealLocus.SOScheme.detKernel_eq_smul_of_comp_adQuotHom_eq
#print axioms RealLocus.SOScheme.exists_comp_baseChangeMap_adQuotHom_eq
#print axioms RealLocus.SOScheme.isCartanInvolution_centerQuotient_of_posDef
#print axioms RealLocus.SOScheme.isCartanInvolutionAtI_centerQuotientι_of_posDef
