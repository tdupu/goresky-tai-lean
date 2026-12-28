import GTDomain
import ShimuraDatum
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Goresky–Tai: `κ : G ≅ GSp₄` as an isomorphism of `ℚ`-group schemes (gt-short.tex, Thm 1.4(1))

`n = 2`, `C = ℚ(√d)`, `d < 0`, `a = N(γ) ≠ 0` (`GTComparison.lean`). `G = GSpin(M̃_a)` is the
Hopf algebra `gspinHopf (D0 d hd) a` of `GSpinScheme.lean`, and `GSp₄` is Tau Ceti's symplectic
similitude group scheme `TauCeti.SymplecticSimilitude.coordinateHopfAlgebra ℚ 2` (pairs
`(h, r) ∈ GL₄ × 𝔾_m` with `h J hᵀ = r J`, `J = JFin 2`).

## Construction

`GTComparison.kappa : C̄⁺(M̃_a) ≃ₐ[ℚ] End_ℚ(S₀)` is an isomorphism of `ℚ`-algebras carrying the
reversal to the `b₀`-adjoint (`b0_kappa`). Composed with the symplectic coordinates
`GTDomain.coord` (in which `b₀` is `Matrix.J`) and `Fin 2 ⊕ Fin 2 ≃ Fin 4` it is an algebra
isomorphism `kapF : C̄⁺ ≃ₐ[ℚ] M₄(ℚ)` with `J kapF(x)ᵀ = kapF(x^*) J` (`kapF_reverse`). Its base change
`muF A : A ⊗ C̄⁺ ≃ₐ M₄(A)` (Mathlib `matrixEquivTensor`) works for every commutative `ℚ`-algebra
`A`. For `g ∈ G(A) = GSpinScheme.pointsGroup` (units of `A ⊗ C(M̃_a)` in `A ⊗ C̄⁺`, normalising
`A ⊗ ι(M̃_a)`):

* **the spinor norm** `g^* g = g g^* = ν(g) ∈ Aˣ` (`revMul_eq`, `mul_rev_eq`, `nrmU`): `g^* g`
  commutes with every `1 ⊗ ι(m)` (because `A ⊗ ι(M̃)` is fixed by the reversal), hence with
  `1 ⊗ C̄⁺`, so its image in `M₄(A)` commutes with the matrix units and is scalar;
* `κ_A(g) := (muF(g), ν(g)) ∈ GSp₄(A)` (`kappaPoints`), a group homomorphism natural in `A`
  (`kappaPoints_natural`), injective, and **surjective**: if `x ∈ (A ⊗ C̄⁺)ˣ` has `x x^* = r`
  scalar then `x` normalises `A ⊗ ι(M̃)` (`conj_mem_tensorVectors`). This is the
  five-dimensional fact `GTComparison.mul_ι_mul_inv_mem_range_of_finrank_eq_five` over an
  arbitrary `A`: over `ℚ`, `ι(M̃)` is the kernel of
  `Ψ(c) = (c̃ + c, c^* - c, tr κ(c ω))` (`ω` an odd central volume element, `ker_Psi`), and
  `ker(A ⊗ Ψ) = A ⊗ ker Ψ` since `A` is flat over the field `ℚ` (`Module.Flat.lTensor_exact`).
  The three components vanish at `x (1 ⊗ ι m) x⁻¹` by the grading, by `x^* = r x⁻¹`, and by
  cyclicity of the trace.

## Main results

* `kappaPointsEquiv A : G(A) ≃* GSp₄(A)`, natural in `A` (`kappaPoints_natural`).
* `kappaPointsIso`: the natural isomorphism of functors of points, and **`kappaHopfIso :
  GSp₄ ≅ gspinHopf (D0 d hd) a` in `CommHopfAlgCat ℚ`** (Tau Ceti's `homOfPointsMap`), i.e.
  `κ : G ≅ GSp₄` as affine group schemes over `ℚ`; `pointsMulEquiv_kappaHopfIso` says that on
  `A`-points it is `κ_A`.
* `nu_kappaPoints`: **`ν ∘ κ = N_s`** on `A`-points for every `A`: the multiplier of `κ_A(g)` is
  the scalar `g g^*` (`Grading.Ns`).
* `kappaPoints_rat`: **`κ_ℚ = kappaG`**: on rational points `κ_ℚ` is the matrix, in the
  coordinates `coord`, of `GTComparison.kappaG`, and `kappaPoints_rat_nu` matches the multipliers.
* `periodMap_real_smul`: **`Φ(g · x) = κ_ℝ(g) · Φ(x)` for every `g ∈ G(ℝ)`** (not only
  `G(ℝ)⁺` or `Γ_K`), where `G(ℝ)` acts on `𝒟` by `Ad` and `κ_ℝ(g) = kapR g` is the real matrix of
  `kappaPoints ℝ g` in the coordinates `coord` (`kapR_eq`). The proof is step (a) of
  `GTDomain.periodMap_ratIso_smul` redone over an arbitrary `A` (`stepA`) and then fed to
  `GTDomain.phiMat_tubeAction`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

noncomputable section

open CategoryTheory TensorProduct CliffordAlgebra RealLocus.GSpinScheme RealLocus.Concrete

namespace RealLocus.GT.Hopf

/-! ### Generic tensor lemmas -/

section TensorGeneric

variable {K : Type*} [Field K] (A : Type*) [CommRing A] [Algebra K A]
  {B : Type*} [Ring B] [Algebra K B]

/-- Base change of an anti-multiplicative linear map is anti-multiplicative. -/
theorem lTensor_antimul (φ : B →ₗ[K] B) (hφ : ∀ x y, φ (x * y) = φ y * φ x)
    (x y : A ⊗[K] B) : φ.lTensor A (x * y) = φ.lTensor A y * φ.lTensor A x := by
  induction x with
  | tmul a b =>
    induction y with
    | tmul a' b' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, hφ, mul_comm a a']
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]

/-- The base change of an algebra map, as `lTensor` of its linear map. -/
theorem lTensor_algHom (f : B →ₐ[K] B) (x : A ⊗[K] B) :
    f.toLinearMap.lTensor A x = Algebra.TensorProduct.map (AlgHom.id K A) f x := by
  induction x with
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `1 ⊗ c` is central when `c` is. -/
theorem commute_one_tmul {c : B} (hc : ∀ z, Commute c z) (x : A ⊗[K] B) :
    Commute ((1 : A) ⊗ₜ[K] c) x := by
  induction x with
  | tmul a b =>
    simp only [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      (hc b).eq]
  | add x y hx hy => exact hx.add_right hy

/-- A linear map into a product is zero after base change iff both components are. -/
theorem lTensor_prod_eq_zero_iff {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module K N₁]
    [AddCommGroup N₂] [Module K N₂] [AddCommGroup N₃] [Module K N₃]
    (f : N₁ →ₗ[K] N₂) (g : N₁ →ₗ[K] N₃) (z : A ⊗[K] N₁) :
    (f.prod g).lTensor A z = 0 ↔ f.lTensor A z = 0 ∧ g.lTensor A z = 0 := by
  have key : TensorProduct.prodRight K K A N₂ N₃ ((f.prod g).lTensor A z) =
      (f.lTensor A z, g.lTensor A z) := by
    induction z with
    | tmul a n => simp
    | add x y hx hy => simp only [map_add, hx, hy, Prod.mk_add_mk]
  rw [← (TensorProduct.prodRight K K A N₂ N₃).map_eq_zero_iff, key, Prod.mk_eq_zero]

/-- Base change of right multiplication by `c` is right multiplication by `1 ⊗ c`. -/
theorem lTensor_mulRight (c : B) (z : A ⊗[K] B) :
    (LinearMap.mulRight K c).lTensor A z = z * ((1 : A) ⊗ₜ[K] c) := by
  induction z with
  | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

end TensorGeneric

/-! ### The matrix form of `κ` over `ℚ` -/

/-- The index set of the symplectic coordinates. -/
abbrev Ix := Fin 2 ⊕ Fin 2

/-- `Fin 2 ⊕ Fin 2 ≃ Fin 4`, the reindexing to Tau Ceti's `GSp₄` coordinates. -/
abbrev eIx : Ix ≃ Fin (2 + 2) := finSumFinEquiv

variable {d : ℤ} {hd : d < 0} {γ : Kd d} {a : ℚ}

variable (d) in
/-- `End_ℚ(S₀) ≃ M₄(ℚ)` in the symplectic coordinates `coord`. -/
def coordAlg : Module.End ℚ (Sd d) ≃ₐ[ℚ] Matrix Ix Ix ℚ :=
  ((coord d).conjAlgEquiv ℚ).trans LinearMap.toMatrixAlgEquiv'

theorem coordAlg_apply (X : Module.End ℚ (Sd d)) : coordAlg d X = coordMat d X := rfl

/-- `κ` in symplectic coordinates: `C̄⁺(M̃_a) ≃ₐ[ℚ] M₄(ℚ)`. -/
def kapQ (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    even (formMtilde (D0 d hd) a) ≃ₐ[ℚ] Matrix Ix Ix ℚ :=
  (kappa hd.ne ha ha0).trans (coordAlg d)

theorem kapQ_apply (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (x : even (formMtilde (D0 d hd) a)) : kapQ ha ha0 x = coordMat d (kappa hd.ne ha ha0 x) :=
  rfl

/-- The reversal is the `J`-adjoint: `J κ(x)ᵀ = κ(x^*) J`. -/
theorem kapQ_reverse (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (x : even (formMtilde (D0 d hd) a)) :
    Matrix.J (Fin 2) ℚ * (kapQ ha ha0 x).transpose =
      kapQ ha ha0 (reverseEven _ x) * Matrix.J (Fin 2) ℚ := by
  set M := kapQ ha ha0 x
  set Ms := kapQ ha ha0 (reverseEven _ x)
  set Jm := Matrix.J (Fin 2) ℚ
  have h1 : M.transpose * Jm = Jm * Ms := by
    apply matrix_eq_of_forall_dotProduct
    intro p q
    obtain ⟨s, rfl⟩ := (coord d).surjective p
    obtain ⟨t, rfl⟩ := (coord d).surjective q
    have h := b0_kappa (hd := hd) hd.ne ha ha0 x s t
    rw [b0_eq_coord d hd.ne, b0_eq_coord d hd.ne, ← coordMat_mulVec, ← coordMat_mulVec] at h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    exact h
  have hJJ : Jm * Jm = -1 := Matrix.J_squared (Fin 2) ℚ
  calc Jm * M.transpose = -(Jm * M.transpose * (Jm * Jm)) := by
        rw [hJJ]; simp
    _ = -(Jm * (M.transpose * Jm) * Jm) := by simp only [Matrix.mul_assoc]
    _ = -(Jm * (Jm * Ms) * Jm) := by rw [h1]
    _ = -((Jm * Jm) * Ms * Jm) := by simp only [Matrix.mul_assoc]
    _ = Ms * Jm := by rw [hJJ]; simp

/-- `κ` in Tau Ceti's `Fin 4` coordinates. -/
def kapF (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    even (formMtilde (D0 d hd) a) ≃ₐ[ℚ] Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℚ :=
  (kapQ ha ha0).trans (Matrix.reindexAlgEquiv ℚ ℚ eIx)

theorem kapF_apply (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (x : even (formMtilde (D0 d hd) a)) :
    kapF ha ha0 x = Matrix.reindex eIx eIx (kapQ ha ha0 x) := rfl

theorem JFin_eq_reindex (R : Type*) [CommRing R] :
    TauCeti.JFin 2 R = Matrix.reindex eIx eIx (Matrix.J (Fin 2) R) := rfl

theorem kapF_reverse (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (x : even (formMtilde (D0 d hd) a)) :
    TauCeti.JFin 2 ℚ * (kapF ha ha0 x).transpose =
      kapF ha ha0 (reverseEven _ x) * TauCeti.JFin 2 ℚ := by
  rw [JFin_eq_reindex, kapF_apply, kapF_apply, Matrix.transpose_reindex,
    ← Matrix.reindexLinearEquiv_apply ℚ ℚ, ← Matrix.reindexLinearEquiv_apply ℚ ℚ,
    ← Matrix.reindexLinearEquiv_apply ℚ ℚ, Matrix.reindexLinearEquiv_mul,
    Matrix.reindexLinearEquiv_mul, kapQ_reverse]

/-! ### Base change to a commutative `ℚ`-algebra `A` -/

section Points

variable (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
variable (A : Type) [CommRing A] [Algebra ℚ A]

local notation "Qt" => formMtilde (D0 d hd) a
local notation "Cl" => CliffordAlgebra (formMtilde (D0 d hd) a)
local notation "Ev" => (even (formMtilde (D0 d hd) a))

/-- `muF A : A ⊗ C̄⁺ ≃ₐ M₄(A)`, the base change of `kapF`. -/
def muF : A ⊗[ℚ] Ev ≃ₐ[ℚ] Matrix (Fin (2 + 2)) (Fin (2 + 2)) A :=
  (Algebra.TensorProduct.congr AlgEquiv.refl (kapF (hd := hd) ha ha0)).trans
    (matrixEquivTensor (Fin (2 + 2)) ℚ A).symm

variable {A}

theorem muF_tmul (r : A) (x : Ev) :
    muF (hd := hd) ha ha0 A (r ⊗ₜ x) = r • (kapF ha ha0 x).map (algebraMap ℚ A) := by
  simp [muF, matrixEquivTensor_apply_symm]

theorem muF_algebraMap (r : A) :
    muF (hd := hd) ha ha0 A (algebraMap A (A ⊗[ℚ] Ev) r) = Matrix.scalar (Fin (2 + 2)) r := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    muF_tmul, map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_one_eq_diagonal,
    Matrix.scalar_apply]

omit [Algebra ℚ A] in
theorem scalar_injective {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    Function.Injective (Matrix.scalar n : A → Matrix n n A) := by
  intro r s h
  obtain ⟨i⟩ := ‹Nonempty n›
  have := congrFun (congrFun h i) i
  simpa [Matrix.scalar_apply] using this

include ha ha0 in
/-- `algebraMap A (A ⊗ C̄⁺)` is injective. -/
theorem algebraMap_even_injective :
    Function.Injective (algebraMap A (A ⊗[ℚ] Ev)) := by
  intro r s h
  have := congrArg (muF (hd := hd) ha ha0 A) h
  rw [muF_algebraMap, muF_algebraMap] at this
  exact scalar_injective this

/-- The reversal on `A ⊗ C̄⁺`. -/
abbrev revE : A ⊗[ℚ] Ev →ₗ[ℚ] A ⊗[ℚ] Ev := (reverseEven Qt).lTensor A

theorem revE_mul (x y : A ⊗[ℚ] Ev) : revE (x * y) = revE y * revE x :=
  lTensor_antimul A _ (fun x y => reverseEven_mul x y) x y

theorem revE_one : revE (1 : A ⊗[ℚ] Ev) = 1 := by
  rw [Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, reverseEven_map_one]

theorem revE_revE (x : A ⊗[ℚ] Ev) : revE (revE x) = x := by
  induction x with
  | tmul r e => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The reversal is the `J`-adjoint over `A`**: `J muF(x)ᵀ = muF(x^*) J`. -/
theorem muF_revE (x : A ⊗[ℚ] Ev) :
    TauCeti.JFin 2 A * (muF (hd := hd) ha ha0 A x).transpose = muF (hd := hd) ha ha0 A (revE x) * TauCeti.JFin 2 A := by
  induction x with
  | tmul r e =>
    rw [LinearMap.lTensor_tmul, muF_tmul, muF_tmul, Matrix.transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul, ← TauCeti.JFin_map 2 (algebraMap ℚ A), ← Matrix.transpose_map,
      ← Matrix.map_mul, ← Matrix.map_mul, kapF_reverse]
  | add x y hx hy =>
    rw [map_add, map_add, Matrix.transpose_add, Matrix.mul_add, hx, hy, map_add, Matrix.add_mul]

/-- The `GSp₄` condition `h J hᵀ = (x x^*) J` for `h = muF(x)`. -/
theorem muF_mul_J_mul_transpose (x : A ⊗[ℚ] Ev) :
    muF (hd := hd) ha ha0 A x * TauCeti.JFin 2 A * (muF (hd := hd) ha ha0 A x).transpose =
      muF (hd := hd) ha ha0 A (x * revE x) * TauCeti.JFin 2 A := by
  rw [Matrix.mul_assoc, muF_revE, ← Matrix.mul_assoc, map_mul]

/-! #### Even parts -/

/-- `A ⊗ C̄⁺ → A ⊗ C`. -/
abbrev iotaE : A ⊗[ℚ] Ev →ₐ[ℚ] A ⊗[ℚ] Cl :=
  Algebra.TensorProduct.map (AlgHom.id ℚ A) (even Qt).val

/-- The `ℚ`-linear retraction `C → C̄⁺` (`GSpinScheme.evenProj`). -/
def p0 : Cl →ₗ[ℚ] Ev :=
  (evenProj Qt).codRestrict (Subalgebra.toSubmodule (even Qt))
    (fun x => Submodule.projection_apply_mem _ x)

theorem p0_val (e : Ev) : p0 (hd := hd) (a := a) (e : Cl) = e :=
  Subtype.ext (Submodule.projection_apply_of_mem_left _ e.2)

theorem val_p0 (c : Cl) : ((p0 (hd := hd) (a := a) c : Ev) : Cl) = evenProj Qt c := rfl

variable (A) in
/-- The even part `A ⊗ C → A ⊗ C̄⁺`. -/
abbrev evenPart : A ⊗[ℚ] Cl →ₗ[ℚ] A ⊗[ℚ] Ev := (p0 (hd := hd) (a := a)).lTensor A

theorem evenPart_iotaE (u : A ⊗[ℚ] Ev) : evenPart A (iotaE u) = u := by
  induction u with
  | tmul r e => simp [p0_val]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem iotaE_injective : Function.Injective (iotaE (hd := hd) (a := a) (A := A)) :=
  Function.LeftInverse.injective evenPart_iotaE

theorem iotaE_evenPart_eq (z : A ⊗[ℚ] Cl) : iotaE (evenPart A z) = (evenProj Qt).lTensor A z := by
  induction z with
  | tmul r c => simp [val_p0]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem evenProj_val (e : Ev) : evenProj Qt (e : Cl) = e := by
  rw [← val_p0, p0_val]

theorem iotaE_evenPart {z : A ⊗[ℚ] Cl} (hz : z ∈ tensorEven Qt A) : iotaE (evenPart A z) = z := by
  rw [iotaE_evenPart_eq]; exact (mem_tensorEven_iff z).mp hz

theorem iotaE_mem_tensorEven (u : A ⊗[ℚ] Ev) : iotaE u ∈ tensorEven Qt A := by
  rw [mem_tensorEven_iff]
  induction u with
  | tmul r e => simp [evenProj_val]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem iotaE_algebraMap (r : A) :
    iotaE (algebraMap A (A ⊗[ℚ] Ev) r) = algebraMap A (A ⊗[ℚ] Cl) r := by
  simp [Algebra.TensorProduct.algebraMap_apply]

include ha ha0 in
/-- `algebraMap A (A ⊗ C)` is injective. -/
theorem algebraMap_cl_injective : Function.Injective (algebraMap A (A ⊗[ℚ] Cl)) := by
  intro r s h
  rw [← iotaE_algebraMap, ← iotaE_algebraMap] at h
  exact algebraMap_even_injective ha ha0 (iotaE_injective h)

/-! #### The reversal on `A ⊗ C` -/

/-- The reversal on `A ⊗ C`. -/
abbrev tRev : A ⊗[ℚ] Cl →ₗ[ℚ] A ⊗[ℚ] Cl := (reverse : Cl →ₗ[ℚ] Cl).lTensor A

theorem tRev_mul (x y : A ⊗[ℚ] Cl) : tRev (x * y) = tRev y * tRev x :=
  lTensor_antimul A _ (fun x y => reverse.map_mul x y) x y

theorem tRev_one : tRev (1 : A ⊗[ℚ] Cl) = 1 := by
  rw [Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, reverse.map_one]

theorem tRev_iotaE (u : A ⊗[ℚ] Ev) : tRev (iotaE u) = iotaE (revE u) := by
  induction u with
  | tmul r e => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tRev_ι (m : Mtilde (D0 d hd)) : tRev ((1 : A) ⊗ₜ[ℚ] ι Qt m) = (1 : A) ⊗ₜ[ℚ] ι Qt m := by
  simp

theorem tRev_of_mem_tensorVectors {v : A ⊗[ℚ] Cl} (hv : v ∈ tensorVectors Qt A) : tRev v = v := by
  obtain ⟨t, rfl⟩ := hv
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  congr 1
  congr 1
  apply LinearMap.ext
  rintro ⟨_, m, rfl⟩
  simp

theorem tRev_mem_tensorEven {z : A ⊗[ℚ] Cl} (hz : z ∈ tensorEven Qt A) : tRev z ∈ tensorEven Qt A := by
  rw [← iotaE_evenPart hz, tRev_iotaE]
  exact iotaE_mem_tensorEven _

/-! #### The spinor norm on `A`-points -/

/-- `g^* g` commutes with every `1 ⊗ ι(m)`. -/
theorem revMul_commute_ι (g : pointsGroup Qt A) (m : Mtilde (D0 d hd)) :
    Commute (tRev ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) * ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl))
      ((1 : A) ⊗ₜ[ℚ] ι Qt m) := by
  obtain ⟨-, -, h3, -⟩ := (mem_pointsGroup_iff _).mp g.2
  set G : A ⊗[ℚ] Cl := ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)
  set Gi : A ⊗[ℚ] Cl := (((g : (A ⊗[ℚ] Cl)ˣ)⁻¹ : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)
  set v : A ⊗[ℚ] Cl := (1 : A) ⊗ₜ[ℚ] ι Qt m
  have hfix := tRev_of_mem_tensorVectors (h3 m)
  rw [tRev_mul, tRev_mul, tRev_ι] at hfix
  have hGiG : Gi * G = 1 := Units.inv_mul _
  have hrr : tRev G * tRev Gi = 1 := by rw [← tRev_mul, hGiG, tRev_one]
  show tRev G * G * v = v * (tRev G * G)
  calc tRev G * G * v = tRev G * (G * v * Gi) * G := by
        simp only [mul_assoc, hGiG, mul_one]
    _ = tRev G * (tRev Gi * v * tRev G) * G := by
        congr 2
        rw [mul_assoc (tRev Gi)]
        exact hfix.symm
    _ = (tRev G * tRev Gi) * v * (tRev G * G) := by simp only [mul_assoc]
    _ = v * (tRev G * G) := by rw [hrr, one_mul]

theorem commute_one_tmul_even {W : A ⊗[ℚ] Cl}
    (hW : ∀ m : Mtilde (D0 d hd), Commute W ((1 : A) ⊗ₜ[ℚ] ι Qt m)) {c : Cl}
    (hc : c ∈ evenOdd Qt 0) : Commute W ((1 : A) ⊗ₜ[ℚ] c) := by
  induction c, hc using CliffordAlgebra.even_induction with
  | algebraMap r =>
    have : (1 : A) ⊗ₜ[ℚ] (algebraMap ℚ Cl r) = algebraMap ℚ (A ⊗[ℚ] Cl) r := by
      rw [Algebra.TensorProduct.algebraMap_apply' ]
    rw [this]
    exact Algebra.commutes r W |>.symm
  | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact hx.add_right hy
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    have : (1 : A) ⊗ₜ[ℚ] (ι Qt m₁ * ι Qt m₂ * x) =
        ((1 : A) ⊗ₜ[ℚ] ι Qt m₁) * ((1 : A) ⊗ₜ[ℚ] ι Qt m₂) * ((1 : A) ⊗ₜ[ℚ] x) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [this]
    exact ((hW m₁).mul_right (hW m₂)).mul_right ih

/-- An element of `A ⊗ C̄⁺` commuting with `1 ⊗ C̄⁺` is a scalar. -/
theorem eq_algebraMap_of_commute (w : A ⊗[ℚ] Ev)
    (hw : ∀ e : Ev, Commute w ((1 : A) ⊗ₜ[ℚ] e)) :
    w = algebraMap A _ ((muF (hd := hd) ha ha0 A w) 0 0) := by
  have hsc : muF (hd := hd) ha ha0 A w ∈ Set.range (Matrix.scalar (Fin (2 + 2))) := by
    rw [Matrix.mem_range_scalar_iff_commute_single']
    intro i j
    have hij : Matrix.single i j (1 : A) =
        muF (hd := hd) ha ha0 A ((1 : A) ⊗ₜ[ℚ] (kapF (hd := hd) ha ha0).symm (Matrix.single i j 1)) := by
      rw [muF_tmul, AlgEquiv.apply_symm_apply, one_smul]
      ext k l
      simp [Matrix.single_apply]
    rw [hij]
    exact ((hw _).map (muF (hd := hd) ha ha0 A)).symm
  obtain ⟨r, hr⟩ := hsc
  apply (muF (hd := hd) ha ha0 A).injective
  rw [muF_algebraMap, ← hr]
  simp [Matrix.scalar_apply]

/-- The spinor norm value `ν(g)`. -/
def nrm (g : pointsGroup Qt A) : A :=
  muF (hd := hd) ha ha0 A (evenPart A (tRev ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) *
    ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl))) 0 0

/-- **`g^* g = ν(g)`** for `g ∈ G(A)`. -/
theorem revMul_eq (g : pointsGroup Qt A) :
    tRev ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) * ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) =
      algebraMap A _ (nrm ha ha0 g) := by
  set G : A ⊗[ℚ] Cl := ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)
  have hev : tRev G * G ∈ tensorEven Qt A :=
    mul_mem_tensorEven (tRev_mem_tensorEven g.2.1) g.2.1
  have hW := revMul_commute_ι g
  have hw : ∀ e : Ev, Commute (evenPart A (tRev G * G)) ((1 : A) ⊗ₜ[ℚ] e) := by
    intro e
    apply iotaE_injective
    have h := commute_one_tmul_even hW (c := (e : Cl)) (by rw [← even_toSubmodule]; exact e.2)
    rw [map_mul (iotaE (hd := hd) (a := a) (A := A)), map_mul (iotaE (hd := hd) (a := a) (A := A)),
      iotaE_evenPart hev]
    simpa using h.eq
  have := eq_algebraMap_of_commute ha ha0 _ hw
  rw [← iotaE_evenPart hev, this, iotaE_algebraMap]
  rfl

/-- **`g g^* = ν(g)`** for `g ∈ G(A)`. -/
theorem mul_rev_eq (g : pointsGroup Qt A) :
    ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) * tRev ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) =
      algebraMap A _ (nrm ha ha0 g) := by
  set G : A ⊗[ℚ] Cl := ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)
  set Gi : A ⊗[ℚ] Cl := (((g : (A ⊗[ℚ] Cl)ˣ)⁻¹ : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)
  have h := revMul_eq ha ha0 g
  have hrev : tRev G = algebraMap A _ (nrm ha ha0 g) * Gi := by
    rw [← h, mul_assoc, Units.mul_inv, mul_one]
  rw [hrev, ← mul_assoc, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

theorem nrm_mul_nrm_inv (g : pointsGroup Qt A) : nrm ha ha0 g * nrm ha ha0 g⁻¹ = 1 := by
  apply algebraMap_cl_injective ha ha0
  rw [map_mul, map_one, ← revMul_eq, ← mul_rev_eq]
  set G : A ⊗[ℚ] Cl := ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)
  set Gi : A ⊗[ℚ] Cl := (((g : (A ⊗[ℚ] Cl)ˣ)⁻¹ : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)
  show tRev G * G * (Gi * tRev Gi) = 1
  rw [mul_assoc, ← mul_assoc G, Units.mul_inv, one_mul, ← tRev_mul, Units.inv_mul, tRev_one]

/-- `ν(g)` as a unit. -/
def nrmU (g : pointsGroup Qt A) : Aˣ where
  val := nrm ha ha0 g
  inv := nrm ha ha0 g⁻¹
  val_inv := nrm_mul_nrm_inv ha ha0 g
  inv_val := by
    have := nrm_mul_nrm_inv ha ha0 g⁻¹
    rwa [inv_inv] at this

theorem nrm_mul (g h : pointsGroup Qt A) : nrm ha ha0 (g * h) = nrm ha ha0 g * nrm ha ha0 h := by
  apply algebraMap_cl_injective ha ha0
  rw [← revMul_eq, map_mul, ← revMul_eq, ← revMul_eq]
  show tRev (((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) * ((h : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)) *
      (((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) * ((h : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)) = _
  rw [tRev_mul, revMul_eq ha ha0 g, revMul_eq ha ha0 h]
  calc tRev ((h : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) * tRev ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) *
        (((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) * ((h : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl))
      = tRev ((h : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) * (tRev ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) *
        ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)) * ((h : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [revMul_eq ha ha0 g, ← Algebra.commutes, mul_assoc, revMul_eq ha ha0 h, ← map_mul,
          mul_comm]

/-! #### `κ` on `A`-points -/

/-- The even part of `g ∈ G(A)` as a unit of `A ⊗ C̄⁺`. -/
def evenUnitA (g : pointsGroup Qt A) : (A ⊗[ℚ] Ev)ˣ where
  val := evenPart A ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)
  inv := evenPart A (((g : (A ⊗[ℚ] Cl)ˣ)⁻¹ : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl)
  val_inv := iotaE_injective (by rw [map_mul, iotaE_evenPart g.2.1, iotaE_evenPart g.2.2.1,
    Units.mul_inv, map_one])
  inv_val := iotaE_injective (by rw [map_mul, iotaE_evenPart g.2.1, iotaE_evenPart g.2.2.1,
    Units.inv_mul, map_one])

theorem iotaE_evenUnitA (g : pointsGroup Qt A) :
    iotaE ((evenUnitA g : (A ⊗[ℚ] Ev)ˣ) : A ⊗[ℚ] Ev) = ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) :=
  iotaE_evenPart g.2.1

theorem evenUnitA_mul (g h : pointsGroup Qt A) : evenUnitA (g * h) = evenUnitA g * evenUnitA h :=
  Units.ext (iotaE_injective (by
    rw [Units.val_mul, map_mul, iotaE_evenUnitA, iotaE_evenUnitA, iotaE_evenUnitA]; rfl))

theorem evenUnitA_mul_revE (g : pointsGroup Qt A) :
    ((evenUnitA g : (A ⊗[ℚ] Ev)ˣ) : A ⊗[ℚ] Ev) * revE ((evenUnitA g : (A ⊗[ℚ] Ev)ˣ) : A ⊗[ℚ] Ev) =
      algebraMap A _ (nrm ha ha0 g) := by
  apply iotaE_injective
  rw [map_mul, ← tRev_iotaE, iotaE_evenUnitA, mul_rev_eq, iotaE_algebraMap]

/-- `muF(x) ∈ GSp₄(A)` with multiplier `r` iff `x x^* = r`. -/
theorem mem_GSp_iff (x : A ⊗[ℚ] Ev) (r : A) :
    muF (hd := hd) ha ha0 A x * TauCeti.JFin 2 A * (muF (hd := hd) ha ha0 A x).transpose = r • TauCeti.JFin 2 A ↔
      x * revE x = algebraMap A _ r := by
  rw [muF_mul_J_mul_transpose]
  constructor
  · intro h
    apply (muF (hd := hd) ha ha0 A).injective
    rw [muF_algebraMap]
    have hJ : TauCeti.JFin 2 A * TauCeti.JFin 2 A = -1 := TauCeti.JFin_mul_self 2 A
    have := congrArg (· * (-TauCeti.JFin 2 A)) h
    simp only [Matrix.mul_neg, Matrix.mul_assoc, hJ, neg_neg, Matrix.mul_one,
      Matrix.smul_mul] at this
    rw [this, smul_neg, neg_neg, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  · intro h
    rw [h, muF_algebraMap, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul,
      Matrix.one_mul]

variable (A) in
/-- **`κ_A : G(A) → GSp₄(A)`**, `g ↦ (muF(g), ν(g))`. -/
def kappaPoints : pointsGroup Qt A →* TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 A where
  toFun g := ⟨(Units.map (muF (hd := hd) ha ha0 A).toRingHom.toMonoidHom (evenUnitA g), nrmU ha ha0 g), by
    rw [TauCeti.SymplecticSimilitude.mem_pointsSubgroup_iff]
    exact (mem_GSp_iff ha ha0 _ _).mpr (evenUnitA_mul_revE ha ha0 g)⟩
  map_one' := by
    apply Subtype.ext
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · change muF (hd := hd) ha ha0 A (evenPart A 1) = 1
      rw [← map_one (iotaE (hd := hd) (a := a) (A := A)), evenPart_iotaE, map_one]
    · show nrm ha ha0 1 = 1
      have := nrm_mul_nrm_inv ha ha0 (1 : pointsGroup Qt A)
      rw [inv_one] at this
      have h2 := nrm_mul ha ha0 (1 : pointsGroup Qt A) 1
      rw [mul_one] at h2
      calc nrm ha ha0 (1 : pointsGroup Qt A) = nrm ha ha0 1 * (nrm ha ha0 1 * nrm ha ha0 1) := by
            rw [this, mul_one]
        _ = 1 := by rw [← h2, this]
  map_mul' g h := by
    apply Subtype.ext
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · change muF (hd := hd) ha ha0 A ((evenUnitA (g * h) : (A ⊗[ℚ] Ev)ˣ) : A ⊗[ℚ] Ev) = _
      rw [evenUnitA_mul, Units.val_mul, map_mul]
      rfl
    · exact nrm_mul ha ha0 g h

theorem coe_kappaPoints_fst (g : pointsGroup Qt A) :
    (((kappaPoints ha ha0 A g : TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 A) :
      GL (Fin (2 + 2)) A × Aˣ).1 : Matrix (Fin (2 + 2)) (Fin (2 + 2)) A) =
      muF (hd := hd) ha ha0 A ((evenUnitA g : (A ⊗[ℚ] Ev)ˣ) : A ⊗[ℚ] Ev) := rfl

/-- **`ν ∘ κ = N_s`** on `A`-points: the multiplier of `κ_A(g)` is `g g^*`. -/
theorem nu_kappaPoints (g : pointsGroup Qt A) :
    algebraMap A (A ⊗[ℚ] Cl)
        ((TauCeti.SymplecticSimilitude.multiplierPoints ℚ 2 A (kappaPoints ha ha0 A g) : Aˣ) : A) =
      ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) * tRev ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl) :=
  (mul_rev_eq ha ha0 g).symm

theorem kappaPoints_injective : Function.Injective (kappaPoints (hd := hd) ha ha0 A) := by
  intro g h hgh
  have h1 := congrArg (fun p : TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 A =>
    (((p : GL (Fin (2 + 2)) A × Aˣ).1 : GL (Fin (2 + 2)) A) : Matrix (Fin (2 + 2)) (Fin (2 + 2)) A))
    hgh
  simp only [coe_kappaPoints_fst] at h1
  have h2 := congrArg iotaE ((muF (hd := hd) ha ha0 A).injective h1)
  rw [iotaE_evenUnitA, iotaE_evenUnitA] at h2
  exact Subtype.ext (Units.ext h2)

/-! #### Surjectivity: `A ⊗ ι(M̃)` is the kernel of `A ⊗ Ψ` -/

/-- The trace functional `τ(c) = tr κ(c⁺)` on `C(M̃_a)`. -/
def tauQ : Cl →ₗ[ℚ] ℚ :=
  Matrix.traceLinearMap (Fin (2 + 2)) ℚ ℚ ∘ₗ (kapF (hd := hd) ha ha0).toLinearMap ∘ₗ p0

theorem tauQ_coe (e : Ev) : tauQ ha ha0 (e : Cl) = Matrix.trace (kapF ha ha0 e) := by
  simp [tauQ, p0_val]

theorem tauQ_algebraMap (s : ℚ) : tauQ (hd := hd) ha ha0 (algebraMap ℚ Cl s) = 4 * s := by
  rw [show algebraMap ℚ Cl s = ((algebraMap ℚ Ev s : Ev) : Cl) from rfl, tauQ_coe,
    AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

theorem mem_even_of_mem_evenOdd {x : Cl} (h : x ∈ evenOdd Qt 0) : x ∈ even Qt := by
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]; exact h

theorem mul_mem_evenOdd_zero_of_odd {x y : Cl} (hx : x ∈ evenOdd Qt 1) (hy : y ∈ evenOdd Qt 1) :
    x * y ∈ evenOdd Qt 0 := by
  have h := SetLike.mul_mem_graded hx hy
  rwa [show (1 : ZMod 2) + 1 = 0 from rfl] at h

/-- The trace of `κ(P)` vanishes if `P` anticommutes with an element `u` of nonzero scalar
square. -/
theorem trace_kapF_eq_zero (P u : Ev) {c : ℚ} (hc : c ≠ 0) (hu : u * u = algebraMap ℚ Ev c)
    (hanti : u * P = -(P * u)) : Matrix.trace (kapF (hd := hd) ha ha0 P) = 0 := by
  set U := kapF (hd := hd) ha ha0 u
  set M := kapF (hd := hd) ha ha0 P
  have hUU : U * U = c • (1 : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℚ) := by
    rw [← map_mul, hu, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
  have hUM : U * M = -(M * U) := by rw [← map_mul, hanti, map_neg, map_mul]
  have h1 : Matrix.trace (U * M * U) = c * Matrix.trace M := by
    rw [Matrix.trace_mul_cycle, hUU, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul]
  have h2 : Matrix.trace (U * M * U) = -(c * Matrix.trace M) := by
    rw [hUM, Matrix.neg_mul, Matrix.mul_assoc, hUU, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  have h3 : c * Matrix.trace M = 0 := by linarith
  exact (mul_eq_zero.mp h3).resolve_left hc

/-- `τ(ι(v) ω) = 0` for `v` anisotropic with an anisotropic orthogonal partner `w`
(`ω` central and odd): `ι(v) ι(w)` anticommutes with `ι(v) ω`. -/
theorem tauQ_ι_mul_vol {vol : Cl} (hvol : vol ∈ evenOdd Qt 1) (hcen : ∀ z, Commute vol z)
    {v w : Mtilde (D0 d hd)} (hvw : QuadraticMap.IsOrtho Qt v w) (hv : Qt v ≠ 0) (hw : Qt w ≠ 0) :
    tauQ ha ha0 (ι Qt v * vol) = 0 := by
  have hc : ι Qt w * ι Qt v = -(ι Qt v * ι Qt w) :=
    ι_mul_ι_comm_of_isOrtho (QuadraticMap.isOrtho_comm.mp hvw)
  let u : Ev := ⟨ι Qt v * ι Qt w, mem_even_of_mem_evenOdd (ι_mul_ι_mem_evenOdd_zero _ _ _)⟩
  let P : Ev := ⟨ι Qt v * vol,
    mem_even_of_mem_evenOdd (mul_mem_evenOdd_zero_of_odd (ι_mem_evenOdd_one _ _) hvol)⟩
  have hu : u * u = algebraMap ℚ Ev (-(Qt v * Qt w)) := by
    apply Subtype.ext
    show ι Qt v * ι Qt w * (ι Qt v * ι Qt w) = algebraMap ℚ Cl (-(Qt v * Qt w))
    calc ι Qt v * ι Qt w * (ι Qt v * ι Qt w) = ι Qt v * (ι Qt w * ι Qt v) * ι Qt w := by
          simp only [mul_assoc]
      _ = -((ι Qt v * ι Qt v) * (ι Qt w * ι Qt w)) := by
          rw [hc]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = _ := by rw [ι_sq_scalar, ι_sq_scalar, ← map_mul, ← map_neg]
  have hanti : u * P = -(P * u) := by
    apply Subtype.ext
    show ι Qt v * ι Qt w * (ι Qt v * vol) = -(ι Qt v * vol * (ι Qt v * ι Qt w))
    calc ι Qt v * ι Qt w * (ι Qt v * vol) = ι Qt v * (ι Qt w * ι Qt v) * vol := by
          simp only [mul_assoc]
      _ = -(ι Qt v * ι Qt v * ι Qt w * vol) := by
          rw [hc]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(ι Qt v * vol * (ι Qt v * ι Qt w)) := by
          rw [mul_assoc (ι Qt v) vol, (hcen _).eq]; simp only [mul_assoc]
  have := trace_kapF_eq_zero ha ha0 P u (neg_ne_zero.mpr (mul_ne_zero hv hw)) hu hanti
  rw [show ι Qt v * vol = (P : Cl) from rfl, tauQ_coe]
  exact this

/-- `τ(ι(m) ω) = 0` for every `m`, `ω` the volume element of an orthogonal basis. -/
theorem tauQ_ι_mul_vol_all {l : List (Mtilde (D0 d hd))} (hl : l.Pairwise (QuadraticMap.IsOrtho Qt))
    (hspan : Submodule.span ℚ {x | x ∈ l} = ⊤) (hlen : l.length = 5)
    (haniso : ∀ v ∈ l, Qt v ≠ 0) (m : Mtilde (D0 d hd)) :
    tauQ ha ha0 (ι Qt m * (l.map (ι Qt)).prod) = 0 := by
  have hvol : (l.map (ι Qt)).prod ∈ evenOdd Qt 1 :=
    prod_map_ι_mem_evenOdd_one_of_odd_length (by rw [hlen]; decide)
  have hcen : ∀ z : Cl, Commute (l.map (ι Qt)).prod z := fun z =>
    (Subalgebra.mem_center_iff.mp
      (prod_map_ι_mem_center_of_odd_length hl (by rw [hlen]; decide) hspan) z).symm
  have hl0 : ∀ v ∈ l, tauQ ha ha0 (ι Qt v * (l.map (ι Qt)).prod) = 0 := by
    obtain ⟨e0, e1, e2, e3, e4, rfl⟩ : ∃ e0 e1 e2 e3 e4, l = [e0, e1, e2, e3, e4] := by
      match l, hlen with
      | [e0, e1, e2, e3, e4], _ => exact ⟨e0, e1, e2, e3, e4, rfl⟩
    have h0 := (List.pairwise_cons.mp hl).1
    have o1 : QuadraticMap.IsOrtho Qt e0 e1 := h0 e1 (by simp)
    have o2 : QuadraticMap.IsOrtho Qt e0 e2 := h0 e2 (by simp)
    have o3 : QuadraticMap.IsOrtho Qt e0 e3 := h0 e3 (by simp)
    have o4 : QuadraticMap.IsOrtho Qt e0 e4 := h0 e4 (by simp)
    have a0 := haniso e0 (by simp)
    have a1 := haniso e1 (by simp)
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact tauQ_ι_mul_vol ha ha0 hvol hcen o1 a0 a1
    · exact tauQ_ι_mul_vol ha ha0 hvol hcen (QuadraticMap.isOrtho_comm.mp o1) a1 a0
    · exact tauQ_ι_mul_vol ha ha0 hvol hcen (QuadraticMap.isOrtho_comm.mp o2)
        (haniso _ (by simp)) a0
    · exact tauQ_ι_mul_vol ha ha0 hvol hcen (QuadraticMap.isOrtho_comm.mp o3)
        (haniso _ (by simp)) a0
    · exact tauQ_ι_mul_vol ha ha0 hvol hcen (QuadraticMap.isOrtho_comm.mp o4)
        (haniso _ (by simp)) a0
  have hf : tauQ ha ha0 ∘ₗ LinearMap.mulRight ℚ (l.map (ι Qt)).prod ∘ₗ ι Qt = 0 :=
    LinearMap.ext_on hspan (fun v hv => by simpa using hl0 v hv)
  simpa using LinearMap.congr_fun hf m

/-- `Ψ(c) = (c̃ + c, c^* - c, τ(c ω))`. -/
def Psi (vol : Cl) : Cl →ₗ[ℚ] Cl × (Cl × ℚ) :=
  ((involute : Cl →ₐ[ℚ] Cl).toLinearMap + LinearMap.id).prod
    (((reverse : Cl →ₗ[ℚ] Cl) - LinearMap.id).prod (tauQ ha ha0 ∘ₗ LinearMap.mulRight ℚ vol))

/-- **`ker Ψ = ι(M̃)`** over `ℚ`. -/
theorem exact_Psi {l : List (Mtilde (D0 d hd))} (hl : l.Pairwise (QuadraticMap.IsOrtho Qt))
    (hspan : Submodule.span ℚ {x | x ∈ l} = ⊤) (hlen : l.length = 5)
    (haniso : ∀ v ∈ l, Qt v ≠ 0) :
    Function.Exact (ι Qt) (Psi ha ha0 (l.map (ι Qt)).prod) := by
  have hs := prod_map_ι_sq_scalar (Q := Qt) hl
  have hs0 := neg_one_pow_choose_two_mul_prod_map_ne_zero (Q := Qt) haniso
  have key : ∀ y, Psi ha ha0 (l.map (ι Qt)).prod y =
      (involute y + y, reverse y - y, tauQ ha ha0 (y * (l.map (ι Qt)).prod)) := fun _ => rfl
  intro y
  constructor
  · intro h
    rw [key] at h
    simp only [Prod.mk_eq_zero] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hodd : y ∈ evenOdd Qt 1 := involute_eq_neg_iff.mp (eq_neg_of_add_eq_zero_left h1)
    have hrev : reverse y = y := sub_eq_zero.mp h2
    obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp
      (mem_range_ι_sup_span_of_mem_evenOdd_one_of_reverse_eq_of_length_eq_five hl hspan hlen hodd
        hrev)
    obtain ⟨w, rfl⟩ := hy₁
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    rw [← hy, add_mul, map_add, tauQ_ι_mul_vol_all ha ha0 hl hspan hlen haniso, zero_add,
      smul_mul_assoc, map_smul, hs, tauQ_algebraMap, smul_eq_mul] at h3
    have hc : c = 0 := (mul_eq_zero.mp h3).resolve_right (mul_ne_zero (by norm_num) hs0)
    rw [← hy, hc, zero_smul, add_zero]
    exact ⟨w, rfl⟩
  · rintro ⟨m, rfl⟩
    rw [key, involute_ι, reverse_ι, neg_add_cancel, sub_self,
      tauQ_ι_mul_vol_all ha ha0 hl hspan hlen haniso, Prod.mk_zero_zero, Prod.mk_zero_zero]

omit [Algebra ℚ A] in
theorem range_lTensor_ι_le [Algebra ℚ A] :
    LinearMap.range ((ι Qt).lTensor A) ≤ tensorVectors Qt A := by
  rintro _ ⟨t, rfl⟩
  have : ι Qt = (LinearMap.range (ι Qt)).subtype ∘ₗ (ι Qt).rangeRestrict :=
    LinearMap.ext fun _ => rfl
  rw [this, LinearMap.lTensor_comp, LinearMap.comp_apply]
  exact ⟨_, rfl⟩

theorem tInv_of_mem_tensorEven {z : A ⊗[ℚ] Cl} (hz : z ∈ tensorEven Qt A) :
    Algebra.TensorProduct.map (AlgHom.id ℚ A) (involute : Cl →ₐ[ℚ] Cl) z = z := by
  rw [← lTensor_algHom]
  obtain ⟨t, rfl⟩ := hz
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  congr 1
  congr 1
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  show involute x = x
  exact involute_eq_of_mem_even (by rw [← even_toSubmodule]; exact hx)

theorem lid_lTensor_tauQ_iotaE (u : A ⊗[ℚ] Ev) :
    Algebra.TensorProduct.rid ℚ ℚ A ((tauQ ha ha0).lTensor A (iotaE u)) =
      Matrix.trace (muF (hd := hd) ha ha0 A u) := by
  induction u with
  | tmul r e =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val,
      LinearMap.lTensor_tmul, tauQ_coe, Algebra.TensorProduct.rid_tmul, muF_tmul,
      Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, ← map_sum, Algebra.smul_def,
      mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.trace_add]

include ha ha0 in
/-- **The five-dimensional normalisation lemma over `A`**: an even unit `X` of `A ⊗ C` with
`X^* = r X⁻¹`, `r ∈ Aˣ`, conjugates `1 ⊗ ι(m)` into `A ⊗ ι(M̃)`. -/
theorem conj_mem_tensorVectors {X Xi : A ⊗[ℚ] Cl} (hX : X ∈ tensorEven Qt A)
    (hXi : Xi ∈ tensorEven Qt A) (hXiX : Xi * X = 1) (r : Aˣ)
    (hrev : tRev X = algebraMap A _ (r : A) * Xi)
    (hrevi : tRev Xi = algebraMap A _ ((r⁻¹ : Aˣ) : A) * X) (m : Mtilde (D0 d hd)) :
    X * ((1 : A) ⊗ₜ[ℚ] ι Qt m) * Xi ∈ tensorVectors Qt A := by
  obtain ⟨l, hl, hlen, hspan, haniso⟩ :=
    (formMtilde_nondegenerate (D0 d hd) ha0).exists_list_pairwise_isOrtho
  rw [finrank_Mtilde] at hlen
  have hvol : (l.map (ι Qt)).prod ∈ evenOdd Qt 1 :=
    prod_map_ι_mem_evenOdd_one_of_odd_length (by rw [hlen]; decide)
  have hcen : ∀ z : Cl, Commute (l.map (ι Qt)).prod z := fun z =>
    (Subalgebra.mem_center_iff.mp
      (prod_map_ι_mem_center_of_odd_length hl (by rw [hlen]; decide) hspan) z).symm
  have hexA := Module.Flat.lTensor_exact A (exact_Psi ha ha0 hl hspan hlen haniso)
  apply range_lTensor_ι_le
  refine (hexA _).mp ?_
  rw [Psi, lTensor_prod_eq_zero_iff, lTensor_prod_eq_zero_iff]
  refine ⟨?_, ?_, ?_⟩
  · have e3 : Algebra.TensorProduct.map (AlgHom.id ℚ A) (involute : Cl →ₐ[ℚ] Cl)
        ((1 : A) ⊗ₜ[ℚ] ι Qt m) = -((1 : A) ⊗ₜ[ℚ] ι Qt m) := by
      rw [Algebra.TensorProduct.map_tmul, involute_ι, TensorProduct.tmul_neg, AlgHom.id_apply]
    rw [LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.lTensor_id, LinearMap.id_apply,
      lTensor_algHom, map_mul, map_mul, tInv_of_mem_tensorEven hX, tInv_of_mem_tensorEven hXi, e3]
    simp only [mul_neg, neg_mul, neg_add_cancel]
  · rw [LinearMap.lTensor_sub, LinearMap.sub_apply, LinearMap.lTensor_id, LinearMap.id_apply,
      sub_eq_zero]
    show tRev (X * ((1 : A) ⊗ₜ[ℚ] ι Qt m) * Xi) = X * ((1 : A) ⊗ₜ[ℚ] ι Qt m) * Xi
    rw [tRev_mul, tRev_mul, tRev_ι, hrev, hrevi]
    simp only [← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul,
      Units.mul_inv, one_smul, mul_assoc]
  · rw [LinearMap.lTensor_comp, LinearMap.comp_apply, lTensor_mulRight]
    set x := evenPart A X
    set xi := evenPart A Xi
    have hXe : iotaE x = X := iotaE_evenPart hX
    have hXie : iotaE xi = Xi := iotaE_evenPart hXi
    have hxix : xi * x = 1 := iotaE_injective (by rw [map_mul, hXe, hXie, hXiX, map_one])
    let Pm : Ev := ⟨ι Qt m * (l.map (ι Qt)).prod,
      mem_even_of_mem_evenOdd (mul_mem_evenOdd_zero_of_odd (ι_mem_evenOdd_one _ _) hvol)⟩
    have hP : iotaE ((1 : A) ⊗ₜ[ℚ] Pm) =
        ((1 : A) ⊗ₜ[ℚ] ι Qt m) * ((1 : A) ⊗ₜ[ℚ] (l.map (ι Qt)).prod) := by
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        AlgHom.id_apply]
      rfl
    have hZ : X * ((1 : A) ⊗ₜ[ℚ] ι Qt m) * Xi * ((1 : A) ⊗ₜ[ℚ] (l.map (ι Qt)).prod) =
        iotaE (x * ((1 : A) ⊗ₜ[ℚ] Pm) * xi) := by
      rw [map_mul, map_mul, hXe, hXie, hP, mul_assoc _ Xi,
        ← (commute_one_tmul A hcen Xi).eq]
      simp only [mul_assoc]
    rw [hZ]
    apply (Algebra.TensorProduct.rid ℚ ℚ A).injective
    rw [lid_lTensor_tauQ_iotaE, map_zero, map_mul, map_mul, Matrix.trace_mul_cycle,
      ← map_mul, hxix, map_one, Matrix.one_mul, ← lid_lTensor_tauQ_iotaE, hP]
    have h0 : tauQ ha ha0 (ι Qt m * (l.map (ι Qt)).prod) = 0 :=
      tauQ_ι_mul_vol_all ha ha0 hl hspan hlen haniso m
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.lTensor_tmul, h0,
      TensorProduct.tmul_zero, map_zero]

/-- **`κ_A` is surjective.** -/
theorem kappaPoints_surjective : Function.Surjective (kappaPoints (hd := hd) ha ha0 A) := by
  rintro ⟨⟨h, r⟩, hp⟩
  rw [TauCeti.SymplecticSimilitude.mem_pointsSubgroup_iff] at hp
  set x := (muF (hd := hd) ha ha0 A).symm (h : Matrix (Fin (2 + 2)) (Fin (2 + 2)) A)
  set xi := (muF (hd := hd) ha ha0 A).symm
    ((h⁻¹ : GL (Fin (2 + 2)) A) : Matrix (Fin (2 + 2)) (Fin (2 + 2)) A)
  have hmx : muF (hd := hd) ha ha0 A x = h := AlgEquiv.apply_symm_apply _ _
  have hmxi : muF (hd := hd) ha ha0 A xi = ((h⁻¹ : GL (Fin (2 + 2)) A) :
      Matrix (Fin (2 + 2)) (Fin (2 + 2)) A) := AlgEquiv.apply_symm_apply _ _
  have hxxi : x * xi = 1 :=
    (muF (hd := hd) ha ha0 A).injective (by rw [map_mul, hmx, hmxi, map_one]; exact h.mul_inv)
  have hxix : xi * x = 1 :=
    (muF (hd := hd) ha ha0 A).injective (by rw [map_mul, hmx, hmxi, map_one]; exact h.inv_mul)
  have hxr : x * revE x = algebraMap A _ (r : A) :=
    (mem_GSp_iff ha ha0 x r).mp (by rw [hmx]; exact hp)
  have hrevx : revE x = algebraMap A _ (r : A) * xi := by
    calc revE x = xi * x * revE x := by rw [hxix, one_mul]
      _ = xi * algebraMap A _ (r : A) := by rw [mul_assoc, hxr]
      _ = _ := (Algebra.commutes _ _).symm
  set X : A ⊗[ℚ] Cl := iotaE x
  set Xi : A ⊗[ℚ] Cl := iotaE xi
  have hXXi : X * Xi = 1 := by rw [← map_mul, hxxi, map_one]
  have hXiX : Xi * X = 1 := by rw [← map_mul, hxix, map_one]
  have hrev : tRev X = algebraMap A _ (r : A) * Xi := by
    rw [tRev_iotaE, hrevx, map_mul, iotaE_algebraMap]
  have h1 : tRev Xi * tRev X = 1 := by rw [← tRev_mul, hXXi, tRev_one]
  have h2 : tRev X * (algebraMap A _ ((r⁻¹ : Aˣ) : A) * X) = 1 := by
    rw [hrev, ← Algebra.smul_def, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul,
      Units.mul_inv, one_smul, hXiX]
  have hrevi : tRev Xi = algebraMap A _ ((r⁻¹ : Aˣ) : A) * X := by
    calc tRev Xi = tRev Xi * (tRev X * (algebraMap A _ ((r⁻¹ : Aˣ) : A) * X)) := by
          rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  let U : (A ⊗[ℚ] Cl)ˣ := ⟨X, Xi, hXXi, hXiX⟩
  have hU : U ∈ pointsGroup Qt A := by
    rw [mem_pointsGroup_iff]
    refine ⟨iotaE_mem_tensorEven x, iotaE_mem_tensorEven xi, fun m => ?_, fun m => ?_⟩
    · exact conj_mem_tensorVectors ha ha0 (iotaE_mem_tensorEven x) (iotaE_mem_tensorEven xi)
        hXiX r hrev hrevi m
    · exact conj_mem_tensorVectors ha ha0 (iotaE_mem_tensorEven xi) (iotaE_mem_tensorEven x)
        hXXi r⁻¹ hrevi (by rw [inv_inv]; exact hrev) m
  refine ⟨⟨U, hU⟩, ?_⟩
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · change muF (hd := hd) ha ha0 A (evenPart A X) = h
    rw [evenPart_iotaE, hmx]
  · change nrm ha ha0 ⟨U, hU⟩ = r
    apply algebraMap_cl_injective ha ha0
    rw [← revMul_eq]
    change tRev X * X = _
    rw [hrev, mul_assoc, hXiX, mul_one]

variable (A) in
/-- **`κ_A : G(A) ≃* GSp₄(A)`.** -/
def kappaPointsEquiv : pointsGroup Qt A ≃* TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 A :=
  MulEquiv.ofBijective (kappaPoints ha ha0 A)
    ⟨kappaPoints_injective ha ha0, kappaPoints_surjective ha ha0⟩

theorem kappaPointsEquiv_apply (g : pointsGroup Qt A) :
    kappaPointsEquiv ha ha0 A g = kappaPoints ha ha0 A g := rfl

/-! #### Naturality in `A` -/

variable {B : Type} [CommRing B] [Algebra ℚ B]

theorem evenPart_tmap (φ : A →ₐ[ℚ] B) (z : A ⊗[ℚ] Cl) :
    evenPart B (tmap Qt φ z) =
      Algebra.TensorProduct.map φ (AlgHom.id ℚ Ev) (evenPart A z) := by
  induction z with
  | tmul r c => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem muF_map (φ : A →ₐ[ℚ] B) (u : A ⊗[ℚ] Ev) :
    muF (hd := hd) ha ha0 B (Algebra.TensorProduct.map φ (AlgHom.id ℚ Ev) u) =
      (muF (hd := hd) ha ha0 A u).map φ := by
  induction u with
  | tmul r e =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, muF_tmul, muF_tmul]
    ext i j
    simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    ext i j
    simp

theorem nrm_pointsMap (φ : A →ₐ[ℚ] B) (g : pointsGroup Qt A) :
    nrm ha ha0 (pointsMap Qt φ g) = φ (nrm ha ha0 g) := by
  unfold nrm
  rw [coe_pointsMap, ← tmap_endo_lTensor, ← map_mul, evenPart_tmap, muF_map, Matrix.map_apply]

/-- **`κ` is natural in the value algebra.** -/
theorem kappaPoints_natural (φ : A →ₐ[ℚ] B) (g : pointsGroup Qt A) :
    kappaPoints ha ha0 B (pointsMap Qt φ g) =
      TauCeti.ConstantFormSimilitude.pointsSubgroupMap ℚ (2 + 2) (TauCeti.JFin 2 ℚ) φ
        (kappaPoints ha ha0 A g) := by
  apply Subtype.ext
  rw [TauCeti.ConstantFormSimilitude.coe_pointsSubgroupMap]
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · change muF (hd := hd) ha ha0 B (evenPart B (tmap Qt φ
        ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl))) =
      (muF (hd := hd) ha ha0 A (evenPart A ((g : (A ⊗[ℚ] Cl)ˣ) : A ⊗[ℚ] Cl))).map φ
    rw [evenPart_tmap, muF_map]
  · exact nrm_pointsMap ha ha0 φ g

/-! #### `κ` as an isomorphism of Hopf algebras -/

variable (A) in
/-- `κ` on the points of the coordinate Hopf algebras. -/
def kappaHopfPointsEquiv :
    TauCeti.HopfAlgebra.points (R := ℚ) (H := gspinHopf (D0 d hd) a) (CommAlgCat.of ℚ A) ≃*
      TauCeti.HopfAlgebra.points (R := ℚ)
        (H := TauCeti.SymplecticSimilitude.coordinateHopfAlgebra ℚ 2) (CommAlgCat.of ℚ A) :=
  ((pointsMulEquiv Qt (CommAlgCat.of ℚ A)).trans (kappaPointsEquiv ha ha0 A)).trans
    (TauCeti.SymplecticSimilitude.pointsMulEquiv ℚ 2 A).symm

theorem pointsMulEquiv_kappaHopfPointsEquiv
    (p : TauCeti.HopfAlgebra.points (R := ℚ) (H := gspinHopf (D0 d hd) a) (CommAlgCat.of ℚ A)) :
    TauCeti.SymplecticSimilitude.pointsMulEquiv ℚ 2 A (kappaHopfPointsEquiv ha ha0 A p) =
      kappaPoints ha ha0 A (pointsMulEquiv Qt (CommAlgCat.of ℚ A) p) := by
  rw [kappaHopfPointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    MulEquiv.trans_apply, kappaPointsEquiv_apply]

theorem mapValue_kappaHopfPointsEquiv (φ : A →ₐ[ℚ] B)
    (p : TauCeti.HopfAlgebra.points (R := ℚ) (H := gspinHopf (D0 d hd) a) (CommAlgCat.of ℚ A)) :
    AlgHom.mapValue (H := TauCeti.SymplecticSimilitude.coordinateHopfAlgebra ℚ 2) φ
        (kappaHopfPointsEquiv ha ha0 A p) =
      kappaHopfPointsEquiv ha ha0 B (AlgHom.mapValue (H := gspinHopf (D0 d hd) a) φ p) := by
  apply (TauCeti.SymplecticSimilitude.pointsMulEquiv ℚ 2 B).injective
  rw [TauCeti.SymplecticSimilitude.pointsMulEquiv_mapValue, pointsMulEquiv_kappaHopfPointsEquiv,
    pointsMulEquiv_kappaHopfPointsEquiv, ← kappaPoints_natural]
  have h := map_pointsMulEquiv (Q := Qt) (CommAlgCat.ofHom φ) p
  rw [CommAlgCat.hom_ofHom] at h
  rw [h]

set_option maxRecDepth 8000 in
variable (hd) in
/-- **`κ` as a natural isomorphism of functors of points** `G(-) ≅ GSp₄(-)` on commutative
`ℚ`-algebras. -/
def kappaPointsIso :
    TauCeti.HopfAlgebra.pointsFunctor (R := ℚ) (H := gspinHopf (D0 d hd) a) ≅
      TauCeti.HopfAlgebra.pointsFunctor (R := ℚ)
        (H := TauCeti.SymplecticSimilitude.coordinateHopfAlgebra ℚ 2) :=
  NatIso.ofComponents (fun A => (kappaHopfPointsEquiv ha ha0 A).toGrpIso) fun {A B} f => by
    ext p
    change kappaHopfPointsEquiv ha ha0 B ((TauCeti.HopfAlgebra.pointsFunctor.map f) p) =
      (TauCeti.HopfAlgebra.pointsFunctor.map f) (kappaHopfPointsEquiv ha ha0 A p)
    exact (congrArg (kappaHopfPointsEquiv ha ha0 B)
      (TauCeti.HopfAlgebra.pointsFunctor_map_eq_mapValue f p)).trans
      ((mapValue_kappaHopfPointsEquiv ha ha0 f.hom p).symm.trans
        (TauCeti.HopfAlgebra.pointsFunctor_map_eq_mapValue f (kappaHopfPointsEquiv ha ha0 A p)).symm)

variable (hd) in
/-- The morphism of Hopf algebras `𝒪(GSp₄) ⟶ 𝒪(G)` inducing `κ` on points. -/
def kappaHopfHom :
    TauCeti.SymplecticSimilitude.coordinateHopfAlgebra ℚ 2 ⟶ gspinHopf (D0 d hd) a :=
  TauCeti.CommHopfAlgCat.homOfPointsMap (kappaPointsIso hd ha ha0).hom

instance : IsIso (kappaHopfHom hd ha ha0) := by
  have h : IsIso (CommHopfAlgCat.Hom.mapPointsFunctor (kappaHopfHom hd ha ha0)) := by
    rw [kappaHopfHom, TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap]
    infer_instance
  exact TauCeti.CommHopfAlgCat.isIso_of_isIso_mapPointsFunctor _

variable (hd) in
/-- **gt-short Theorem 1.4(1): `κ : G ≅ GSp₄` as affine group schemes over `ℚ`**, i.e. an
isomorphism `𝒪(GSp₄) ≅ 𝒪(G)` of commutative Hopf `ℚ`-algebras. -/
def kappaHopfIso :
    TauCeti.SymplecticSimilitude.coordinateHopfAlgebra ℚ 2 ≅ gspinHopf (D0 d hd) a :=
  asIso (kappaHopfHom hd ha ha0)

/-- **`kappaHopfIso` on points is `κ_A`**: precomposing a point `p` of `G` with the Hopf
algebra map gives the point of `GSp₄` whose similitude is `κ_A(p)`. -/
theorem pointsMulEquiv_kappaHopfIso
    (p : TauCeti.HopfAlgebra.points (R := ℚ) (H := gspinHopf (D0 d hd) a) (CommAlgCat.of ℚ A)) :
    TauCeti.SymplecticSimilitude.pointsMulEquiv ℚ 2 A
        (WithConv.toConv (p.ofConv.comp ((kappaHopfIso hd ha ha0).hom.hom :
          TauCeti.SymplecticSimilitude.coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] gspinHopf (D0 d hd) a))) =
      kappaPoints ha ha0 A (pointsMulEquiv Qt (CommAlgCat.of ℚ A) p) := by
  have h := TauCeti.CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app
    (kappaPointsIso hd ha ha0).hom (CommAlgCat.of ℚ A) p
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  have happ : (kappaPointsIso hd ha ha0).hom.app (CommAlgCat.of ℚ (gspinHopf (D0 d hd) a))
      (WithConv.toConv (AlgHom.id ℚ (gspinHopf (D0 d hd) a))) =
      kappaHopfPointsEquiv ha ha0 (gspinHopf (D0 d hd) a)
        (WithConv.toConv (AlgHom.id ℚ (gspinHopf (D0 d hd) a))) := rfl
  change TauCeti.SymplecticSimilitude.pointsMulEquiv ℚ 2 A
      (WithConv.toConv (p.ofConv.comp (kappaHopfHom hd ha ha0).hom)) = _
  rw [kappaHopfHom, h, happ, mapValue_kappaHopfPointsEquiv, pointsMulEquiv_kappaHopfPointsEquiv,
    AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_id, WithConv.toConv_ofConv]

/-! #### Rational points: `κ_ℚ = kappaG` -/

theorem coe_pointsGroupSelfMulEquiv_symm (g : G (D0 d hd) a) :
    ((((pointsGroupSelfMulEquiv Qt).symm g : pointsGroup Qt ℚ) : (ℚ ⊗[ℚ] Cl)ˣ) : ℚ ⊗[ℚ] Cl) =
      (1 : ℚ) ⊗ₜ[ℚ] ((g : Clˣ) : Cl) := rfl

/-- **`κ_ℚ = kappaG`**: on rational points, `κ_ℚ(g)` is the matrix of `GTComparison.kappaG g` in
the symplectic coordinates `coord`, reindexed to `Fin 4`. -/
theorem kappaPoints_rat (g : G (D0 d hd) a) :
    (((kappaPoints ha ha0 ℚ ((pointsGroupSelfMulEquiv Qt).symm g) :
        TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 ℚ) : GL (Fin (2 + 2)) ℚ × ℚˣ).1 :
        Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℚ) =
      Matrix.reindex eIx eIx (coordMat d (((kappaG ha ha0 g : GSp d) :
        (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d))) := by
  rw [coe_kappaPoints_fst]
  change muF (hd := hd) ha ha0 ℚ (evenPart ℚ ((1 : ℚ) ⊗ₜ[ℚ] ((g : Clˣ) : Cl))) = _
  rw [LinearMap.lTensor_tmul, muF_tmul, one_smul, coe_kappaG, ← kapQ_apply, ← kapF_apply,
    show p0 (hd := hd) (a := a) ((g : Clˣ) : Cl) = evenUnit g from
      p0_val (hd := hd) ((evenUnit g : Evˣ) : Ev)]
  ext i j
  simp

/-- **`ν ∘ κ_ℚ = N_s`** on rational points: the multiplier of `κ_ℚ(g)` is the scalar `g g^*`. -/
theorem kappaPoints_rat_nu (g : G (D0 d hd) a) {c : ℚ}
    (hc : Grading.Ns Qt ((g : Clˣ) : Cl) = algebraMap ℚ _ c) :
    ((TauCeti.SymplecticSimilitude.multiplierPoints ℚ 2 ℚ
      (kappaPoints ha ha0 ℚ ((pointsGroupSelfMulEquiv Qt).symm g)) : ℚˣ) : ℚ) = c := by
  apply algebraMap_cl_injective ha ha0 (A := ℚ)
  rw [nu_kappaPoints, coe_pointsGroupSelfMulEquiv_symm, LinearMap.lTensor_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  change (1 : ℚ) ⊗ₜ[ℚ] Grading.Ns Qt ((g : Clˣ) : Cl) = _
  rw [hc, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.algebraMap_eq_smul_one c, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

/-! #### Step (a) of the equivariance over `A` -/

/-- `X ↦ coordMat(h X h⁻¹)`, so that `kapQ = cj ∘ κ₀`. -/
def cj : Module.End ℚ (Sd d) ≃ₐ[ℚ] Matrix Ix Ix ℚ :=
  ((hEquiv (γ := γ) hd.ne ha ha0).conjAlgEquiv ℚ).trans (coordAlg d)

theorem kapQ_eq_cj (x : Ev) : kapQ ha ha0 x = cj (hd := hd) ha ha0 (kappa0 ha x) := rfl

/-- `P(u)` in symplectic coordinates. -/
def PI : Mtilde (D0 d hd) →ₗ[ℚ] Matrix Ix Ix ℚ := (cj (hd := hd) ha ha0).toLinearMap ∘ₗ P d hd γ

/-- `P'(u)` in symplectic coordinates; this is `GTDomain.PmatQ` (`P'I_apply`). -/
def P'I : Mtilde (D0 d hd) →ₗ[ℚ] Matrix Ix Ix ℚ := (cj (hd := hd) ha ha0).toLinearMap ∘ₗ P' d hd γ

theorem P'I_apply (u : Mtilde (D0 d hd)) : P'I ha ha0 u = PmatQ γ a u :=
  coordMat_hP' ha ha0 u

theorem PI_mul_P'I (u₁ u₂ : Mtilde (D0 d hd)) :
    PI ha ha0 u₁ * P'I ha ha0 u₂ = kapQ ha ha0 ((even.ι Qt).bilin u₁ u₂) := by
  rw [kapQ_eq_cj, kappa0_ι]
  simp only [PI, P'I, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, ← map_mul]

theorem P'I_mul_PI (u : Mtilde (D0 d hd)) :
    P'I ha ha0 u * PI ha ha0 u = algebraMap ℚ _ (Qt u) := by
  simp only [PI, P'I, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, ← map_mul]
  rw [P'_mul_P d hd γ ha, AlgEquiv.commutes]

variable (A) in
/-- `muF` in the `Fin 2 ⊕ Fin 2` coordinates. -/
def muI : A ⊗[ℚ] Ev ≃ₐ[ℚ] Matrix Ix Ix A :=
  (Algebra.TensorProduct.congr AlgEquiv.refl (kapQ (hd := hd) ha ha0)).trans
    (matrixEquivTensor Ix ℚ A).symm

theorem muI_tmul (r : A) (x : Ev) :
    muI (hd := hd) ha ha0 A (r ⊗ₜ x) = r • (kapQ ha ha0 x).map (algebraMap ℚ A) := by
  simp [muI, matrixEquivTensor_apply_symm]

theorem muF_eq_reindex (x : A ⊗[ℚ] Ev) :
    muF (hd := hd) ha ha0 A x = Matrix.reindex eIx eIx (muI ha ha0 A x) := by
  induction x with
  | tmul r e => rw [muF_tmul, muI_tmul, kapF_apply]; ext i j; simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]; ext i j; simp

variable (A) in
/-- `P'(t)` for `t ∈ A ⊗ M̃`, in symplectic coordinates. -/
def matI : A ⊗[ℚ] Mtilde (D0 d hd) →ₗ[ℚ] Matrix Ix Ix A :=
  (matrixEquivTensor Ix ℚ A).symm.toLinearMap ∘ₗ (P'I (hd := hd) ha ha0).lTensor A

theorem matI_tmul (r : A) (m : Mtilde (D0 d hd)) :
    matI ha ha0 A (r ⊗ₜ m) = r • (P'I ha ha0 m).map (algebraMap ℚ A) := by
  simp [matI, matrixEquivTensor_apply_symm]

theorem one_tmul_ι_mul_lTensor (w : Mtilde (D0 d hd)) (t : A ⊗[ℚ] Mtilde (D0 d hd)) :
    ((1 : A) ⊗ₜ[ℚ] ι Qt w) * (ι Qt).lTensor A t =
      iotaE (((even.ι Qt).bilin w).lTensor A t) := by
  induction t with
  | tmul r m =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.lTensor_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add]

theorem muI_lTensor_bilin (w : Mtilde (D0 d hd)) (t : A ⊗[ℚ] Mtilde (D0 d hd)) :
    muI ha ha0 A (((even.ι Qt).bilin w).lTensor A t) =
      (PI ha ha0 w).map (algebraMap ℚ A) * matI ha ha0 A t := by
  induction t with
  | tmul r m =>
    rw [LinearMap.lTensor_tmul, muI_tmul, matI_tmul, ← PI_mul_P'I, Matrix.map_mul,
      Matrix.mul_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mul_add]

theorem conj_ι_mem_tensorEven (w : Mtilde (D0 d hd)) {z : A ⊗[ℚ] Cl}
    (hz : z ∈ tensorEven Qt A) :
    ((1 : A) ⊗ₜ[ℚ] ι Qt w) * z * ((1 : A) ⊗ₜ[ℚ] ι Qt w) ∈ tensorEven Qt A := by
  obtain ⟨t, rfl⟩ := hz
  induction t with
  | tmul r e =>
    rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact ⟨r ⊗ₜ ⟨_, ι_mul_mul_ι_mem_even w e.2⟩, rfl⟩
  | add x y hx hy => rw [map_add, mul_add, add_mul]; exact add_mem hx hy

theorem evenPart_mul {z₁ z₂ : A ⊗[ℚ] Cl} (h₁ : z₁ ∈ tensorEven Qt A)
    (h₂ : z₂ ∈ tensorEven Qt A) : evenPart A (z₁ * z₂) = evenPart A z₁ * evenPart A z₂ := by
  apply iotaE_injective
  rw [iotaE_evenPart (mul_mem_tensorEven h₁ h₂), map_mul, iotaE_evenPart h₁, iotaE_evenPart h₂]

variable (A) in
/-- The matrix `Y` of step (a): `a⁻² P'(e) κ(e g e) P(e)`, `e = (0, 1)`. -/
def stepY (G : A ⊗[ℚ] Cl) : Matrix Ix Ix A :=
  (a⁻¹ * a⁻¹) • ((P'I ha ha0 ((0, 1) : Mtilde (D0 d hd))).map (algebraMap ℚ A) *
    muI ha ha0 A (evenPart A (((1 : A) ⊗ₜ[ℚ] ι Qt ((0, 1) : Mtilde (D0 d hd))) * G *
      ((1 : A) ⊗ₜ[ℚ] ι Qt ((0, 1) : Mtilde (D0 d hd))))) *
    (PI ha ha0 ((0, 1) : Mtilde (D0 d hd))).map (algebraMap ℚ A))

/-- **Step (a) over `A`**: if `t ∈ A ⊗ M̃` satisfies `ι(t) G = G ι(u)` for an even `G`, then
`P'(t) κ(G) = Y P'(u)` with `Y = stepY G` independent of `u` and `t`. -/
theorem stepA {G : A ⊗[ℚ] Cl} (hG : G ∈ tensorEven Qt A) (u : Mtilde (D0 d hd))
    (t : A ⊗[ℚ] Mtilde (D0 d hd)) (ht : (ι Qt).lTensor A t * G = G * ((1 : A) ⊗ₜ[ℚ] ι Qt u)) :
    matI ha ha0 A t * muI ha ha0 A (evenPart A G) =
      stepY ha ha0 A G * matI ha ha0 A ((1 : A) ⊗ₜ[ℚ] u) := by
  set w : Mtilde (D0 d hd) := (0, 1)
  have hQw : Qt w = a := formMtilde_e0
  set vw : A ⊗[ℚ] Cl := (1 : A) ⊗ₜ[ℚ] ι Qt w
  have hvv : vw * vw = algebraMap ℚ _ a := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ι_sq_scalar, hQw,
      Algebra.TensorProduct.algebraMap_apply']
  have hvv' : ∀ x, vw * (vw * x) = a • x := fun x => by rw [← mul_assoc, hvv, Algebra.smul_def]
  have hXw := conj_ι_mem_tensorEven w hG
  have e1 : vw * (ι Qt).lTensor A t * G =
      iotaE (((even.ι Qt).bilin w).lTensor A t * evenPart A G) := by
    rw [one_tmul_ι_mul_lTensor, map_mul, iotaE_evenPart hG]
  have e2 : vw * G * ((1 : A) ⊗ₜ[ℚ] ι Qt u) = a⁻¹ • iotaE (evenPart A (vw * G * vw) *
      ((even.ι Qt).bilin w).lTensor A ((1 : A) ⊗ₜ[ℚ] u)) := by
    rw [map_mul, iotaE_evenPart hXw, ← one_tmul_ι_mul_lTensor, LinearMap.lTensor_tmul,
      mul_assoc (vw * G) vw, hvv', mul_smul_comm, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  have e3 : ((even.ι Qt).bilin w).lTensor A t * evenPart A G =
      a⁻¹ • (evenPart A (vw * G * vw) * ((even.ι Qt).bilin w).lTensor A ((1 : A) ⊗ₜ[ℚ] u)) := by
    apply iotaE_injective
    rw [map_smul, ← e1, ← e2]
    simp only [mul_assoc, ht]
  have e4 := congrArg (muI ha ha0 A) e3
  rw [map_mul, map_smul, map_mul, muI_lTensor_bilin, muI_lTensor_bilin] at e4
  have hPP : (P'I ha ha0 w).map (algebraMap ℚ A) * (PI ha ha0 w).map (algebraMap ℚ A) =
      a • (1 : Matrix Ix Ix A) := by
    rw [← Matrix.map_mul, P'I_mul_PI, hQw]
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.algebraMap_matrix_apply, Algebra.smul_def]
  calc matI ha ha0 A t * muI ha ha0 A (evenPart A G)
      = a⁻¹ • ((P'I ha ha0 w).map (algebraMap ℚ A) * (PI ha ha0 w).map (algebraMap ℚ A)) *
          (matI ha ha0 A t * muI ha ha0 A (evenPart A G)) := by
        rw [hPP, smul_smul, inv_mul_cancel₀ ha0, one_smul, Matrix.one_mul]
    _ = a⁻¹ • ((P'I ha ha0 w).map (algebraMap ℚ A) * ((PI ha ha0 w).map (algebraMap ℚ A) *
          matI ha ha0 A t * muI ha ha0 A (evenPart A G))) := by
        rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    _ = a⁻¹ • ((P'I ha ha0 w).map (algebraMap ℚ A) * (a⁻¹ • (muI ha ha0 A (evenPart A (vw * G * vw)) *
          ((PI ha ha0 w).map (algebraMap ℚ A) * matI ha ha0 A ((1 : A) ⊗ₜ[ℚ] u))))) := by
        rw [e4]
    _ = stepY ha ha0 A G * matI ha ha0 A ((1 : A) ⊗ₜ[ℚ] u) := by
        rw [stepY, Matrix.mul_smul, smul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]; rfl

end Points

/-! ### `G(ℝ)`-equivariance of the period map -/

section RealEquivariance

variable (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)

local notation "Qt" => formMtilde (D0 d hd) a
local notation "Cl" => CliffordAlgebra (formMtilde (D0 d hd) a)

theorem cliffBridgeEquiv_ι (v : RealMtilde (D0 d hd)) :
    cliffBridgeEquiv (D0 d hd) a (ι _ v) = (ι Qt).lTensor ℝ ((realTensorEquiv (D0 d hd)).symm v) := by
  rw [cliffBridgeEquiv_apply, cliffBridge, AlgHom.comp_apply, CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.toBaseChange ℝ Qt (ι _ ((realTensorEquiv (D0 d hd)).symm v)) = _
  generalize (realTensorEquiv (D0 d hd)).symm v = t
  induction t with
  | tmul r m => rw [CliffordAlgebra.toBaseChange_ι, LinearMap.lTensor_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- A real point `g ∈ G(ℝ)` as an `ℝ`-point of the group scheme. -/
abbrev gPt (g : RealG (D0 d hd) a) : pointsGroup Qt ℝ := (realPointsMulEquiv (D0 d hd) a).symm g

theorem coe_gPt (g : RealG (D0 d hd) a) :
    ((gPt g : (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl) = cliffBridgeEquiv (D0 d hd) a
      ((g : (CliffordAlgebra (realFormMtilde (D0 d hd) a))ˣ) :
        CliffordAlgebra (realFormMtilde (D0 d hd) a)) := rfl

/-- `Ad g` as a real linear map. -/
abbrev adL (g : RealG (D0 d hd) a) : RealMtilde (D0 d hd) →ₗ[ℝ] RealMtilde (D0 d hd) :=
  ((adIso _ g : isometryGroup (realFormMtilde (D0 d hd) a)) :
    RealMtilde (D0 d hd) ≃ₗ[ℝ] RealMtilde (D0 d hd))

theorem lTensor_adL (g : RealG (D0 d hd) a) (u : Mtilde (D0 d hd)) :
    (ι Qt).lTensor ℝ ((realTensorEquiv (D0 d hd)).symm (adL g (MtildeToReal _ u))) *
        ((gPt g : (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl) =
      ((gPt g : (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl) * ((1 : ℝ) ⊗ₜ[ℚ] ι Qt u) := by
  rw [← cliffBridgeEquiv_ι, show adL g (MtildeToReal _ u) = ((adIso _ g : isometryGroup _) :
    RealMtilde (D0 d hd) ≃ₗ[ℝ] RealMtilde (D0 d hd)) (MtildeToReal _ u) from rfl, ι_adIso, map_mul, map_mul, cliffBridgeEquiv_apply (D0 d hd) a (ι _ (MtildeToReal _ u)),
    cliffBridge_ι_MtildeToReal, coe_gPt, mul_assoc, ← map_mul, Subgroup.coe_inv, Units.inv_mul,
    map_one, mul_one]

theorem ofReImM_MtildeToReal (u : Mtilde (D0 d hd)) :
    ofReImM _ (MtildeToReal _ u) 0 = ratC u := by
  ext <;> simp [ofReImM, ratC, MtildeToReal, MToReal, vectorCoordsToReal]

theorem PmatC_ofReImM (t : ℝ ⊗[ℚ] Mtilde (D0 d hd)) :
    PmatC hd γ a (ofReImM _ (realTensorEquiv _ t) 0) =
      (matI ha ha0 ℝ t).map ((↑) : ℝ → ℂ) := by
  induction t with
  | tmul r m =>
    rw [realTensorEquiv_tmul, matI_tmul, P'I_apply]
    have : ofReImM _ (r • MtildeToReal _ m) 0 = (r : ℂ) • ratC m := by
      ext <;> simp [ofReImM, ratC, MtildeToReal, MToReal, vectorCoordsToReal]
    rw [this, PmatC_smul, PmatC_ratC]
    ext i j
    simp
  | add x y hx hy =>
    have h := ofReImM_add _ (realTensorEquiv _ x) 0 (realTensorEquiv _ y) 0
    rw [add_zero] at h
    rw [map_add, ← h, PmatC_add, hx, hy, map_add]
    ext i j
    simp

theorem map_ofReal_mul (M N : Matrix Ix Ix ℝ) :
    (M * N).map ((↑) : ℝ → ℂ) = M.map ((↑) : ℝ → ℂ) * N.map ((↑) : ℝ → ℂ) :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The real matrix of `κ_ℝ(g)` in symplectic coordinates. -/
def kapR (g : RealG (D0 d hd) a) : Matrix Ix Ix ℝ :=
  muI ha ha0 ℝ (evenPart ℝ ((gPt g : (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl))

theorem kapR_eq (g : RealG (D0 d hd) a) :
    kapR ha ha0 g = Matrix.reindex eIx.symm eIx.symm
      (((kappaPoints ha ha0 ℝ (gPt g) : TauCeti.SymplecticSimilitude.pointsSubgroup ℚ 2 ℝ) :
        GL (Fin (2 + 2)) ℝ × ℝˣ).1 : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ) := by
  rw [coe_kappaPoints_fst]
  change _ = Matrix.reindex eIx.symm eIx.symm (muF (hd := hd) ha ha0 ℝ
    (evenPart ℝ ((gPt g : (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl)))
  rw [muF_eq_reindex, ← Matrix.reindex_symm, Equiv.symm_apply_apply]
  rfl

/-- **Step (b) over `ℝ`**: the identity of step (a) on `M̃_ℂ`, for every `g ∈ G(ℝ)`. -/
theorem PmatC_complexify_real (g : RealG (D0 d hd) a) (v : MtildeC (D0 d hd)) :
    PmatC hd γ a (complexify _ (adL g) v) * (kapR ha ha0 g).map ((↑) : ℝ → ℂ) =
      (stepY ha ha0 ℝ ((gPt g : (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl)).map ((↑) : ℝ → ℂ) *
        PmatC hd γ a v := by
  have hrat : ∀ u : Mtilde (D0 d hd),
      PmatC hd γ a (complexify _ (adL g) (ratC u)) * (kapR ha ha0 g).map ((↑) : ℝ → ℂ) =
        (stepY ha ha0 ℝ ((gPt g : (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl)).map ((↑) : ℝ → ℂ) *
          PmatC hd γ a (ratC u) := by
    intro u
    have hc : complexify _ (adL g) (ratC u) = ofReImM _ (realTensorEquiv _
        ((realTensorEquiv (D0 d hd)).symm (adL g (MtildeToReal _ u)))) 0 := by
      show ofReImM _ (adL g (reM _ (ratC u))) (adL g (imM _ (ratC u))) = _
      rw [reM_ratC, imM_ratC, map_zero, LinearEquiv.apply_symm_apply]
    have h1 : PmatC hd γ a (ratC u) = (matI ha ha0 ℝ ((1 : ℝ) ⊗ₜ[ℚ] u)).map ((↑) : ℝ → ℂ) := by
      rw [← PmatC_ofReImM ha ha0, realTensorEquiv_one_tmul, ofReImM_MtildeToReal]
    rw [hc, PmatC_ofReImM ha ha0, h1, kapR, ← map_ofReal_mul, ← map_ofReal_mul,
      stepA ha ha0 (gPt g).2.1 u _ (lTensor_adL g u)]
  rw [MtildeC_decomp v]
  simp only [map_add, map_smul, PmatC_add, PmatC_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, hrat]

theorem isUnit_det_kapR (g : RealG (D0 d hd) a) :
    IsUnit ((kapR ha ha0 g).map ((↑) : ℝ → ℂ)).det := by
  apply Matrix.isUnit_det_of_right_inverse
    (B := (muI ha ha0 ℝ ((((evenUnitA (gPt g))⁻¹ : (ℝ ⊗[ℚ] even Qt)ˣ)) :
      ℝ ⊗[ℚ] even Qt)).map ((↑) : ℝ → ℂ))
  rw [kapR, ← map_ofReal_mul, show evenPart ℝ ((gPt g : (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl) =
    ((evenUnitA (gPt g) : (ℝ ⊗[ℚ] even Qt)ˣ) : ℝ ⊗[ℚ] even Qt) from rfl, ← map_mul,
    Units.mul_inv, map_one, Matrix.map_one _ (by simp) (by simp)]

/-- **gt-short Theorem 1.4(1), equivariance: `Φ(g · x) = κ_ℝ(g) · Φ(x)` for every
`g ∈ G(ℝ)`**, with `G(ℝ)` acting on `𝒟` by `Ad` and `κ_ℝ(g) ∈ GSp₄(ℝ)` acting on `M₂(ℂ)` by Tau
Ceti's `siegelAction`; `κ_ℝ(g)` is `kappaPoints ℝ` of `g`, read in the symplectic coordinates
(`kapR_eq`). -/
theorem periodMap_real_smul (hpos : 0 < a) (g : RealG (D0 d hd) a)
    (x : RealDomain (D0 d hd) a) :
    periodMap hd γ a (adIso _ g • x) =
      TauCeti.siegelAction (kapR ha hpos.ne' g) (periodMap hd γ a x) := by
  rw [periodMap, domainChart_smul, periodMap]
  exact phiMat_tubeAction ha hpos _ _ _ (PmatC_complexify_real ha hpos.ne' g)
    (isUnit_det_kapR ha hpos.ne' g) _ (complexify_isoLift_y_ne_zero _ (domainChart_mem _ a x))

end RealEquivariance

end RealLocus.GT.Hopf

#print axioms RealLocus.GT.Hopf.kappaPointsEquiv
#print axioms RealLocus.GT.Hopf.kappaPoints_natural
#print axioms RealLocus.GT.Hopf.kappaPointsIso
#print axioms RealLocus.GT.Hopf.kappaHopfIso
#print axioms RealLocus.GT.Hopf.pointsMulEquiv_kappaHopfIso
#print axioms RealLocus.GT.Hopf.nu_kappaPoints
#print axioms RealLocus.GT.Hopf.kappaPoints_rat
#print axioms RealLocus.GT.Hopf.kappaPoints_rat_nu
#print axioms RealLocus.GT.Hopf.kapR_eq
#print axioms RealLocus.GT.Hopf.periodMap_real_smul
