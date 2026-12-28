import Grading
import WittIndex
import GSpinScheme
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Even
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Five
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Center
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Units
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.CliffordGroup

/-!
# The Goresky–Tai comparison (gt-short.tex, Theorem 1.4 and §7)

`n = 2`, `C = ℚ(√d)` (`D0 d hd = quadDatum d`), `d < 0`, and `a = N(γ) = γ.re² - d γ.im²`
with `γ ∈ ℚ(√d)` (this is exactly "`(d, a)_ℚ` split", `WittIndex.lean`; the split form of
Theorem 1.4 is `GTAdelic.thm_gt_of_split`).

## Goresky–Tai data (choices recorded)

* `ℚ(√d) = QuadraticAlgebra ℚ d 0`, `S₀ = ℚ(√d)²`, `J = √d` (`J`), `𝒪_d = integralClosure ℤ`,
  `L = 𝒪_d²` (`InL`), `Λ = End_ℤ L` (`Lam`).
* `b₀(s,t) = Tr(det(s,t)/√D) = c_d · Im det(s,t)`, `c_d = 2` if `d ≡ 1 (4)` else `1`
  (`b0`, `b0_apply`). It is `ℤ`-valued on `L` (`b0_int`, for `d` squarefree), takes the value 1
  on `L` (`b0_s0_t0`), and `b₀(Jx,y) = b₀(x,Jy)` (`b0_J`). This matches GT §5.8 up to the unit
  `1/√D` of the inverse different (GT's exact normalisation was not checked: no copy).
* `GSp₄ = GSp(S₀, b₀)` (`GSp`), `Γ_Sp(N)`, `Γ_N`, `Γ(N)` (`GammaSp`, `GammaN`, `GammaPrinc`).

## Main results

* Lemma 7.1: `omegaU_mem_GSpin`, `omegaM_mul_self`, `Ns_omegaM`, `reverse_omegaM`,
  `omega_conj` (`ω x ω⁻¹ = e x e⁻¹` on all of `C̄(M̃)`), `conjE_eq_omega`, `omega_conj_ι`.
* Theorem 1.4(1), algebraic part: an explicit Clifford module `P, P'` gives
  `kappa : C̄⁺(M̃_a) ≃ₐ End_ℚ(S₀)` (injective since `C̄⁺` is simple, Tau Ceti; bijective by
  dimension), carrying `*` to the `b₀`-adjoint (`b0_kappa`); `kappaG : G(ℚ) ≃* GSp(S₀,b₀)` with
  `ν ∘ κ = Ns` (`kappaG_nu`), `κ(ω) = J` (`kappaG_omega`), `κ ∘ Ad(e) = Ad(J) ∘ κ`
  (`kappaG_conjE`). The intermediate `M₂((a,-ad))` of the manuscript is bypassed: the module is
  explicit, and `GSpin = {g : g g^* ∈ ℚ^×}` in dimension 5 is
  `mul_ι_mul_inv_mem_range_of_finrank_eq_five`.
* Theorem 1.4(2): `OGT`, `OGT_eStable`, `kappaG_GammaK` (`κ(Γ_K) = Γ_N`), `kappaG_SpinM`
  (`κ(Spin_M(ℚ)) = SL₂(ℚ(√d))`), `kappaG_Gamma` (`κ(Γ) = Γ(N)`), with `Γ_K` stated on rational
  points (`GammaK`). `GTAdelic.GammaK_eq_adelic` proves `GammaK = G(ℚ)₊ ∩ K_{𝒪_GT}(N)` for the
  adelic level of `LevelN.lean`, and `GTAdelic.kappaG_GammaKAdelic`, `kappaG_GammaAdelic` restate
  these results with the adelic group.
* Final remark: `xRem_mem_LamGT`, `xRem_even_not_mem_Lam`, `OGT_not_graded`.

## Not done here

* `κ` on points of the group scheme over other `ℚ`-algebras (only `ℚ`-points), in particular
  over `ℝ`.
* `*`-stability of `𝒪_GT` and `Φ : 𝒟 → 𝔥₂^±`, Theorem 1.4(1) domain part and 1.4(3) are in
  `GTDomain.lean`; the adelic level and the split hypothesis are in `GTAdelic.lean`.
-/

noncomputable section

namespace RealLocus.GT

open QuadraticAlgebra CliffordAlgebra RealLocus.Concrete

/-! ### The field `ℚ(√d)` and the space `S₀ = ℚ(√d)²` -/

/-- `ℚ(√d)`, as Mathlib's quadratic algebra `ℚ[ω]/(ω² = d)`. -/
abbrev Kd (d : ℤ) := QuadraticAlgebra ℚ (d : ℚ) 0

/-- `S₀ = L ⊗ ℚ = ℚ(√d)²`, as a `ℚ`-vector space. -/
abbrev Sd (d : ℤ) := Kd d × Kd d

variable (d : ℤ)

/-- `√d ∈ ℚ(√d)`. -/
def sqrtD : Kd d := ⟨0, 1⟩

/-- Multiplication by `c ∈ ℚ(√d)` on both coordinates of `S₀`. -/
def scal (c : Kd d) : Module.End ℚ (Sd d) :=
  LinearMap.prodMap (LinearMap.mulLeft ℚ c) (LinearMap.mulLeft ℚ c)

/-- Goresky–Tai's `J = √d` acting on `S₀`. -/
def J : Module.End ℚ (Sd d) := scal d (sqrtD d)

/-- Galois conjugation on `ℚ(√d)`, as a `ℚ`-linear map. -/
def starL : Kd d →ₗ[ℚ] Kd d := (starAlgEquiv (R := ℚ) (a := (d : ℚ)) (b := 0)).toLinearMap

@[simp] theorem starL_apply (x : Kd d) : starL d x = star x := rfl

@[simp] theorem scal_apply (c : Kd d) (s : Sd d) : scal d c s = (c * s.1, c * s.2) := rfl

/-! ### The explicit Clifford module -/

/-- `s ↦ (s₂, 0)`. -/
def opY : Module.End ℚ (Sd d) := LinearMap.inl ℚ _ _ ∘ₗ LinearMap.snd ℚ _ _
/-- `s ↦ (0, s₁)`. -/
def opZ : Module.End ℚ (Sd d) := LinearMap.inr ℚ _ _ ∘ₗ LinearMap.fst ℚ _ _
/-- `s ↦ (-√d s₁, √d s₂)`. -/
def opW : Module.End ℚ (Sd d) :=
  LinearMap.prodMap (LinearMap.mulLeft ℚ (-sqrtD d)) (LinearMap.mulLeft ℚ (sqrtD d))
/-- `s ↦ (γ s̄₁, -γ s̄₂)`. -/
def opE (γ : Kd d) : Module.End ℚ (Sd d) :=
  LinearMap.prodMap (LinearMap.mulLeft ℚ γ ∘ₗ starL d) (LinearMap.mulLeft ℚ (-γ) ∘ₗ starL d)

@[simp] theorem opY_apply (s : Sd d) : opY d s = (s.2, 0) := rfl
@[simp] theorem opZ_apply (s : Sd d) : opZ d s = (0, s.1) := rfl
@[simp] theorem opW_apply (s : Sd d) : opW d s = (-sqrtD d * s.1, sqrtD d * s.2) := rfl
@[simp] theorem opE_apply (γ : Kd d) (s : Sd d) :
    opE d γ s = (γ * star s.1, -γ * star s.2) := rfl

variable (hd : d < 0)

/-- The datum `n = 2`, `C = ℚ(√d)`. -/
abbrev D0 : Datum := quadDatum (d : ℚ) (by exact_mod_cast hd)

/-- Coordinates `(y, z, r, w, t)` of `M̃ = ℚ² ⊕ Vec(ℚ(√d)) ⊕ ℚe`, the Clifford vector being
`x = r + w√d`. -/
def cY : Mtilde (D0 d hd) →ₗ[ℚ] ℚ where
  toFun u := u.1.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def cZ : Mtilde (D0 d hd) →ₗ[ℚ] ℚ where
  toFun u := u.1.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def cR : Mtilde (D0 d hd) →ₗ[ℚ] ℚ where
  toFun u := u.1.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def cW : Mtilde (D0 d hd) →ₗ[ℚ] ℚ where
  toFun u := u.1.2.2 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def cT : Mtilde (D0 d hd) →ₗ[ℚ] ℚ where
  toFun u := u.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (γ : Kd d)

/-- The odd half of the spinor representation: for `u = (y, z, x, t)`,
`P(u) = [[x̄, y], [z, x]] + t·(γ W κ̄)` with `W = diag(1, -1)` and `κ̄` Galois conjugation. -/
def P : Mtilde (D0 d hd) →ₗ[ℚ] Module.End ℚ (Sd d) :=
  (cY d hd).smulRight (opY d) + (cZ d hd).smulRight (opZ d) + (cR d hd).smulRight 1 +
    (cW d hd).smulRight (opW d) + (cT d hd).smulRight (opE d γ)

/-- The other half: `P'(u) = P(u) - 2r`, i.e. `-[[x̄,y],[z,x]]^♯ + t γ W κ̄`. -/
def P' : Mtilde (D0 d hd) →ₗ[ℚ] Module.End ℚ (Sd d) :=
  P d hd γ - (2 : ℚ) • (cR d hd).smulRight 1

theorem P_apply (u : Mtilde (D0 d hd)) (s : Sd d) :
    P d hd γ u s = (u.1.1.1 • s.2 + u.1.2.1 • s.1 + u.1.2.2 0 • (-sqrtD d * s.1) +
        u.2 • (γ * star s.1),
      u.1.1.2 • s.1 + u.1.2.1 • s.2 + u.1.2.2 0 • (sqrtD d * s.2) + u.2 • (-γ * star s.2)) := by
  refine Prod.ext ?_ ?_ <;> simp [P, cY, cZ, cR, cW, cT]

theorem P'_apply (u : Mtilde (D0 d hd)) (s : Sd d) :
    P' d hd γ u s = (u.1.1.1 • s.2 - u.1.2.1 • s.1 + u.1.2.2 0 • (-sqrtD d * s.1) +
        u.2 • (γ * star s.1),
      u.1.1.2 • s.1 - u.1.2.1 • s.2 + u.1.2.2 0 • (sqrtD d * s.2) + u.2 • (-γ * star s.2)) := by
  simp only [P', LinearMap.sub_apply, LinearMap.smul_apply, P_apply]
  simp [cR, Prod.ext_iff]
  constructor <;> module

theorem formMtilde_D0 (a : ℚ) (u : Mtilde (D0 d hd)) :
    formMtilde (D0 d hd) a u =
      u.1.1.1 * u.1.1.2 - (u.1.2.1 ^ 2 - d * u.1.2.2 0 ^ 2) + a * u.2 ^ 2 := by
  rw [formMtilde_apply, formM_apply, smallForm_apply']
  simp
  ring

variable {d} in
theorem ext_Sd {s t : Sd d} (h1 : s.1.re = t.1.re) (h2 : s.1.im = t.1.im)
    (h3 : s.2.re = t.2.re) (h4 : s.2.im = t.2.im) : s = t :=
  Prod.ext (QuadraticAlgebra.ext h1 h2) (QuadraticAlgebra.ext h3 h4)

theorem P_mul_P' {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (u : Mtilde (D0 d hd)) :
    P d hd γ u * P' d hd γ u = algebraMap ℚ _ (formMtilde (D0 d hd) a u) := by
  subst ha
  refine LinearMap.ext fun s => ext_Sd ?_ ?_ ?_ ?_ <;>
  simp [P_apply, P'_apply, formMtilde_D0, sqrtD, Algebra.algebraMap_eq_smul_one] <;> ring

theorem P'_mul_P {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (u : Mtilde (D0 d hd)) :
    P' d hd γ u * P d hd γ u = algebraMap ℚ _ (formMtilde (D0 d hd) a u) := by
  subst ha
  refine LinearMap.ext fun s => ext_Sd ?_ ?_ ?_ ?_ <;>
  simp [P_apply, P'_apply, formMtilde_D0, sqrtD, Algebra.algebraMap_eq_smul_one] <;> ring


/-! ### The even Clifford algebra acts on `S₀` -/

variable {d hd γ}

/-- The bilinear map `(u, v) ↦ P(u) P'(v)`, accepted by `CliffordAlgebra.even.lift`. -/
def evenHom {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) :
    EvenHom (formMtilde (D0 d hd) a) (Module.End ℚ (Sd d)) where
  bilin := (LinearMap.mul ℚ (Module.End ℚ (Sd d))).compl₁₂ (P d hd γ) (P' d hd γ)
  contract m := by simpa using P_mul_P' d hd γ ha m
  contract_mid m₁ m₂ m₃ := by
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    rw [mul_assoc, ← mul_assoc (P' d hd γ m₂), P'_mul_P d hd γ ha,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]

/-- `κ₀ : C̄⁺(M̃_a) → End_ℚ(S₀)`, the algebra map attached to `P, P'`. -/
def kappa0 {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) :
    even (formMtilde (D0 d hd) a) →ₐ[ℚ] Module.End ℚ (Sd d) :=
  even.lift (formMtilde (D0 d hd) a) (evenHom ha)

theorem kappa0_ι {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (m₁ m₂ : Mtilde (D0 d hd)) :
    kappa0 ha ((even.ι (formMtilde (D0 d hd) a)).bilin m₁ m₂) = P d hd γ m₁ * P' d hd γ m₂ := by
  simp [kappa0, evenHom]

variable (d hd) in
theorem finrank_Mtilde : Module.finrank ℚ (Mtilde (D0 d hd)) = 5 := by
  simp [Module.finrank_prod]

theorem kappa0_injective {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    Function.Injective (kappa0 (hd := hd) ha) := by
  have := TauCeti.CliffordAlgebra.isSimpleRing_even_of_odd_finrank
    (formMtilde_nondegenerate (D0 d hd) ha0) (by rw [finrank_Mtilde]; exact ⟨2, rfl⟩)
  exact RingHom.injective (kappa0 (hd := hd) ha).toRingHom

theorem kappa0_bijective {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    Function.Bijective (kappa0 (hd := hd) ha) := by
  have hinj := kappa0_injective (hd := hd) ha ha0
  refine ⟨hinj, ?_⟩
  have h1 : Module.finrank ℚ (even (formMtilde (D0 d hd) a)) =
      Module.finrank ℚ (Module.End ℚ (Sd d)) := by
    rw [CliffordAlgebra.finrank_even, finrank_Mtilde, Module.finrank_linearMap,
      Module.finrank_prod, QuadraticAlgebra.finrank_eq_two]
    norm_num
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (kappa0 (hd := hd) ha).toLinearMap) h1).mp hinj

/-! ### Trace forms on `S₀` -/

variable (d) in
/-- `b_β(s, t) = Tr(β · det(s, t))` on `S₀ = ℚ(√d)²`, with `Tr z = 2 re z`. -/
def bform (β : Kd d) : Sd d →ₗ[ℚ] Sd d →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun s t => 2 * (β * (s.1 * t.2 - s.2 * t.1)).re)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring)

theorem bform_apply (β : Kd d) (s t : Sd d) :
    bform d β s t = 2 * (β * (s.1 * t.2 - s.2 * t.1)).re := rfl

theorem bform_P (u : Mtilde (D0 d hd)) (s t : Sd d) :
    bform d (star γ) (P d hd γ u s) t = -bform d (star γ) s (P' d hd γ u t) := by
  simp [bform_apply, P_apply, P'_apply, sqrtD]
  ring

theorem bform_P' (u : Mtilde (D0 d hd)) (s t : Sd d) :
    bform d (star γ) (P' d hd γ u s) t = -bform d (star γ) s (P d hd γ u t) := by
  simp [bform_apply, P_apply, P'_apply, sqrtD]
  ring

/-- The transpose `*` of `C̄⁺(M̃)` is the `b_{γ̄}`-adjoint under `κ₀`. -/
theorem bform_kappa0 {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (x : even (formMtilde (D0 d hd) a)) (s t : Sd d) :
    bform d (star γ) (kappa0 ha x s) t =
      bform d (star γ) s (kappa0 ha (reverseEven _ x) t) := by
  obtain ⟨x, hx⟩ := x
  induction x, hx using even_induction generalizing s t with
  | algebraMap r =>
    have : (⟨algebraMap ℚ _ r, SetLike.algebraMap_mem_graded _ _⟩ :
        even (formMtilde (D0 d hd) a)) = algebraMap ℚ _ r := rfl
    rw [this, reverseEven_algebraMap, AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : even (formMtilde (D0 d hd) a)) =
        ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
      LinearMap.add_apply, map_add, ihx, ihy]
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
    have : (⟨ι _ m₁ * ι _ m₂ * x, zero_add (0 : ZMod 2) ▸
        SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero _ m₁ m₂) hx⟩ :
          even (formMtilde (D0 d hd) a)) =
        (even.ι (formMtilde (D0 d hd) a)).bilin m₁ m₂ * ⟨x, hx⟩ := rfl
    rw [this, reverseEven_mul, reverseEven_ι, map_mul, map_mul, kappa0_ι, kappa0_ι]
    simp only [mul_apply_eq_comp]
    rw [bform_P, bform_P', ih, neg_neg]


/-! ### Goresky–Tai's form `b₀` and the transport `h` -/

variable (d) in
/-- `c_d = 2` if `d ≡ 1 (mod 4)` and `1` otherwise, so that `√D = (2/c_d)√d` for the
discriminant `D` of `ℚ(√d)`. -/
def gtFactor : ℚ := if d % 4 = 1 then 2 else 1

theorem gtFactor_ne_zero : gtFactor d ≠ 0 := by
  unfold gtFactor; split_ifs <;> norm_num

variable (d) in
/-- `β₀ = 1/√D`, so that `b₀ = Tr(β₀ det)`. -/
def beta0 : Kd d := ⟨0, gtFactor d / (2 * d)⟩

variable (d) in
/-- **Goresky–Tai's alternating form** `b₀(s, t) = Tr(det(s, t)/√D)` on `S₀ = ℚ(√d)²`,
`D` the discriminant of `ℚ(√d)`. It is `ℤ`-valued and unimodular on `L = 𝒪_d²`
(GT §5.8 up to the choice of the unit `1/√D` of the inverse different), and
`b₀(Jx, y) = b₀(x, Jy)`. -/
def b0 : Sd d →ₗ[ℚ] Sd d →ₗ[ℚ] ℚ := bform d (beta0 d)

theorem b0_apply (hd0 : d ≠ 0) (s t : Sd d) :
    b0 d s t = gtFactor d * (s.1 * t.2 - s.2 * t.1).im := by
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  simp [b0, bform_apply, beta0]
  field_simp

theorem b0_J (s t : Sd d) : b0 d (J d s) t = b0 d s (J d t) := by
  simp [b0, bform_apply, J, sqrtD]
  ring

variable (d) in
/-- `ρ = γ̄ / β₀`, the scalar by which `h` rescales the first coordinate. -/
def rho (γ : Kd d) : Kd d := (2 / gtFactor d) • (sqrtD d * star γ)

variable (d) in
/-- `ρ⁻¹ = β₀ γ / a`. -/
def rho' (γ : Kd d) (a : ℚ) : Kd d := (gtFactor d / (2 * d * a)) • (sqrtD d * γ)

theorem rho_mul_rho' (hd0 : d ≠ 0) {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    rho d γ * rho' d γ a = 1 := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hg := gtFactor_ne_zero (d := d)
  ext
  · simp [rho, rho', sqrtD]
    field_simp
    rw [ha]
    ring
  · simp [rho, rho', sqrtD]
    right; right; ring

theorem rho'_mul_rho (hd0 : d ≠ 0) {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    rho' d γ a * rho d γ = 1 := by
  rw [mul_comm]; exact rho_mul_rho' hd0 ha ha0

/-- `h : S₀ → S₀`, `(s₁, s₂) ↦ (ρ s₁, s₂)`: `ℚ(√d)`-linear, with `b₀(h s, h t) = b_{γ̄}(s, t)`. -/
def hEquiv (hd0 : d ≠ 0) {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    Sd d ≃ₗ[ℚ] Sd d :=
  LinearEquiv.ofLinearMap
    (LinearMap.prodMap (LinearMap.mulLeft ℚ (rho d γ)) LinearMap.id)
    (LinearMap.prodMap (LinearMap.mulLeft ℚ (rho' d γ a)) LinearMap.id)
    (by ext s <;> simp [← mul_assoc, rho_mul_rho' hd0 ha ha0])
    (by ext s <;> simp [← mul_assoc, rho'_mul_rho hd0 ha ha0])

@[simp] theorem hEquiv_apply (hd0 : d ≠ 0) {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) (s : Sd d) : hEquiv hd0 ha ha0 s = (rho d γ * s.1, s.2) := rfl

@[simp] theorem hEquiv_symm_apply (hd0 : d ≠ 0) {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) (s : Sd d) : (hEquiv hd0 ha ha0).symm s = (rho' d γ a * s.1, s.2) := rfl

theorem b0_hEquiv (hd0 : d ≠ 0) {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (s t : Sd d) :
    b0 d (hEquiv hd0 ha ha0 s) (hEquiv hd0 ha ha0 t) = bform d (star γ) s t := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hg := gtFactor_ne_zero (d := d)
  simp [b0, bform_apply, beta0, rho, sqrtD]
  field_simp
  ring

theorem hEquiv_J (hd0 : d ≠ 0) {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (s : Sd d) : hEquiv hd0 ha ha0 (J d s) = J d (hEquiv hd0 ha ha0 s) := by
  simp [J]; ring

/-! ### The isomorphism `κ : C̄⁺(M̃_a) ≃ End_ℚ(S₀)` -/

/-- **`κ : C̄⁺(M̃_a) ≃ₐ End_ℚ(S₀)`** (Theorem 1.4(1), algebra part): `κ = Ad(h) ∘ κ₀`. -/
def kappa (hd0 : d ≠ 0) {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    even (formMtilde (D0 d hd) a) ≃ₐ[ℚ] Module.End ℚ (Sd d) :=
  (AlgEquiv.ofBijective (kappa0 ha) (kappa0_bijective ha ha0)).trans
    ((hEquiv hd0 ha ha0).conjAlgEquiv ℚ)

theorem kappa_apply (hd0 : d ≠ 0) {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (x : even (formMtilde (D0 d hd) a)) (s : Sd d) :
    kappa hd0 ha ha0 x s = hEquiv hd0 ha ha0 (kappa0 ha x ((hEquiv hd0 ha ha0).symm s)) := rfl

/-- The transpose `*` of `C̄⁺(M̃_a)` is the `b₀`-adjoint under `κ`. -/
theorem b0_kappa (hd0 : d ≠ 0) {a : ℚ} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (x : even (formMtilde (D0 d hd) a)) (s t : Sd d) :
    b0 d (kappa hd0 ha ha0 x s) t = b0 d s (kappa hd0 ha ha0 (reverseEven _ x) t) := by
  set h := hEquiv hd0 ha ha0
  have ht : t = h (h.symm t) := (h.apply_symm_apply t).symm
  have hs : s = h (h.symm s) := (h.apply_symm_apply s).symm
  rw [kappa_apply, kappa_apply, ht, b0_hEquiv, bform_kappa0, ← b0_hEquiv hd0 ha ha0,
    ← hs, h.symm_apply_apply]


/-! ### Lemma 7.1: the element `ω = w₁w₂w₃w₄` -/

section Omega

open RealLocus.Grading

variable (d hd)

/-- `w₁ = (1, 1, 0)`. -/
def w1 : M (D0 d hd) := ((1, 1), (0, 0))
/-- `w₂ = (1, -1, 0)`. -/
def w2 : M (D0 d hd) := ((1, -1), (0, 0))
/-- `w₃ = (0, 0, 1)`. -/
def w3 : M (D0 d hd) := ((0, 0), (1, 0))
/-- `w₄ = (0, 0, √d)`. -/
def w4 : M (D0 d hd) := ((0, 0), (0, fun _ => 1))

/-- The orthogonal basis `w₁, …, w₄` of `M`. -/
def wList : List (M (D0 d hd)) := [w1 d hd, w2 d hd, w3 d hd, w4 d hd]

theorem formM_D0 (m : M (D0 d hd)) :
    formM (D0 d hd) m = m.1.1 * m.1.2 - (m.2.1 ^ 2 - d * m.2.2 0 ^ 2) := by
  rw [formM_apply, smallForm_apply']
  simp
  ring

theorem formM_w1 : formM (D0 d hd) (w1 d hd) = 1 := by simp [w1, formM_D0]
theorem formM_w2 : formM (D0 d hd) (w2 d hd) = -1 := by simp [w2, formM_D0]
theorem formM_w3 : formM (D0 d hd) (w3 d hd) = -1 := by simp [w3, formM_D0]
theorem formM_w4 : formM (D0 d hd) (w4 d hd) = d := by simp [w4, formM_D0]

theorem wList_pairwise : (wList d hd).Pairwise (formM (D0 d hd)).IsOrtho := by
  simp [wList, QuadraticMap.IsOrtho, formM_D0, w1, w2, w3, w4]
  norm_num
  ring

theorem mem_span_wList (m : M (D0 d hd)) :
    m ∈ Submodule.span ℚ {x | x ∈ wList d hd} := by
  have hm : m = ((m.1.1 + m.1.2) / 2) • w1 d hd + ((m.1.1 - m.1.2) / 2) • w2 d hd +
      m.2.1 • w3 d hd + m.2.2 0 • w4 d hd := by
    obtain ⟨⟨y, z⟩, ⟨r, w⟩⟩ := m
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (funext fun i => ?_))
    · simp [w1, w2, w3, w4]; ring
    · simp [w1, w2, w3, w4]; ring
    · simp [w1, w2, w3, w4]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [w1, w2, w3, w4]
  rw [hm]
  have hmem : ∀ x ∈ wList d hd, x ∈ Submodule.span ℚ {x | x ∈ wList d hd} :=
    fun x hx => Submodule.subset_span hx
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (hmem _ (by simp [wList]))

/-- `ω = w₁w₂w₃w₄ ∈ C̄(M)`. -/
def omegaM : CliffordAlgebra (formM (D0 d hd)) := ((wList d hd).map (ι _)).prod

theorem omegaM_eq : omegaM d hd = ι _ (w1 d hd) * ι _ (w2 d hd) * (ι _ (w3 d hd) * ι _ (w4 d hd)) := by
  simp [omegaM, wList, mul_assoc]

/-- `ω² = d`. -/
theorem omegaM_mul_self : omegaM d hd * omegaM d hd = algebraMap ℚ _ d := by
  rw [omegaM, prod_map_ι_sq_scalar (wList_pairwise d hd)]
  simp [wList, formM_w1, formM_w2, formM_w3, formM_w4, Nat.choose]
  norm_num

/-- `ω^* = ω`. -/
theorem reverse_omegaM : reverse (omegaM d hd) = omegaM d hd := by
  rw [omegaM, reverse_prod_map_ι_of_pairwise_isOrtho (wList_pairwise d hd)]
  simp [wList, Nat.choose]
  norm_num

/-- `Ns(ω) = ω ω^* = d`. -/
theorem Ns_omegaM : Ns (formM (D0 d hd)) (omegaM d hd) = algebraMap ℚ _ d := by
  rw [Ns, reverse_omegaM, omegaM_mul_self]

/-- `ω` anticommutes with every vector of `M`. -/
theorem omegaM_mul_ι (m : M (D0 d hd)) :
    omegaM d hd * ι _ m = -(ι _ m * omegaM d hd) :=
  prod_map_ι_mul_ι_of_even_length (wList_pairwise d hd) ⟨2, rfl⟩ (mem_span_wList d hd m)

theorem omegaM_mem_even : omegaM d hd ∈ even (formM (D0 d hd)) := by
  rw [omegaM_eq]
  exact (even _).mul_mem ((even.ι _).bilin (w1 d hd) (w2 d hd)).2
    ((even.ι _).bilin (w3 d hd) (w4 d hd)).2

omit hd in
theorem hdQ (hd : d < 0) : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne

/-- `ω` as a unit of `C̄(M)`, with inverse `ω / d`. -/
def omegaU : (CliffordAlgebra (formM (D0 d hd)))ˣ where
  val := omegaM d hd
  inv := (d : ℚ)⁻¹ • omegaM d hd
  val_inv := by
    rw [mul_smul_comm, omegaM_mul_self, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ (hdQ d hd), one_smul]
  inv_val := by
    rw [smul_mul_assoc, omegaM_mul_self, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ (hdQ d hd), one_smul]

theorem coe_omegaU : ((omegaU d hd : (CliffordAlgebra (formM (D0 d hd)))ˣ) :
    CliffordAlgebra (formM (D0 d hd))) = omegaM d hd := rfl

theorem coe_omegaU_inv : (((omegaU d hd)⁻¹ : (CliffordAlgebra (formM (D0 d hd)))ˣ) :
    CliffordAlgebra (formM (D0 d hd))) = (d : ℚ)⁻¹ • omegaM d hd := rfl

theorem omegaM_ι_omegaM (m : M (D0 d hd)) :
    omegaM d hd * ι _ m * omegaM d hd = -((d : ℚ) • ι _ m) := by
  rw [omegaM_mul_ι, neg_mul, mul_assoc, omegaM_mul_self, ← Algebra.commutes,
    Algebra.smul_def]

/-- `Ad(ω) = -1` on `M`. -/
theorem cliffordAdjoint_omegaU_ι (m : M (D0 d hd)) :
    cliffordAdjoint _ (omegaU d hd) (ι _ m) = ι _ (-m) := by
  rw [cliffordAdjoint, coe_omegaU, coe_omegaU_inv, mul_smul_comm, omegaM_ι_omegaM, smul_neg,
    smul_smul, inv_mul_cancel₀ (hdQ d hd), one_smul, map_neg]

theorem cliffordAdjoint_omegaU_inv_ι (m : M (D0 d hd)) :
    cliffordAdjoint _ (omegaU d hd)⁻¹ (ι _ m) = ι _ (-m) := by
  rw [cliffordAdjoint, inv_inv, coe_omegaU, coe_omegaU_inv, smul_mul_assoc, smul_mul_assoc,
    omegaM_ι_omegaM, smul_neg, smul_smul, inv_mul_cancel₀ (hdQ d hd), one_smul,
    map_neg]

/-- **Lemma 7.1, first part**: `ω ∈ GSpin(M)(ℚ)`. -/
theorem omegaU_mem_GSpin : omegaU d hd ∈ RealLocus.GSpin (formM (D0 d hd)) := by
  refine ⟨omegaM_mem_even d hd, ?_, ?_, ?_⟩
  · rw [coe_omegaU_inv]; exact Submodule.smul_mem _ _ (omegaM_mem_even d hd)
  · rintro _ ⟨m, rfl⟩
    exact ⟨-m, (cliffordAdjoint_omegaU_ι d hd m).symm⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨-m, (cliffordAdjoint_omegaU_inv_ι d hd m).symm⟩

variable {d hd}
variable {a : ℚ}

/-- `ω` inside `C̄(M̃_a)`, as a unit. -/
def omegaTU (a : ℚ) : (CliffordAlgebra (Qt (formM (D0 d hd)) a))ˣ :=
  unitsMapJ (formM (D0 d hd)) a (omegaU d hd)

theorem omegaTU_mem_G (ha : a ≠ 0) : omegaTU (hd := hd) a ∈ G (D0 d hd) a := by
  have h : omegaTU (hd := hd) a ∈ {g : (CliffordAlgebra (Qt (formM (D0 d hd)) a))ˣ |
      g ∈ G (D0 d hd) a ∧ conjE (formM (D0 d hd)) ha g = g} := by
    rw [G_fixed_eq_map_GSpin (D0 d hd) ha]
    exact ⟨omegaU d hd, omegaU_mem_GSpin d hd, rfl⟩
  exact h.1


theorem coe_omegaTU : ((omegaTU (hd := hd) a : (CliffordAlgebra (Qt (formM (D0 d hd)) a))ˣ) :
    CliffordAlgebra (Qt (formM (D0 d hd)) a)) = j (formM (D0 d hd)) a (omegaM d hd) := rfl

theorem cliffordAdjoint_unitsMapJ (u : (CliffordAlgebra (formM (D0 d hd)))ˣ)
    (x : CliffordAlgebra (formM (D0 d hd))) :
    cliffordAdjoint (Qt (formM (D0 d hd)) a) (unitsMapJ (formM (D0 d hd)) a u)
      (j (formM (D0 d hd)) a x) = j (formM (D0 d hd)) a (cliffordAdjoint _ u x) := by
  simp [cliffordAdjoint]

theorem omegaM_mem_evenOdd : omegaM d hd ∈ evenOdd (formM (D0 d hd)) 0 := omegaM_mem_even d hd

theorem cliffordAdjoint_omegaTU_eC :
    cliffordAdjoint (Qt (formM (D0 d hd)) a) (omegaTU a) (eC (formM (D0 d hd)) a) =
      eC (formM (D0 d hd)) a := by
  simp only [cliffordAdjoint]
  rw [coe_omegaTU, ← eC_mul_j_of_even _ _ (omegaM_mem_evenOdd (d := d) (hd := hd)),
    mul_assoc, ← coe_omegaTU, Units.mul_inv, mul_one]

/-- **Lemma 7.1**: `ω x ω⁻¹ = e x e⁻¹` for every `x ∈ C̄(M̃_a)`. -/
theorem omega_conj (ha : a ≠ 0) (x : CliffordAlgebra (Qt (formM (D0 d hd)) a)) :
    cliffordAdjoint _ (omegaTU (hd := hd) a) x = adE (formM (D0 d hd)) ha x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [cliffordAdjoint_algebraMap]; unfold adE; rw [cliffordAdjoint_algebraMap]
  | ι v =>
    obtain ⟨m, t⟩ := v
    have hlin : ∀ (g : (CliffordAlgebra (Qt (formM (D0 d hd)) a))ˣ) x y (c : ℚ),
        cliffordAdjoint _ g (x + c • y) = cliffordAdjoint _ g x + c • cliffordAdjoint _ g y := by
      intro g x y c; simp [cliffordAdjoint, mul_add, add_mul]
    rw [adE_ι, ι_pair, ι_pair, hlin, cliffordAdjoint_omegaTU_eC, omegaTU,
      cliffordAdjoint_unitsMapJ, cliffordAdjoint_omegaU_ι]
  | mul x y hx hy => rw [cliffordAdjoint_mul_arg, adE_mul, hx, hy]
  | add x y hx hy =>
    rw [adE_add, ← hx, ← hy]; simp only [cliffordAdjoint, mul_add, add_mul]

/-- **Lemma 7.1** on `G`: `ω g ω⁻¹ = e g e⁻¹`, i.e. `Ad(ω) = Ad(e)`. -/
theorem conjE_eq_omega (ha : a ≠ 0) (g : (CliffordAlgebra (Qt (formM (D0 d hd)) a))ˣ) :
    conjE (formM (D0 d hd)) ha g = omegaTU a * g * (omegaTU a)⁻¹ :=
  Units.ext (by rw [coe_conjE, ← omega_conj ha]; rfl)

/-- **Lemma 7.1**: `Ad(ω)|_{M̃} = -r_e`. -/
theorem omega_conj_ι (ha : a ≠ 0) (v : Mtilde (D0 d hd)) :
    cliffordAdjoint _ (omegaTU (hd := hd) a) (ι (Qt (formM (D0 d hd)) a) v) =
      ι (Qt (formM (D0 d hd)) a) (-(reflectE (D0 d hd) v)) := by
  rw [omega_conj ha, adE_ι_eq_neg_reflectE]

/-- `ω ∈ C̄⁺(M̃_a)`, as an element of the even subalgebra. -/
def omegaE (a : ℚ) : even (formMtilde (D0 d hd) a) :=
  (even.ι _).bilin ((w1 d hd, 0) : Mtilde (D0 d hd)) (w2 d hd, 0) *
    (even.ι _).bilin ((w3 d hd, 0) : Mtilde (D0 d hd)) (w4 d hd, 0)

theorem coe_omegaE : (omegaE (hd := hd) a : CliffordAlgebra (formMtilde (D0 d hd) a)) =
    j (formM (D0 d hd)) a (omegaM d hd) := by
  rw [omegaM_eq]
  simp only [map_mul, j_ι]
  rfl

theorem kappa0_omegaE {γ : Kd d} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) :
    kappa0 ha (omegaE (hd := hd) a) = J d := by
  rw [omegaE, map_mul, kappa0_ι, kappa0_ι]
  refine LinearMap.ext fun s => ext_Sd ?_ ?_ ?_ ?_ <;>
    simp [P_apply, P'_apply, J, sqrtD, w1, w2, w3, w4]

/-- **`κ(ω) = J`.** -/
theorem kappa_omegaE {γ : Kd d} (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    kappa (hd := hd) hd.ne ha ha0 (omegaE a) = J d := by
  refine LinearMap.ext fun s => ?_
  rw [kappa_apply, kappa0_omegaE, hEquiv_J, LinearEquiv.apply_symm_apply]

variable (d) in
theorem J_mul_J : J d * J d = (d : ℚ) • (1 : Module.End ℚ (Sd d)) := by
  refine LinearMap.ext fun s => ext_Sd ?_ ?_ ?_ ?_ <;> simp [J, sqrtD]

end Omega

/-! ### A five-dimensional lemma: elements with scalar norm normalise the vectors -/

section Five

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]

/-- In dimension five, an even Clifford unit `x` with `x^* x = ν` scalar conjugates vectors to
vectors (KMRT §15.C / the argument of Tau Ceti's `evenUnitaryGroup_le_lipschitzGroup_of_finrank_eq_five`,
for an arbitrary scalar norm). -/
theorem mul_ι_mul_inv_mem_range_of_finrank_eq_five (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hV : Module.finrank K V = 5) (x : (CliffordAlgebra Q)ˣ)
    (hx : (x : CliffordAlgebra Q) ∈ evenOdd Q 0) {ν : K} (hν0 : ν ≠ 0)
    (hν : reverse (x : CliffordAlgebra Q) * x = algebraMap K _ ν) (m : V) :
    (x : CliffordAlgebra Q) * ι Q m * ↑x⁻¹ ∈ LinearMap.range (ι Q) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨l, hl, hlen, hspan, haniso⟩ := hQ.exists_list_pairwise_isOrtho
  rw [hV] at hlen
  set vol : CliffordAlgebra Q := (l.map (ι Q)).prod
  have hcenter : ∀ z, Commute vol z := fun z =>
    (Subalgebra.mem_center_iff.mp
      (prod_map_ι_mem_center_of_odd_length hl (by rw [hlen]; decide) hspan) z).symm
  have hsq : vol * vol = algebraMap K _ ((-1 : K) ^ l.length.choose 2 * (l.map Q).prod) :=
    prod_map_ι_sq_scalar hl
  have hs : (-1 : K) ^ l.length.choose 2 * (l.map Q).prod ≠ 0 :=
    neg_one_pow_choose_two_mul_prod_map_ne_zero haniso
  have h0 : 0 < l.length := by omega
  have h1 : 1 < l.length := by omega
  have hu₁ : Q l[0] ≠ 0 := haniso _ (List.getElem_mem h0)
  have hu₂ : Q l[1] ≠ 0 := haniso _ (List.getElem_mem h1)
  have hu₁u₂ : Q.IsOrtho l[0] l[1] := List.pairwise_iff_getElem.mp hl 0 1 h0 h1 zero_lt_one
  have hcentral : ∀ {w : V} (t : K), ι Q w = t • vol → w = 0 := fun t ht =>
    eq_zero_of_commute_ι_of_isOrtho hu₁ hu₂ hu₁u₂
      (by rw [ht]; exact (hcenter _).symm.smul_right t)
      (by rw [ht]; exact (hcenter _).symm.smul_right t)
  have hodd := Units.val_mul_mul_inv_mem_graded _ hx (ι_mem_evenOdd_one Q m)
  -- `x^* = ν x⁻¹` and `(x⁻¹)^* = ν⁻¹ x`.
  have hrevx : reverse (x : CliffordAlgebra Q) = ν • ((x⁻¹ : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) := by
    calc reverse (x : CliffordAlgebra Q)
        = reverse (x : CliffordAlgebra Q) * x * ((x⁻¹ : (CliffordAlgebra Q)ˣ) :
          CliffordAlgebra Q) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hν, Algebra.smul_def]
  have hrevxi : reverse (↑x⁻¹ : CliffordAlgebra Q) = ν⁻¹ • (x : CliffordAlgebra Q) := by
    have h1 : reverse (↑x⁻¹ : CliffordAlgebra Q) * reverse (x : CliffordAlgebra Q) = 1 := by
      rw [← reverse.map_mul, Units.mul_inv, reverse.map_one]
    rw [hrevx, mul_smul_comm] at h1
    have h2 := congrArg (· * (x : CliffordAlgebra Q)) h1
    simp only [mul_assoc, Units.inv_mul, mul_one, smul_mul_assoc, one_mul] at h2
    rw [← h2, smul_smul, inv_mul_cancel₀ hν0, one_smul]
  have hrev : reverse ((x : CliffordAlgebra Q) * ι Q m *
      ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) =
      (x : CliffordAlgebra Q) * ι Q m * ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
    rw [reverse.map_mul, reverse.map_mul, reverse_ι, hrevx, hrevxi]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hν0, one_smul,
      mul_assoc]
  obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp
    (mem_range_ι_sup_span_of_mem_evenOdd_one_of_reverse_eq_of_length_eq_five hl hspan hlen hodd
      hrev)
  obtain ⟨w, rfl⟩ := hy₁
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
  have hysq : (ι Q w + c • vol) * (ι Q w + c • vol) = algebraMap K _ (Q m) := by
    rw [hy]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc (ι Q m), ι_sq_scalar, Algebra.commutes, ← mul_assoc, Units.mul_inv, one_mul]
  rcases eq_zero_or_exists_ι_eq_smul_of_mul_self_eq_algebraMap (hcenter (ι Q w)) hsq hs hysq with
    hc | ⟨t, ht⟩
  · rw [← hy, hc, zero_smul, add_zero]
    exact LinearMap.mem_range_self _ w
  · rw [hcentral t ht, map_zero, zero_add] at hy
    have hm : ι Q m = c • vol :=
      (Units.mul_mul_inv_eq_iff_eq_of_commute x ((hcenter x).smul_left c)).mp hy.symm
    rw [← hy, ← hm]
    exact LinearMap.mem_range_self _ m

end Five

/-! ### `GSp(S₀, b₀)` and the isomorphism `κ : G ≃ GSp₄` -/

theorem unit_apply_inv {M : Type*} [AddCommGroup M] [Module ℚ M] (g : (Module.End ℚ M)ˣ)
    (s : M) : (g : Module.End ℚ M) (((g⁻¹ : (Module.End ℚ M)ˣ) : Module.End ℚ M) s) = s := by
  rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]

theorem unit_inv_apply {M : Type*} [AddCommGroup M] [Module ℚ M] (g : (Module.End ℚ M)ˣ)
    (s : M) : ((g⁻¹ : (Module.End ℚ M)ˣ) : Module.End ℚ M) ((g : Module.End ℚ M) s) = s := by
  rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]

variable (d) in
/-- **`GSp₄ = GSp(S₀, b₀)`**, the similitudes of Goresky–Tai's alternating form. -/
def GSp : Subgroup (Module.End ℚ (Sd d))ˣ where
  carrier := {g | ∃ ν : ℚ, ∀ s t, b0 d ((g : Module.End ℚ (Sd d)) s)
    ((g : Module.End ℚ (Sd d)) t) = ν * b0 d s t}
  one_mem' := ⟨1, fun s t => by simp⟩
  mul_mem' := by
    rintro g h ⟨ν, hν⟩ ⟨μ, hμ⟩
    refine ⟨ν * μ, fun s t => ?_⟩
    rw [Units.val_mul, mul_apply_eq_comp, mul_apply_eq_comp, hν, hμ]
    ring
  inv_mem' := by
    rintro g ⟨ν, hν⟩
    let gi : Module.End ℚ (Sd d) := ((g⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d))
    have hgi : ∀ s, (g : Module.End ℚ (Sd d)) (gi s) = s := unit_apply_inv g
    by_cases h0 : ν = 0
    · refine ⟨0, fun s t => ?_⟩
      have := hν (gi (gi s)) (gi (gi t))
      rw [hgi, hgi, h0, zero_mul] at this
      rw [this, zero_mul]
    · refine ⟨ν⁻¹, fun s t => ?_⟩
      have := hν (gi s) (gi t)
      rw [hgi, hgi] at this
      change b0 d (gi s) (gi t) = _
      rw [this, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

theorem b0_sqrtD (hd0 : d ≠ 0) : b0 d (1, 0) (0, sqrtD d) = gtFactor d := by
  rw [b0_apply hd0]; simp [sqrtD]

/-- `b₀` is nondegenerate. -/
theorem b0_nondeg (hd0 : d ≠ 0) {y : Sd d} (hy : ∀ s, b0 d s y = 0) : y = 0 := by
  have hg := gtFactor_ne_zero (d := d)
  have h1 := hy (1, 0)
  have h2 := hy (sqrtD d, 0)
  have h3 := hy (0, 1)
  have h4 := hy (0, sqrtD d)
  simp only [b0_apply hd0] at h1 h2 h3 h4
  simp [sqrtD, hg] at h1 h2 h3 h4
  exact ext_Sd (by simpa using h4) (by simpa using h3) (by simpa using h2) (by simpa using h1)

theorem GSp_nu_ne_zero (hd0 : d ≠ 0) {g : (Module.End ℚ (Sd d))ˣ} {ν : ℚ}
    (hν : ∀ s t, b0 d ((g : Module.End ℚ (Sd d)) s) ((g : Module.End ℚ (Sd d)) t) =
      ν * b0 d s t) : ν ≠ 0 := by
  intro h0
  have := hν (((g⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) (1, 0)) (((g⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) (0, sqrtD d))
  rw [unit_apply_inv, unit_apply_inv, h0, zero_mul, b0_sqrtD hd0] at this
  exact gtFactor_ne_zero this

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

theorem algebraMap_clifford_injective' {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : QuadraticForm ℚ V) : Function.Injective (algebraMap ℚ (CliffordAlgebra Q)) := by
  intro r s h
  have := CliffordAlgebra.scalarAddVector_injective Q
    (a₁ := (r, 0)) (a₂ := (s, 0)) (by
      simp only [CliffordAlgebra.scalarAddVector_apply, map_zero, add_zero]; exact h)
  exact congrArg Prod.fst this

section Kappa

open RealLocus.Grading

variable {a : ℚ}

/-- An element of `G` as a unit of `C̄⁺(M̃_a)`. -/
def evenUnit (g : G (D0 d hd) a) : (even (formMtilde (D0 d hd) a))ˣ where
  val := ⟨((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) : CliffordAlgebra (formMtilde (D0 d hd) a)), g.2.1⟩
  inv := ⟨(((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ)⁻¹ :
    (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) : CliffordAlgebra (formMtilde (D0 d hd) a)), g.2.2.1⟩
  val_inv := Subtype.ext (Units.mul_inv _)
  inv_val := Subtype.ext (Units.inv_mul _)

/-- `G → C̄⁺(M̃_a)ˣ`. -/
def evenUnitHom : G (D0 d hd) a →* (even (formMtilde (D0 d hd) a))ˣ where
  toFun := evenUnit
  map_one' := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

theorem coe_evenUnit (g : G (D0 d hd) a) :
    ((evenUnit g : even (formMtilde (D0 d hd) a)) : CliffordAlgebra (formMtilde (D0 d hd) a)) =
      ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) : CliffordAlgebra (formMtilde (D0 d hd) a)) := rfl

/-- `Ns(g) = g g^*` is a nonzero scalar on `G`, and so is `g^* g` (Tau Ceti `gSpinNorm`). -/
theorem exists_Ns (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    ∃ c : ℚ, c ≠ 0 ∧
      reverse ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) : CliffordAlgebra (formMtilde (D0 d hd) a)) *
        ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) : CliffordAlgebra (formMtilde (D0 d hd) a)) =
        algebraMap ℚ _ c ∧
      Grading.Ns (formMtilde (D0 d hd) a)
        ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) : CliffordAlgebra (formMtilde (D0 d hd) a)) =
        algebraMap ℚ _ c := by
  have hg : (g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) ∈
      gSpinGroup (formMtilde (D0 d hd) a) := G_eq_gSpinGroup (D0 d hd) ha0 ▸ g.2
  let x : gSpinGroup (formMtilde (D0 d hd) a) := ⟨g, hg⟩
  have hstar : star ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) : CliffordAlgebra (formMtilde (D0 d hd) a)) =
      reverse ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) : CliffordAlgebra (formMtilde (D0 d hd) a)) := by
    rw [CliffordAlgebra.star_def, involute_eq_of_mem_even g.2.1]
  refine ⟨(gSpinNorm _ x : ℚ), Units.ne_zero _, ?_, ?_⟩
  · rw [← hstar]; exact star_mul_self_eq_algebraMap_gSpinNorm _ x
  · rw [Grading.Ns, ← hstar]; exact self_mul_star_eq_algebraMap_gSpinNorm _ x

theorem b0_kappa_kappa (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (x : even (formMtilde (D0 d hd) a)) {c : ℚ}
    (hc : reverse (x : CliffordAlgebra (formMtilde (D0 d hd) a)) * x = algebraMap ℚ _ c)
    (s t : Sd d) :
    b0 d (kappa (hd := hd) hd.ne ha ha0 x s) (kappa (hd := hd) hd.ne ha ha0 x t) = c * b0 d s t := by
  have hx : reverseEven _ x * x = algebraMap ℚ _ c := Subtype.ext (by simpa using hc)
  rw [b0_kappa, ← mul_apply_eq_comp, ← map_mul, hx, AlgEquiv.commutes,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, map_smul,
    smul_eq_mul]

/-- `κ` on `G`, as a group homomorphism into `End_ℚ(S₀)ˣ`. -/
def kappaHom (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    G (D0 d hd) a →* (Module.End ℚ (Sd d))ˣ :=
  (Units.map (kappa (hd := hd) hd.ne ha ha0).toAlgHom.toRingHom.toMonoidHom).comp evenUnitHom

theorem coe_kappaHom (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    ((kappaHom ha ha0 g : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) =
      kappa (hd := hd) hd.ne ha ha0 (evenUnit g) := rfl

theorem kappaHom_mem (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    kappaHom ha ha0 g ∈ GSp d := by
  obtain ⟨c, -, hc, -⟩ := exists_Ns ha0 g
  exact ⟨c, fun s t => by rw [coe_kappaHom]; exact b0_kappa_kappa ha ha0 _ hc s t⟩

theorem kappaHom_injective (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    Function.Injective (kappaHom (hd := hd) ha ha0) := by
  intro g h hgh
  have := congrArg (fun u : (Module.End ℚ (Sd d))ˣ => (u : Module.End ℚ (Sd d))) hgh
  simp only [coe_kappaHom] at this
  have h2 := congrArg Subtype.val ((kappa (hd := hd) hd.ne ha ha0).injective this)
  exact Subtype.ext (Units.ext h2)

theorem kappaHom_surjective (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (X : (Module.End ℚ (Sd d))ˣ) (hX : X ∈ GSp d) :
    ∃ g : G (D0 d hd) a, kappaHom ha ha0 g = X := by
  obtain ⟨ν, hν⟩ := hX
  have hν0 : ν ≠ 0 := GSp_nu_ne_zero hd.ne hν
  have hκx : kappa (hd := hd) hd.ne ha ha0 ((kappa (hd := hd) hd.ne ha ha0).symm
      (X : Module.End ℚ (Sd d))) = X := (kappa (hd := hd) hd.ne ha ha0).apply_symm_apply _
  generalize hx : (kappa (hd := hd) hd.ne ha ha0).symm (X : Module.End ℚ (Sd d)) = x at hκx
  -- `R X = ν` with `R = κ(x^*)`.
  have hRX : kappa (hd := hd) hd.ne ha ha0 (reverseEven _ x) * X = ν • 1 := by
    refine LinearMap.ext fun t => sub_eq_zero.mp (b0_nondeg hd.ne fun s => ?_)
    rw [map_sub, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, map_smul,
      smul_eq_mul, ← hκx, ← b0_kappa, hκx, hν, sub_self]
  have hXR : (X : Module.End ℚ (Sd d)) * kappa (hd := hd) hd.ne ha ha0 (reverseEven _ x) =
      ν • 1 := by
    have hR : kappa (hd := hd) hd.ne ha ha0 (reverseEven _ x) =
        ν • ((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) := by
      calc kappa (hd := hd) hd.ne ha ha0 (reverseEven _ x)
          = kappa (hd := hd) hd.ne ha ha0 (reverseEven _ x) * X *
            ((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = _ := by rw [hRX, smul_mul_assoc, one_mul]
    rw [hR, mul_smul_comm, Units.mul_inv]
  have h1 : reverseEven _ x * x = algebraMap ℚ _ ν := (kappa (hd := hd) hd.ne ha ha0).injective (by
    rw [map_mul, hκx, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]; exact hRX)
  have h2 : x * reverseEven _ x = algebraMap ℚ _ ν := (kappa (hd := hd) hd.ne ha ha0).injective (by
    rw [map_mul, hκx, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]; exact hXR)
  have h1' : reverse (x : CliffordAlgebra (formMtilde (D0 d hd) a)) * x = algebraMap ℚ _ ν := by
    have := congrArg Subtype.val h1
    simpa only [MulMemClass.coe_mul, coe_reverseEven_apply, Subalgebra.coe_algebraMap] using this
  have h2' : (x : CliffordAlgebra (formMtilde (D0 d hd) a)) * reverse (x : CliffordAlgebra (formMtilde (D0 d hd) a)) =
      algebraMap ℚ _ ν := by
    have := congrArg Subtype.val h2
    simpa only [MulMemClass.coe_mul, coe_reverseEven_apply, Subalgebra.coe_algebraMap] using this
  let u : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ :=
    { val := x
      inv := ν⁻¹ • reverse (x : CliffordAlgebra (formMtilde (D0 d hd) a))
      val_inv := by
        rw [mul_smul_comm, h2', Algebra.algebraMap_eq_smul_one, smul_smul,
          inv_mul_cancel₀ hν0, one_smul]
      inv_val := by
        rw [smul_mul_assoc, h1', Algebra.algebraMap_eq_smul_one, smul_smul,
          inv_mul_cancel₀ hν0, one_smul] }
  have hfin := finrank_Mtilde d hd
  have hQ := formMtilde_nondegenerate (D0 d hd) ha0
  have hue : (u : CliffordAlgebra (formMtilde (D0 d hd) a)) ∈ evenOdd _ 0 := x.2
  have huie : ((u⁻¹ : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
      CliffordAlgebra (formMtilde (D0 d hd) a)) ∈ evenOdd _ 0 :=
    Submodule.smul_mem _ _ (by
      have h := (reverseEven _ x).2
      rw [coe_reverseEven_apply] at h
      exact h)
  have hrevui : reverse ((u⁻¹ : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
      CliffordAlgebra (formMtilde (D0 d hd) a)) * ↑u⁻¹ = algebraMap ℚ _ ν⁻¹ := by
    change reverse (ν⁻¹ • reverse (x : CliffordAlgebra (formMtilde (D0 d hd) a))) * (ν⁻¹ • reverse (x : CliffordAlgebra (formMtilde (D0 d hd) a))) = _
    rw [map_smul, reverse_reverse, smul_mul_smul_comm, h2', Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_smul]
    congr 1
    field_simp
  have hu : u ∈ G (D0 d hd) a := by
    refine ⟨hue, huie, ?_, ?_⟩
    · rintro _ ⟨m, rfl⟩
      exact mul_ι_mul_inv_mem_range_of_finrank_eq_five _ hQ hfin u hue hν0 h1' m
    · rintro _ ⟨m, rfl⟩
      exact mul_ι_mul_inv_mem_range_of_finrank_eq_five _ hQ hfin u⁻¹ huie (inv_ne_zero hν0)
        hrevui m
  refine ⟨⟨u, hu⟩, Units.ext ?_⟩
  rw [coe_kappaHom, ← hκx]
  rfl

/-- **Theorem 1.4(1), group part**: `κ : G(ℚ) ≃* GSp(S₀, b₀)(ℚ)`. -/
def kappaG (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) : G (D0 d hd) a ≃* GSp d :=
  MulEquiv.ofBijective ((kappaHom ha ha0).codRestrict (GSp d) (kappaHom_mem ha ha0))
    ⟨fun g h hgh => kappaHom_injective ha ha0 (congrArg Subtype.val hgh),
     fun X => by
      obtain ⟨g, hg⟩ := kappaHom_surjective ha ha0 X X.2
      exact ⟨g, Subtype.ext hg⟩⟩

theorem coe_kappaG (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    (((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) =
      kappa (hd := hd) hd.ne ha ha0 (evenUnit g) := rfl

/-- **`ν ∘ κ = Ns`.** -/
theorem kappaG_nu (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (g : G (D0 d hd) a) {c : ℚ}
    (hc : Grading.Ns (formMtilde (D0 d hd) a)
      ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) : CliffordAlgebra (formMtilde (D0 d hd) a)) =
        algebraMap ℚ _ c) (s t : Sd d) :
    b0 d ((((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) s)
      ((((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) t) =
      c * b0 d s t := by
  obtain ⟨c', -, hc', hNs⟩ := exists_Ns ha0 g
  have : c' = c := by
    rw [hc] at hNs
    exact (algebraMap_clifford_injective' (formMtilde (D0 d hd) a) hNs).symm
  subst this
  exact b0_kappa_kappa ha ha0 _ hc' s t


theorem coe_omegaTU_inv : ((((omegaTU (hd := hd) a)⁻¹ : (CliffordAlgebra (Qt (formM (D0 d hd)) a))ˣ)) :
    CliffordAlgebra (Qt (formM (D0 d hd)) a)) =
      (d : ℚ)⁻¹ • j (formM (D0 d hd)) a (omegaM d hd) := by
  show j (formM (D0 d hd)) a (((omegaU d hd)⁻¹ : (CliffordAlgebra (formM (D0 d hd)))ˣ) :
    CliffordAlgebra (formM (D0 d hd))) = _
  rw [coe_omegaU_inv, map_smul]

/-- `Ad(e)` on `G = GSpin(M̃_a)` (Lemma 3.1(2), `Grading.conjEHom`). -/
def conjEG (ha0 : a ≠ 0) : G (D0 d hd) a →* G (D0 d hd) a := conjEHom (formM (D0 d hd)) ha0

theorem coe_conjEG (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    ((conjEG ha0 g : G (D0 d hd) a) : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) =
      conjE (formM (D0 d hd)) ha0 (g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) := rfl

/-- `e g e⁻¹ = ω g ω⁻¹` inside `C̄⁺(M̃_a)`. -/
theorem evenUnit_conjE (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    ((evenUnit (conjEG ha0 g) : (even (formMtilde (D0 d hd) a))ˣ) :
      even (formMtilde (D0 d hd) a)) =
      omegaE (hd := hd) a * ((evenUnit g : (even (formMtilde (D0 d hd) a))ˣ) :
        even (formMtilde (D0 d hd) a)) * ((d : ℚ)⁻¹ • omegaE (hd := hd) a) := by
  apply Subtype.ext
  show (((conjE (formM (D0 d hd)) ha0 ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
      (CliffordAlgebra (Qt (formM (D0 d hd)) a))ˣ)) :
      (CliffordAlgebra (Qt (formM (D0 d hd)) a))ˣ) : CliffordAlgebra (Qt (formM (D0 d hd)) a)) =
    (omegaE (hd := hd) a : CliffordAlgebra (formMtilde (D0 d hd) a)) *
      ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) : CliffordAlgebra (formMtilde (D0 d hd) a)) *
      ((d : ℚ)⁻¹ • (omegaE (hd := hd) a : CliffordAlgebra (formMtilde (D0 d hd) a)))
  have key : ∀ u : (CliffordAlgebra (Qt (formM (D0 d hd)) a))ˣ,
      ((conjE (formM (D0 d hd)) ha0 u : (CliffordAlgebra (Qt (formM (D0 d hd)) a))ˣ) :
        CliffordAlgebra (Qt (formM (D0 d hd)) a)) =
      j (formM (D0 d hd)) a (omegaM d hd) * u * ((d : ℚ)⁻¹ • j (formM (D0 d hd)) a (omegaM d hd)) := by
    intro u
    rw [coe_conjE, ← omega_conj ha0, cliffordAdjoint, coe_omegaTU, coe_omegaTU_inv]
  rw [coe_omegaE]
  exact key _

/-- **Theorem 1.4(1)**: `κ ∘ Ad(e) = Ad(J) ∘ κ` on `G`, i.e. `κ(e g e⁻¹) J = J κ(g)`. -/
theorem kappaG_conjE (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    (((kappaG ha ha0 (conjEG ha0 g) : GSp d) : (Module.End ℚ (Sd d))ˣ) :
      Module.End ℚ (Sd d)) * J d =
      J d * (((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) := by
  rw [coe_kappaG, coe_kappaG, evenUnit_conjE, map_mul, map_mul, map_smul, kappa_omegaE,
    mul_assoc (_ * _), smul_mul_assoc, J_mul_J, smul_smul, inv_mul_cancel₀ (hdQ d hd), one_smul,
    mul_one]

/-- **`κ(ω) = J`** on `G`. -/
theorem kappaG_omega (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) :
    (((kappaG ha ha0 ⟨(omegaTU (hd := hd) a : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ),
      omegaTU_mem_G ha0⟩ : GSp d) : (Module.End ℚ (Sd d))ˣ) :
      Module.End ℚ (Sd d)) = J d := by
  rw [coe_kappaG, ← kappa_omegaE (hd := hd) ha ha0]
  congr 1
  exact Subtype.ext (coe_omegaE (hd := hd)).symm

end Kappa

/-! ### The lattice `L = 𝒪_d²` -/

section Lattice

variable (d) in
/-- `𝒪_d`, the ring of integers of `ℚ(√d)`: the integral closure of `ℤ`. -/
abbrev Od : Subalgebra ℤ (Kd d) := integralClosure ℤ (Kd d)

theorem trace_norm_of_mem_Od {z : Kd d} (hz : z ∈ Od d) :
    (∃ t : ℤ, 2 * z.re = t) ∧ ∃ n : ℤ, z.re ^ 2 - d * z.im ^ 2 = n := by
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := (QuadraticAlgebra.isIntegral_iff (R := ℤ) (K := ℚ)
    (a := (d : ℚ)) (b := 0) (z := z)).mp hz
  rw [show QuadraticAlgebra.trace z = 2 * z.re + 0 * z.im from rfl] at ht
  rw [QuadraticAlgebra.norm_def] at hn
  simp only [algebraMap_int_eq, eq_intCast] at ht hn
  exact ⟨⟨t, by linarith⟩, ⟨n, by linarith⟩⟩

theorem mem_Od_of_trace_norm {z : Kd d} (ht : ∃ t : ℤ, 2 * z.re = t)
    (hn : ∃ n : ℤ, z.re ^ 2 - d * z.im ^ 2 = n) : z ∈ Od d := by
  obtain ⟨t, ht⟩ := ht
  obtain ⟨n, hn⟩ := hn
  refine QuadraticAlgebra.isIntegral_of_trace_mem_range_of_norm_mem_range (R := ℤ) (K := ℚ)
    ⟨t, ?_⟩ ⟨n, ?_⟩
  · rw [show QuadraticAlgebra.trace z = 2 * z.re + 0 * z.im from rfl]
    simp only [algebraMap_int_eq, eq_intCast]; linarith
  · rw [QuadraticAlgebra.norm_def]
    simp only [algebraMap_int_eq, eq_intCast]; linarith

/-- If `d` is squarefree and `d q² ∈ ℤ`, then `q ∈ ℤ`. -/
theorem int_of_squarefree_mul_sq (hsf : Squarefree d) {q : ℚ} {k : ℤ}
    (hk : (d : ℚ) * q ^ 2 = k) : q.den = 1 := by
  have h1 : d * q.num ^ 2 = k * (q.den : ℤ) ^ 2 := by
    have : (d : ℚ) * q.num ^ 2 = k * (q.den : ℚ) ^ 2 := by
      rw [← Rat.mul_den_eq_num, mul_pow, ← mul_assoc, hk]
    exact_mod_cast this
  have hcop : IsCoprime ((q.den : ℤ) ^ 2) (q.num ^ 2) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := q.reduced
    rw [Int.gcd_comm]
    simpa [Int.gcd, Int.natAbs_natCast] using this
  have hdvd : (q.den : ℤ) ^ 2 ∣ d := by
    apply hcop.dvd_of_dvd_mul_right
    exact ⟨k, by rw [h1]; ring⟩
  have hu := hsf (q.den : ℤ) (by simpa [sq] using hdvd)
  have := Int.isUnit_iff.mp hu
  omega

/-- For `z ∈ 𝒪_d` and `d` squarefree, `2 Im z ∈ ℤ`. -/
theorem two_im_int (hsf : Squarefree d) {z : Kd d} (hz : z ∈ Od d) :
    ∃ q : ℤ, 2 * z.im = q := by
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := trace_norm_of_mem_Od hz
  have hk : (d : ℚ) * (2 * z.im) ^ 2 = ((t ^ 2 - 4 * n : ℤ) : ℚ) := by
    push_cast; rw [← ht, ← hn]; ring
  have h1 := int_of_squarefree_mul_sq hsf hk
  exact ⟨(2 * z.im).num, (Rat.intCast_num_of_den_eq_one h1).symm⟩

theorem not_four_dvd (hsf : Squarefree d) : ¬ (4 : ℤ) ∣ d := fun h => by
  obtain ⟨c, hc⟩ := h
  have := Int.isUnit_iff.mp (hsf 2 ⟨c, by rw [hc]; ring⟩)
  omega

/-- For `d ≢ 1 (mod 4)` squarefree, `𝒪_d = ℤ[√d]`: both coordinates are integers. -/
theorem im_re_int (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) {z : Kd d} (hz : z ∈ Od d) :
    (∃ m : ℤ, z.im = m) ∧ ∃ r : ℤ, z.re = r := by
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := trace_norm_of_mem_Od hz
  obtain ⟨q, hq⟩ := two_im_int hsf hz
  have key : t ^ 2 - d * q ^ 2 = 4 * n := by
    have : ((t : ℚ) ^ 2 - d * (q : ℚ) ^ 2 = 4 * n) := by rw [← ht, ← hq, ← hn]; ring
    exact_mod_cast this
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' q
  · subst hk
    obtain ⟨l, hl | hl⟩ := Int.even_or_odd' t
    · subst hl
      push_cast at hq ht
      exact ⟨⟨k, by linarith⟩, ⟨l, by linarith⟩⟩
    · exfalso
      subst hl
      have : (1 : ℤ) = 4 * (n + d * k ^ 2 - l ^ 2 - l) := by linear_combination key
      omega
  · exfalso
    subst hk
    obtain ⟨l, hl | hl⟩ := Int.even_or_odd' t
    · subst hl
      exact not_four_dvd hsf ⟨l ^ 2 - d * k ^ 2 - d * k - n, by linear_combination -key⟩
    · subst hl
      have : d = 4 * (l ^ 2 + l - d * k ^ 2 - d * k - n) + 1 := by linear_combination -key
      generalize l ^ 2 + l - d * k ^ 2 - d * k - n = X at this
      omega

theorem gtFactor_mul_im_int (hsf : Squarefree d) {z : Kd d} (hz : z ∈ Od d) :
    ∃ n : ℤ, gtFactor d * z.im = n := by
  unfold gtFactor
  split_ifs with h
  · exact two_im_int hsf hz
  · obtain ⟨⟨m, hm⟩, -⟩ := im_re_int hsf h hz
    exact ⟨m, by rw [hm, one_mul]⟩

variable (d) in
/-- The second basis vector of `𝒪_d = ℤ[θ]`: `θ = (1 + √d)/2` or `√d`. -/
def theta : Kd d := if d % 4 = 1 then ⟨1 / 2, 1 / 2⟩ else ⟨0, 1⟩

theorem theta_mem : theta d ∈ Od d := by
  unfold theta
  split_ifs with h
  · obtain ⟨m, hm⟩ : ∃ m, d = 4 * m + 1 := ⟨d / 4, by omega⟩
    exact mem_Od_of_trace_norm ⟨1, by norm_num⟩ ⟨-m, by rw [hm]; push_cast; ring⟩
  · exact mem_Od_of_trace_norm ⟨0, by simp⟩ ⟨-d, by simp⟩

theorem gtFactor_mul_theta_im : gtFactor d * (theta d).im = 1 := by
  unfold gtFactor theta
  split_ifs <;> norm_num

variable (d) in
/-- Membership in `L = 𝒪_d² ⊂ S₀`. -/
def InL (s : Sd d) : Prop := s.1 ∈ Od d ∧ s.2 ∈ Od d

/-- `b₀(L, L) ⊆ ℤ`. -/
theorem b0_int (hd0 : d ≠ 0) (hsf : Squarefree d) {s t : Sd d} (hs : InL d s) (ht : InL d t) :
    ∃ n : ℤ, b0 d s t = n := by
  rw [b0_apply hd0]
  exact gtFactor_mul_im_int hsf (sub_mem (mul_mem hs.1 ht.2) (mul_mem hs.2 ht.1))

variable (d) in
def s0 : Sd d := (1, 0)
variable (d) in
def t0 : Sd d := (0, theta d)

theorem s0_mem : InL d (s0 d) := ⟨one_mem _, zero_mem _⟩
theorem t0_mem : InL d (t0 d) := ⟨zero_mem _, theta_mem⟩

/-- `b₀` takes the value `1` on `L`. -/
theorem b0_s0_t0 (hd0 : d ≠ 0) : b0 d (s0 d) (t0 d) = 1 := by
  rw [b0_apply hd0]; simp [s0, t0, gtFactor_mul_theta_im]

end Lattice

/-! ### Theorem 1.4(2): `𝒪_GT`, `Γ_K` and `κ(Γ_K) = Γ_N` -/

section Level

open RealLocus.Grading

variable {a : ℚ}

variable (d) in
/-- `Λ = End_ℤ L`: the `ℚ`-endomorphisms of `S₀` preserving `L`. -/
def Lam : Set (Module.End ℚ (Sd d)) := {X | ∀ s, InL d s → InL d (X s)}

variable (d) in
/-- `J⁻¹ = J / d`. -/
def Jinv : Module.End ℚ (Sd d) := (d : ℚ)⁻¹ • J d

theorem Jinv_mul_J (hd0 : d ≠ 0) : Jinv d * J d = 1 := by
  rw [Jinv, smul_mul_assoc, J_mul_J, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hd0),
    one_smul]

theorem J_mul_Jinv (hd0 : d ≠ 0) : J d * Jinv d = 1 := by
  rw [Jinv, mul_smul_comm, J_mul_J, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hd0),
    one_smul]

theorem Jinv_J_apply (hd0 : d ≠ 0) (s : Sd d) : Jinv d (J d s) = s := by
  rw [← mul_apply_eq_comp, Jinv_mul_J hd0, one_apply_eq_self]

variable (d) in
/-- `Λ ∩ J Λ J⁻¹ = End_ℤ L ∩ J End_ℤ(L) J⁻¹`. -/
def LamGT : Set (Module.End ℚ (Sd d)) := {X | X ∈ Lam d ∧ Jinv d * X * J d ∈ Lam d}

/-- **`𝒪_GT = κ⁻¹(End_ℤ L ∩ J End_ℤ(L) J⁻¹)`** `⊂ C̄⁺(M̃_a)`. -/
def OGT (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) : Set (even (formMtilde (D0 d hd) a)) :=
  {x | kappa (hd := hd) hd.ne ha ha0 x ∈ LamGT d}

/-- **`Γ_K = G(ℚ)_+ ∩ K_{𝒪_GT}(N)`**, stated on rational points: `Ns g > 0`,
`g^{±1} ∈ 𝒪_GT` and `g - 1 ∈ N 𝒪_GT`. It equals `G(ℚ)₊ ∩ K_{𝒪_GT}(N)` for the adelic level
`K_{𝒪_GT}(N) ≤ G(𝔸_f)` (`GTAdelic.GammaK_eq_adelic`, for `N ≠ 0`, `d` squarefree). -/
def GammaK (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) : Set (G (D0 d hd) a) :=
  {g | (∃ c : ℚ, 0 < c ∧ Grading.Ns (formMtilde (D0 d hd) a)
      ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
        CliffordAlgebra (formMtilde (D0 d hd) a)) = algebraMap ℚ _ c) ∧
    ((evenUnit g : (even (formMtilde (D0 d hd) a))ˣ) : even (formMtilde (D0 d hd) a)) ∈
      OGT ha ha0 ∧
    (((evenUnit g)⁻¹ : (even (formMtilde (D0 d hd) a))ˣ) : even (formMtilde (D0 d hd) a)) ∈
      OGT ha ha0 ∧
    ∃ y ∈ OGT ha ha0, ((evenUnit g : (even (formMtilde (D0 d hd) a))ˣ) :
      even (formMtilde (D0 d hd) a)) - 1 = (N : ℚ) • y}

variable (d) in
/-- **`Γ_Sp(N) = {g ∈ Sp(L) : g ≡ 1 mod NL}`**. -/
def GammaSp (N : ℕ) : Set (Module.End ℚ (Sd d))ˣ :=
  {X | (∀ s t, b0 d ((X : Module.End ℚ (Sd d)) s) ((X : Module.End ℚ (Sd d)) t) = b0 d s t) ∧
    (X : Module.End ℚ (Sd d)) ∈ Lam d ∧
    ((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) ∈ Lam d ∧
    ∀ s, InL d s → InL d ((N : ℚ)⁻¹ • ((X : Module.End ℚ (Sd d)) s - s))}

/-- `J` as a unit of `End_ℚ(S₀)`. -/
def JU (hd0 : d ≠ 0) : (Module.End ℚ (Sd d))ˣ := ⟨J d, Jinv d, J_mul_Jinv hd0, Jinv_mul_J hd0⟩

variable (d) in
/-- **`Γ_N = Γ_Sp(N) ∩ J Γ_Sp(N) J⁻¹`**. -/
def GammaN (hd0 : d ≠ 0) (N : ℕ) : Set (Module.End ℚ (Sd d))ˣ :=
  {X | X ∈ GammaSp d N ∧ (JU hd0)⁻¹ * X * JU hd0 ∈ GammaSp d N}

theorem coe_JU_conj (hd0 : d ≠ 0) (X : (Module.End ℚ (Sd d))ˣ) :
    (((JU hd0)⁻¹ * X * JU hd0 : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) =
      Jinv d * X * J d := rfl

theorem JU_conj_inv (hd0 : d ≠ 0) (X : (Module.End ℚ (Sd d))ˣ) :
    ((JU hd0)⁻¹ * X * JU hd0)⁻¹ = (JU hd0)⁻¹ * X⁻¹ * JU hd0 := by
  simp [mul_inv_rev, mul_assoc]

theorem b0_J_J (s t : Sd d) : b0 d (J d s) (J d t) = d * b0 d s t := by
  rw [b0_J, ← mul_apply_eq_comp, J_mul_J, LinearMap.smul_apply, one_apply_eq_self, map_smul,
    smul_eq_mul]

theorem b0_Jinv_Jinv (hd0 : d ≠ 0) (s t : Sd d) :
    b0 d (Jinv d s) (Jinv d t) = (d : ℚ)⁻¹ * b0 d s t := by
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  simp only [Jinv, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, b0_J_J]
  field_simp

theorem conj_sub_apply (hd0 : d ≠ 0) (N : ℚ) (Z : Module.End ℚ (Sd d)) (s : Sd d) :
    N⁻¹ • ((Jinv d * Z * J d) s - s) = (Jinv d * (N⁻¹ • (Z - 1)) * J d) s := by
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    map_smul, map_sub, Jinv_J_apply hd0]

/-- A positive similitude factor `c` of an automorphism of `L` is `1`. -/
theorem nu_eq_one (hd0 : d ≠ 0) (hsf : Squarefree d) {X : (Module.End ℚ (Sd d))ˣ} {c : ℚ}
    (hc0 : 0 < c)
    (hν : ∀ s t, b0 d ((X : Module.End ℚ (Sd d)) s) ((X : Module.End ℚ (Sd d)) t) = c * b0 d s t)
    (hX : (X : Module.End ℚ (Sd d)) ∈ Lam d)
    (hXi : ((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) ∈ Lam d) : c = 1 := by
  obtain ⟨m, hm⟩ := b0_int hd0 hsf (hX _ s0_mem) (hX _ t0_mem)
  obtain ⟨n, hn⟩ := b0_int hd0 hsf (hXi _ s0_mem) (hXi _ t0_mem)
  rw [hν, b0_s0_t0 hd0, mul_one] at hm
  have h1 := hν (((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) (s0 d))
    (((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) (t0 d))
  rw [unit_apply_inv, unit_apply_inv, b0_s0_t0 hd0, hn, hm] at h1
  have h2 : m * n = 1 := by exact_mod_cast h1.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h | h
  · rw [hm, h]; simp
  · rw [hm, h] at hc0; norm_num at hc0

theorem kappa_evenUnit_inv (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    kappa (hd := hd) hd.ne ha ha0
      (((evenUnit g)⁻¹ : (even (formMtilde (D0 d hd) a))ˣ) : even (formMtilde (D0 d hd) a)) =
      ((((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ)⁻¹ : (Module.End ℚ (Sd d))ˣ) :
        Module.End ℚ (Sd d)) := by
  have h1 : (evenUnit g)⁻¹ = evenUnit g⁻¹ := (map_inv (evenUnitHom (hd := hd) (a := a)) g).symm
  have h2 : ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ)⁻¹ =
      ((kappaG ha ha0 g⁻¹ : GSp d) : (Module.End ℚ (Sd d))ˣ) := by
    rw [map_inv, Subgroup.coe_inv]
  rw [h1, h2, coe_kappaG]

/-- **Theorem 1.4(2), first part**: `κ(Γ_K) = Γ_N`. -/
theorem kappaG_GammaK (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d)
    {N : ℕ} (hN : N ≠ 0) (X : (Module.End ℚ (Sd d))ˣ) :
    X ∈ GammaN d hd.ne N ↔
      ∃ g ∈ GammaK (hd := hd) ha ha0 N, ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X := by
  have hd0 := hd.ne
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  constructor
  · rintro ⟨hX1, hX2⟩
    have hXG : X ∈ GSp d := ⟨1, fun s t => by rw [hX1.1, one_mul]⟩
    set g := (kappaG ha ha0).symm ⟨X, hXG⟩ with hg
    have hκg : ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X := by
      rw [hg, MulEquiv.apply_symm_apply]
    have hX0 : kappa (hd := hd) hd0 ha ha0
        ((evenUnit g : (even (formMtilde (D0 d hd) a))ˣ) : even (formMtilde (D0 d hd) a)) =
        (X : Module.End ℚ (Sd d)) := by rw [← coe_kappaG, hκg]
    have hXi : kappa (hd := hd) hd0 ha ha0
        (((evenUnit g)⁻¹ : (even (formMtilde (D0 d hd) a))ˣ) : even (formMtilde (D0 d hd) a)) =
        ((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) := by
      rw [kappa_evenUnit_inv, hκg]
    refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, hκg⟩
    · obtain ⟨c, -, -, hNs⟩ := exists_Ns ha0 g
      refine ⟨c, ?_, hNs⟩
      have := kappaG_nu ha ha0 g hNs (s0 d) (t0 d)
      rw [hκg, hX1.1, b0_s0_t0 hd0, mul_one] at this
      rw [← this]; exact one_pos
    · refine ⟨?_, ?_⟩
      · rw [hX0]; exact hX1.2.1
      · rw [hX0]; exact hX2.2.1
    · refine ⟨?_, ?_⟩
      · rw [hXi]; exact hX1.2.2.1
      · rw [hXi]
        have := hX2.2.2.1
        rwa [JU_conj_inv] at this
    · refine ⟨(kappa (hd := hd) hd0 ha ha0).symm ((N : ℚ)⁻¹ • ((X : Module.End ℚ (Sd d)) - 1)),
        ⟨?_, ?_⟩, ?_⟩
      · rw [AlgEquiv.apply_symm_apply]
        intro s hs
        simpa only [LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self] using
          hX1.2.2.2 s hs
      · rw [AlgEquiv.apply_symm_apply]
        intro s hs
        rw [← conj_sub_apply hd0]
        exact hX2.2.2.2 s hs
      · apply (kappa (hd := hd) hd0 ha ha0).injective
        rw [map_sub, map_one, map_smul, AlgEquiv.apply_symm_apply, hX0, smul_smul,
          mul_inv_cancel₀ hNQ, one_smul]
  · rintro ⟨g, ⟨⟨c, hc0, hNs⟩, hx, hxi, y, hy, hxy⟩, rfl⟩
    have hν := kappaG_nu ha ha0 g hNs
    have hx' : kappa (hd := hd) hd0 ha ha0 _ ∈ LamGT d := hx
    have hxi' : kappa (hd := hd) hd0 ha ha0 _ ∈ LamGT d := hxi
    rw [kappa_evenUnit_inv] at hxi'
    rw [← coe_kappaG] at hx'
    have hc1 : c = 1 := nu_eq_one hd0 hsf hc0 hν hx'.1 hxi'.1
    subst hc1
    have hY : (((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) - 1 =
        (N : ℚ) • kappa (hd := hd) hd0 ha ha0 y := by
      rw [coe_kappaG, ← map_one (kappa (hd := hd) hd0 ha ha0), ← map_sub, hxy, map_smul]
    have hZ : (N : ℚ)⁻¹ • ((((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) :
        Module.End ℚ (Sd d)) - 1) = kappa (hd := hd) hd0 ha ha0 y := by
      rw [hY, smul_smul, inv_mul_cancel₀ hNQ, one_smul]
    refine ⟨⟨fun s t => by rw [hν, one_mul], hx'.1, hxi'.1, fun s hs => ?_⟩,
      ⟨fun s t => ?_, ?_, ?_, fun s hs => ?_⟩⟩
    · have := hy.1 s hs
      rw [← hZ] at this
      simpa only [LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self] using this
    · rw [coe_JU_conj]
      simp only [mul_apply_eq_comp]
      rw [b0_Jinv_Jinv hd0, hν, one_mul, b0_J_J, ← mul_assoc, inv_mul_cancel₀ (hdQ d hd),
        one_mul]
    · rw [coe_JU_conj]; exact hx'.2
    · rw [JU_conj_inv, coe_JU_conj]; exact hxi'.2
    · rw [coe_JU_conj, conj_sub_apply hd0, hZ]
      exact hy.2 s hs

end Level

/-! ### Theorem 1.4(2), second part: `κ(Spin_M(ℚ)) = SL₂(ℚ(√d))` -/

section SL2

open RealLocus.Grading

variable {a : ℚ}

variable (d) in
/-- A `2 × 2` matrix over `ℚ(√d)` acting `ℚ(√d)`-linearly on `S₀ = ℚ(√d)²`. -/
def kMat (A : Matrix (Fin 2) (Fin 2) (Kd d)) : Module.End ℚ (Sd d) where
  toFun v := (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

@[simp] theorem kMat_apply (A : Matrix (Fin 2) (Fin 2) (Kd d)) (v : Sd d) :
    kMat d A v = (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2) := rfl

theorem kMat_mul (A B : Matrix (Fin 2) (Fin 2) (Kd d)) : kMat d (A * B) = kMat d A * kMat d B := by
  refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_apply_eq_comp] <;> ring

theorem kMat_one : kMat d 1 = 1 := by
  refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp

theorem kMat_J (A : Matrix (Fin 2) (Fin 2) (Kd d)) : kMat d A * J d = J d * kMat d A := by
  refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp [J, mul_apply_eq_comp] <;> ring

/-- `SL₂(ℚ(√d))` acting on `S₀`, as a unit of `End_ℚ(S₀)`. -/
def kUnit (A : Matrix.SpecialLinearGroup (Fin 2) (Kd d)) : (Module.End ℚ (Sd d))ˣ where
  val := kMat d A
  inv := kMat d (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (Kd d))
  val_inv := by rw [← kMat_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, kMat_one]
  inv_val := by rw [← kMat_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, kMat_one]

variable (d) in
/-- **`SL₂(ℚ(√d))` acting on `ℚ(√d)²`**, inside `End_ℚ(S₀)ˣ`. -/
def SL2 : Set (Module.End ℚ (Sd d))ˣ :=
  {X | ∃ A : Matrix.SpecialLinearGroup (Fin 2) (Kd d), (X : Module.End ℚ (Sd d)) = kMat d A}

/-- `Spin_M(ℚ) ⊂ G(ℚ)`: the elements fixed by `Ad(e)` (that is, `GSpin(M)`, Lemma 3.1(3))
with `Ns = 1`. -/
def SpinM (ha0 : a ≠ 0) : Set (G (D0 d hd) a) :=
  {g | conjEG ha0 g = g ∧ Grading.Ns (formMtilde (D0 d hd) a)
      ((g : (CliffordAlgebra (formMtilde (D0 d hd) a))ˣ) :
        CliffordAlgebra (formMtilde (D0 d hd) a)) = 1}

theorem scal_eq (c : Kd d) : scal d c = c.re • (1 : Module.End ℚ (Sd d)) + c.im • J d := by
  refine LinearMap.ext fun v => ext_Sd ?_ ?_ ?_ ?_ <;> simp [J, sqrtD] <;> ring

/-- An endomorphism commuting with `J` is `ℚ(√d)`-linear, hence a `2 × 2` matrix. -/
theorem eq_kMat_of_comm_J {X : Module.End ℚ (Sd d)} (hX : X * J d = J d * X) :
    X = kMat d !![(X (1, 0)).1, (X (0, 1)).1; (X (1, 0)).2, (X (0, 1)).2] := by
  have hscal : ∀ c w, X (scal d c w) = scal d c (X w) := by
    intro c w
    rw [scal_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add,
      map_smul, map_smul, one_apply_eq_self, ← mul_apply_eq_comp, hX, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, mul_apply_eq_comp]
  refine LinearMap.ext fun v => ?_
  have hv : v = scal d v.1 (1, 0) + scal d v.2 (0, 1) := by ext <;> simp
  conv_lhs => rw [hv, map_add, hscal, hscal]
  simp only [scal_apply, Prod.fst_add, Prod.snd_add, kMat_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons]
  ext <;> simp <;> ring

theorem b0_kMat (hd0 : d ≠ 0) (A : Matrix (Fin 2) (Fin 2) (Kd d)) (s t : Sd d) :
    b0 d (kMat d A s) (kMat d A t) = gtFactor d * (A.det * (s.1 * t.2 - s.2 * t.1)).im := by
  rw [b0_apply hd0, Matrix.det_fin_two]
  congr 2
  simp only [kMat_apply]
  ring

theorem det_eq_one_of_b0 (hd0 : d ≠ 0) (A : Matrix (Fin 2) (Fin 2) (Kd d))
    (h : ∀ s t, b0 d (kMat d A s) (kMat d A t) = b0 d s t) : A.det = 1 := by
  have hg := gtFactor_ne_zero (d := d)
  have h1 := h (1, 0) (0, 1)
  have h2 := h (1, 0) (0, sqrtD d)
  rw [b0_kMat hd0, b0_apply hd0] at h1 h2
  generalize A.det = w at h1 h2
  generalize gtFactor d = gF at h1 h2 hg
  simp [sqrtD] at h1 h2
  ext
  · show w.re = 1
    exact mul_left_cancel₀ hg (by rw [mul_one]; exact h2)
  · show w.im = 0
    tauto

/-- **Theorem 1.4(2)**: `κ(Spin_M(ℚ)) = SL₂(ℚ(√d))` acting on `ℚ(√d)²`. -/
theorem kappaG_SpinM (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (X : (Module.End ℚ (Sd d))ˣ) :
    X ∈ SL2 d ↔
      ∃ g ∈ SpinM (hd := hd) ha0, ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X := by
  have hd0 := hd.ne
  constructor
  · rintro ⟨A, hA⟩
    have hb : ∀ s t, b0 d ((X : Module.End ℚ (Sd d)) s) ((X : Module.End ℚ (Sd d)) t) =
        b0 d s t := by
      intro s t
      rw [hA, b0_kMat hd0, Matrix.SpecialLinearGroup.det_coe, one_mul, b0_apply hd0]
    have hXG : X ∈ GSp d := ⟨1, fun s t => by rw [hb, one_mul]⟩
    set g := (kappaG ha ha0).symm ⟨X, hXG⟩ with hg
    have hκg : ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X := by
      rw [hg, MulEquiv.apply_symm_apply]
    refine ⟨g, ⟨?_, ?_⟩, hκg⟩
    · apply (kappaG ha ha0).injective
      apply Subtype.ext
      apply Units.ext
      have h1 := kappaG_conjE ha ha0 g
      rw [hκg, hA, ← kMat_J, ← hA] at h1
      have h2 := congrArg (· * Jinv d) h1
      simp only [mul_assoc, J_mul_Jinv hd0, mul_one] at h2
      rw [h2, hκg]
    · obtain ⟨c, -, -, hNs⟩ := exists_Ns ha0 g
      have := kappaG_nu ha ha0 g hNs (s0 d) (t0 d)
      rw [hκg, hb, b0_s0_t0 hd0, mul_one] at this
      rw [hNs, ← this, map_one]
  · rintro ⟨g, ⟨hfix, hNs⟩, rfl⟩
    have hJ := kappaG_conjE ha ha0 g
    rw [hfix] at hJ
    have hX := eq_kMat_of_comm_J hJ
    set A := !![((((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d))
        (1, 0)).1, ((((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) :
        Module.End ℚ (Sd d)) (0, 1)).1;
      ((((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d))
        (1, 0)).2, ((((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) :
        Module.End ℚ (Sd d)) (0, 1)).2] with hAdef
    have hν := kappaG_nu ha ha0 g (c := 1) (by rw [hNs, map_one])
    have hdet : A.det = 1 := det_eq_one_of_b0 hd0 A (by
      intro s t; rw [← hX, hν, one_mul])
    exact ⟨⟨A, hdet⟩, hX⟩

end SL2

/-! ### `𝒪_GT` is `e`-stable, and the remark that it is not graded -/

section Remark

open RealLocus.Grading

variable {a : ℚ}

/-- `Ad(e)` on `C̄⁺(M̃_a)`, written as `x ↦ ω x ω⁻¹` (Lemma 7.1). -/
def adEven (x : even (formMtilde (D0 d hd) a)) : even (formMtilde (D0 d hd) a) :=
  omegaE (hd := hd) a * x * ((d : ℚ)⁻¹ • omegaE (hd := hd) a)

/-- `adEven x = e x e⁻¹`. -/
theorem coe_adEven (ha0 : a ≠ 0) (x : even (formMtilde (D0 d hd) a)) :
    ((adEven x : even (formMtilde (D0 d hd) a)) : CliffordAlgebra (formMtilde (D0 d hd) a)) =
      adE (formM (D0 d hd)) ha0 (x : CliffordAlgebra (formMtilde (D0 d hd) a)) := by
  have key : ∀ y : CliffordAlgebra (Qt (formM (D0 d hd)) a),
      j (formM (D0 d hd)) a (omegaM d hd) * y *
        ((d : ℚ)⁻¹ • j (formM (D0 d hd)) a (omegaM d hd)) = adE (formM (D0 d hd)) ha0 y := by
    intro y
    rw [← omega_conj ha0, cliffordAdjoint, coe_omegaTU, coe_omegaTU_inv]
  show (omegaE (hd := hd) a : CliffordAlgebra (formMtilde (D0 d hd) a)) * x *
    ((d : ℚ)⁻¹ • (omegaE (hd := hd) a : CliffordAlgebra (formMtilde (D0 d hd) a))) = _
  rw [coe_omegaE]
  exact key _

theorem kappa_adEven (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (x : even (formMtilde (D0 d hd) a)) :
    kappa (hd := hd) hd.ne ha ha0 (adEven x) =
      J d * kappa (hd := hd) hd.ne ha ha0 x * Jinv d := by
  rw [adEven, map_mul, map_mul, map_smul, kappa_omegaE, Jinv, mul_smul_comm]

theorem J_eq_smul_Jinv (hd0 : d ≠ 0) : J d = (d : ℚ) • Jinv d := by
  rw [Jinv, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hd0), one_smul]

/-- **Theorem 1.4(2)**: `𝒪_GT` is `e`-stable: `e 𝒪_GT e⁻¹ = 𝒪_GT`. -/
theorem OGT_eStable (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    {x : even (formMtilde (D0 d hd) a)} (hx : x ∈ OGT ha ha0) : adEven x ∈ OGT ha ha0 := by
  have hd0 := hd.ne
  have hc : J d * kappa (hd := hd) hd0 ha ha0 x * Jinv d =
      Jinv d * kappa (hd := hd) hd0 ha ha0 x * J d := by
    conv_lhs => rw [J_eq_smul_Jinv hd0]
    conv_rhs => rw [J_eq_smul_Jinv hd0]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  show kappa (hd := hd) hd0 ha ha0 (adEven x) ∈ LamGT d
  rw [kappa_adEven, hc]
  refine ⟨hx.2, ?_⟩
  have : Jinv d * (Jinv d * kappa (hd := hd) hd0 ha ha0 x * J d) * J d =
      (d : ℚ)⁻¹ • ((d : ℚ)⁻¹ • (J d * J d) * kappa (hd := hd) hd0 ha ha0 x * (J d * J d)) := by
    simp only [Jinv, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  rw [this, J_mul_J]
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hc1 : ∀ c : ℚ, c = 1 → c • kappa (hd := hd) hd0 ha ha0 x ∈ Lam d := by
    rintro c rfl; rw [one_smul]; exact hx.1
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
  apply hc1
  field_simp

theorem int_mem_Od (m : ℤ) : (⟨(m : ℚ), 0⟩ : Kd d) ∈ Od d :=
  mem_Od_of_trace_norm ⟨2 * m, by push_cast; ring⟩ ⟨m ^ 2, by push_cast; ring⟩

theorem int_sqrtD_mem_Od (m : ℤ) : (⟨0, (m : ℚ)⟩ : Kd d) ∈ Od d :=
  mem_Od_of_trace_norm ⟨0, by simp⟩ ⟨-d * m ^ 2, by push_cast; ring⟩

theorem half_not_mem_Od : (⟨1 / 2, 0⟩ : Kd d) ∉ Od d := by
  intro h
  obtain ⟨-, ⟨n, hn⟩⟩ := trace_norm_of_mem_Od h
  norm_num at hn
  have h4 : (4 : ℚ) * n = 1 := by linarith
  have : (4 : ℤ) * n = 1 := by exact_mod_cast h4
  omega

variable (d) in
/-- The element `x ∈ Λ` of the final remark: `x(u₀ + u₁√d, z) = (u₀, 0)`. -/
def xRem : Module.End ℚ (Sd d) where
  toFun v := (⟨v.1.re, 0⟩, 0)
  map_add' v w := by ext <;> simp
  map_smul' c v := by ext <;> simp

theorem Jinv_xRem_J (hd0 : d ≠ 0) (v : Sd d) : (Jinv d * xRem d * J d) v = (⟨0, v.1.im⟩, 0) := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  ext <;> simp [mul_apply_eq_comp, Jinv, xRem, J, sqrtD] <;> field_simp

theorem J_xRem_Jinv (hd0 : d ≠ 0) (v : Sd d) : (J d * xRem d * Jinv d) v = (⟨0, v.1.im⟩, 0) := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  ext <;> simp [mul_apply_eq_comp, Jinv, xRem, J, sqrtD] <;> field_simp

/-- **Remark (the Goresky–Tai order is not graded)**, in `End_ℚ(S₀)`: for `d ≢ 1 (mod 4)`,
`x ∈ Λ ∩ JΛJ⁻¹`, but its `Ad(J)`-even part `(x + JxJ⁻¹)/2` (half the first projection) is
not in `Λ`. -/
theorem xRem_mem_LamGT (hd0 : d ≠ 0) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) :
    xRem d ∈ LamGT d := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨-, ⟨r, hr⟩⟩ := im_re_int hsf hd4 hv.1
    refine ⟨?_, zero_mem _⟩
    show (⟨v.1.re, 0⟩ : Kd d) ∈ Od d
    rw [hr]; exact int_mem_Od r
  · obtain ⟨⟨m, hm⟩, -⟩ := im_re_int hsf hd4 hv.1
    rw [Jinv_xRem_J hd0]
    refine ⟨?_, zero_mem _⟩
    show (⟨0, v.1.im⟩ : Kd d) ∈ Od d
    rw [hm]; exact int_sqrtD_mem_Od m

theorem xRem_even_not_mem_Lam (hd0 : d ≠ 0) :
    (1 / 2 : ℚ) • (xRem d + J d * xRem d * Jinv d) ∉ Lam d := by
  intro h
  have := (h (1, 0) ⟨one_mem _, zero_mem _⟩).1
  have he : ((1 / 2 : ℚ) • (xRem d + J d * xRem d * Jinv d)) (1, 0) = ((⟨1 / 2, 0⟩ : Kd d), 0) := by
    rw [LinearMap.smul_apply, LinearMap.add_apply, J_xRem_Jinv hd0]
    ext <;> simp [xRem]
  rw [he] at this
  exact half_not_mem_Od this

/-- **Remark (the Goresky–Tai order is not graded)**: for `d ≡ 2, 3 (mod 4)` there is
`y ∈ 𝒪_GT` whose `Ad(e)`-even part `(y + e y e⁻¹)/2` is not in `𝒪_GT`; so `𝒪_GT` is not the
sum of its intersections with the eigenspaces of `Ad(e)`. -/
theorem OGT_not_graded (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d)
    (hd4 : d % 4 ≠ 1) :
    ∃ y ∈ OGT (hd := hd) ha ha0, (1 / 2 : ℚ) • (y + adEven y) ∉ OGT (hd := hd) ha ha0 := by
  have hd0 := hd.ne
  refine ⟨(kappa (hd := hd) hd0 ha ha0).symm (xRem d), ?_, fun h => ?_⟩
  · show kappa (hd := hd) hd0 ha ha0 _ ∈ LamGT d
    rw [AlgEquiv.apply_symm_apply]
    exact xRem_mem_LamGT hd0 hsf hd4
  · have h1 := h.1
    rw [map_smul, map_add, kappa_adEven, AlgEquiv.apply_symm_apply] at h1
    exact xRem_even_not_mem_Lam hd0 h1

end Remark

/-! ### Theorem 1.4(2), last part: `κ(Γ) = Γ(N) ⊂ SL₂(𝒪_d)` -/

section Principal

open RealLocus.Grading

variable {a : ℚ}

theorem kMat_mem_Lam (B : Matrix (Fin 2) (Fin 2) (Kd d)) :
    kMat d B ∈ Lam d ↔ ∀ i j, B i j ∈ Od d := by
  constructor
  · intro h
    have h1 := h (1, 0) ⟨one_mem _, zero_mem _⟩
    have h2 := h (0, 1) ⟨zero_mem _, one_mem _⟩
    simp only [kMat_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    intro i j
    fin_cases i <;> fin_cases j
    · exact h1.1
    · exact h2.1
    · exact h1.2
    · exact h2.2
  · intro h v hv
    exact ⟨add_mem (mul_mem (h 0 0) hv.1) (mul_mem (h 0 1) hv.2),
      add_mem (mul_mem (h 1 0) hv.1) (mul_mem (h 1 1) hv.2)⟩

theorem kMat_smul_sub_one (c : ℚ) (A : Matrix (Fin 2) (Fin 2) (Kd d)) (s : Sd d) :
    kMat d (c • (A - 1)) s = c • (kMat d A s - s) := by
  ext <;> simp <;> ring

variable (d) in
/-- **The principal congruence subgroup `Γ(N) = {g ∈ SL₂(𝒪_d) : g ≡ 1 mod N}`**, acting on
`L = 𝒪_d²`. -/
def GammaPrinc (N : ℕ) : Set (Module.End ℚ (Sd d))ˣ :=
  {X | ∃ A : Matrix.SpecialLinearGroup (Fin 2) (Kd d), (X : Module.End ℚ (Sd d)) = kMat d A ∧
    (∀ i j, (A : Matrix (Fin 2) (Fin 2) (Kd d)) i j ∈ Od d) ∧
    ∀ i j, ((N : ℚ)⁻¹ • ((A : Matrix (Fin 2) (Fin 2) (Kd d)) - 1)) i j ∈ Od d}

theorem GammaN_iff_of_kMat (hd0 : d ≠ 0) {N : ℕ} (X : (Module.End ℚ (Sd d))ˣ)
    (A : Matrix.SpecialLinearGroup (Fin 2) (Kd d)) (hA : (X : Module.End ℚ (Sd d)) = kMat d A) :
    X ∈ GammaN d hd0 N ↔ (∀ i j, (A : Matrix (Fin 2) (Fin 2) (Kd d)) i j ∈ Od d) ∧
      ∀ i j, ((N : ℚ)⁻¹ • ((A : Matrix (Fin 2) (Fin 2) (Kd d)) - 1)) i j ∈ Od d := by
  have hXi : ((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) = kMat d ↑A⁻¹ := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hA, ← kMat_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, kMat_one]
  have hconj : (JU hd0)⁻¹ * X * JU hd0 = X := by
    apply Units.ext
    rw [coe_JU_conj, hA, mul_assoc, kMat_J, ← mul_assoc, Jinv_mul_J hd0, one_mul]
  have hb : ∀ s t, b0 d ((X : Module.End ℚ (Sd d)) s) ((X : Module.End ℚ (Sd d)) t) =
      b0 d s t := by
    intro s t
    rw [hA, b0_kMat hd0, Matrix.SpecialLinearGroup.det_coe, one_mul, b0_apply hd0]
  have hNs : ∀ s, (N : ℚ)⁻¹ • ((X : Module.End ℚ (Sd d)) s - s) =
      kMat d ((N : ℚ)⁻¹ • ((A : Matrix (Fin 2) (Fin 2) (Kd d)) - 1)) s := by
    intro s; rw [kMat_smul_sub_one, hA]
  have hinvent : (∀ i j, (A : Matrix (Fin 2) (Fin 2) (Kd d)) i j ∈ Od d) →
      ∀ i j, ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (Kd d)) :
        Matrix (Fin 2) (Fin 2) (Kd d)) i j ∈ Od d := by
    intro h i j
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [h]
  constructor
  · rintro ⟨h1, -⟩
    refine ⟨(kMat_mem_Lam _).1 (hA ▸ h1.2.1), (kMat_mem_Lam _).1 fun s hs => ?_⟩
    rw [← hNs]; exact h1.2.2.2 s hs
  · rintro ⟨hent, hNent⟩
    have hSp : X ∈ GammaSp d N := ⟨hb, hA ▸ (kMat_mem_Lam _).2 hent,
      hXi ▸ (kMat_mem_Lam _).2 (hinvent hent), fun s hs => by
        rw [hNs]; exact (kMat_mem_Lam _).2 hNent s hs⟩
    refine ⟨hSp, ?_⟩
    rw [hconj]; exact hSp

/-- **Theorem 1.4(2), last part**: `κ(Γ) = Γ(N)` for `Γ = Spin_M(ℚ) ∩ K`, where `Γ_K` is as in
`GammaK`. -/
theorem kappaG_Gamma (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d)
    {N : ℕ} (hN : N ≠ 0) (X : (Module.End ℚ (Sd d))ˣ) :
    X ∈ GammaPrinc d N ↔
      ∃ g ∈ SpinM (hd := hd) ha0 ∩ GammaK (hd := hd) ha ha0 N,
        ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) = X := by
  have hd0 := hd.ne
  constructor
  · rintro ⟨A, hA, hent, hNent⟩
    obtain ⟨g₁, hg₁, hκ₁⟩ := (kappaG_SpinM (hd := hd) ha ha0 X).1 ⟨A, hA⟩
    obtain ⟨g₂, hg₂, hκ₂⟩ := (kappaG_GammaK (hd := hd) ha ha0 hsf hN X).1
      ((GammaN_iff_of_kMat hd0 X A hA).2 ⟨hent, hNent⟩)
    have : g₁ = g₂ := (kappaG ha ha0).injective (Subtype.ext (hκ₁.trans hκ₂.symm))
    subst this
    exact ⟨g₁, ⟨hg₁, hg₂⟩, hκ₁⟩
  · rintro ⟨g, ⟨hg₁, hg₂⟩, hκ⟩
    obtain ⟨A, hA⟩ := (kappaG_SpinM (hd := hd) ha ha0 X).2 ⟨g, hg₁, hκ⟩
    have hN' := (kappaG_GammaK (hd := hd) ha ha0 hsf hN X).2 ⟨g, hg₂, hκ⟩
    exact ⟨A, hA, (GammaN_iff_of_kMat hd0 X A hA).1 hN'⟩

end Principal

end RealLocus.GT

end

#print axioms RealLocus.GT.omegaU_mem_GSpin
#print axioms RealLocus.GT.omega_conj
#print axioms RealLocus.GT.kappaG
#print axioms RealLocus.GT.kappaG_nu
#print axioms RealLocus.GT.kappaG_conjE
#print axioms RealLocus.GT.kappaG_omega
#print axioms RealLocus.GT.b0_kappa
#print axioms RealLocus.GT.kappaG_GammaK
#print axioms RealLocus.GT.kappaG_SpinM
#print axioms RealLocus.GT.kappaG_Gamma
#print axioms RealLocus.GT.OGT_eStable
#print axioms RealLocus.GT.OGT_not_graded
