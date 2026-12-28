import GTComparison
import Holomorphy
import Rohlfs
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Manifold

/-!
# Goresky–Tai: the period map `Φ : 𝒟 → 𝔥₂^±` (gt-short.tex, Theorem 1.4(1) domain part, 1.4(3))

`n = 2`, `C = ℚ(√d)`, `d < 0`, `a = N(γ) > 0` (`GTComparison.lean`).

## `*`-stability of `𝒪_GT`

`L = 𝒪_d²` is self-dual for `b₀` (`InL_of_b0_int`), so the `b₀`-adjoint preserves
`End_ℤ L` (`mem_Lam_of_adjoint`), and `*` corresponds to the `b₀`-adjoint under `κ`
(`GTComparison.b0_kappa`): `OGT_star`.

## The period map, built explicitly

Choose the rational symplectic basis `E₁ = (0, √d/c)`, `E₂ = (0, 1/c)`, `F₁ = (1, 0)`,
`F₂ = (√d, 0)` of `S₀ = ℚ(√d)²` (`c = gtFactor d`). In these coordinates (`coord`) `b₀` is the
standard form `uᵀ J v` of Mathlib/Tau Ceti (`b0_eq_coord`), and `J = √d` is the block matrix
`diag(A, D)`, `A = [[0,1],[d,0]]`, `D = [[0,d],[1,0]]` (`coord_J`).

For `τ = ((r, w), t)` in the tube chart of `𝒟` (`DomainComplex.lean`) put
`X = γ_r r + d γ_i w`, `Y = γ_i r + γ_r w` and

  `Φ(τ) = c²/(2a) · [[(a t + X)/d, Y], [Y, X - a t]]`   (`phiMat`).

This is the matrix `Z` of the Lagrangian `h(ker P'(ℓ_τ)) = span [Z; 1]` cut out by the
isotropic vector `ℓ_τ = (1, -q_W(τ), τ)` through the explicit spinor module `P'` of
`GTComparison.lean` (computed symbolically; the identity is not formalised here, see the gaps).
`Φ` is `ℂ`-linear in the global tube chart, so holomorphic, and:

* `det Im Φ(τ) = -c⁴ q_W(Im τ) / (4 a d)` (`det_phiMatR`), and `Im Φ(τ)` is positive definite iff
  `τ` lies in the tube component of `𝒟⁺` (`posDef_phiMatR_iff`);
* `periodMap : 𝒟 → M₂(ℂ)` is injective with image `𝔥₂^± = 𝔥₂ ⊔ 𝔥₂⁻`
  (`periodEquiv : 𝒟 ≃ 𝔥₂^±`), and `Φ(𝒟⁺) = 𝔥₂` (`periodEquivPlus : 𝒟⁺ ≃ 𝔥₂`);
* `Φ(x̄) = conj Φ(x)` (`periodMap_conj`) and `Φ(σ_𝒟 x) = J · conj Φ(x) = τ_GT(Φ x)`
  (`periodMap_sigmaD`), with `J` acting by Tau Ceti's `siegelAction`.

## Theorem 1.4(3), group part

* `GammaSpSub`, `GammaNSub`, `GammaKSub`: `Γ_Sp(N)`, `Γ_N`, `Γ_K` are subgroups
  (`Γ_K = κ⁻¹ Γ_N` by `kappaG_GammaK`);
* `kappaGamma : Γ_K ≃* Γ_N` intertwining `Ad(e)` and `τ_GT = Ad(J)` (`kappaGamma_conjE`);
* `Rohlfs.RohlfsData.H1Equiv`: an isomorphism of groups with involution induces a bijection on
  `H¹` and on twisted centralisers, and an equivariant bijection intertwining the involutions
  carries the twisted fixed sets onto each other (`image_twistedFixed`), so the decompositions of
  `Rohlfs.lean` correspond class by class.

## `Φ` is the period map of `κ`'s spinor module

`coordMat_hP'`: in the coordinates `coord`, `h P'(u) h⁻¹ = PmatForm(u)` for every rational `u`
(`P'` the half-spinor map defining `κ₀`, `h` the transport with `κ = Ad(h) ∘ κ₀`).
`PmatC_isoLift_mul_phiMat`: the complexification kills `[Φ(τ); 1]` at `ℓ_τ = (1, -q_W(τ), τ)`,
i.e. `span [Φ(τ); 1] ⊆ h(ker P'_ℂ(ℓ_τ))` (equality by dimension, not formalised).

## `κ`-equivariance, descent, holomorphy

* `periodMap_ratIso_smul`: **`Φ(g x) = κ(g) · Φ(x)`** for `g ∈ G(ℚ)` acting on `𝒟` through
  `ShimuraComplex.ratIso` and on `M₂(ℂ)` through Tau Ceti's `siegelAction` of the real matrix of
  `κ(g)` in the coordinates `coord`. Steps: (a) `P'(g u g⁻¹) κ₀(g) = Y P'(u)` (`P'_vectorAdjoint`,
  via `κ₀(ι e ι u) = P(e) P'(u)`); (b) its complexification (`PmatC_complexify`, using
  `ratIso_rat`: `ratIso g` is the real base change of `Ad g`); (c) the lower-left block of
  `PmatC(v)` has determinant `4 d a y(v)² / c⁴` (`isUnit_det_PmatC₂₁`), which pins down `Z`
  (`eq_phiMat_of_bottom`); (d) `C Z + D` is invertible by a kernel argument from invertibility of
  `κ(g)` (`phiMat_tubeAction`), so no symplecticity is needed for this step.
* `coordMat_symplectic_real`: `κ(g)` is a similitude of `Matrix.J`; `gammaNToGSpPos`:
  `Γ_N → GSp⁺₄(ℝ)`, so `Γ_N` acts on `𝔥₂` by Tau Ceti's action (`gammaNMulAction`).
* `periodHomeomorphPlus : 𝒟⁺ ≃ₜ 𝔥₂`, `Γ_K` acts on `𝒟⁺` (`gammaKMulAction`), and
  `periodHomeomorphPlus_smul`: `Φ(g x) = κ(g) Φ(x)` for `g ∈ Γ_K`.
* **Descent** `descentHomeomorph : Γ_K \ 𝒟⁺ ≃ₜ Γ_N \ 𝔥₂` intertwining `σ̄` and `τ̄_GT`
  (`descentHomeomorph_tauBar`); with `rohlfsKPlus`, `rohlfsNPlus` the Rohlfs data on `𝒟⁺` and
  `𝔥₂`, `kappaH1Plus` matches `H¹` and `descentHomeomorph_image_classPiece` matches the Rohlfs
  pieces class by class; `image_periodHomeomorphPlus_twistedFixed` matches the twisted fixed sets.
  (The generic part is `Rohlfs.RohlfsData.quotHomeomorph`, `image_piece`, `image_classPiece`.)
* **Holomorphy** `contMDiff_periodHomeomorphPlus`: `Φ : 𝒟⁺ → 𝔥₂` is `ContMDiff ω` for the
  tube-domain manifold structure (`DomainComplex.lean`) and Tau Ceti's `SiegelUpperHalfSpace`
  manifold structure (`Φ` is the `ℂ`-linear `phiEntries` in the global charts).
* **Biholomorphism** `periodBiholomorphPlus : 𝒟⁺ ≅ 𝔥₂` (a `Diffeomorph` of class `ω` over `ℂ`):
  `Φ⁻¹` is holomorphic too (`contMDiff_periodPlusInv`; in the charts it is the `ℂ`-linear
  `periodInvCoord`). `Φ` is holomorphic, not antiholomorphic, for these structures.

## Not done

* `κ` over `ℝ` (equivariance for all of `G(ℝ)`, not only `G(ℚ)`): no real form of `κ` is defined.
* Holomorphy of the descended map between `Γ_K \ 𝒟⁺` and `Γ_N \ 𝔥₂` as complex manifolds:
  these orbit spaces are complex manifolds (Mathlib's quotient charts) only once `Γ_K` and `Γ_N`
  are known to act freely and properly discontinuously, which is not proved for these groups
  here. The descended map is induced by the biholomorphism `periodBiholomorphPlus`
  (`descentHomeomorph_qmk`). DONE in `GTQuotient.lean` (freeness and proper discontinuity of
  `Γ_N`, `N ≥ 3`, and of `Γ_K`; `descentBiholomorph`, `thm_gt_quotient`).
* The identity `span [Φ(τ); 1] = h(ker P'_ℂ(ℓ_τ))` (equality, not just inclusion) is not needed
  above and not formalised.
-/

noncomputable section

namespace RealLocus.GT

open QuadraticAlgebra CliffordAlgebra RealLocus.Concrete Matrix

/-! ### `*`-stability of `𝒪_GT` -/

section Star

variable {d : ℤ}

/-- Self-duality of `𝒪_d` under `(x, y) ↦ c_d Im(xy)`: the two tests `y = 1, θ` suffice. -/
theorem mem_Od_of_gtFactor_im (hd0 : d ≠ 0) {z : Kd d}
    (h1 : ∃ n : ℤ, gtFactor d * z.im = n) (h2 : ∃ n : ℤ, gtFactor d * (theta d * z).im = n) :
    z ∈ Od d := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨k, hk⟩ := h2
  unfold gtFactor theta at *
  split_ifs at hm hk with h
  · simp at hk
    obtain ⟨j, hj⟩ : ∃ j, d = 4 * j + 1 := ⟨d / 4, by omega⟩
    have hre : z.re = k - m / 2 := by linarith
    have him : z.im = m / 2 := by linarith
    refine mem_Od_of_trace_norm ⟨2 * k - m, ?_⟩ ⟨k ^ 2 - k * m - j * m ^ 2, ?_⟩
    · rw [hre]; push_cast; ring
    · rw [hre, him, hj]; push_cast; ring
  · simp at hk hm
    refine mem_Od_of_trace_norm ⟨2 * k, ?_⟩ ⟨k ^ 2 - d * m ^ 2, ?_⟩
    · rw [hk]; push_cast; ring
    · rw [hk, hm]; push_cast; ring

/-- **`L = 𝒪_d²` is self-dual for `b₀`**. -/
theorem InL_of_b0_int (hd0 : d ≠ 0) {y : Sd d} (hy : ∀ s, InL d s → ∃ n : ℤ, b0 d s y = n) :
    InL d y := by
  have hθ := theta_mem (d := d)
  obtain ⟨n1, h1⟩ := hy (1, 0) ⟨one_mem _, zero_mem _⟩
  obtain ⟨n2, h2⟩ := hy (theta d, 0) ⟨hθ, zero_mem _⟩
  obtain ⟨n3, h3⟩ := hy (0, 1) ⟨zero_mem _, one_mem _⟩
  obtain ⟨n4, h4⟩ := hy (0, theta d) ⟨zero_mem _, hθ⟩
  rw [b0_apply hd0] at h1 h2 h3 h4
  simp only [one_mul, zero_mul, sub_zero, zero_sub] at h1 h2 h3 h4
  refine ⟨mem_Od_of_gtFactor_im hd0 ⟨-n3, ?_⟩ ⟨-n4, ?_⟩, mem_Od_of_gtFactor_im hd0 ⟨n1, h1⟩
    ⟨n2, h2⟩⟩
  · simp at h3 ⊢; push_cast; linarith
  · simp at h4 ⊢; push_cast; linarith

/-- The `b₀`-adjoint of an element of `Λ = End_ℤ L` lies in `Λ`. -/
theorem mem_Lam_of_adjoint (hd0 : d ≠ 0) (hsf : Squarefree d) {X Y : Module.End ℚ (Sd d)}
    (hX : X ∈ Lam d) (hXY : ∀ s t, b0 d (X s) t = b0 d s (Y t)) : Y ∈ Lam d := fun t ht =>
  InL_of_b0_int hd0 fun s hs => by
    rw [← hXY]; exact b0_int hd0 hsf (hX s hs) ht

theorem b0_Jinv (s t : Sd d) : b0 d (Jinv d s) t = b0 d s (Jinv d t) := by
  simp only [Jinv, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, b0_J]

variable {hd : d < 0} {γ : Kd d} {a : ℚ}

/-- **`𝒪_GT` is `*`-stable** (Theorem 1.4(2)): `𝒪_GT^* = 𝒪_GT`. -/
theorem OGT_star (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d)
    {x : even (formMtilde (D0 d hd) a)} (hx : x ∈ OGT ha ha0) :
    reverseEven _ x ∈ OGT ha ha0 := by
  have hd0 := hd.ne
  set X := kappa (hd := hd) hd0 ha ha0 x
  set Y := kappa (hd := hd) hd0 ha ha0 (reverseEven _ x)
  have hXY : ∀ s t, b0 d (X s) t = b0 d s (Y t) := b0_kappa hd0 ha ha0 x
  refine ⟨mem_Lam_of_adjoint hd0 hsf hx.1 hXY, ?_⟩
  -- the adjoint of `J⁻¹ X J` is `J Y J⁻¹ = J⁻¹ Y J`
  have hc : J d * Y * Jinv d = Jinv d * Y * J d := by
    conv_lhs => rw [J_eq_smul_Jinv hd0]
    conv_rhs => rw [J_eq_smul_Jinv hd0]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  have h2 : ∀ s t, b0 d ((Jinv d * X * J d) s) t = b0 d s ((Jinv d * Y * J d) t) := by
    intro s t
    rw [← hc]
    simp only [mul_apply_eq_comp]
    rw [b0_Jinv, hXY, b0_J]
  exact mem_Lam_of_adjoint hd0 hsf hx.2 h2

end Star

/-! ### The explicit period matrix, over any field -/

section Form

variable {K : Type*} [Field K]

/-- `Φ(r, w, t) = k · [[(a t + X)/d, Y], [Y, X - a t]]`, `X = γ_r r + d γ_i w`,
`Y = γ_i r + γ_r w`. -/
def phiForm (k a d gr gi r w t : K) : Matrix (Fin 2) (Fin 2) K :=
  !![k * ((a * t + (gr * r + d * gi * w)) / d), k * (gi * r + gr * w);
    k * (gi * r + gr * w), k * ((gr * r + d * gi * w) - a * t)]

/-- The inverse of `phiForm` on symmetric matrices. -/
def phiInvForm (k a d gr gi : K) (Ω : Matrix (Fin 2) (Fin 2) K) : K × K × K :=
  ((gr * ((Ω 1 1 + d * Ω 0 0) / (2 * k)) - d * gi * (Ω 0 1 / k)) / a,
    (gr * (Ω 0 1 / k) - gi * ((Ω 1 1 + d * Ω 0 0) / (2 * k))) / a,
    (d * Ω 0 0 - Ω 1 1) / (2 * k * a))

variable {k a d gr gi : K}

theorem phiForm_transpose (r w t : K) : (phiForm k a d gr gi r w t)ᵀ = phiForm k a d gr gi r w t := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem det_phiForm (hd : d ≠ 0) (ha : a = gr ^ 2 - d * gi ^ 2) (r w t : K) :
    (phiForm k a d gr gi r w t).det = k ^ 2 * (a * (r ^ 2 - d * w ^ 2) - a ^ 2 * t ^ 2) / d := by
  rw [phiForm, Matrix.det_fin_two_of]
  subst ha
  field_simp
  ring

theorem phiForm_phiInvForm [NeZero (2 : K)] (hk : k ≠ 0) (hd : d ≠ 0) (ha0 : a ≠ 0)
    (ha : a = gr ^ 2 - d * gi ^ 2) {Ω : Matrix (Fin 2) (Fin 2) K} (hΩ : Ω 1 0 = Ω 0 1) :
    phiForm k a d gr gi (phiInvForm k a d gr gi Ω).1 (phiInvForm k a d gr gi Ω).2.1
      (phiInvForm k a d gr gi Ω).2.2 = Ω := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phiForm, phiInvForm, hΩ] <;> field_simp <;> subst ha <;> ring

theorem phiInvForm_phiForm [NeZero (2 : K)] (hk : k ≠ 0) (hd : d ≠ 0) (ha0 : a ≠ 0)
    (ha : a = gr ^ 2 - d * gi ^ 2) (r w t : K) :
    phiInvForm k a d gr gi (phiForm k a d gr gi r w t) = (r, w, t) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  simp only [phiInvForm, phiForm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp <;> subst ha <;> ring

theorem phiForm_neg_k (r w t : K) : phiForm (-k) a d gr gi r w t = -phiForm k a d gr gi r w t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiForm]

/-- `J · Φ(r, w, t) = Φ(r, w, -t)` for `J = diag(A, D)`, `A = [[0,1],[d,0]]`, `D = [[0,d],[1,0]]`. -/
theorem phiForm_J (hd : d ≠ 0) (r w t : K) :
    !![0, 1; d, 0] * phiForm k a d gr gi r w t * (!![0, d; 1, 0])⁻¹ =
      phiForm k a d gr gi r w (-t) := by
  have hdet : IsUnit (!![(0 : K), d; 1, 0]).det := by
    rw [Matrix.det_fin_two_of]; simpa using hd
  have key : !![0, 1; d, 0] * phiForm k a d gr gi r w t =
      phiForm k a d gr gi r w (-t) * !![0, d; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phiForm, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  rw [key, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

end Form

/-! ### Two-by-two positive definite matrices -/

theorem posDef_fin_two {p q s : ℝ} : (!![p, q; q, s]).PosDef ↔ 0 < p ∧ 0 < p * s - q ^ 2 := by
  constructor
  · intro h
    have h1 := h.diag_pos (i := 0)
    have h2 := h.det_pos
    rw [Matrix.det_fin_two_of] at h2
    exact ⟨by simpa using h1, by nlinarith⟩
  · rintro ⟨hp, hdet⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one]
      have key : p * (x 0 * (p * x 0 + q * x 1) + x 1 * (q * x 0 + s * x 1)) =
          (p * x 0 + q * x 1) ^ 2 + (p * s - q ^ 2) * x 1 ^ 2 := by ring
      by_cases h1 : x 1 = 0
      · have h0 : x 0 ≠ 0 := by
          intro h0; apply hx; ext i; fin_cases i <;> simp [h0, h1]
        rw [h1]
        have := pow_pos (abs_pos.mpr h0) 2
        rw [sq_abs] at this
        nlinarith
      · have h1' : 0 < x 1 ^ 2 := by positivity
        have : 0 < p * (x 0 * (p * x 0 + q * x 1) + x 1 * (q * x 0 + s * x 1)) := by
          rw [key]; nlinarith [sq_nonneg (p * x 0 + q * x 1), mul_pos hdet h1']
        exact pos_of_mul_pos_right this hp.le

/-! ### Positivity of the imaginary part -/

section RealForm

variable {k a d gr gi : ℝ}

theorem posDef_phiForm_iff (hk : 0 < k) (hd : d < 0) (ha0 : 0 < a)
    (ha : a = gr ^ 2 - d * gi ^ 2) (r w t : ℝ) :
    (phiForm k a d gr gi r w t).PosDef ↔ 0 < a * t ^ 2 - (r ^ 2 - d * w ^ 2) ∧ t < 0 := by
  have hX : (gr * r + d * gi * w) ^ 2 - d * (gi * r + gr * w) ^ 2 = a * (r ^ 2 - d * w ^ 2) := by
    rw [ha]; ring
  have hdet := det_phiForm (k := k) hd.ne ha r w t
  rw [phiForm, Matrix.det_fin_two_of] at hdet
  have hdet2 : k * ((a * t + (gr * r + d * gi * w)) / d) * (k * (gr * r + d * gi * w - a * t)) -
      (k * (gi * r + gr * w)) ^ 2 = k ^ 2 * (a * (r ^ 2 - d * w ^ 2) - a ^ 2 * t ^ 2) / d := by
    rw [← hdet]; ring
  rw [phiForm, posDef_fin_two, hdet2]
  set X := gr * r + d * gi * w
  set Y := gi * r + gr * w
  have hY := sq_nonneg Y
  have hrw : 0 ≤ r ^ 2 - d * w ^ 2 := by nlinarith [sq_nonneg r, sq_nonneg w]
  have hdet' : k ^ 2 * (a * (r ^ 2 - d * w ^ 2) - a ^ 2 * t ^ 2) / d =
      (k ^ 2 * a / -d) * (a * t ^ 2 - (r ^ 2 - d * w ^ 2)) := by
    field_simp; ring
  have hnd : 0 < -d := by linarith
  have hc : 0 < k ^ 2 * a / -d := div_pos (by positivity) hnd
  have hp : k * ((a * t + X) / d) = (k / -d) * (-(a * t + X)) := by field_simp
  have hc' : 0 < k / -d := div_pos hk hnd
  rw [hdet', hp]
  constructor
  · rintro ⟨h1, h2⟩
    have hq := (pos_iff_pos_of_mul_pos h2).mp hc
    have h1' : a * t + X < 0 := by nlinarith [(pos_iff_pos_of_mul_pos h1).mp hc']
    refine ⟨hq, ?_⟩
    by_contra ht
    push Not at ht
    -- `X < -a t ≤ 0`, so `X² > (a t)² ≥ a (r² - d w²) ≥ X²`
    have hat : 0 ≤ a * t := mul_nonneg ha0.le ht
    nlinarith
  · rintro ⟨hq, ht⟩
    refine ⟨mul_pos hc' ?_, mul_pos hc hq⟩
    have hX2 : X ^ 2 < (a * t) ^ 2 := by nlinarith
    have hat : a * t < 0 := mul_neg_of_pos_of_neg ha0 ht
    nlinarith

theorem negDef_phiForm_iff (hk : 0 < k) (hd : d < 0) (ha0 : 0 < a)
    (ha : a = gr ^ 2 - d * gi ^ 2) (r w t : ℝ) :
    (-phiForm k a d gr gi r w t).PosDef ↔ 0 < a * t ^ 2 - (r ^ 2 - d * w ^ 2) ∧ 0 < t := by
  have hX : (gr * r + d * gi * w) ^ 2 - d * (gi * r + gr * w) ^ 2 = a * (r ^ 2 - d * w ^ 2) := by
    rw [ha]; ring
  have hdet := det_phiForm (k := -k) hd.ne ha r w t
  rw [phiForm, Matrix.det_fin_two_of] at hdet
  have hdet2 : -k * ((a * t + (gr * r + d * gi * w)) / d) * (-k * (gr * r + d * gi * w - a * t)) -
      (-k * (gi * r + gr * w)) ^ 2 = (-k) ^ 2 * (a * (r ^ 2 - d * w ^ 2) - a ^ 2 * t ^ 2) / d := by
    rw [← hdet]; ring
  rw [← phiForm_neg_k, phiForm, posDef_fin_two, hdet2]
  set X := gr * r + d * gi * w
  set Y := gi * r + gr * w
  have hY := sq_nonneg Y
  have hrw : 0 ≤ r ^ 2 - d * w ^ 2 := by nlinarith [sq_nonneg r, sq_nonneg w]
  have hdet' : (-k) ^ 2 * (a * (r ^ 2 - d * w ^ 2) - a ^ 2 * t ^ 2) / d =
      (k ^ 2 * a / -d) * (a * t ^ 2 - (r ^ 2 - d * w ^ 2)) := by
    field_simp; ring
  have hnd : 0 < -d := by linarith
  have hc : 0 < k ^ 2 * a / -d := div_pos (by positivity) hnd
  have hp : -k * ((a * t + X) / d) = (k / -d) * (a * t + X) := by field_simp
  have hc' : 0 < k / -d := div_pos hk hnd
  rw [hdet', hp]
  constructor
  · rintro ⟨h1, h2⟩
    have hq := (pos_iff_pos_of_mul_pos h2).mp hc
    have h1' : 0 < a * t + X := (pos_iff_pos_of_mul_pos h1).mp hc'
    refine ⟨hq, ?_⟩
    by_contra ht
    push Not at ht
    have hat : a * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0.le ht
    nlinarith
  · rintro ⟨hq, ht⟩
    refine ⟨mul_pos hc' ?_, mul_pos hc hq⟩
    have hX2 : X ^ 2 < (a * t) ^ 2 := by nlinarith
    have hat : 0 < a * t := mul_pos ha0 ht
    nlinarith

end RealForm

/-! ### Complex coefficients: imaginary part and conjugation -/

theorem phiForm_map_im (k a d gr gi : ℝ) (r w t : ℂ) :
    (phiForm (k : ℂ) a d gr gi r w t).map Complex.im = phiForm k a d gr gi r.im w.im t.im := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phiForm, Complex.mul_im, Complex.mul_re, Complex.div_ofReal_im, Complex.div_ofReal_re] <;>
    ring

theorem phiForm_map_star (k a d gr gi : ℝ) (r w t : ℂ) :
    (phiForm (k : ℂ) a d gr gi r w t).map star =
      phiForm (k : ℂ) a d gr gi (star r) (star w) (star t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phiForm, map_div₀]

/-! ### The period map `Φ : 𝒟 → 𝔥₂^±` -/

section Period

variable {d : ℤ} (hd : d < 0) (γ : Kd d) (a : ℚ)

/-- `k = c_d² / (2a)`. -/
def kGT (d : ℤ) (a : ℚ) : ℝ := ((gtFactor d : ℚ) : ℝ) ^ 2 / (2 * (a : ℝ))

/-- **The period matrix** `Φ(τ)` of a tube point `τ = ((r, w), t)`. -/
def phiMat (τ : TubeSpace (D0 d hd)) : Matrix (Fin 2) (Fin 2) ℂ :=
  phiForm ((kGT d a : ℝ) : ℂ) ((a : ℝ) : ℂ) ((d : ℝ) : ℂ) ((γ.re : ℝ) : ℂ) ((γ.im : ℝ) : ℂ)
    τ.1.1 (τ.1.2 0) τ.2

/-- Its real counterpart, evaluated on `Im τ`. -/
def phiMatR (η : LorentzCoords (D0 d hd)) : Matrix (Fin 2) (Fin 2) ℝ :=
  phiForm (kGT d a) (a : ℝ) (d : ℝ) (γ.re : ℝ) (γ.im : ℝ) η.1.1 (η.1.2 0) η.2

/-- `Φ` is `ℂ`-linear in the tube chart (hence holomorphic: the chart is global). -/
def phiLin : TubeSpace (D0 d hd) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := phiMat hd γ a
  map_add' τ τ' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [phiMat, phiForm] <;> ring
  map_smul' c τ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [phiMat, phiForm] <;> ring

theorem phiLin_apply (τ : TubeSpace (D0 d hd)) : phiLin hd γ a τ = phiMat hd γ a τ := rfl

theorem phiMat_transpose (τ : TubeSpace (D0 d hd)) : (phiMat hd γ a τ)ᵀ = phiMat hd γ a τ :=
  phiForm_transpose _ _ _

theorem phiMat_map_im (τ : TubeSpace (D0 d hd)) :
    (phiMat hd γ a τ).map Complex.im = phiMatR hd γ a (imT _ τ) := by
  rw [phiMat, phiForm_map_im]; rfl

theorem phiMat_star (τ : TubeSpace (D0 d hd)) :
    phiMat hd γ a (star τ) = (phiMat hd γ a τ).map star := by
  rw [phiMat, phiMat, phiForm_map_star]; rfl

theorem lorentzForm_D0 (η : LorentzCoords (D0 d hd)) :
    lorentzForm (D0 d hd) a η = (a : ℝ) * η.2 ^ 2 - (η.1.1 ^ 2 - (d : ℝ) * η.1.2 0 ^ 2) := by
  rw [lorentzForm_apply, realVectorNorm_apply, realSmallForm_apply]
  simp
  ring

variable {γ a}

theorem kGT_pos (ha0 : 0 < a) : 0 < kGT d a := by
  have := gtFactor_ne_zero (d := d)
  unfold kGT
  have : ((gtFactor d : ℚ) : ℝ) ≠ 0 := by exact_mod_cast this
  have ha : (0 : ℝ) < a := by exact_mod_cast ha0
  positivity

theorem haR (ha : a = γ.re ^ 2 - d * γ.im ^ 2) :
    (a : ℝ) = (γ.re : ℝ) ^ 2 - (d : ℝ) * (γ.im : ℝ) ^ 2 := by
  rw [ha]; push_cast; ring

theorem hdR {d : ℤ} (h : d < 0) : (d : ℝ) < 0 := by exact_mod_cast h

/-- `Im Φ(τ)` is positive definite iff `τ` is in the tube component of `𝒟⁺`. -/
theorem posDef_phiMatR_iff (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (η : LorentzCoords (D0 d hd)) :
    (phiMatR hd γ a η).PosDef ↔ 0 < lorentzForm (D0 d hd) a η ∧ η.2 < 0 := by
  rw [phiMatR, posDef_phiForm_iff (kGT_pos ha0) (hdR hd) (by exact_mod_cast ha0) (haR ha),
    lorentzForm_D0]

theorem negDef_phiMatR_iff (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (η : LorentzCoords (D0 d hd)) :
    (-phiMatR hd γ a η).PosDef ↔ 0 < lorentzForm (D0 d hd) a η ∧ 0 < η.2 := by
  rw [phiMatR, negDef_phiForm_iff (kGT_pos ha0) (hdR hd) (by exact_mod_cast ha0) (haR ha),
    lorentzForm_D0]

/-- **`det Im Φ(τ) = -c⁴ q_W(Im τ) / (4 a d)`**, a positive multiple of `q_W(Im τ)`. -/
theorem det_phiMatR (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (η : LorentzCoords (D0 d hd)) :
    (phiMatR hd γ a η).det = (kGT d a ^ 2 * a / -(d : ℝ)) * lorentzForm (D0 d hd) a η := by
  rw [phiMatR, det_phiForm (hdR hd).ne (haR ha), lorentzForm_D0]
  have := (hdR hd).ne
  field_simp
  ring

/-- The lower Siegel space `𝔥₂⁻ = {Ω = Ωᵀ, Im Ω < 0}`. -/
def siegelLower : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {Ω | Ωᵀ = Ω ∧ (-(Ω.map Complex.im)).PosDef}

/-- `𝔥₂^± = 𝔥₂ ⊔ 𝔥₂⁻`. -/
def siegelPM : Set (Matrix (Fin 2) (Fin 2) ℂ) := TauCeti.SiegelUpperHalfSpace 2 ∪ siegelLower

variable (γ a) in
/-- **The period map** `Φ : 𝒟 → M₂(ℂ)`, `Φ = phiLin ∘ domainChart`. -/
def periodMap (x : RealDomain (D0 d hd) a) : Matrix (Fin 2) (Fin 2) ℂ :=
  phiMat hd γ a (domainChart _ a x)

/-- **`Φ(𝒟⁺) ⊆ 𝔥₂` and conversely**: `Φ x ∈ 𝔥₂ ↔ x ∈ 𝒟⁺`. -/
theorem periodMap_mem_siegel_iff (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (x : RealDomain (D0 d hd) a) :
    periodMap hd γ a x ∈ TauCeti.SiegelUpperHalfSpace 2 ↔ x ∈ domainPlus _ a := by
  rw [TauCeti.mem_siegelUpperHalfSpace_iff, periodMap, phiMat_map_im,
    posDef_phiMatR_iff hd ha ha0, mem_domainPlus_iff_chart]
  exact ⟨fun h => h.2.2, fun h => ⟨phiMat_transpose hd γ a _, domainChart_mem _ a x, h⟩⟩

theorem periodMap_mem_lower_iff (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (x : RealDomain (D0 d hd) a) :
    periodMap hd γ a x ∈ siegelLower ↔ x ∈ domainMinus _ a := by
  have hq : 0 < lorentzForm (D0 d hd) a (imT _ (domainChart _ a x)) := domainChart_mem _ a x
  rw [siegelLower, Set.mem_ofPred_eq, periodMap, phiMat_map_im, negDef_phiMatR_iff hd ha ha0,
    ← compl_domainPlus, Set.mem_compl_iff, mem_domainPlus_iff_chart]
  constructor
  · exact fun h => not_lt.mpr h.2.2.le
  · intro h
    refine ⟨phiMat_transpose hd γ a _, hq, ?_⟩
    rcases (not_lt.mp h).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      rw [lorentzForm_D0, ← h'] at hq
      nlinarith [sq_nonneg ((imT _ (domainChart _ a x)).1.1),
        sq_nonneg ((imT _ (domainChart _ a x)).1.2 0), (hdR hd)]

theorem periodMap_mem (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (x : RealDomain (D0 d hd) a) : periodMap hd γ a x ∈ siegelPM := by
  by_cases hx : x ∈ domainPlus _ a
  · exact Or.inl ((periodMap_mem_siegel_iff hd ha ha0 x).mpr hx)
  · refine Or.inr ((periodMap_mem_lower_iff hd ha ha0 x).mpr ?_)
    rw [← compl_domainPlus]; exact hx

theorem phiMat_injective (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a) :
    Function.Injective (phiMat hd γ a) := by
  intro τ τ' h
  have hk : ((kGT d a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (kGT_pos ha0).ne'
  have hdC : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hdR hd).ne
  have haC0 : ((a : ℝ) : ℂ) ≠ 0 := by
    have : (a : ℝ) ≠ 0 := by exact_mod_cast ha0.ne'
    exact_mod_cast this
  have haC : ((a : ℝ) : ℂ) = ((γ.re : ℝ) : ℂ) ^ 2 - ((d : ℝ) : ℂ) * ((γ.im : ℝ) : ℂ) ^ 2 := by
    rw [haR ha]; push_cast; ring
  have h1 := phiInvForm_phiForm hk hdC haC0 haC τ.1.1 (τ.1.2 0) τ.2
  have h2 := phiInvForm_phiForm hk hdC haC0 haC τ'.1.1 (τ'.1.2 0) τ'.2
  simp only [phiMat] at h
  rw [h, h2] at h1
  simp only [Prod.mk.injEq] at h1
  refine Prod.ext (Prod.ext h1.1.symm (funext fun i => ?_)) h1.2.2.symm
  fin_cases i; exact h1.2.1.symm

theorem periodMap_injective (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a) :
    Function.Injective (periodMap hd γ a) :=
  (phiMat_injective hd ha ha0).comp (isOpenEmbedding_domainChart _ a).injective

/-- **`Φ` is onto `𝔥₂^±`.** -/
theorem periodMap_surjective (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    {Ω : Matrix (Fin 2) (Fin 2) ℂ} (hΩ : Ω ∈ siegelPM) : ∃ x, periodMap hd γ a x = Ω := by
  have hk : ((kGT d a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (kGT_pos ha0).ne'
  have hdC : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hdR hd).ne
  have haC0 : ((a : ℝ) : ℂ) ≠ 0 := by
    have : (a : ℝ) ≠ 0 := by exact_mod_cast ha0.ne'
    exact_mod_cast this
  have haC : ((a : ℝ) : ℂ) = ((γ.re : ℝ) : ℂ) ^ 2 - ((d : ℝ) : ℂ) * ((γ.im : ℝ) : ℂ) ^ 2 := by
    rw [haR ha]; push_cast; ring
  have hsym : Ωᵀ = Ω := by rcases hΩ with h | h; exacts [h.1, h.1]
  have hΩ10 : Ω 1 0 = Ω 0 1 := by
    have := congrFun (congrFun hsym 0) 1; simpa using this
  set v := phiInvForm ((kGT d a : ℝ) : ℂ) ((a : ℝ) : ℂ) ((d : ℝ) : ℂ) ((γ.re : ℝ) : ℂ)
    ((γ.im : ℝ) : ℂ) Ω
  let τ : TubeSpace (D0 d hd) := ((v.1, fun _ => v.2.1), v.2.2)
  have hτ : phiMat hd γ a τ = Ω := phiForm_phiInvForm hk hdC haC0 haC hΩ10
  have hdet : 0 < (Ω.map Complex.im).det := by
    rcases hΩ with h | h
    · exact h.2.det_pos
    · have := h.2.det_pos
      rwa [Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul] at this
  have hmem : τ ∈ tubeSet (D0 d hd) a := by
    show 0 < lorentzForm (D0 d hd) a (imT _ τ)
    rw [← hτ, phiMat_map_im, det_phiMatR hd ha ha0] at hdet
    have hc : 0 < kGT d a ^ 2 * a / -(d : ℝ) := by
      have h1 := kGT_pos (d := d) ha0
      have h2 : 0 < -(d : ℝ) := by linarith [hdR hd]
      have h3 : (0 : ℝ) < a := by exact_mod_cast ha0
      exact div_pos (by positivity) h2
    exact (pos_iff_pos_of_mul_pos hdet).mp hc
  refine ⟨tubeToDomain _ a ⟨τ, hmem⟩, ?_⟩
  rw [periodMap, domainChart_tubeToDomain]
  exact hτ

/-- **`Φ : 𝒟 ≃ 𝔥₂^±`.** -/
def periodEquiv (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a) :
    RealDomain (D0 d hd) a ≃ siegelPM :=
  Equiv.ofBijective (fun x => ⟨periodMap hd γ a x, periodMap_mem hd ha ha0 x⟩)
    ⟨fun x y h => periodMap_injective hd ha ha0 (congrArg Subtype.val h),
      fun Ω => by
        obtain ⟨x, hx⟩ := periodMap_surjective hd ha ha0 Ω.2
        exact ⟨x, Subtype.ext hx⟩⟩

/-- **`Φ(𝒟⁺) = 𝔥₂`**: `Φ : 𝒟⁺ ≃ 𝔥₂`. -/
def periodEquivPlus (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a) :
    domainPlus (D0 d hd) a ≃ TauCeti.SiegelUpperHalfSpace 2 :=
  Equiv.ofBijective
    (fun x => ⟨periodMap hd γ a x, (periodMap_mem_siegel_iff hd ha ha0 x).mpr x.2⟩)
    ⟨fun x y h => Subtype.ext (periodMap_injective hd ha ha0 (congrArg Subtype.val h)),
      fun Ω => by
        obtain ⟨x, hx⟩ := periodMap_surjective hd ha ha0 (Or.inl Ω.2)
        refine ⟨⟨x, (periodMap_mem_siegel_iff hd ha ha0 x).mp (hx ▸ Ω.2)⟩, Subtype.ext hx⟩⟩

theorem image_periodMap_domainPlus (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a) :
    periodMap hd γ a '' domainPlus _ a = TauCeti.SiegelUpperHalfSpace 2 := by
  ext Ω
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (periodMap_mem_siegel_iff hd ha ha0 x).mpr hx
  · intro hΩ
    obtain ⟨x, hx⟩ := periodMap_surjective hd ha ha0 (Or.inl hΩ)
    exact ⟨x, (periodMap_mem_siegel_iff hd ha ha0 x).mp (hx ▸ hΩ), hx⟩

/-- **`Φ(x̄) = conj Φ(x)`.** -/
theorem periodMap_conj (x : RealDomain (D0 d hd) a) :
    periodMap hd γ a (OrientedPositivePlanes.conj _ x) = (periodMap hd γ a x).map star := by
  rw [periodMap, periodMap, domainChart_conj, phiMat_star]

/-- `r_e` acts on the tube by `(r, w, t) ↦ (r, w, -t)`. -/
theorem tubeAction_reflectionE (τ : TubeSpace (D0 d hd)) :
    tubeAction _ a ((reflectionE (D0 d hd) a : RealMtilde (D0 d hd) ≃ₗ[ℝ] RealMtilde (D0 d hd)) :
      RealMtilde (D0 d hd) →ₗ[ℝ] RealMtilde (D0 d hd)) τ = (τ.1, -τ.2) := by
  have h1 : ((complexify _ ((reflectionE (D0 d hd) a : RealMtilde (D0 d hd) ≃ₗ[ℝ]
      RealMtilde (D0 d hd)) : RealMtilde (D0 d hd) →ₗ[ℝ] RealMtilde (D0 d hd))
      (isoLift _ a τ)).1.1.1) = 1 := by
    simp [complexify, isoLift, ofReImM, reM, imM, reflectionE, realReflectE_apply]
  rw [tubeAction, h1, inv_one, one_smul]
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;>
    simp [complexify, isoLift, ofReImM, reM, imM, reflectionE, realReflectE_apply,
      Complex.re_add_im]
  rw [← neg_add, Complex.re_add_im]

/-- `J` as a real block matrix `diag(A, D)` acting on `𝔥₂^±` (see `coordMat_J`). -/
def Jblock (d : ℤ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks !![0, 1; (d : ℝ), 0] 0 0 !![0, (d : ℝ); 1, 0]

theorem map_fin_two {α β : Type*} (f : α → β) (p q r s : α) :
    (!![p, q; r, s]).map f = !![f p, f q; f r, f s] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **`Φ ∘ σ_𝒟 = τ_GT ∘ Φ`**: `Φ(r_e x̄) = J · conj Φ(x)`. -/
theorem periodMap_sigmaD (x : RealDomain (D0 d hd) a) :
    periodMap hd γ a (sigmaD _ a x) =
      TauCeti.siegelAction (Jblock d) ((periodMap hd γ a x).map star) := by
  rw [periodMap, domainChart_sigmaD, tubeAction_reflectionE, periodMap, ← phiMat_star, Jblock,
    TauCeti.siegelAction_fromBlocks_zero₁₂_zero₂₁, map_fin_two, map_fin_two]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, phiMat]
  rw [phiForm_J (by exact_mod_cast (hdR hd).ne)]

/-- `τ_GT(Ω) = J · Ω̄` on matrices. -/
def tauGTMat (d : ℤ) (Ω : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.siegelAction (Jblock d) (Ω.map star)

/-- **`Φ(ℋ_e) = 𝔥₂^{τ_GT}`**: `Φ` carries `Fix(σ_𝒟) ∩ 𝒟⁺` (`= ℋ_e`,
`fix_sigmaD_inter_domainPlus`) onto the `τ_GT`-fixed points of `𝔥₂`. -/
theorem image_periodMap_fixed (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a) :
    periodMap hd γ a '' ({x | sigmaD _ a x = x} ∩ domainPlus _ a) =
      {Ω | tauGTMat d Ω = Ω} ∩ TauCeti.SiegelUpperHalfSpace 2 := by
  ext Ω
  constructor
  · rintro ⟨x, ⟨hfix, hx⟩, rfl⟩
    refine ⟨?_, (periodMap_mem_siegel_iff hd ha ha0 x).mpr hx⟩
    show tauGTMat d (periodMap hd γ a x) = periodMap hd γ a x
    rw [tauGTMat, ← periodMap_sigmaD, hfix]
  · rintro ⟨hfix, hΩ⟩
    obtain ⟨x, rfl⟩ := periodMap_surjective hd ha ha0 (Or.inl hΩ)
    refine ⟨x, ⟨periodMap_injective hd ha ha0 ?_, (periodMap_mem_siegel_iff hd ha ha0 x).mp hΩ⟩,
      rfl⟩
    rw [periodMap_sigmaD]; exact hfix

include hd in
/-- `τ_GT` preserves `𝔥₂` (transported from `σ_𝒟` preserving `𝒟⁺`). -/
theorem tauGTMat_mem (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    {Ω : Matrix (Fin 2) (Fin 2) ℂ} (hΩ : Ω ∈ TauCeti.SiegelUpperHalfSpace 2) :
    tauGTMat d Ω ∈ TauCeti.SiegelUpperHalfSpace 2 := by
  obtain ⟨x, rfl⟩ := periodMap_surjective hd ha ha0 (Or.inl hΩ)
  rw [tauGTMat, ← periodMap_sigmaD, periodMap_mem_siegel_iff hd ha ha0,
    sigmaD_mem_domainPlus_iff, ← periodMap_mem_siegel_iff hd ha ha0]
  exact hΩ

end Period

/-! ### Symplectic coordinates on `S₀` -/

section Coord

variable (d : ℤ)

/-- Coordinates in the basis `E₁ = (0, √d/c)`, `E₂ = (0, 1/c)`, `F₁ = (1, 0)`, `F₂ = (√d, 0)`. -/
def coord : Sd d ≃ₗ[ℚ] (Fin 2 ⊕ Fin 2 → ℚ) where
  toFun s := Sum.elim ![gtFactor d * s.2.im, gtFactor d * s.2.re] ![s.1.re, s.1.im]
  map_add' s t := by funext i; rcases i with i | i <;> fin_cases i <;> simp <;> ring
  map_smul' c s := by funext i; rcases i with i | i <;> fin_cases i <;> simp <;> ring
  invFun v := (⟨v (Sum.inr 0), v (Sum.inr 1)⟩,
    ⟨v (Sum.inl 1) / gtFactor d, v (Sum.inl 0) / gtFactor d⟩)
  left_inv s := by
    have := gtFactor_ne_zero (d := d)
    refine Prod.ext (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_) <;> simp <;>
      field_simp
  right_inv v := by
    have := gtFactor_ne_zero (d := d)
    funext i; rcases i with i | i <;> fin_cases i <;> simp <;> field_simp

/-- **In these coordinates `b₀` is the standard symplectic form** `uᵀ J v` (`Matrix.J`). -/
theorem b0_eq_coord (hd0 : d ≠ 0) (s t : Sd d) :
    b0 d s t = coord d s ⬝ᵥ (Matrix.J (Fin 2) ℚ *ᵥ coord d t) := by
  rw [b0_apply hd0]
  simp [coord, Matrix.J, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
    Matrix.one_apply]
  ring

/-- The matrix of an endomorphism of `S₀` in the coordinates `coord`. -/
def coordMat (X : Module.End ℚ (Sd d)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  LinearMap.toMatrix' ((coord d).toLinearMap ∘ₗ X ∘ₗ (coord d).symm.toLinearMap)

theorem coordMat_mulVec (X : Module.End ℚ (Sd d)) (s : Sd d) :
    coordMat d X *ᵥ coord d s = coord d (X s) := by
  simp [coordMat, LinearMap.toMatrix'_mulVec]

/-- **`J = diag([[0,1],[d,0]], [[0,d],[1,0]])`** in the coordinates `coord`. -/
theorem coordMat_J :
    coordMat d (J d) = Matrix.fromBlocks !![0, 1; (d : ℚ), 0] 0 0 !![0, (d : ℚ); 1, 0] := by
  have := gtFactor_ne_zero (d := d)
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [coordMat, LinearMap.toMatrix'_apply, coord, J, scal, sqrtD, Pi.single_apply] <;>
    field_simp

/-- `Jblock d` is the real image of the matrix of `J`. -/
theorem Jblock_eq : Jblock d = (coordMat d (J d)).map ((↑) : ℚ → ℝ) := by
  rw [coordMat_J, Matrix.fromBlocks_map, map_fin_two, map_fin_two]
  simp [Jblock]

end Coord

/-! ### `Φ` is cut out by the spinor module `P'` of `κ`

`PmatForm (y, z, r, w, t)` is the matrix of `h ∘ P'(u) ∘ h⁻¹` in the coordinates `coord`
(`coordMat_hP'`), where `P'` is the half-spinor map of `GTComparison.lean` and `h` the transport
defining `κ = Ad(h) ∘ κ₀`. Its complexification at `ℓ_τ = isoLift τ = (1, -q_W(τ), τ)` kills the
columns of `[Φ(τ); 1]` (`PmatC_isoLift_mul_phiMat`): `Φ(τ)` is the period matrix of the
Lagrangian `h(ker P'(ℓ_τ))`. This is the identity from which `κ`-equivariance of `Φ` follows
(see the gaps in the module docstring). -/

section Spinor

variable {K : Type*} [Field K]

/-- The matrix of `h P'(u) h⁻¹` in symplectic coordinates, `u = (y, z, r + w√d, t)`. -/
def PmatForm (c a d gr gi y z r w t : K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K :=
  Matrix.fromBlocks
    !![gr * t - r, -(gi * t) + w; d * (gi * t + w), -(gr * t) - r]
    !![c ^ 2 * gr * z / (2 * d * a), c ^ 2 * gi * z / (2 * a);
      c ^ 2 * gi * z / (2 * a), c ^ 2 * gr * z / (2 * a)]
    !![2 * d * gr * y / c ^ 2, -(2 * d * gi * y) / c ^ 2;
      -(2 * d * gi * y) / c ^ 2, 2 * gr * y / c ^ 2]
    !![-(gr * t) - r, -(d * (gi * t + w)); gi * t - w, gr * t - r]

end Spinor

section SpinorQ

variable {d : ℤ} {hd : d < 0} {γ : Kd d} {a : ℚ}

/-- **`h P'(u) h⁻¹` in coordinates.** -/
theorem coordMat_hP' (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (u : Mtilde (D0 d hd)) :
    coordMat d ((hEquiv hd.ne ha ha0).toLinearMap ∘ₗ P' d hd γ u ∘ₗ
        (hEquiv hd.ne ha ha0).symm.toLinearMap) =
      PmatForm (gtFactor d) a d γ.re γ.im u.1.1.1 u.1.1.2 u.1.2.1 (u.1.2.2 0) u.2 := by
  have hc := gtFactor_ne_zero (d := d)
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [coordMat, LinearMap.toMatrix'_apply, coord, P'_apply, rho, rho', sqrtD, PmatForm,
      Pi.single_apply] <;> field_simp <;> subst ha <;> ring

end SpinorQ

section SpinorC

variable {d : ℤ} (hd : d < 0) (γ : Kd d) (a : ℚ)

/-- The complexified `h P' h⁻¹` at a point of `M̃_ℂ`, in symplectic coordinates. -/
def PmatC (v : MtildeC (D0 d hd)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  PmatForm (((gtFactor d : ℚ) : ℝ) : ℂ) ((a : ℝ) : ℂ) ((d : ℝ) : ℂ) ((γ.re : ℝ) : ℂ)
    ((γ.im : ℝ) : ℂ) v.1.1.1 v.1.1.2 v.1.2.1 (v.1.2.2 0) v.2

/-- **`P'(ℓ_τ) [Φ(τ); 1] = 0`**: `Φ(τ)` is the period matrix of `h(ker P'(ℓ_τ))`. -/
theorem PmatC_isoLift_mul_phiMat (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (τ : TubeSpace (D0 d hd)) :
    PmatC hd γ a (isoLift _ a τ) *
      Matrix.fromRows (phiMat hd γ a τ) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  have hc : ((gtFactor d : ℚ) : ℂ) ≠ 0 := by exact_mod_cast gtFactor_ne_zero (d := d)
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne
  have haC0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  ext i j
  rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
    simp [PmatC, PmatForm, isoLift, lorentzFormC, phiMat, phiForm, kGT, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.one_apply] <;>
    field_simp <;> subst ha <;> push_cast <;> ring

end SpinorC

/-! ### Transport of `H¹` along an isomorphism of groups with involution -/

end RealLocus.GT

namespace RealLocus.Rohlfs.RohlfsData

variable {Δ X Δ' X' : Type*} [Group Δ] [MulAction Δ X] [Group Δ'] [MulAction Δ' X']
  (S : RohlfsData Δ X) (S' : RohlfsData Δ' X') (φ : Δ ≃* Δ')
  (hφ : ∀ δ, φ (S.θ δ) = S'.θ (φ δ))

include hφ

theorem isCocycle_map_iff (γ : Δ) : S'.IsCocycle (φ γ) ↔ S.IsCocycle γ := by
  unfold IsCocycle
  rw [← hφ, ← map_mul, MulEquiv.map_eq_one_iff]

theorem cohomologous_map_iff (γ γ' : Δ) :
    S'.Cohomologous (φ γ) (φ γ') ↔ S.Cohomologous γ γ' := by
  constructor
  · rintro ⟨δ', h⟩
    refine ⟨φ.symm δ', φ.injective ?_⟩
    rw [h, map_mul, map_mul, map_inv, hφ, MulEquiv.apply_symm_apply]
  · rintro ⟨δ, rfl⟩
    exact ⟨φ δ, by rw [map_mul, map_mul, map_inv, hφ]⟩

/-- Cocycles correspond. -/
def cocyclesEquiv : S.Cocycles ≃ S'.Cocycles where
  toFun γ := ⟨φ γ.1, (S.isCocycle_map_iff S' φ hφ γ.1).2 γ.2⟩
  invFun γ := ⟨φ.symm γ.1, (S.isCocycle_map_iff S' φ hφ _).1 (by simpa using γ.2)⟩
  left_inv γ := Subtype.ext (by simp)
  right_inv γ := Subtype.ext (by simp)

/-- **An isomorphism of groups with involution induces a bijection on `H¹`.** -/
def H1Equiv : S.H1 ≃ S'.H1 :=
  Quotient.congr (S.cocyclesEquiv S' φ hφ) fun γ γ' =>
    (S.cohomologous_map_iff S' φ hφ γ.1 γ'.1).symm

/-- Twisted centralisers correspond. -/
theorem map_twistedCentralizer (γ : Δ) :
    (S.twistedCentralizer γ).map φ.toMonoidHom = S'.twistedCentralizer (φ γ) := by
  ext δ'
  rw [Subgroup.mem_map, mem_twistedCentralizer_iff]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    rw [mem_twistedCentralizer_iff] at hδ
    simp only [MulEquiv.coe_toMonoidHom]
    rw [← hφ, ← map_mul, hδ, map_mul]
  · intro h
    refine ⟨φ.symm δ', ?_, by simp⟩
    rw [mem_twistedCentralizer_iff]
    apply φ.injective
    rw [map_mul, map_mul, hφ, MulEquiv.apply_symm_apply, h]

/-- An equivariant bijection intertwining the involutions carries `X^(γ)` onto `X'^(φ γ)`. -/
theorem image_twistedFixed (Ψ : X ≃ X') (hΨ : ∀ (δ : Δ) x, Ψ (δ • x) = φ δ • Ψ x)
    (hτ : ∀ x, Ψ (S.τ x) = S'.τ (Ψ x)) (γ : Δ) :
    Ψ '' S.twistedFixed γ = S'.twistedFixed (φ γ) := by
  ext x'
  constructor
  · rintro ⟨x, hx, rfl⟩
    show S'.τ (Ψ x) = φ γ • Ψ x
    rw [← hτ, ← hΨ, hx]
  · intro hx
    refine ⟨Ψ.symm x', Ψ.injective ?_, Ψ.apply_symm_apply x'⟩
    rw [hτ, hΨ, Ψ.apply_symm_apply]
    exact hx

end RealLocus.Rohlfs.RohlfsData

namespace RealLocus.GT

open QuadraticAlgebra CliffordAlgebra RealLocus.Concrete Matrix

/-! ### `Γ_K ≅ Γ_N` as groups with involution -/

section Groups

open RealLocus.Rohlfs

variable {d : ℤ}

theorem InL_zero : InL d 0 := ⟨zero_mem _, zero_mem _⟩

theorem InL_add {s t : Sd d} (hs : InL d s) (ht : InL d t) : InL d (s + t) :=
  ⟨add_mem hs.1 ht.1, add_mem hs.2 ht.2⟩

theorem InL_neg {s : Sd d} (hs : InL d s) : InL d (-s) := ⟨neg_mem hs.1, neg_mem hs.2⟩

variable (d) in
/-- `Γ_Sp(N)` is a subgroup. -/
def GammaSpSub (N : ℕ) : Subgroup (Module.End ℚ (Sd d))ˣ where
  carrier := GammaSp d N
  one_mem' := ⟨fun _ _ => rfl, fun _ hs => hs, fun _ hs => hs, fun s _ => by
    simpa using (InL_zero : InL d 0)⟩
  mul_mem' := by
    rintro X Y ⟨hX1, hX2, hX3, hX4⟩ ⟨hY1, hY2, hY3, hY4⟩
    refine ⟨fun s t => ?_, fun s hs => hX2 _ (hY2 s hs), fun s hs => ?_, fun s hs => ?_⟩
    · simp only [Units.val_mul, mul_apply_eq_comp, hX1, hY1]
    · rw [_root_.mul_inv_rev, Units.val_mul, mul_apply_eq_comp]; exact hY3 _ (hX3 s hs)
    · have : (N : ℚ)⁻¹ • (((X * Y : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) s - s) =
          (N : ℚ)⁻¹ • ((X : Module.End ℚ (Sd d)) ((Y : Module.End ℚ (Sd d)) s) -
            (Y : Module.End ℚ (Sd d)) s) +
          (N : ℚ)⁻¹ • ((Y : Module.End ℚ (Sd d)) s - s) := by
        rw [← smul_add, Units.val_mul, mul_apply_eq_comp]; congr 1; abel
      rw [this]
      exact InL_add (hX4 _ (hY2 s hs)) (hY4 s hs)
  inv_mem' := by
    rintro X ⟨hX1, hX2, hX3, hX4⟩
    refine ⟨fun s t => ?_, hX3, by simpa using hX2, fun s hs => ?_⟩
    · have := hX1 (((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) s)
        (((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) t)
      rw [unit_apply_inv, unit_apply_inv] at this
      exact this.symm
    · set u := ((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) s
      have hu : InL d u := hX3 s hs
      have hXu : (X : Module.End ℚ (Sd d)) u = s := unit_apply_inv X s
      have : (N : ℚ)⁻¹ • (u - s) = -((N : ℚ)⁻¹ • ((X : Module.End ℚ (Sd d)) u - u)) := by
        rw [hXu, ← smul_neg, neg_sub]
      rw [this]
      exact InL_neg (hX4 u hu)

variable (hd0 : d ≠ 0)

variable (d) in
/-- `Γ_N = Γ_Sp(N) ∩ J Γ_Sp(N) J⁻¹` is a subgroup. -/
def GammaNSub (N : ℕ) : Subgroup (Module.End ℚ (Sd d))ˣ :=
  GammaSpSub d N ⊓ (GammaSpSub d N).comap (MulAut.conj (JU hd0)⁻¹).toMonoidHom

theorem mem_GammaNSub {N : ℕ} (X : (Module.End ℚ (Sd d))ˣ) :
    X ∈ GammaNSub d hd0 N ↔ X ∈ GammaN d hd0 N := by
  simp only [GammaNSub, Subgroup.mem_inf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  rfl

theorem JU_conj_eq (X : (Module.End ℚ (Sd d))ˣ) :
    JU hd0 * X * (JU hd0)⁻¹ = (JU hd0)⁻¹ * X * JU hd0 := by
  apply Units.ext
  show J d * (X : Module.End ℚ (Sd d)) * Jinv d = Jinv d * X * J d
  simp only [Jinv, mul_smul_comm, smul_mul_assoc]

variable (d) in
/-- **`τ_GT = Ad(J)`** on `GL(S₀)`. -/
def tauGT : (Module.End ℚ (Sd d))ˣ →* (Module.End ℚ (Sd d))ˣ := (MulAut.conj (JU hd0)).toMonoidHom

theorem tauGT_apply (X : (Module.End ℚ (Sd d))ˣ) : tauGT d hd0 X = JU hd0 * X * (JU hd0)⁻¹ := rfl

theorem tauGT_tauGT (X : (Module.End ℚ (Sd d))ˣ) : tauGT d hd0 (tauGT d hd0 X) = X := by
  rw [tauGT_apply, tauGT_apply, JU_conj_eq hd0 X]; group

theorem tauGT_mem {N : ℕ} {X : (Module.End ℚ (Sd d))ˣ} (hX : X ∈ GammaNSub d hd0 N) :
    tauGT d hd0 X ∈ GammaNSub d hd0 N := by
  rw [mem_GammaNSub] at hX ⊢
  refine ⟨?_, ?_⟩
  · show tauGT d hd0 X ∈ GammaSp d N
    rw [tauGT_apply, JU_conj_eq hd0 X]; exact hX.2
  · have : (JU hd0)⁻¹ * tauGT d hd0 X * JU hd0 = X := by rw [tauGT_apply]; group
    show (JU hd0)⁻¹ * tauGT d hd0 X * JU hd0 ∈ GammaSp d N
    rw [this]; exact hX.1

/-- `Ad(J)` as an involution of `Γ_N`. -/
def tauGTN (N : ℕ) : GammaNSub d hd0 N →* GammaNSub d hd0 N where
  toFun X := ⟨tauGT d hd0 X.1, tauGT_mem hd0 X.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' X Y := Subtype.ext (map_mul _ _ _)

variable {hd : d < 0} {γ : Kd d} {a : ℚ}

/-- **`Γ_K = κ⁻¹(Γ_N)`** as a subgroup of `G(ℚ)`. -/
def GammaKSub (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) :
    Subgroup (G (D0 d hd) a) :=
  (GammaNSub d hd.ne N).comap ((GSp d).subtype.comp (kappaG ha ha0).toMonoidHom)

theorem mem_GammaKSub (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d)
    {N : ℕ} (hN : N ≠ 0) (g : G (D0 d hd) a) :
    g ∈ GammaKSub ha ha0 N ↔ g ∈ GammaK (hd := hd) ha ha0 N := by
  show _ ∈ GammaNSub d hd.ne N ↔ _
  rw [mem_GammaNSub]
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
    MulEquiv.coe_toMonoidHom]
  rw [kappaG_GammaK (hd := hd) ha ha0 hsf hN]
  constructor
  · rintro ⟨g', hg', h⟩
    have : g' = g := (kappaG ha ha0).injective (Subtype.ext h)
    exact this ▸ hg'
  · exact fun hg => ⟨g, hg, rfl⟩

/-- **`κ(e g e⁻¹) = J κ(g) J⁻¹`**, on units. -/
theorem kappaG_conjE_units (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    ((kappaG ha ha0 (conjEG ha0 g) : GSp d) : (Module.End ℚ (Sd d))ˣ) =
      tauGT d hd.ne ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) := by
  apply Units.ext
  have h := kappaG_conjE (hd := hd) ha ha0 g
  show _ = J d * _ * Jinv d
  rw [← h, mul_assoc, J_mul_Jinv hd.ne, mul_one]

theorem conjEG_mem (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) {N : ℕ} {g : G (D0 d hd) a}
    (hg : g ∈ GammaKSub ha ha0 N) : conjEG ha0 g ∈ GammaKSub (hd := hd) ha ha0 N := by
  show _ ∈ GammaNSub d hd.ne N
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, kappaG_conjE_units]
  exact tauGT_mem hd.ne hg

/-- `Ad(e)` as an involution of `Γ_K`. -/
def conjEK (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) :
    GammaKSub (hd := hd) ha ha0 N →* GammaKSub (hd := hd) ha ha0 N where
  toFun g := ⟨conjEG ha0 g.1, conjEG_mem ha ha0 g.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ _ _)

/-- `κ : Γ_K → Γ_N`. -/
def kappaGammaHom (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) :
    GammaKSub (hd := hd) ha ha0 N →* GammaNSub d hd.ne N where
  toFun g := ⟨((kappaG ha ha0 g.1 : GSp d) : (Module.End ℚ (Sd d))ˣ), g.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp)

/-- **`κ : Γ_K ≃* Γ_N`** (Theorem 1.4(2)–(3)). -/
def kappaGamma (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d) {N : ℕ}
    (hN : N ≠ 0) : GammaKSub (hd := hd) ha ha0 N ≃* GammaNSub d hd.ne N :=
  MulEquiv.ofBijective (kappaGammaHom ha ha0 N)
    ⟨fun g g' h => Subtype.ext ((kappaG ha ha0).injective (Subtype.ext
      (by have h' := congrArg Subtype.val h; exact h'))),
      fun X => by
        obtain ⟨g, hg, hgX⟩ := (kappaG_GammaK (hd := hd) ha ha0 hsf hN X.1).1
          ((mem_GammaNSub hd.ne X.1).1 X.2)
        exact ⟨⟨g, (mem_GammaKSub ha ha0 hsf hN g).2 hg⟩, Subtype.ext hgX⟩⟩

theorem coe_kappaGamma (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d)
    {N : ℕ} (hN : N ≠ 0) (g : GammaKSub (hd := hd) ha ha0 N) :
    ((kappaGamma ha ha0 hsf hN g : GammaNSub d hd.ne N) : (Module.End ℚ (Sd d))ˣ) =
      ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) := rfl

/-- **`κ ∘ Ad(e) = τ_GT ∘ κ`** on `Γ_K`: `κ` is an isomorphism of groups with involution
`(Γ_K, Ad e) ≅ (Γ_N, τ_GT)`. -/
theorem kappaGamma_conjE (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d)
    {N : ℕ} (hN : N ≠ 0) (g : GammaKSub (hd := hd) ha ha0 N) :
    kappaGamma ha ha0 hsf hN (conjEK ha ha0 N g) = tauGTN hd.ne N (kappaGamma ha ha0 hsf hN g) :=
  Subtype.ext (kappaG_conjE_units ha ha0 g.1)

/-- `(Γ_K, Ad e)` as Rohlfs data (on a point; `H¹` only depends on the involution). -/
def rohlfsK (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) :
    RohlfsData (GammaKSub (hd := hd) ha ha0 N) Unit where
  θ := conjEK ha ha0 N
  θ_θ g := Subtype.ext (Grading.conjEHom_conjEHom _ ha0 g.1)
  τ := id
  τ_τ _ := rfl
  τ_smul _ _ := rfl

/-- `(Γ_N, τ_GT)` as Rohlfs data. -/
def rohlfsN (N : ℕ) : RohlfsData (GammaNSub d hd0 N) Unit where
  θ := tauGTN hd0 N
  θ_θ X := Subtype.ext (tauGT_tauGT hd0 X.1)
  τ := id
  τ_τ _ := rfl
  τ_smul _ _ := rfl

/-- **Theorem 1.4(3), cohomological part**: `κ` induces `H¹(⟨Ad e⟩, Γ_K) ≃ H¹(⟨τ_GT⟩, Γ_N)`. -/
def kappaH1 (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d) {N : ℕ}
    (hN : N ≠ 0) : (rohlfsK (hd := hd) ha ha0 N).H1 ≃ (rohlfsN hd.ne N).H1 :=
  RohlfsData.H1Equiv _ _ (kappaGamma ha ha0 hsf hN) (kappaGamma_conjE ha ha0 hsf hN)

/-- Twisted centralisers correspond under `κ`. -/
theorem map_kappa_twistedCentralizer (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) (g : GammaKSub (hd := hd) ha ha0 N) :
    ((rohlfsK ha ha0 N).twistedCentralizer g).map (kappaGamma ha ha0 hsf hN).toMonoidHom =
      (rohlfsN hd.ne N).twistedCentralizer (kappaGamma ha ha0 hsf hN g) :=
  RohlfsData.map_twistedCentralizer _ _ _ (kappaGamma_conjE ha ha0 hsf hN) g

end Groups

/-! ### `κ`-equivariance of `Φ`

Step (a): `P'(g u g⁻¹) κ₀(g) = Y_g P'(u)` for one endomorphism `Y_g` (`P'_vectorAdjoint`), from
`κ₀(ι w ι u) = P(w) P'(u)` with the anisotropic `w = e`. In coordinates this is
`PmatQ (Ad g u) · K_g = Y · PmatQ u` (`PmatQ_vectorAdjoint`), `K_g` the matrix of `κ(g)`.
Step (b): both sides are `ℂ`-linear in `u`, so the identity holds on `M̃_ℂ` with `Ad g` replaced by
the complexification of `ratIso g` (`PmatC_complexify`).
Step (c): the lower-left block of `PmatC(v)` is invertible when `y(v) ≠ 0`
(`isUnit_det_PmatC₂₁`), and only the lower blocks are needed to pin down `Z` with
`PmatC(v) [Z; 1] = 0`. Step (d) is replaced by a kernel argument: `C Z + D` is invertible because
`κ(g)` is (`isUnit_det_siegelFactor_of_kernel`); no symplectic input is needed. -/

section Equivariance

open RealLocus.Grading

variable {d : ℤ} {hd : d < 0} {γ : Kd d} {a : ℚ}

theorem formMtilde_e0 : formMtilde (D0 d hd) a ((0, 1) : Mtilde (D0 d hd)) = a := by
  rw [formMtilde_D0 d hd]; simp

theorem ι_mul_mul_ι_mem_even {V : Type*} [AddCommGroup V] [Module ℚ V] {Q : QuadraticForm ℚ V}
    (w : V) {x : CliffordAlgebra Q} (hx : x ∈ even Q) : ι Q w * x * ι Q w ∈ even Q := by
  have hx' : x ∈ evenOdd Q 0 := by rw [← even_toSubmodule]; exact hx
  have h := evenOdd_mul_le Q _ _ (Submodule.mul_mem_mul
    (evenOdd_mul_le Q _ _ (Submodule.mul_mem_mul (ι_mem_evenOdd_one Q w) hx'))
    (ι_mem_evenOdd_one Q w))
  have h2 : ((1 : ZMod 2) + 0 + 1) = 0 := by decide
  rw [h2, ← even_toSubmodule] at h
  exact h

/-- **Step (a)**: `P'(g u g⁻¹) κ₀(g) = Y P'(u)` for a single `Y` (independent of `u`). -/
theorem P'_vectorAdjoint (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    ∃ Y : Module.End ℚ (Sd d), ∀ u : Mtilde (D0 d hd),
      P' d hd γ (vectorAdjointLinear _ g u) *
          kappa0 ha (evenUnit g : even (formMtilde (D0 d hd) a)) = Y * P' d hd γ u := by
  set Q := formMtilde (D0 d hd) a with hQ
  let w : Mtilde (D0 d hd) := (0, 1)
  have hQw : Q w = a := formMtilde_e0
  let x : even Q := ⟨ι Q w * ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q w,
    ι_mul_mul_ι_mem_even w g.2.1⟩
  refine ⟨(a⁻¹ * a⁻¹) • (P' d hd γ w * kappa0 ha x * P d hd γ w), fun u => ?_⟩
  have hgu : ι Q (vectorAdjointLinear Q g u) * ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q u := by
    rw [ι_vectorAdjointLinear, cliffordAdjoint, mul_assoc, Units.inv_mul, mul_one]
  have hww : ι Q w * ι Q w = algebraMap ℚ _ a := by rw [ι_sq_scalar, hQw]
  have key : (even.ι Q).bilin w (vectorAdjointLinear Q g u) * (evenUnit g : even Q) =
      a⁻¹ • (x * (even.ι Q).bilin w u) := by
    apply Subtype.ext
    show ι Q w * ι Q (vectorAdjointLinear Q g u) * ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      a⁻¹ • (ι Q w * ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q w * (ι Q w * ι Q u))
    rw [mul_assoc (ι Q w), hgu]
    have : ι Q w * ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q w * (ι Q w * ι Q u) =
        ι Q w * ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (ι Q w * ι Q w) * ι Q u := by
      simp only [mul_assoc]
    rw [this, hww, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      smul_smul, inv_mul_cancel₀ ha0, one_smul, mul_assoc]
  have hk := congrArg (kappa0 (hd := hd) ha) key
  rw [map_mul, map_smul, map_mul, kappa0_ι, kappa0_ι] at hk
  calc P' d hd γ (vectorAdjointLinear Q g u) * kappa0 ha (evenUnit g : even Q)
      = (a⁻¹ • (P' d hd γ w * P d hd γ w)) *
          (P' d hd γ (vectorAdjointLinear Q g u) * kappa0 ha (evenUnit g : even Q)) := by
        rw [P'_mul_P d hd γ ha w, Algebra.algebraMap_eq_smul_one, hQw, smul_smul,
          inv_mul_cancel₀ ha0, one_smul, one_mul]
    _ = a⁻¹ • (P' d hd γ w * (P d hd γ w * P' d hd γ (vectorAdjointLinear Q g u) *
          kappa0 ha (evenUnit g : even Q))) := by
        rw [smul_mul_assoc]; simp only [mul_assoc]
    _ = a⁻¹ • (P' d hd γ w * (a⁻¹ • (kappa0 ha x * (P d hd γ w * P' d hd γ u)))) := by rw [hk]
    _ = _ := by
        rw [mul_smul_comm, smul_smul, smul_mul_assoc]; simp only [mul_assoc]

variable (d) in
theorem coordMat_mul (X Y : Module.End ℚ (Sd d)) :
    coordMat d (X * Y) = coordMat d X * coordMat d Y := by
  rw [coordMat, coordMat, coordMat, ← LinearMap.toMatrix'_mul]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp [Module.End.mul_apply]

variable (d) in
theorem coordMat_one : coordMat d 1 = 1 := by
  rw [coordMat, ← LinearMap.toMatrix'_id]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp

/-- `PmatForm` at a rational vector: the matrix of `h P'(u) h⁻¹` (`coordMat_hP'`). -/
def PmatQ (γ : Kd d) (a : ℚ) (u : Mtilde (D0 d hd)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  PmatForm (gtFactor d) a d γ.re γ.im u.1.1.1 u.1.1.2 u.1.2.1 (u.1.2.2 0) u.2

/-- Step (a) in symplectic coordinates. -/
theorem PmatQ_vectorAdjoint (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (g : G (D0 d hd) a) :
    ∃ Ym : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ, ∀ u : Mtilde (D0 d hd),
      PmatQ γ a (vectorAdjointLinear _ g u) *
          coordMat d (kappa hd.ne ha ha0 (evenUnit g : even (formMtilde (D0 d hd) a))) =
        Ym * PmatQ γ a u := by
  obtain ⟨Y, hY⟩ := P'_vectorAdjoint ha ha0 g
  refine ⟨coordMat d ((hEquiv (γ := γ) hd.ne ha ha0).toLinearMap ∘ₗ Y ∘ₗ
    (hEquiv (γ := γ) hd.ne ha ha0).symm.toLinearMap), fun u => ?_⟩
  rw [PmatQ, PmatQ, ← coordMat_hP' ha ha0, ← coordMat_hP' ha ha0, ← coordMat_mul, ← coordMat_mul]
  congr 1
  refine LinearMap.ext fun s => ?_
  have := LinearMap.congr_fun (hY u) ((hEquiv (γ := γ) hd.ne ha ha0).symm s)
  simp only [Module.End.mul_apply] at this
  simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, kappa_apply,
    LinearEquiv.symm_apply_apply]
  rw [this]

/-! #### Complexification -/

/-- A rational vector of `M̃` inside `M̃_ℂ`. -/
def ratC (u : Mtilde (D0 d hd)) : MtildeC (D0 d hd) :=
  ((((u.1.1.1 : ℂ), (u.1.1.2 : ℂ)), ((u.1.2.1 : ℂ), fun i => (u.1.2.2 i : ℂ))), (u.2 : ℂ))

theorem reM_ratC (u : Mtilde (D0 d hd)) : reM _ (ratC u) = MtildeToReal _ u := by
  ext <;> simp [reM, ratC, MtildeToReal, MToReal, vectorCoordsToReal]

theorem imM_ratC (u : Mtilde (D0 d hd)) : imM _ (ratC u) = 0 := by
  ext <;> simp [imM, ratC]

theorem complexify_ratC (L : RealMtilde (D0 d hd) →ₗ[ℝ] RealMtilde (D0 d hd))
    {u v : Mtilde (D0 d hd)} (h : L (MtildeToReal _ u) = MtildeToReal _ v) :
    complexify _ L (ratC u) = ratC v := by
  show ofReImM _ (L (reM _ (ratC u))) (L (imM _ (ratC u))) = _
  rw [reM_ratC, imM_ratC, map_zero, h]
  ext <;> simp [ofReImM, ratC, MtildeToReal, MToReal, vectorCoordsToReal]

/-- `ratIso g` is the real base change of `Ad g`. -/
theorem ratIso_rat (ha : a ≠ 0) (g : G (D0 d hd) a) (u : Mtilde (D0 d hd)) :
    ((ShimuraComplex.ratIso (D0 d hd) a ha g : isometryGroup (realFormMtilde (D0 d hd) a)) :
      RealMtilde (D0 d hd) ≃ₗ[ℝ] RealMtilde (D0 d hd)) (MtildeToReal _ u) =
      MtildeToReal _ (vectorAdjointLinear _ g u) := by
  simp only [ShimuraComplex.ratIso, MonoidHom.comp_apply, adIso_apply]
  apply CliffordAlgebra.ι_injective (realFormMtilde (D0 d hd) a)
  rw [ι_vectorAdjointLinear, ← ShimuraComplex.cliffToReal_ι (D := D0 d hd) (a := a),
    ← ShimuraComplex.cliffToReal_ι (D := D0 d hd) (a := a), ι_vectorAdjointLinear, cliffordAdjoint,
    cliffordAdjoint, map_mul, map_mul]
  rfl

theorem PmatC_ratC (γ : Kd d) (a : ℚ) (u : Mtilde (D0 d hd)) :
    PmatC hd γ a (ratC u) = (PmatQ γ a u).map (Rat.castHom ℂ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [PmatC, PmatQ, PmatForm, ratC] <;> push_cast <;> ring

theorem PmatC_add (γ : Kd d) (a : ℚ) (v v' : MtildeC (D0 d hd)) :
    PmatC hd γ a (v + v') = PmatC hd γ a v + PmatC hd γ a v' := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [PmatC, PmatForm] <;> ring

theorem PmatC_smul (γ : Kd d) (a : ℚ) (c : ℂ) (v : MtildeC (D0 d hd)) :
    PmatC hd γ a (c • v) = c • PmatC hd γ a v := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [PmatC, PmatForm] <;> ring

theorem MtildeC_decomp (v : MtildeC (D0 d hd)) :
    v = v.1.1.1 • ratC ((((1, 0), (0, 0)), 0) : Mtilde (D0 d hd)) +
      v.1.1.2 • ratC ((((0, 1), (0, 0)), 0) : Mtilde (D0 d hd)) +
      v.1.2.1 • ratC ((((0, 0), (1, 0)), 0) : Mtilde (D0 d hd)) +
      v.1.2.2 0 • ratC ((((0, 0), (0, fun _ => 1)), 0) : Mtilde (D0 d hd)) +
      v.2 • ratC ((((0, 0), (0, 0)), 1) : Mtilde (D0 d hd)) := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (funext fun i => ?_))) ?_
  all_goals try fin_cases i
  all_goals simp [ratC]

/-- `ratIso g` as a real linear map. -/
abbrev ratIsoL (ha : a ≠ 0) (g : G (D0 d hd) a) : RealMtilde (D0 d hd) →ₗ[ℝ] RealMtilde (D0 d hd) :=
  ((ShimuraComplex.ratIso (D0 d hd) a ha g : isometryGroup (realFormMtilde (D0 d hd) a)) :
    RealMtilde (D0 d hd) ≃ₗ[ℝ] RealMtilde (D0 d hd))

variable (d) in
/-- `End_ℚ(S₀) → M₄(ℚ)` in the symplectic coordinates, as a monoid hom. -/
def coordMatHom : Module.End ℚ (Sd d) →* Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ where
  toFun := coordMat d
  map_one' := coordMat_one d
  map_mul' := coordMat_mul d

variable (d) in
/-- `GL(S₀) → GL₄(ℝ)` in the symplectic coordinates. -/
def matR : (Module.End ℚ (Sd d))ˣ →* GL (Fin 2 ⊕ Fin 2) ℝ :=
  Units.map ((RingHom.mapMatrix (Rat.castHom ℝ)).toMonoidHom.comp (coordMatHom d))

theorem coe_matR (X : (Module.End ℚ (Sd d))ˣ) :
    ((matR d X : GL (Fin 2 ⊕ Fin 2) ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      (coordMat d X).map (Rat.castHom ℝ) := rfl

/-- The real matrix of `κ(g)`. -/
def kappaMatR (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  ((matR d ((kappaG ha ha0 g : GSp d) : (Module.End ℚ (Sd d))ˣ) : GL (Fin 2 ⊕ Fin 2) ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)

theorem kappaMatR_map (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    (kappaMatR ha ha0 g).map ((↑) : ℝ → ℂ) =
      (coordMat d (kappa hd.ne ha ha0 (evenUnit g : even (formMtilde (D0 d hd) a)))).map
        (Rat.castHom ℂ) := by
  rw [kappaMatR, coe_matR, coe_kappaG, Matrix.map_map]
  congr 1

/-- **Step (b)**: the identity of step (a) on `M̃_ℂ`. -/
theorem PmatC_complexify (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (g : G (D0 d hd) a) :
    ∃ Yc : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, ∀ v : MtildeC (D0 d hd),
      PmatC hd γ a (complexify _ (ratIsoL ha0 g) v) * (kappaMatR ha ha0 g).map ((↑) : ℝ → ℂ) =
        Yc * PmatC hd γ a v := by
  obtain ⟨Ym, hYm⟩ := PmatQ_vectorAdjoint ha ha0 g
  refine ⟨Ym.map (Rat.castHom ℂ), fun v => ?_⟩
  have hrat : ∀ u : Mtilde (D0 d hd),
      PmatC hd γ a (complexify _ (ratIsoL ha0 g) (ratC u)) *
          (kappaMatR ha ha0 g).map ((↑) : ℝ → ℂ) =
        Ym.map (Rat.castHom ℂ) * PmatC hd γ a (ratC u) := by
    intro u
    rw [complexify_ratC _ (ratIso_rat ha0 g u), PmatC_ratC, PmatC_ratC, kappaMatR_map,
      ← Matrix.map_mul, ← Matrix.map_mul, hYm]
  rw [MtildeC_decomp v]
  simp only [map_add, map_smul, PmatC_add, PmatC_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, hrat]

/-! #### Steps (c), (d): uniqueness of the period matrix -/

theorem fromBlocks_mul_fromRows {R : Type*} [CommRing R] (A B C D X Y : Matrix (Fin 2) (Fin 2) R) :
    Matrix.fromBlocks A B C D * Matrix.fromRows X Y =
      Matrix.fromRows (A * X + B * Y) (C * X + D * Y) := by
  ext i j
  rcases i with i | i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem bottom_eq_zero {R : Type*} [CommRing R] {P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R}
    {X Y : Matrix (Fin 2) (Fin 2) R} (h : P * Matrix.fromRows X Y = 0) :
    P.toBlocks₂₁ * X + P.toBlocks₂₂ * Y = 0 := by
  rw [← Matrix.fromBlocks_toBlocks P, fromBlocks_mul_fromRows] at h
  ext i j
  have := congrFun (congrFun h (Sum.inr i)) j
  simpa using this

theorem fromRows_mulVec' {R : Type*} [CommRing R] (X Y : Matrix (Fin 2) (Fin 2) R)
    (u : Fin 2 → R) : Matrix.fromRows X Y *ᵥ u = Sum.elim (X *ᵥ u) (Y *ᵥ u) := by
  ext i; rcases i with i | i <;> rfl

theorem eq_zero_of_mulVec {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (h : IsUnit M.det) {u : n → ℂ} (hu : M *ᵥ u = 0) : u = 0 := by
  by_contra hne
  exact h.ne_zero (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hne, hu⟩)

theorem PmatC_toBlocks₂₁_congr {v v' : MtildeC (D0 d hd)} (h : v.1.1.1 = v'.1.1.1) :
    (PmatC hd γ a v).toBlocks₂₁ = (PmatC hd γ a v').toBlocks₂₁ := by
  simp only [PmatC, PmatForm, Matrix.toBlocks_fromBlocks₂₁, h]

theorem PmatC_toBlocks₂₂_congr {v v' : MtildeC (D0 d hd)} (h1 : v.1.2.1 = v'.1.2.1)
    (h2 : v.1.2.2 0 = v'.1.2.2 0) (h3 : v.2 = v'.2) :
    (PmatC hd γ a v).toBlocks₂₂ = (PmatC hd γ a v').toBlocks₂₂ := by
  simp only [PmatC, PmatForm, Matrix.toBlocks_fromBlocks₂₂, h1, h2, h3]

/-- **Step (c)**: the lower-left block of `PmatC(v)` has determinant `4 d a y² / c⁴ ≠ 0`. -/
theorem isUnit_det_PmatC₂₁ (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    {v : MtildeC (D0 d hd)} (hy : v.1.1.1 ≠ 0) : IsUnit (PmatC hd γ a v).toBlocks₂₁.det := by
  have hc : ((gtFactor d : ℚ) : ℂ) ≠ 0 := by exact_mod_cast gtFactor_ne_zero (d := d)
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne
  have haC0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have haC : (a : ℂ) = (γ.re : ℂ) ^ 2 - (d : ℂ) * (γ.im : ℂ) ^ 2 := by
    rw [ha]; push_cast; ring
  have key : (PmatC hd γ a v).toBlocks₂₁.det =
      4 * (d : ℂ) * (a : ℂ) * v.1.1.1 ^ 2 / ((gtFactor d : ℚ) : ℂ) ^ 4 := by
    simp only [PmatC, PmatForm, Matrix.toBlocks_fromBlocks₂₁, Matrix.det_fin_two_of]
    push_cast
    rw [haC]
    field_simp
    ring
  rw [isUnit_iff_ne_zero, key]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hdC) haC0)
    (pow_ne_zero _ hy)) (pow_ne_zero _ hc)

/-- If `PmatC(isoLift τ)`'s lower blocks kill `[Z; 1]` then `Z = Φ(τ)`. -/
theorem eq_phiMat_of_bottom (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (τ : TubeSpace (D0 d hd)) {Z : Matrix (Fin 2) (Fin 2) ℂ}
    (hZ : (PmatC hd γ a (isoLift _ a τ)).toBlocks₂₁ * Z +
      (PmatC hd γ a (isoLift _ a τ)).toBlocks₂₂ = 0) : Z = phiMat hd γ a τ := by
  have h := bottom_eq_zero (PmatC_isoLift_mul_phiMat hd γ a ha ha0 τ)
  rw [Matrix.mul_one] at h
  have hC := isUnit_det_PmatC₂₁ (hd := hd) ha ha0.ne' (v := isoLift _ a τ) one_ne_zero
  have hCu : IsUnit (PmatC hd γ a (isoLift _ a τ)).toBlocks₂₁ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hC
  apply hCu.mul_left_cancel
  rw [eq_neg_of_add_eq_zero_left hZ, eq_neg_of_add_eq_zero_left h]

theorem isUnit_det_kappaMatC (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (g : G (D0 d hd) a) : IsUnit ((kappaMatR ha ha0 g).map ((↑) : ℝ → ℂ)).det := by
  set u := evenUnit g
  have h0 : IsUnit (coordMat d (kappa hd.ne ha ha0 (u : even (formMtilde (D0 d hd) a)))).det := by
    apply Matrix.isUnit_det_of_right_inverse
      (B := coordMat d (kappa hd.ne ha ha0 ((u⁻¹ : (even (formMtilde (D0 d hd) a))ˣ) :
        even (formMtilde (D0 d hd) a))))
    rw [← coordMat_mul, ← map_mul, Units.mul_inv, map_one, coordMat_one]
  rw [kappaMatR_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact h0.map _

/-- The `y`-coordinate of `g_ℂ (isoLift τ)` is nonzero for an isometry `g` and `τ` in the tube. -/
theorem complexify_isoLift_y_ne_zero (g : isometryGroup (realFormMtilde (D0 d hd) a))
    {τ : TubeSpace (D0 d hd)} (hτ : τ ∈ tubeSet (D0 d hd) a) :
    (complexify _ ((g : RealMtilde (D0 d hd) ≃ₗ[ℝ] RealMtilde (D0 d hd)) :
      RealMtilde (D0 d hd) →ₗ[ℝ] RealMtilde (D0 d hd)) (isoLift _ a τ)).1.1.1 ≠ 0 := by
  rw [complexify_isoLift]
  exact yPair_ne_zero _ a _ (OrientedPositivePlanes.mapFrame _ g (tubeFrame _ a ⟨τ, hτ⟩)).2

/-- **Steps (c), (d)**, for any real linear `L` whose complexification satisfies the identity
of step (b) with an invertible matrix `M`: `Φ(L · τ) = M · Φ(τ)`. -/
theorem phiMat_tubeAction (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (L : RealMtilde (D0 d hd) →ₗ[ℝ] RealMtilde (D0 d hd))
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (Yc : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (hY : ∀ v : MtildeC (D0 d hd),
      PmatC hd γ a (complexify _ L v) * M.map ((↑) : ℝ → ℂ) = Yc * PmatC hd γ a v)
    (hM : IsUnit (M.map ((↑) : ℝ → ℂ)).det) (τ : TubeSpace (D0 d hd))
    (hlam : (complexify _ L (isoLift _ a τ)).1.1.1 ≠ 0) :
    phiMat hd γ a (tubeAction _ a L τ) = TauCeti.siegelAction M (phiMat hd γ a τ) := by
  -- `M [Z; 1] = [num; fac]`
  have hN : M.map ((↑) : ℝ → ℂ) * Matrix.fromRows (phiMat hd γ a τ) (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.fromRows (TauCeti.siegelNumerator M (phiMat hd γ a τ))
        (TauCeti.siegelFactor M (phiMat hd γ a τ)) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (M.map ((↑) : ℝ → ℂ))]
    rw [fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one, TauCeti.siegelNumerator_def,
      TauCeti.siegelFactor_def]
  have h1 : PmatC hd γ a (complexify _ L (isoLift _ a τ)) *
      (M.map ((↑) : ℝ → ℂ) * Matrix.fromRows (phiMat hd γ a τ) (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    rw [← Matrix.mul_assoc, hY, Matrix.mul_assoc, PmatC_isoLift_mul_phiMat hd γ a ha ha0,
      Matrix.mul_zero]
  have h2 : PmatC hd γ a ((complexify _ L (isoLift _ a τ)).1.1.1⁻¹ • complexify _ L (isoLift _ a τ)) *
      Matrix.fromRows (TauCeti.siegelNumerator M (phiMat hd γ a τ))
        (TauCeti.siegelFactor M (phiMat hd γ a τ)) = 0 := by
    rw [← hN, PmatC_smul, Matrix.smul_mul, h1, smul_zero]
  generalize hv : (complexify _ L (isoLift _ a τ)).1.1.1⁻¹ • complexify _ L (isoLift _ a τ) = v
    at h2
  generalize hnum : TauCeti.siegelNumerator M (phiMat hd γ a τ) = num at h2 hN
  generalize hfac : TauCeti.siegelFactor M (phiMat hd γ a τ) = fac at h2 hN
  have hbot := bottom_eq_zero h2
  have hvy : v.1.1.1 = 1 := by
    rw [← hv]
    show (complexify _ L (isoLift _ a τ)).1.1.1⁻¹ * (complexify _ L (isoLift _ a τ)).1.1.1 = 1
    exact inv_mul_cancel₀ hlam
  have hCv : IsUnit (PmatC hd γ a v).toBlocks₂₁.det :=
    isUnit_det_PmatC₂₁ ha ha0.ne' (by rw [hvy]; exact one_ne_zero)
  -- the automorphy factor is invertible
  have hfacU : IsUnit fac.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hnumu : num *ᵥ u = 0 := by
      apply eq_zero_of_mulVec hCv
      have := congrArg (· *ᵥ u) hbot
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero, add_zero,
        Matrix.zero_mulVec] at this
      exact this
    have hNu : M.map ((↑) : ℝ → ℂ) *ᵥ (Matrix.fromRows (phiMat hd γ a τ) (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) = 0 := by
      rw [Matrix.mulVec_mulVec, hN, fromRows_mulVec', hnumu, hu]
      ext i; rcases i with i | i <;> rfl
    have := eq_zero_of_mulVec hM hNu
    rw [fromRows_mulVec', Matrix.one_mulVec] at this
    exact hu0 (funext fun i => congrFun this (Sum.inr i))
  -- `C (num fac⁻¹) + D = 0`
  have hbot' : (PmatC hd γ a v).toBlocks₂₁ * (num * fac⁻¹) + (PmatC hd γ a v).toBlocks₂₂ = 0 := by
    have := congrArg (· * fac⁻¹) hbot
    simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc] at this
    rwa [Matrix.mul_nonsing_inv _ hfacU, Matrix.mul_one] at this
  have hC : (PmatC hd γ a (isoLift _ a (tubeAction _ a L τ))).toBlocks₂₁ =
      (PmatC hd γ a v).toBlocks₂₁ := PmatC_toBlocks₂₁_congr (by rw [hvy]; rfl)
  have hD : (PmatC hd γ a (isoLift _ a (tubeAction _ a L τ))).toBlocks₂₂ =
      (PmatC hd γ a v).toBlocks₂₂ := by
    subst hv
    exact PmatC_toBlocks₂₂_congr rfl rfl rfl
  rw [TauCeti.siegelAction_def, hnum, hfac]
  exact (eq_phiMat_of_bottom (Z := num * fac⁻¹) ha ha0 (tubeAction _ a L τ)
    (by rw [hC, hD]; exact hbot')).symm

/-- **`Φ(g x) = κ(g) · Φ(x)`** for `g ∈ G(ℚ)`, acting on `𝒟` through `ratIso` and on `M₂(ℂ)` by
Tau Ceti's `siegelAction` of the real matrix of `κ(g)` in symplectic coordinates. -/
theorem periodMap_ratIso_smul (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (g : G (D0 d hd) a) (x : RealDomain (D0 d hd) a) :
    periodMap hd γ a (ShimuraComplex.ratIso (D0 d hd) a ha0.ne' g • x) =
      TauCeti.siegelAction (kappaMatR ha ha0.ne' g) (periodMap hd γ a x) := by
  obtain ⟨Yc, hY⟩ := PmatC_complexify (γ := γ) ha ha0.ne' g
  rw [periodMap, domainChart_smul, periodMap]
  exact phiMat_tubeAction ha ha0 _ _ Yc hY (isUnit_det_kappaMatC ha ha0.ne' g) _
    (complexify_isoLift_y_ne_zero _ (domainChart_mem _ a x))

end Equivariance

/-! ### `κ(Γ_N)` acts on `𝔥₂` through Tau Ceti's `GSp⁺₄(ℝ)` -/

section Symplectic

variable {d : ℤ}

theorem matrix_eq_of_forall_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℚ} (h : ∀ p q, p ⬝ᵥ (A *ᵥ q) = p ⬝ᵥ (B *ᵥ q)) : A = B := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single_one, single_one_dotProduct] using this

/-- **The matrix of a `b₀`-similitude is a similitude of `Matrix.J`** (`b0_eq_coord`). -/
theorem coordMat_symplectic (hd0 : d ≠ 0) {X : Module.End ℚ (Sd d)} {ν : ℚ}
    (hX : ∀ s t, b0 d (X s) (X t) = ν * b0 d s t) :
    (coordMat d X)ᵀ * Matrix.J (Fin 2) ℚ * coordMat d X = ν • Matrix.J (Fin 2) ℚ := by
  apply matrix_eq_of_forall_dotProduct
  intro p q
  obtain ⟨s, rfl⟩ := (coord d).surjective p
  obtain ⟨t, rfl⟩ := (coord d).surjective q
  have h := hX s t
  rw [b0_eq_coord d hd0, b0_eq_coord d hd0, ← coordMat_mulVec, ← coordMat_mulVec] at h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, h, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem J_map_real : (Matrix.J (Fin 2) ℚ).map (Rat.castHom ℝ) = Matrix.J (Fin 2) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;>
    (try split_ifs) <;> simp_all

theorem coordMat_symplectic_real (hd0 : d ≠ 0) {X : Module.End ℚ (Sd d)} {ν : ℚ}
    (hX : ∀ s t, b0 d (X s) (X t) = ν * b0 d s t) :
    ((coordMat d X).map (Rat.castHom ℝ))ᵀ * Matrix.J (Fin 2) ℝ * (coordMat d X).map (Rat.castHom ℝ) =
      (ν : ℝ) • Matrix.J (Fin 2) ℝ := by
  calc ((coordMat d X).map (Rat.castHom ℝ))ᵀ * Matrix.J (Fin 2) ℝ *
        (coordMat d X).map (Rat.castHom ℝ)
      = ((coordMat d X)ᵀ * Matrix.J (Fin 2) ℚ * coordMat d X).map (Rat.castHom ℝ) := by
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, J_map_real]
    _ = (ν • Matrix.J (Fin 2) ℚ).map (Rat.castHom ℝ) := by rw [coordMat_symplectic hd0 hX]
    _ = (ν : ℝ) • Matrix.J (Fin 2) ℝ := by
        rw [← J_map_real]; ext i j; simp

theorem matR_mem_GSpPos (hd0 : d ≠ 0) {N : ℕ} {X : (Module.End ℚ (Sd d))ˣ}
    (hX : X ∈ GammaSp d N) : matR d X ∈ TauCeti.GSpPos (Fin 2) ℝ := by
  rw [TauCeti.GSpPos.mem_iff']
  refine ⟨1, one_pos, ?_⟩
  rw [coe_matR, coordMat_symplectic_real hd0 (ν := 1) (fun s t => by rw [hX.1, one_mul])]
  simp

variable (hd0 : d ≠ 0)

/-- `Γ_N → GSp⁺₄(ℝ)`, `X ↦` its matrix in symplectic coordinates. -/
def gammaNToGSpPos (N : ℕ) : GammaNSub d hd0 N →* TauCeti.GSpPos (Fin 2) ℝ :=
  ((matR d).comp (GammaNSub d hd0 N).subtype).codRestrict _
    (fun X => matR_mem_GSpPos hd0 ((mem_GammaNSub hd0 X.1).1 X.2).1)

/-- **`Γ_N` acts on `𝔥₂`** through `GSp⁺₄(ℝ)` (Tau Ceti's fractional linear action). -/
noncomputable instance gammaNMulAction (N : ℕ) :
    MulAction (GammaNSub d hd0 N) (TauCeti.SiegelUpperHalfSpace 2) :=
  MulAction.compHom _ (gammaNToGSpPos hd0 N)

theorem coe_gammaN_smul {N : ℕ} (X : GammaNSub d hd0 N) (Ω : TauCeti.SiegelUpperHalfSpace 2) :
    ((X • Ω : TauCeti.SiegelUpperHalfSpace 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      TauCeti.siegelAction
        ((matR d X.1 : GL (Fin 2 ⊕ Fin 2) ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) Ω := rfl

end Symplectic

/-! ### `Φ : 𝒟⁺ ≃ₜ 𝔥₂` -/

section Homeo

variable {d : ℤ} (hd : d < 0) (γ : Kd d) (a : ℚ)

/-- The inverse of `phiMat`, as a tube point. -/
def periodInvTube (Ω : Matrix (Fin 2) (Fin 2) ℂ) : TubeSpace (D0 d hd) :=
  (((phiInvForm ((kGT d a : ℝ) : ℂ) ((a : ℝ) : ℂ) ((d : ℝ) : ℂ) ((γ.re : ℝ) : ℂ) ((γ.im : ℝ) : ℂ)
      Ω).1,
    fun _ => (phiInvForm ((kGT d a : ℝ) : ℂ) ((a : ℝ) : ℂ) ((d : ℝ) : ℂ) ((γ.re : ℝ) : ℂ)
      ((γ.im : ℝ) : ℂ) Ω).2.1),
    (phiInvForm ((kGT d a : ℝ) : ℂ) ((a : ℝ) : ℂ) ((d : ℝ) : ℂ) ((γ.re : ℝ) : ℂ)
      ((γ.im : ℝ) : ℂ) Ω).2.2)

theorem continuous_periodInvTube : Continuous (periodInvTube hd γ a) := by
  have hF : Continuous (phiInvForm ((kGT d a : ℝ) : ℂ) ((a : ℝ) : ℂ) ((d : ℝ) : ℂ)
      ((γ.re : ℝ) : ℂ) ((γ.im : ℝ) : ℂ)) := by
    unfold phiInvForm; fun_prop
  unfold periodInvTube; fun_prop

theorem continuous_phiMat : Continuous (phiMat hd γ a) :=
  (phiLin hd γ a).continuous_of_finiteDimensional

theorem continuous_periodMap : Continuous (periodMap hd γ a) :=
  (continuous_phiMat hd γ a).comp (continuous_domainChart _ a)

variable {γ a}

theorem phiMat_periodInvTube (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    {Ω : Matrix (Fin 2) (Fin 2) ℂ} (hΩ : Ωᵀ = Ω) : phiMat hd γ a (periodInvTube hd γ a Ω) = Ω := by
  have hk : ((kGT d a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (kGT_pos ha0).ne'
  have hdC : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hdR hd).ne
  have haC0 : ((a : ℝ) : ℂ) ≠ 0 := by
    have : (a : ℝ) ≠ 0 := by exact_mod_cast ha0.ne'
    exact_mod_cast this
  have haC : ((a : ℝ) : ℂ) = ((γ.re : ℝ) : ℂ) ^ 2 - ((d : ℝ) : ℂ) * ((γ.im : ℝ) : ℂ) ^ 2 := by
    rw [haR ha]; push_cast; ring
  have hΩ10 : Ω 1 0 = Ω 0 1 := by
    have := congrFun (congrFun hΩ 0) 1; simpa using this
  exact phiForm_phiInvForm hk hdC haC0 haC hΩ10

theorem periodInvTube_mem (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    {Ω : Matrix (Fin 2) (Fin 2) ℂ} (hΩ : Ω ∈ siegelPM) :
    periodInvTube hd γ a Ω ∈ tubeSet (D0 d hd) a := by
  have hsym : Ωᵀ = Ω := by rcases hΩ with h | h; exacts [h.1, h.1]
  have hτ := phiMat_periodInvTube hd ha ha0 hsym
  have hdet : 0 < (Ω.map Complex.im).det := by
    rcases hΩ with h | h
    · exact h.2.det_pos
    · have := h.2.det_pos
      rwa [Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul] at this
  show 0 < lorentzForm (D0 d hd) a (imT _ (periodInvTube hd γ a Ω))
  rw [← hτ, phiMat_map_im, det_phiMatR hd ha ha0] at hdet
  have hc : 0 < kGT d a ^ 2 * a / -(d : ℝ) := by
    have h1 := kGT_pos (d := d) ha0
    have h2 : 0 < -(d : ℝ) := by linarith [hdR hd]
    have h3 : (0 : ℝ) < a := by exact_mod_cast ha0
    exact div_pos (by positivity) h2
  exact (pos_iff_pos_of_mul_pos hdet).mp hc

/-- `Φ` on `𝒟⁺`. -/
def periodPlusFun (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (x : domainPlusOpens (D0 d hd) a) : TauCeti.SiegelUpperHalfSpace 2 :=
  ⟨periodMap hd γ a x.1, (periodMap_mem_siegel_iff hd ha ha0 x.1).mpr x.2⟩

theorem periodPlusInv_mem (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (Ω : TauCeti.SiegelUpperHalfSpace 2) :
    tubeToDomain _ a ⟨periodInvTube hd γ a Ω, periodInvTube_mem hd ha ha0 (Or.inl Ω.2)⟩ ∈
      domainPlusOpens (D0 d hd) a := by
  show _ ∈ domainPlus _ a
  rw [← periodMap_mem_siegel_iff hd ha ha0, periodMap, domainChart_tubeToDomain,
    phiMat_periodInvTube hd ha ha0 Ω.2.1]
  exact Ω.2

/-- The inverse of `Φ` on `𝔥₂`. -/
def periodPlusInv (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (Ω : TauCeti.SiegelUpperHalfSpace 2) : domainPlusOpens (D0 d hd) a :=
  ⟨tubeToDomain _ a ⟨periodInvTube hd γ a Ω, periodInvTube_mem hd ha ha0 (Or.inl Ω.2)⟩,
    periodPlusInv_mem hd ha ha0 Ω⟩

theorem periodPlusInv_left (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (x : domainPlusOpens (D0 d hd) a) :
    periodPlusInv hd ha ha0 (periodPlusFun hd ha ha0 x) = x := by
  apply Subtype.ext
  apply periodMap_injective hd ha ha0
  show phiMat hd γ a (domainChart _ a (tubeToDomain _ a _)) = periodMap hd γ a x.1
  rw [domainChart_tubeToDomain]
  exact phiMat_periodInvTube hd ha ha0 (phiMat_transpose hd γ a _)

theorem periodPlusInv_right (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (Ω : TauCeti.SiegelUpperHalfSpace 2) :
    periodPlusFun hd ha ha0 (periodPlusInv hd ha ha0 Ω) = Ω := by
  apply Subtype.ext
  show phiMat hd γ a (domainChart _ a (tubeToDomain _ a _)) = Ω
  rw [domainChart_tubeToDomain]
  exact phiMat_periodInvTube hd ha ha0 Ω.2.1

/-- **`Φ : 𝒟⁺ ≃ₜ 𝔥₂`**, a homeomorphism. -/
def periodHomeomorphPlus (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a) :
    domainPlusOpens (D0 d hd) a ≃ₜ TauCeti.SiegelUpperHalfSpace 2 where
  toFun := periodPlusFun hd ha ha0
  invFun := periodPlusInv hd ha ha0
  left_inv := periodPlusInv_left hd ha ha0
  right_inv := periodPlusInv_right hd ha ha0
  continuous_toFun :=
    ((continuous_periodMap hd γ a).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((continuous_tubeToDomain _ a).comp
      (((continuous_periodInvTube hd γ a).comp continuous_subtypeVal).subtype_mk _)).subtype_mk _

theorem coe_periodHomeomorphPlus (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (x : domainPlusOpens (D0 d hd) a) :
    ((periodHomeomorphPlus hd ha ha0 x : TauCeti.SiegelUpperHalfSpace 2) :
      Matrix (Fin 2) (Fin 2) ℂ) = periodMap hd γ a x.1 := rfl

end Homeo

/-! ### Holomorphy of `Φ` -/

section Holo

open scoped ContDiff Manifold

variable {d : ℤ} (hd : d < 0) (γ : Kd d) (a : ℚ)

/-- `τ ↦ (Φ(τ)_{ij})_{i ≤ j}`, the period map in Tau Ceti's coordinates on `𝔥₂`: `ℂ`-linear. -/
def phiEntries : TubeSpace (D0 d hd) →ₗ[ℂ] TauCeti.SiegelUpperHalfSpace.Coordinates 2 where
  toFun τ := Matrix.upperEntries (phiMat hd γ a τ)
  map_add' τ τ' := by
    funext ij
    simp only [Matrix.upperEntries, Pi.add_apply]
    rw [← phiLin_apply, map_add]; rfl
  map_smul' c τ := by
    funext ij
    simp only [Matrix.upperEntries, Pi.smul_apply, RingHom.id_apply]
    rw [← phiLin_apply, map_smul]; rfl

variable {γ a}

/-- The tube-domain manifold structure of `𝒟`, for the datum `D0` (instance search does not see
through the `abbrev`s `D0`, `quadDatum`). -/
noncomputable instance instChartedSpaceD0 [Fact (0 < a)] :
    ChartedSpace (TubeSpace (D0 d hd)) (RealDomain (D0 d hd) a) :=
  instChartedSpaceRealDomain (D0 d hd) a

instance instIsManifoldD0 [Fact (0 < a)] :
    IsManifold 𝓘(ℂ, TubeSpace (D0 d hd)) ω (RealDomain (D0 d hd) a) :=
  instIsManifoldRealDomain (D0 d hd) a

/-- **`Φ : 𝒟⁺ → 𝔥₂` is holomorphic** for the tube-domain manifold structure on `𝒟⁺`
(`DomainComplex.lean`) and Tau Ceti's manifold structure on `𝔥₂`. -/
theorem contMDiff_periodHomeomorphPlus [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : 0 < a) :
    ContMDiff 𝓘(ℂ, TubeSpace (D0 d hd)) 𝓘(ℂ, TauCeti.SiegelUpperHalfSpace.Coordinates 2) ω
      (periodHomeomorphPlus hd ha ha0) := by
  apply TauCeti.SiegelUpperHalfSpace.contMDiff_of_contMDiff_upperEntries
  have h1 : ContMDiff 𝓘(ℂ, TubeSpace (D0 d hd)) 𝓘(ℂ, TubeSpace (D0 d hd)) ω
      (fun x : domainPlusOpens (D0 d hd) a => domainChart _ a x.1) :=
    (contMDiff_isOpenEmbedding (isOpenEmbedding_domainChart _ a)).comp contMDiff_subtypeVal
  have h2 : ContDiff ℂ ω (phiEntries hd γ a) :=
    (LinearMap.toContinuousLinearMap (phiEntries hd γ a)).contDiff
  exact h2.comp_contMDiff h1

/-- The entries of the symmetric matrix with given upper-triangular coordinates are analytic
(here: `ℂ`-linear) functions of the coordinates. -/
theorem contDiff_ofUpperEntries_apply (i j : Fin 2) :
    ContDiff ℂ ω (fun u : TauCeti.SiegelUpperHalfSpace.Coordinates 2 =>
      Matrix.ofUpperEntries u i j) := by
  simp only [Matrix.ofUpperEntries_apply]
  split_ifs
  · exact contDiff_pi.1 contDiff_id _
  · exact contDiff_pi.1 contDiff_id _

variable (γ a) in
/-- `Φ⁻¹` in Tau Ceti's coordinates on `𝔥₂` and the tube coordinates on `𝒟`. -/
def periodInvCoord (u : TauCeti.SiegelUpperHalfSpace.Coordinates 2) : TubeSpace (D0 d hd) :=
  periodInvTube hd γ a (Matrix.ofUpperEntries u)

variable (γ a) in
theorem contDiff_periodInvCoord : ContDiff ℂ ω (periodInvCoord hd γ a) := by
  have h00 := contDiff_ofUpperEntries_apply 0 0
  have h01 := contDiff_ofUpperEntries_apply 0 1
  have h11 := contDiff_ofUpperEntries_apply 1 1
  have hr : ContDiff ℂ ω (fun u : TauCeti.SiegelUpperHalfSpace.Coordinates 2 =>
      (phiInvForm ((kGT d a : ℝ) : ℂ) ((a : ℝ) : ℂ) ((d : ℝ) : ℂ) ((γ.re : ℝ) : ℂ)
        ((γ.im : ℝ) : ℂ) (Matrix.ofUpperEntries u)).1) := by
    unfold phiInvForm; fun_prop
  have hw : ContDiff ℂ ω (fun u : TauCeti.SiegelUpperHalfSpace.Coordinates 2 =>
      (phiInvForm ((kGT d a : ℝ) : ℂ) ((a : ℝ) : ℂ) ((d : ℝ) : ℂ) ((γ.re : ℝ) : ℂ)
        ((γ.im : ℝ) : ℂ) (Matrix.ofUpperEntries u)).2.1) := by
    unfold phiInvForm; fun_prop
  have ht : ContDiff ℂ ω (fun u : TauCeti.SiegelUpperHalfSpace.Coordinates 2 =>
      (phiInvForm ((kGT d a : ℝ) : ℂ) ((a : ℝ) : ℂ) ((d : ℝ) : ℂ) ((γ.re : ℝ) : ℂ)
        ((γ.im : ℝ) : ℂ) (Matrix.ofUpperEntries u)).2.2) := by
    unfold phiInvForm; fun_prop
  exact (hr.prodMk (contDiff_pi.2 fun _ => hw)).prodMk ht

/-- **`Φ⁻¹ : 𝔥₂ → 𝒟⁺` is holomorphic**, for Tau Ceti's manifold structure on `𝔥₂` and the
tube-domain structure on `𝒟⁺`: in the global charts it is the `ℂ`-linear map
`periodInvCoord`. -/
theorem contMDiff_periodPlusInv [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : 0 < a) :
    ContMDiff 𝓘(ℂ, TauCeti.SiegelUpperHalfSpace.Coordinates 2) 𝓘(ℂ, TubeSpace (D0 d hd)) ω
      (periodPlusInv hd ha ha0) := by
  refine (RealLocus.contMDiff_subtypeVal_comp_iff (domainPlusOpens (D0 d hd) a) _).mp ?_
  apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_domainChart _ a)
  refine TauCeti.SiegelUpperHalfSpace.contMDiff_of_contDiffAt (periodInvCoord hd γ a)
    (fun _ => (contDiff_periodInvCoord hd γ a).contDiffAt) fun Ω => ?_
  show domainChart _ a (tubeToDomain _ a _) = _
  rw [domainChart_tubeToDomain, periodInvCoord,
    TauCeti.SiegelUpperHalfSpace.ofUpperEntries_upperEntries_coe]

/-- **Theorem 1.4(1), domain part: `Φ : 𝒟⁺ ≅ 𝔥₂` is a biholomorphism** — holomorphic with
holomorphic inverse, for the tube-domain complex structure on `𝒟⁺` (`DomainComplex.lean`) and
Tau Ceti's complex structure on the Siegel upper half space `𝔥₂`. Its underlying homeomorphism
is `periodHomeomorphPlus` (`coe_periodBiholomorphPlus`). -/
noncomputable def periodBiholomorphPlus [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : 0 < a) :
    Diffeomorph 𝓘(ℂ, TubeSpace (D0 d hd)) 𝓘(ℂ, TauCeti.SiegelUpperHalfSpace.Coordinates 2)
      (domainPlusOpens (D0 d hd) a) (TauCeti.SiegelUpperHalfSpace 2) ω where
  toEquiv := (periodHomeomorphPlus hd ha ha0).toEquiv
  contMDiff_toFun := contMDiff_periodHomeomorphPlus hd ha ha0
  contMDiff_invFun := contMDiff_periodPlusInv hd ha ha0

theorem coe_periodBiholomorphPlus [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : 0 < a) : ⇑(periodBiholomorphPlus hd ha ha0) = ⇑(periodHomeomorphPlus hd ha ha0) :=
  rfl

theorem coe_periodBiholomorphPlus_symm [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : 0 < a) :
    ⇑(periodBiholomorphPlus hd ha ha0).symm = ⇑(periodHomeomorphPlus hd ha ha0).symm :=
  rfl

theorem toHomeomorph_periodBiholomorphPlus [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : 0 < a) :
    (periodBiholomorphPlus hd ha ha0).toHomeomorph = periodHomeomorphPlus hd ha ha0 :=
  rfl

end Holo

end RealLocus.GT

/-! ### Descending an equivariant homeomorphism to orbit spaces -/

namespace RealLocus.Rohlfs.RohlfsData

section Transport

variable {Δ X Δ' X' : Type*} [Group Δ] [MulAction Δ X] [Group Δ'] [MulAction Δ' X']
  [TopologicalSpace X] [TopologicalSpace X'] (φ : Δ ≃* Δ') (Ψ : X ≃ₜ X')
  (hΨ : ∀ (δ : Δ) x, Ψ (δ • x) = φ δ • Ψ x)

include hΨ in
theorem symm_smul_of_equivariant (δ' : Δ') (x' : X') :
    Ψ.symm (δ' • x') = φ.symm δ' • Ψ.symm x' := by
  apply Ψ.injective
  rw [hΨ, Ψ.apply_symm_apply, Ψ.apply_symm_apply, MulEquiv.apply_symm_apply]

include hΨ in
/-- An equivariant homeomorphism descends to the orbit spaces. -/
def quotHomeomorph : Quot' Δ X ≃ₜ Quot' Δ' X' where
  toFun := Quotient.map' Ψ (by rintro x y ⟨δ, rfl⟩; exact ⟨φ δ, (hΨ δ y).symm⟩)
  invFun := Quotient.map' Ψ.symm (by
    rintro x y ⟨δ, rfl⟩; exact ⟨φ.symm δ, (symm_smul_of_equivariant φ Ψ hΨ δ y).symm⟩)
  left_inv q := Quotient.inductionOn' q fun x => by
    simp only [Quotient.map'_mk'', Homeomorph.symm_apply_apply]
  right_inv q := Quotient.inductionOn' q fun x => by
    simp only [Quotient.map'_mk'', Homeomorph.apply_symm_apply]
  continuous_toFun := Ψ.continuous.quotient_map' _
  continuous_invFun := Ψ.symm.continuous.quotient_map' _

theorem quotHomeomorph_qmk (x : X) : quotHomeomorph φ Ψ hΨ (qmk Δ x) = qmk Δ' (Ψ x) := rfl

variable (S : RohlfsData Δ X) (S' : RohlfsData Δ' X') (hφ : ∀ δ, φ (S.θ δ) = S'.θ (φ δ))
  (hτ : ∀ x, Ψ (S.τ x) = S'.τ (Ψ x))

include hτ in
/-- The descended homeomorphism intertwines `τ̄` and `τ̄'`. -/
theorem quotHomeomorph_tauBar (q : Quot' Δ X) :
    quotHomeomorph φ Ψ hΨ (S.tauBar q) = S'.tauBar (quotHomeomorph φ Ψ hΨ q) :=
  Quotient.inductionOn' q fun x => congrArg (qmk Δ') (hτ x)

include hφ hτ in
/-- The image of `X^(γ)` in `Δ \ X` goes to the image of `X'^(φ γ)`. -/
theorem image_piece (γ : Δ) : quotHomeomorph φ Ψ hΨ '' S.piece γ = S'.piece (φ γ) := by
  rw [RohlfsData.piece, RohlfsData.piece,
    ← RohlfsData.image_twistedFixed S S' φ hφ Ψ.toEquiv hΨ hτ γ, Set.image_image, Set.image_image] <;>
    rfl

include hφ hτ in
/-- **The Rohlfs decompositions correspond class by class.** -/
theorem image_classPiece (c : S.H1) :
    quotHomeomorph φ Ψ hΨ '' S.classPiece c = S'.classPiece (S.H1Equiv S' φ hφ c) := by
  induction c using Quotient.inductionOn with
  | h γ => exact image_piece φ Ψ hΨ S S' hφ hτ γ.1

end Transport

end RealLocus.Rohlfs.RohlfsData

namespace RealLocus.GT

open QuadraticAlgebra CliffordAlgebra RealLocus.Concrete Matrix RealLocus.Rohlfs

/-! ### Descent: `Γ_K \ 𝒟⁺ ≃ₜ Γ_N \ 𝔥₂` -/

section Descent

variable {d : ℤ} {hd : d < 0} {γ : Kd d} {a : ℚ}

/-- `Φ(g x) = κ(g) · Φ(x)` on `𝒟⁺`, for `g ∈ Γ_K`. -/
theorem periodMap_GammaK_smul_mem (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a) {N : ℕ}
    (g : GammaKSub (hd := hd) ha ha0.ne' N) (x : domainPlusOpens (D0 d hd) a) :
    ShimuraComplex.ratIso (D0 d hd) a ha0.ne' g.1 • x.1 ∈ domainPlusOpens (D0 d hd) a := by
  have hk : ((kappaG ha ha0.ne' g.1 : GSp d) : (Module.End ℚ (Sd d))ˣ) ∈ GammaNSub d hd.ne N :=
    g.2
  show _ ∈ domainPlus _ a
  rw [← periodMap_mem_siegel_iff hd ha ha0, periodMap_ratIso_smul ha ha0]
  exact TauCeti.SiegelUpperHalfSpace.siegelAction_mem_of_mem_GSpPos
    (matR_mem_GSpPos hd.ne ((mem_GammaNSub hd.ne _).1 hk).1)
    ((periodMap_mem_siegel_iff hd ha ha0 x.1).mpr x.2)

/-- **`Γ_K` acts on `𝒟⁺`** through `ratIso`. -/
noncomputable instance gammaKMulAction [hpos : Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) (N : ℕ) :
    MulAction (GammaKSub (hd := hd) ha ha0 N) (domainPlusOpens (D0 d hd) a) where
  smul g x := ⟨ShimuraComplex.ratIso (D0 d hd) a ha0 g.1 • x.1,
    periodMap_GammaK_smul_mem ha hpos.out g x⟩
  one_smul x := Subtype.ext (by
    show ShimuraComplex.ratIso (D0 d hd) a ha0 (1 : G (D0 d hd) a) • x.1 = x.1
    rw [map_one, one_smul])
  mul_smul g h x := Subtype.ext (by
    show ShimuraComplex.ratIso (D0 d hd) a ha0 (g.1 * h.1) • x.1 =
      ShimuraComplex.ratIso (D0 d hd) a ha0 g.1 • ShimuraComplex.ratIso (D0 d hd) a ha0 h.1 • x.1
    rw [map_mul, mul_smul])

theorem coe_gammaK_smul [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) {N : ℕ}
    (g : GammaKSub (hd := hd) ha ha0 N) (x : domainPlusOpens (D0 d hd) a) :
    ((g • x : domainPlusOpens (D0 d hd) a) : RealDomain (D0 d hd) a) =
      ShimuraComplex.ratIso (D0 d hd) a ha0 g.1 • x.1 := rfl

/-- **`Φ` is `κ`-equivariant on `𝒟⁺`**: `Φ(g x) = κ(g) Φ(x)` for `g ∈ Γ_K`. -/
theorem periodHomeomorphPlus_smul [hpos : Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) {N : ℕ} (g : GammaKSub (hd := hd) ha ha0 N) (x : domainPlusOpens (D0 d hd) a) :
    periodHomeomorphPlus hd ha hpos.out (g • x) =
      kappaGammaHom ha ha0 N g • periodHomeomorphPlus hd ha hpos.out x := by
  apply Subtype.ext
  rw [coe_gammaN_smul, coe_periodHomeomorphPlus, coe_periodHomeomorphPlus, coe_gammaK_smul,
    periodMap_ratIso_smul ha hpos.out]
  rfl

/-- `σ_𝒟` on `𝒟⁺`. -/
def sigmaPlus (x : domainPlusOpens (D0 d hd) a) : domainPlusOpens (D0 d hd) a :=
  ⟨sigmaD _ a x.1, (sigmaD_mem_domainPlus_iff _ a x.1).mpr x.2⟩

/-- `τ_GT` on `𝔥₂`. -/
def tauPlus (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a) (Ω : TauCeti.SiegelUpperHalfSpace 2) :
    TauCeti.SiegelUpperHalfSpace 2 :=
  ⟨tauGTMat d Ω, tauGTMat_mem hd ha ha0 Ω.2⟩

theorem periodHomeomorphPlus_sigmaPlus (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : 0 < a)
    (x : domainPlusOpens (D0 d hd) a) :
    periodHomeomorphPlus hd ha ha0 (sigmaPlus x) =
      tauPlus (hd := hd) ha ha0 (periodHomeomorphPlus hd ha ha0 x) :=
  Subtype.ext (periodMap_sigmaD hd x.1)

/-- `(Γ_K, Ad e)` acting on `(𝒟⁺, σ_𝒟)`, as Rohlfs data. -/
def rohlfsKPlus [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) :
    RohlfsData (GammaKSub (hd := hd) ha ha0 N) (domainPlusOpens (D0 d hd) a) where
  θ := conjEK ha ha0 N
  θ_θ g := Subtype.ext (Grading.conjEHom_conjEHom _ ha0 g.1)
  τ := sigmaPlus
  τ_τ x := Subtype.ext (sigmaD_sigmaD _ a x.1)
  τ_smul g x := Subtype.ext (ShimuraComplex.sigmaD_ratIso_smul (D0 d hd) a ha0 g.1 x.1)

/-- `(Γ_N, τ_GT)` acting on `(𝔥₂, τ_GT)`, as Rohlfs data. The compatibility of `τ_GT` with the
action and its involutivity are transported from `𝒟⁺` through `Φ` and `κ`. -/
def rohlfsNPlus [hpos : Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) :
    RohlfsData (GammaNSub d hd.ne N) (TauCeti.SiegelUpperHalfSpace 2) where
  θ := tauGTN hd.ne N
  θ_θ X := Subtype.ext (tauGT_tauGT hd.ne X.1)
  τ := tauPlus (hd := hd) ha hpos.out
  τ_τ Ω := by
    obtain ⟨x, rfl⟩ := (periodHomeomorphPlus hd ha hpos.out).surjective Ω
    rw [← periodHomeomorphPlus_sigmaPlus, ← periodHomeomorphPlus_sigmaPlus]
    exact congrArg _ (Subtype.ext (sigmaD_sigmaD _ a x.1))
  τ_smul X Ω := by
    obtain ⟨g, hg⟩ := (kappaGamma ha ha0 hsf hN).surjective X
    obtain ⟨x, hx⟩ := (periodHomeomorphPlus hd ha hpos.out).surjective Ω
    rw [← hg, ← hx]
    have h1 := periodHomeomorphPlus_smul (hd := hd) ha ha0 g x
    have h2 := periodHomeomorphPlus_smul (hd := hd) ha ha0 (conjEK ha ha0 N g) (sigmaPlus x)
    have h3 := kappaGamma_conjE ha ha0 hsf hN g
    have h4 : sigmaPlus (g • x) = conjEK ha ha0 N g • sigmaPlus x :=
      Subtype.ext (ShimuraComplex.sigmaD_ratIso_smul (D0 d hd) a ha0 g.1 x.1)
    change _ = kappaGamma ha ha0 hsf hN g • _ at h1
    change _ = kappaGamma ha ha0 hsf hN (conjEK ha ha0 N g) • _ at h2
    rw [← h1, ← periodHomeomorphPlus_sigmaPlus, h4, h2, h3, periodHomeomorphPlus_sigmaPlus] <;> rfl

/-- **Theorem 1.4(3), descent**: `Φ` induces a homeomorphism `Γ_K \ 𝒟⁺ ≃ₜ Γ_N \ 𝔥₂`. -/
def descentHomeomorph [hpos : Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) :
    RohlfsData.Quot' (GammaKSub (hd := hd) ha ha0 N) (domainPlusOpens (D0 d hd) a) ≃ₜ
      RohlfsData.Quot' (GammaNSub d hd.ne N) (TauCeti.SiegelUpperHalfSpace 2) :=
  RohlfsData.quotHomeomorph (kappaGamma ha ha0 hsf hN) (periodHomeomorphPlus hd ha hpos.out)
    (periodHomeomorphPlus_smul ha ha0)

/-- The descended map is induced by the biholomorphism `Φ : 𝒟⁺ ≅ 𝔥₂` (`periodBiholomorphPlus`):
`[x] ↦ [Φ x]`. -/
theorem descentHomeomorph_qmk [hpos : Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) (x : domainPlusOpens (D0 d hd) a) :
    descentHomeomorph ha ha0 hsf hN (RohlfsData.qmk (GammaKSub (hd := hd) ha ha0 N) x) =
      RohlfsData.qmk (GammaNSub d hd.ne N) (periodBiholomorphPlus hd ha hpos.out x) :=
  rfl

/-- **The descended map intertwines `σ` and `τ_GT`.** -/
theorem descentHomeomorph_tauBar [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) (q : RohlfsData.Quot' (GammaKSub (hd := hd) ha ha0 N) _) :
    descentHomeomorph ha ha0 hsf hN ((rohlfsKPlus (hd := hd) ha ha0 N).tauBar q) =
      (rohlfsNPlus (hd := hd) ha ha0 hsf hN).tauBar (descentHomeomorph ha ha0 hsf hN q) :=
  RohlfsData.quotHomeomorph_tauBar _ _ _ (rohlfsKPlus (hd := hd) ha ha0 N) (rohlfsNPlus (hd := hd) ha ha0 hsf hN)
    (periodHomeomorphPlus_sigmaPlus ha _) q

/-- `κ : H¹(⟨Ad e⟩, Γ_K) ≃ H¹(⟨τ_GT⟩, Γ_N)` for the Rohlfs data on `𝒟⁺` and `𝔥₂`. -/
def kappaH1Plus [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) :
    (rohlfsKPlus (hd := hd) ha ha0 N).H1 ≃ (rohlfsNPlus (hd := hd) ha ha0 hsf hN).H1 :=
  RohlfsData.H1Equiv _ _ (kappaGamma ha ha0 hsf hN) (kappaGamma_conjE ha ha0 hsf hN)

/-- **Theorem 1.4(3)**: the Rohlfs decompositions of `Fix(σ̄) ⊆ Γ_K \ 𝒟⁺` and
`Fix(τ̄_GT) ⊆ Γ_N \ 𝔥₂` correspond class by class under `Φ` and `κ`. -/
theorem descentHomeomorph_image_classPiece [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0)
    (c : (rohlfsKPlus (hd := hd) ha ha0 N).H1) :
    descentHomeomorph ha ha0 hsf hN '' (rohlfsKPlus (hd := hd) ha ha0 N).classPiece c =
      (rohlfsNPlus (hd := hd) ha ha0 hsf hN).classPiece (kappaH1Plus ha ha0 hsf hN c) :=
  RohlfsData.image_classPiece _ _ _ (rohlfsKPlus (hd := hd) ha ha0 N) (rohlfsNPlus (hd := hd) ha ha0 hsf hN)
    (kappaGamma_conjE ha ha0 hsf hN) (periodHomeomorphPlus_sigmaPlus ha _) c

/-- The twisted fixed sets correspond: `Φ(𝒟⁺^(g)) = 𝔥₂^(κ g)`. -/
theorem image_periodHomeomorphPlus_twistedFixed [hpos : Fact (0 < a)]
    (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0)
    (g : GammaKSub (hd := hd) ha ha0 N) :
    periodHomeomorphPlus hd ha hpos.out '' (rohlfsKPlus (hd := hd) ha ha0 N).twistedFixed g =
      (rohlfsNPlus (hd := hd) ha ha0 hsf hN).twistedFixed (kappaGamma ha ha0 hsf hN g) :=
  RohlfsData.image_twistedFixed (rohlfsKPlus (hd := hd) ha ha0 N)
    (rohlfsNPlus (hd := hd) ha ha0 hsf hN) (kappaGamma ha ha0 hsf hN)
    (kappaGamma_conjE ha ha0 hsf hN) (periodHomeomorphPlus hd ha hpos.out).toEquiv
    (fun g x => periodHomeomorphPlus_smul ha ha0 g x)
    (fun x => periodHomeomorphPlus_sigmaPlus ha hpos.out x) g

end Descent



end RealLocus.GT

end

#print axioms RealLocus.GT.OGT_star
#print axioms RealLocus.GT.periodEquiv
#print axioms RealLocus.GT.periodEquivPlus
#print axioms RealLocus.GT.image_periodMap_domainPlus
#print axioms RealLocus.GT.periodMap_conj
#print axioms RealLocus.GT.periodMap_sigmaD
#print axioms RealLocus.GT.phiLin
#print axioms RealLocus.GT.image_periodMap_fixed
#print axioms RealLocus.GT.tauGTMat_mem
#print axioms RealLocus.GT.b0_eq_coord
#print axioms RealLocus.GT.coordMat_J
#print axioms RealLocus.GT.Jblock_eq
#print axioms RealLocus.GT.coordMat_hP'
#print axioms RealLocus.GT.PmatC_isoLift_mul_phiMat
#print axioms RealLocus.Rohlfs.RohlfsData.H1Equiv
#print axioms RealLocus.Rohlfs.RohlfsData.image_twistedFixed
#print axioms RealLocus.GT.kappaGamma
#print axioms RealLocus.GT.kappaGamma_conjE
#print axioms RealLocus.GT.kappaH1
#print axioms RealLocus.GT.map_kappa_twistedCentralizer
#print axioms RealLocus.GT.P'_vectorAdjoint
#print axioms RealLocus.GT.PmatC_complexify
#print axioms RealLocus.GT.periodMap_ratIso_smul
#print axioms RealLocus.GT.coordMat_symplectic_real
#print axioms RealLocus.GT.periodHomeomorphPlus
#print axioms RealLocus.GT.contMDiff_periodHomeomorphPlus
#print axioms RealLocus.GT.contMDiff_periodPlusInv
#print axioms RealLocus.GT.periodBiholomorphPlus
#print axioms RealLocus.GT.descentHomeomorph_qmk
#print axioms RealLocus.GT.periodHomeomorphPlus_smul
#print axioms RealLocus.GT.rohlfsNPlus
#print axioms RealLocus.GT.descentHomeomorph
#print axioms RealLocus.GT.descentHomeomorph_tauBar
#print axioms RealLocus.GT.kappaH1Plus
#print axioms RealLocus.GT.descentHomeomorph_image_classPiece
#print axioms RealLocus.GT.image_periodHomeomorphPlus_twistedFixed
