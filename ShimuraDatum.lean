import GPlus
import GSpinScheme
import SOScheme
import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.Geometry.Shimura.ShimuraData.Pure

/-!
# The Deligne homomorphisms `h_x` of the GSpin Shimura datum (`gt-short.tex`, thm:main(1))

For an oriented positive plane `x ∈ 𝒟` of `(M̃_{a,ℝ}, Q̃_a)` (signature `(2, n+1)`) with oriented
orthonormal basis `(f₁, f₂)`, put `J_x = f₁ f₂ ∈ C(Q̃_{a,ℝ})` and

`h_x : 𝕊 → G_ℝ = GSpin(M̃_a)_ℝ`,   `a + bi ↦ a - b J_x`.

## Convention (source check)

Madapusi Pera, *Integral canonical models for Spin Shimura varieties* (Compositio 2016), §3.1,
works in signature `(n, 2)` with oriented *negative* planes and characterises `h` only implicitly:
`h` is the unique homomorphism `𝕊 → G_ℝ` inducing the Hodge structure with
`L^{-1,1} = ⟨e + √-1 f⟩`, `L^{0,0} = ⟨e, f⟩^⊥`, `L^{1,-1} = ⟨e - √-1 f⟩` (for an oriented orthogonal
basis with `Q(e) = Q(f) = -1`) and restricting to the central `𝔾_m` on the diagonal; it states the
reflex field is `ℚ`. Text checked against the arXiv version (1212.1243), §3.1. The explicit formula
above is ours: it restricts to `r ↦ r` on `ℝˣ` (`coe_deligneReal_ofReal`), and `Ad(h_x(z))` acts
on `f₁ + i f₂` by `z̄ / z`, which is type `(1, -1)` for Milne's convention (`h(z)` acts on `V^{p,q}`
by `z^{-p} z̄^{-q}`, the one pinned in Tau Ceti's `DeligneTorus`). So `F¹ = ℂ (f₁ + i f₂)`.

**Sign (fix A, Taylor 2026-12-22).** The earlier version used `a + bi ↦ a + b J_x`, for which
`f₁ + i f₂` has type `(-1, 1)` and the tube-domain chart `τ ↦ h_{ψ⁻¹ τ}` is antiholomorphic
(`F¹ = ℂ · conj Φ(τ)` with `Φ(τ) = (1, -q_W(τ), τ)`, `DomainComplex.lean`). The present sign is the
conjugate `h_x(z) := h_x^{old}(z̄)`, chosen so that `F¹ = ℂ · Φ(τ)` and the chart is holomorphic
(`ChartHolomorphic.lean`). It is implemented in `psiR` (and `deligneReal`) by evaluating
`planeCplx x` at `z̄`; `J_x` itself is unchanged.

## Main declarations

Generic (any real quadratic space):
* `wedge`, `gram`, `frameJ`, `planeJ`: `J_x = (u ∧ v)/√gram(u,v)`, independent of the oriented
  frame (`frameJ_of_frameRel`), `J_x² = -1` (`planeJ_mul_self`), `J_x` even;
  `J_{x̄} = -J_x` (`planeJ_conj`).
* `deligneReal x : ℂˣ →* GSpin Q` (`h_x` on real points, valued in the workspace's `G(ℝ)`),
  `h_x(i) = -J_x`, central on `ℝˣ`, `h_{x̄}(z) = h_x(z̄)` (`deligneReal_conj`).
* `deligneReal_adIso_smul`: `h_{g·x} = g h_x g⁻¹` for `g ∈ G(ℝ)`.
* `planeJ_injective`, `deligneReal_injective`: `x ↦ h_x` is injective (the plane is the
  `(-1)`-eigenspace of `Ad(J_x)`, `frameJ_mul_ι_mul_frameJ_eq_iff`; the orientation is the sign).
* `deligneRealPoints`: the same on Tau Ceti's `𝕊(ℝ)` via `DeligneTorus.realPointsMulEquiv`.

Generic transitivity (reflection proof of Witt extension, done by hand for one plane):
* `exists_orthonormal_mk` (Gram–Schmidt), `exists_refl_list` (`u ↦ u'` by ≤ 2 reflections),
  `exists_GSpin_eq_prod` (an even product of anisotropic vectors lies in `GSpin`, via Tau Ceti
  `gSpinGroup`), `exists_GSpin_smul_eq`: for nondegenerate `Q` with a negative value, `GSpin(Q)`
  acts transitively on oriented positive planes (the parity is fixed by a reflection in a
  negative vector orthogonal to the target plane, `exists_neg_perp`).

For `G = GSpin(M̃_a)` (`RealLocus.Concrete`):
* `realTensorEquiv`, `realFormMtilde_comp_realTensorEquiv`, `realTensorIsometryEquiv`:
  `ℝ ⊗[ℚ] M̃_a ≃ M̃_{a,ℝ}` is an isometry for the base-changed form.
* `cliffBridgeEquiv : C(Q̃_{a,ℝ}) ≃ₐ[ℝ] ℝ ⊗[ℚ] C(Q̃_a)` (Mathlib `equivOfIsometry`,
  `equivBaseChange`), agreeing with `cliffBridge`; it matches even parts and vectors
  (`cliffBridgeEquiv_mem_tensorEven_iff`, `cliffBridgeEquiv_mem_tensorVectors_iff`).
* `realPointsMulEquiv : GSpin(Q̃_a)(ℝ) ≃* G(ℝ)` and `hopfRealPointsMulEquiv : G_ℝ(ℝ) ≃* G(ℝ)`
  (Hopf points of `ℝ ⊗[ℚ] 𝒪(G)` with the convolution product).
* `psiR`, `deligneR`: `h_x` on `R`-points for every real algebra `R`,
  `(ℂ ⊗[ℝ] R)ˣ → GSpin(Q̃_a)(R)`, natural in `R` (`pointsMap_deligneR`), equivariant
  (`deligneR_adIso_smul`).
* `deligneHom x : G_ℝ ⟶ 𝕊` (Hopf algebras; i.e. `h_x : 𝕊 → G_ℝ`), via Tau Ceti's
  `CommHopfAlgCat.homOfPointsMap`; `deligneHom_points` gives it on points.
* `smul_deligneHom`: Tau Ceti's conjugation action of `g ∈ G_ℝ(ℝ)` on `deligneHom x` is
  `deligneHom (g · x)`, through `hopfRealPointsMulEquiv`.
* `deligneClass x`: its real conjugacy class, a `ShimuraData.ConjugacyClass`.
* `exists_realG_smul_eq`, `exists_GPlus_smul_eq`: `G(ℝ)` is transitive on `𝒟`, `G(ℝ)₊` on `𝒟⁺`.
* `deligneOrbit`, `range_deligneReal`, `domainEquivDeligneOrbit(_smul)`: `x ↦ h_x` is a
  `G(ℝ)`-equivariant bijection from `𝒟` onto the `G(ℝ)`-conjugacy class of any `h_{x₀}`
  (on real points). At Hopf level, `exists_smul_deligneHom_eq` and
  `smul_deligneHom_eq_deligneHom` show the `G_ℝ(ℝ)`-orbit of `deligneHom x₀` is
  `{deligneHom x : x ∈ 𝒟}`.

SV1 (Milne, *Introduction to Shimura varieties*, Def. 5.5), in Tau Ceti's form:
* `hasShimuraAdjointHodgeTypes_deligneHom`: `DeligneTorus.HasShimuraAdjointHodgeTypes
  (deligneHom D a x)`, i.e. the adjoint Hodge components of `h_x` on `Lie(G_ℝ)_ℂ`
  (`Module.Dual ℝ (CotangentSpace ℝ (ℝ ⊗[ℚ] 𝒪(G)))`, Tau Ceti's Lie algebra) vanish outside
  `{(-1,1), (0,0), (1,-1)}`. This is literally the `sv1` field of `TauCeti.Shimura.PureDatum`
  for `X ∋ h_x` (that field asks it of every point of the class; `PureDatum.ofHom` reduces it
  to one representative). No reductivity is used.
* Ingredients: `tangentElt` (`Lie(G_ℝ) ↪ B ⊗[ℚ] C(Q̃_a)`, injective, `B`-linear, intertwining
  `Ad` with conjugation), `psiR_eq_split` (`h_x(t) = z₂ e₊ + z₁ e₋`, `e_± = (1 ∓ iJ_x)/2`),
  `eq_zero_of_psiR_comm` (conjugation by `h_x(t)` on `E ⊗[ℚ] C` has eigenvalues `z_j/z_k`),
  `eq_zero_of_adjoint_eq_smul`. The eigenvalue statement holds on all of `E ⊗[ℚ] C(Q̃_a)`, so
  it covers the vectors `M̃_ℂ ⊆ C` too (eigenvalues `1, z/z̄, z̄/z`); which line of `x_ℂ` gets
  `z/z̄` is not stated separately.

SV2 (`ShimuraSV2`): `frameJ_mul_ι_mul_frameJ_of_orthonormal` (`J w J = B(w,f₁)f₁ + B(w,f₂)f₂ - w`
for an orthonormal frame, so `Ad(J_x) = s_x`: `-1` on `x`, `+1` on `x^⊥`),
`neg_of_perp_of_sigPos_le_two` (`x^⊥` is negative definite when the positive index is `≤ 2`, via
Mathlib's `le_sigPos_of_posDef`), `neg_polar_reflect_pos` (`-B(w, s_x w) > 0` for `w ≠ 0`),
`coe_pointsMulEquiv_symm_deligneComp_I` (`h_x(i) = -J_x` on Hopf points, any `ℚ`-structure on the
value ring via `Subsingleton (Algebra ℚ E)`), `adPoints_deligneComp_I` (`Ad(h_x(i)) = s_x` on
`ℝ ⊗ M̃_a ≅ M̃_{a,ℝ}`), `adMat_deligneComp_I_sq` (`Ad(h_x(i))² = 1`):
* `isCartanInvolutionAtI_adMtilde_deligneHom` (`a > 0`, every dimension): SV2 for
  `Ad ∘ h_x : 𝕊 → SO(M̃_a)_ℝ`, from `SOScheme.isCartanInvolution_innerConjugationIso_of_posDef`.
* `isCartanInvolutionAtI_centerQuotientι_deligneHom` (`a > 0`, every dimension, both parities):
  **the field `PureDatum.sv2`**, from `SOScheme.isCartanInvolutionAtI_centerQuotientι_of_posDef`
  (in even dimension `G^ad = PSO`); inputs `adMtilde_deligneHom_I_mul_self`,
  `posDef_adMtilde_deligneHom_I`. The older `..._of_odd` (via `G^ad ≅ SO`) is kept.

SV3 (`ShimuraSV3`):
* `augmentation_eq_bot_of_comp_deligneHom_eq` (`a > 0`, `dim M̃_a ≥ 5`, every parity): a rational
  quotient `F : 𝒪(Q') ↪ 𝒪(G)` killing `h_x` is trivial. The kernel of `G(ℂ) → Q'(ℂ)` contains
  `h_x(1 ⊗ c) = c` and `h_x(i ⊗ 1) = J_x = ι y₁ ι y₂` (`cliffEquiv_gammaR_ι`), hence all of
  `GSpin(Q̃_ℂ)` (`SOScheme.GSpin_le_of_conj`); `F(q) - ε(q)` then vanishes at every `ℂ`-point of the
  reduced finite-type `𝒪(G)` (Tau Ceti `eq_of_forall_algHom_apply_eq`).
* `isNontrivialOnRationalQuotients_deligneHom`: **the field `PureDatum.sv3`** (no simplicity box).

**The pure Shimura datum** (`a > 0`, `dim M̃_a ≥ 5`, both parities):
* `gspinDatum ha hdim x₀` (`gspinDatum_G`, `gspinDatum_X`), `gspinDatum_of_rank` (`1 ≤ D.rank`,
  covering GT `D.rank = 1` and Hurwitz `D.rank = 2`); `gspinPureDatum_eq_gspinDatum` (odd case).
Older odd-only interface (no longer used downstream; `ShIdentification.lean` uses `gspinDatumGe4`):
* `gspinPureDatum ha hodd hdim x₀ : TauCeti.Shimura.PureDatum` (`PureDatum.ofHom` at `h_{x₀}`, with
  `G = ⟨hopfFT (formMtilde D a), gspinHopf_reductive⟩` and `X = deligneClass D a x₀`,
  `gspinPureDatum_G`, `gspinPureDatum_X`); `gspinPureDatum_of_odd_rank` (hypothesis `Odd D.rank`,
  `dim M̃_a = D.rank + 4`, `finrank_Mtilde_eq`), which covers GT (`D.rank = 1`, `dim = 5`).

## Not done here

* **`dim M̃_a = 4`** (`D.rank = 0`, `n = 1` in `gt-short.tex`) is done in `ShimuraDatumDim4.lean`
  (DONE 2026-12-22): SV3 from `GSpin_le_of_conj_of_four`, the datum `gspinDatumGe4` for
  `4 ≤ dim M̃_a` (equal to `gspinDatum` by `rfl` when `dim ≥ 5`, `gspinDatum_eq_gspinDatumGe4`),
  and `gspinDatumAll` with no dimension hypothesis (`four_le_finrank_Mtilde`). The downstream part
  (1) files (`ShIdentification`, `PartOne`, `ChartHolomorphic`, `ModelContinuousProof`,
  `PartOneFinal`) use `gspinDatumGe4`.
* Reflex field: see `ReflexField.lean` (not edited here).
* Injectivity of `deligneHom` itself (as opposed to `deligneReal`) is not stated.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All statements and proofs are AI-generated and kernel-checked; not reviewed by a
human.
-/

namespace RealLocus

open CliffordAlgebra QuadraticMap OrientedPositivePlanes

noncomputable section

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-! ### The bivector of a frame -/

/-- The bivector `u ∧ v = ½(uv - vu)` of two vectors in the Clifford algebra. -/
def wedge (u v : V) : CliffordAlgebra Q :=
  (1 / 2 : ℝ) • (ι Q u * ι Q v - ι Q v * ι Q u)

/-- The Gram determinant `Q(u) Q(v) - B(u,v)²` with `B = polar / 2`. -/
def gram (u v : V) : ℝ := Q u * Q v - (polar Q u v / 2) ^ 2

variable {Q}

theorem ι_mul_ι_swap (a b : V) :
    ι Q b * ι Q a = polar Q a b • (1 : CliffordAlgebra Q) - ι Q a * ι Q b := by
  rw [eq_sub_iff_add_eq, add_comm, ι_mul_ι_add_swap, Algebra.algebraMap_eq_smul_one]

theorem ι_mul_self (a : V) : ι Q a * ι Q a = Q a • (1 : CliffordAlgebra Q) := by
  rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]

/-- `u ∧ v = uv - B(u,v)`. -/
theorem wedge_eq (u v : V) :
    wedge Q u v = ι Q u * ι Q v - (polar Q u v / 2) • (1 : CliffordAlgebra Q) := by
  rw [wedge, ι_mul_ι_swap u v]
  module

theorem wedge_swap (u v : V) : wedge Q v u = -wedge Q u v := by
  simp only [wedge]
  module

theorem wedge_self (u : V) : wedge Q u u = 0 := by
  simp [wedge]

theorem wedge_add_left (u u' v : V) : wedge Q (u + u') v = wedge Q u v + wedge Q u' v := by
  simp only [wedge, map_add, add_mul, mul_add]
  module

theorem wedge_smul_left (s : ℝ) (u v : V) : wedge Q (s • u) v = s • wedge Q u v := by
  simp only [wedge, map_smul, smul_mul_assoc, mul_smul_comm]
  module

theorem wedge_add_right (u v v' : V) : wedge Q u (v + v') = wedge Q u v + wedge Q u v' := by
  rw [wedge_swap, wedge_add_left, wedge_swap (Q := Q) u v, wedge_swap (Q := Q) u v']
  abel

theorem wedge_smul_right (s : ℝ) (u v : V) : wedge Q u (s • v) = s • wedge Q u v := by
  rw [wedge_swap, wedge_smul_left, wedge_swap (Q := Q) u v, smul_neg, neg_neg]

/-- **Change of frame.** `(αu+βv) ∧ (γu+δv) = (αδ-βγ) (u ∧ v)`. -/
theorem wedge_combo (α β γ δ : ℝ) (u v : V) :
    wedge Q (α • u + β • v) (γ • u + δ • v) = (α * δ - β * γ) • wedge Q u v := by
  simp only [wedge_add_left, wedge_add_right, wedge_smul_left, wedge_smul_right, wedge_self,
    wedge_swap (Q := Q) v u, smul_zero, smul_neg]
  module

/-- `Q(su + tv) = s² Q(u) + t² Q(v) + st·polar(u,v)`. -/
theorem quad_combo (s t : ℝ) (u v : V) :
    Q (s • u + t • v) = s ^ 2 * Q u + t ^ 2 * Q v + s * t * polar Q u v := by
  have h : Q (s • u + t • v) = polar Q (s • u) (t • v) + Q (s • u) + Q (t • v) := by
    rw [polar]; ring
  rw [h, polar_smul_left, polar_smul_right, QuadraticMap.map_smul, QuadraticMap.map_smul]
  simp only [smul_eq_mul]
  ring

theorem polar_combo (α β γ δ : ℝ) (u v : V) :
    polar Q (α • u + β • v) (γ • u + δ • v) =
      2 * α * γ * Q u + (α * δ + β * γ) * polar Q u v + 2 * β * δ * Q v := by
  simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, polar_self,
    polar_comm Q v u, smul_eq_mul]
  ring

/-- **Change of frame for the Gram determinant.** -/
theorem gram_combo (α β γ δ : ℝ) (u v : V) :
    gram Q (α • u + β • v) (γ • u + δ • v) = (α * δ - β * γ) ^ 2 * gram Q u v := by
  simp only [gram, quad_combo, polar_combo]
  ring

/-- `(u ∧ v)² = -gram(u,v)`. -/
theorem wedge_mul_self (u v : V) :
    wedge Q u v * wedge Q u v = -(gram Q u v) • (1 : CliffordAlgebra Q) := by
  have key : ι Q u * ι Q v * (ι Q u * ι Q v) =
      polar Q u v • (ι Q u * ι Q v) - (Q u * Q v) • (1 : CliffordAlgebra Q) := by
    calc ι Q u * ι Q v * (ι Q u * ι Q v) = ι Q u * (ι Q v * ι Q u) * ι Q v := by
          simp only [mul_assoc]
      _ = polar Q u v • (ι Q u * ι Q v) - ι Q u * ι Q u * (ι Q v * ι Q v) := by
          rw [ι_mul_ι_swap u v]
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
      _ = _ := by
          rw [ι_mul_self, ι_mul_self, smul_mul_smul_comm, one_mul]
  rw [wedge_eq, gram]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, key, smul_smul]
  module

/-- `w(u∧v) - (u∧v)w = polar(w,u) v - polar(w,v) u`, a vector. -/
theorem ι_mul_wedge_sub (w u v : V) :
    ι Q w * wedge Q u v - wedge Q u v * ι Q w =
      ι Q (polar Q w u • v - polar Q w v • u) := by
  have hu : ι Q w * ι Q u = polar Q w u • (1 : CliffordAlgebra Q) - ι Q u * ι Q w := by
    rw [ι_mul_ι_swap u w, polar_comm]
  have hv : ι Q w * ι Q v = polar Q w v • (1 : CliffordAlgebra Q) - ι Q v * ι Q w := by
    rw [ι_mul_ι_swap v w, polar_comm]
  have h1 : ι Q w * (ι Q u * ι Q v) =
      polar Q w u • ι Q v - polar Q w v • ι Q u + ι Q u * (ι Q v * ι Q w) := by
    rw [← mul_assoc, hu, sub_mul, smul_mul_assoc, one_mul, mul_assoc (ι Q u) (ι Q w) (ι Q v), hv,
      mul_sub, mul_smul_comm, mul_one]
    abel
  rw [wedge_eq, map_sub, map_smul, map_smul]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc, h1]
  abel

/-- `u (u∧v) = Q(u) v - B(u,v) u`. -/
theorem ι_fst_mul_wedge (u v : V) :
    ι Q u * wedge Q u v = ι Q (Q u • v - (polar Q u v / 2) • u) := by
  rw [wedge_eq, map_sub, map_smul, map_smul, mul_sub, ← mul_assoc, ι_mul_self, mul_smul_comm,
    mul_one, smul_mul_assoc, one_mul]

/-- `v (u∧v) = B(u,v) v - Q(v) u`. -/
theorem ι_snd_mul_wedge (u v : V) :
    ι Q v * wedge Q u v = ι Q ((polar Q u v / 2) • v - Q v • u) := by
  rw [wedge_eq, map_sub, map_smul, map_smul, mul_sub, ← mul_assoc, ι_mul_ι_swap u v,
    sub_mul, mul_assoc, ι_mul_self, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    mul_smul_comm, mul_one]
  module

/-- Vectors in the plane of `u, v`, multiplied by `u ∧ v`, are vectors. -/
theorem ι_combo_mul_wedge (s t : ℝ) (u v : V) :
    ∃ z, ι Q (s • u + t • v) * wedge Q u v = ι Q z :=
  ⟨s • (Q u • v - (polar Q u v / 2) • u) + t • ((polar Q u v / 2) • v - Q v • u), by
    rw [map_add, map_smul, map_smul, add_mul, smul_mul_assoc, smul_mul_assoc,
      ι_fst_mul_wedge, ι_snd_mul_wedge, map_add, map_smul, map_smul]⟩

theorem wedge_mul_ι_combo (s t : ℝ) (u v : V) :
    ∃ z, wedge Q u v * ι Q (s • u + t • v) = ι Q z := by
  obtain ⟨z, hz⟩ := ι_combo_mul_wedge (Q := Q) s t u v
  refine ⟨z - (polar Q (s • u + t • v) u • v - polar Q (s • u + t • v) v • u), ?_⟩
  rw [map_sub, ← hz, ← ι_mul_wedge_sub]
  abel

/-- `(u∧v) w (u∧v)` is a vector. -/
theorem wedge_mul_ι_mul_wedge (w u v : V) :
    ∃ z, wedge Q u v * ι Q w * wedge Q u v = ι Q z := by
  set p := polar Q w u • v - polar Q w v • u
  obtain ⟨z, hz⟩ := wedge_mul_ι_combo (Q := Q) (-polar Q w v) (polar Q w u) u v
  refine ⟨-(gram Q u v) • w + z, ?_⟩
  have hp : (-polar Q w v) • u + polar Q w u • v = p := by simp only [p]; module
  rw [hp] at hz
  have h1 : ι Q w * wedge Q u v = wedge Q u v * ι Q w + ι Q p := by
    rw [← ι_mul_wedge_sub]; abel
  rw [mul_assoc, h1, mul_add, ← mul_assoc, wedge_mul_self, smul_mul_assoc, one_mul, hz,
    map_add, map_smul]


/-! ### Positive frames: the complex structure `J` of an oriented plane -/

theorem IsPositiveFrame.fst_pos {p : V × V} (hp : IsPositiveFrame Q p) : 0 < Q p.1 := by
  have h := hp 1 0 (Or.inl one_ne_zero)
  simpa using h

/-- The Gram determinant of a positive frame is positive. -/
theorem IsPositiveFrame.gram_pos {p : V × V} (hp : IsPositiveFrame Q p) : 0 < gram Q p.1 p.2 := by
  have hu := hp.fst_pos
  have h := hp (-(polar Q p.1 p.2) / (2 * Q p.1)) 1 (Or.inr one_ne_zero)
  rw [quad_combo] at h
  have e : (-(polar Q p.1 p.2) / (2 * Q p.1)) ^ 2 * Q p.1 + 1 ^ 2 * Q p.2 +
      -(polar Q p.1 p.2) / (2 * Q p.1) * 1 * polar Q p.1 p.2 = gram Q p.1 p.2 / Q p.1 := by
    simp only [gram]
    field_simp
    ring
  rw [e] at h
  exact (div_pos_iff_of_pos_right hu).mp h

variable (Q) in
/-- The complex structure of a frame: `J = (u ∧ v) / √gram(u,v)`. For an oriented orthonormal
frame `(f₁, f₂)` this is `f₁ f₂`. -/
def frameJ (p : V × V) : CliffordAlgebra Q :=
  (Real.sqrt (gram Q p.1 p.2))⁻¹ • wedge Q p.1 p.2

/-- `J² = -1`. -/
theorem frameJ_mul_self {p : V × V} (hp : IsPositiveFrame Q p) :
    frameJ Q p * frameJ Q p = -1 := by
  have hg := hp.gram_pos
  rw [frameJ, smul_mul_smul_comm, wedge_mul_self, smul_smul, ← mul_inv,
    Real.mul_self_sqrt hg.le, mul_neg, inv_mul_cancel₀ hg.ne', neg_smul, one_smul]

/-- `J` depends only on the oriented plane. -/
theorem frameJ_of_frameRel {p q : V × V} (hp : IsPositiveFrame Q p) (h : FrameRel p q) :
    frameJ Q q = frameJ Q p := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  have hs : 0 < Real.sqrt (gram Q p.1 p.2) := Real.sqrt_pos.mpr hp.gram_pos
  rw [frameJ, frameJ, h1, h2, wedge_combo, gram_combo, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hdet.le, smul_smul]
  congr 1
  field_simp

theorem wedge_mem_even (u v : V) : wedge Q u v ∈ even Q := by
  have h (a b : V) : ι Q a * ι Q b ∈ even Q := by
    have := ι_mul_ι_mem_evenOdd_zero Q a b
    rw [← even_toSubmodule] at this
    exact this
  exact Subalgebra.smul_mem _ (sub_mem (h u v) (h v u)) _

theorem frameJ_mem_even (p : V × V) : frameJ Q p ∈ even Q :=
  Subalgebra.smul_mem _ (wedge_mem_even _ _) _

/-- `J w J` is a vector. -/
theorem frameJ_mul_ι_mul_frameJ (p : V × V) (w : V) :
    frameJ Q p * ι Q w * frameJ Q p ∈ LinearMap.range (ι Q) := by
  obtain ⟨z, hz⟩ := wedge_mul_ι_mul_wedge (Q := Q) w p.1 p.2
  refine ⟨((Real.sqrt (gram Q p.1 p.2))⁻¹ * (Real.sqrt (gram Q p.1 p.2))⁻¹) • z, ?_⟩
  rw [map_smul, ← hz, frameJ, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- `w J - J w` is a vector. -/
theorem ι_mul_frameJ_sub (p : V × V) (w : V) :
    ι Q w * frameJ Q p - frameJ Q p * ι Q w ∈ LinearMap.range (ι Q) := by
  refine ⟨(Real.sqrt (gram Q p.1 p.2))⁻¹ • (polar Q w p.1 • p.2 - polar Q w p.2 • p.1), ?_⟩
  rw [map_smul, frameJ, mul_smul_comm, smul_mul_assoc, ← smul_sub, ι_mul_wedge_sub]

/-! ### An abstract conjugation lemma -/

/-- If `J² = -1` and `v`, `JvJ`, `vJ - Jv` lie in `W`, then conjugation by `a + bJ` (with
inverse `c + dJ`) keeps `v` in `W`. -/
theorem mul_mul_mem_of_mul_self_eq_neg_one {k A : Type*} [CommRing k] [Invertible (2 : k)]
    [Ring A] [Algebra k A] (W : Submodule k A) {J v : A} (hJ : J * J = -1) (hv : v ∈ W)
    (hJvJ : J * v * J ∈ W) (hvJ : v * J - J * v ∈ W) {a b c d : k}
    (hxy : (a • (1 : A) + b • J) * (c • (1 : A) + d • J) = 1) :
    (a • (1 : A) + b • J) * v * (c • (1 : A) + d • J) ∈ W := by
  have hJ' : ∀ z : A, J * (J * z) = -z := fun z => by rw [← mul_assoc, hJ, neg_one_mul]
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : A, v₁ = (⅟2 : k) • (v - J * v * J) := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : A, v₂ = (⅟2 : k) • (v + J * v * J) := ⟨_, rfl⟩
  have hv12 : v = v₁ + v₂ := by
    rw [hv₁, hv₂, ← smul_add,
      show v - J * v * J + (v + J * v * J) = (2 : k) • v by rw [two_smul]; abel,
      smul_smul, invOf_mul_self, one_smul]
  have h1 : (a • (1 : A) + b • J) * v₁ = v₁ * (a • (1 : A) + b • J) := by
    rw [hv₁]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, mul_assoc, hJ', hJ, mul_neg, neg_mul]
    module
  have h2 : (a • (1 : A) + b • J) * v₂ = v₂ * (a • (1 : A) - b • J) := by
    rw [hv₂]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, mul_assoc, hJ', hJ, mul_neg, neg_mul]
    module
  have h3 : (a • (1 : A) - b • J) * (c • (1 : A) + d • J) =
      (a * c + b * d) • (1 : A) + (a * d - b * c) • J := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, hJ, smul_neg]
    module
  have m₁ : v₁ ∈ W := hv₁ ▸ W.smul_mem _ (sub_mem hv hJvJ)
  have m₂ : v₂ ∈ W := hv₂ ▸ W.smul_mem _ (add_mem hv hJvJ)
  have m₃ : v₂ * J ∈ W := by
    have e : v₂ * J = (⅟2 : k) • (v * J - J * v) := by
      rw [hv₂, smul_mul_assoc, add_mul, mul_assoc, mul_assoc, hJ, mul_neg, mul_one,
        mul_neg, sub_eq_add_neg]
    rw [e]
    exact W.smul_mem _ hvJ
  have key : (a • (1 : A) + b • J) * v * (c • (1 : A) + d • J) =
      v₁ + ((a * c + b * d) • v₂ + (a * d - b * c) • (v₂ * J)) := by
    calc (a • (1 : A) + b • J) * v * (c • (1 : A) + d • J)
        = (a • (1 : A) + b • J) * v₁ * (c • (1 : A) + d • J) +
          (a • (1 : A) + b • J) * v₂ * (c • (1 : A) + d • J) := by
          rw [← add_mul, ← mul_add, ← hv12]
      _ = v₁ * ((a • (1 : A) + b • J) * (c • (1 : A) + d • J)) +
          v₂ * ((a • (1 : A) - b • J) * (c • (1 : A) + d • J)) := by
          rw [h1, h2, mul_assoc, mul_assoc]
      _ = _ := by
          rw [hxy, h3, mul_one, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  rw [key]
  exact add_mem m₁ (add_mem (W.smul_mem _ m₂) (W.smul_mem _ m₃))


/-! ### The complex structure of an oriented plane, and `h_x` on real points -/

variable (Q) in
/-- **The complex structure `J_x`** of an oriented positive plane `x`: `f₁ f₂` for any oriented
orthonormal basis `(f₁, f₂)` of `x` (`frameJ`, independent of the frame). -/
def planeJ : OrientedPositivePlanes Q → CliffordAlgebra Q :=
  Quotient.lift (fun p => frameJ Q p.1) (fun p _ h => (frameJ_of_frameRel p.2 h).symm)

theorem planeJ_mk (p : PositiveFrame Q) :
    planeJ Q (Quotient.mk'' p) = frameJ Q p.1 := rfl

theorem planeJ_mul_self (x : OrientedPositivePlanes Q) : planeJ Q x * planeJ Q x = -1 := by
  induction x using Quotient.inductionOn' with
  | h p => exact frameJ_mul_self p.2

theorem planeJ_mem_even (x : OrientedPositivePlanes Q) : planeJ Q x ∈ even Q := by
  induction x using Quotient.inductionOn' with
  | h p => exact frameJ_mem_even p.1

theorem planeJ_mul_ι_mul_planeJ (x : OrientedPositivePlanes Q) (w : V) :
    planeJ Q x * ι Q w * planeJ Q x ∈ LinearMap.range (ι Q) := by
  induction x using Quotient.inductionOn' with
  | h p => exact frameJ_mul_ι_mul_frameJ p.1 w

theorem ι_mul_planeJ_sub (x : OrientedPositivePlanes Q) (w : V) :
    ι Q w * planeJ Q x - planeJ Q x * ι Q w ∈ LinearMap.range (ι Q) := by
  induction x using Quotient.inductionOn' with
  | h p => exact ι_mul_frameJ_sub p.1 w

theorem wedge_neg_right (u v : V) : wedge Q u (-v) = -wedge Q u v := by
  rw [← neg_one_smul ℝ v, wedge_smul_right, neg_one_smul]

theorem gram_neg_right (u v : V) : gram Q u (-v) = gram Q u v := by
  simp only [gram, QuadraticMap.map_neg, polar_neg_right, neg_div, neg_sq]

/-- **Orientation reversal is `J ↦ -J`.** -/
theorem planeJ_conj (x : OrientedPositivePlanes Q) : planeJ Q (conj Q x) = -planeJ Q x := by
  induction x using Quotient.inductionOn' with
  | h p =>
    change frameJ Q (p.1.1, -p.1.2) = -frameJ Q p.1
    rw [frameJ, frameJ]
    simp only [wedge_neg_right, gram_neg_right, smul_neg]

theorem gram_map (f : V ≃ₗ[ℝ] V) (hf : ∀ v, Q (f v) = Q v) (u v : V) :
    gram Q (f u) (f v) = gram Q u v := by
  simp only [gram, polar, ← map_add, hf]

variable (Q) in
/-- `x ↦ (a + bi ↦ a + b J_x)`, an `ℝ`-algebra map `ℂ → C(Q)`. -/
def planeCplx (x : OrientedPositivePlanes Q) : ℂ →ₐ[ℝ] CliffordAlgebra Q :=
  Complex.liftAux (planeJ Q x) (planeJ_mul_self x)

theorem planeCplx_apply (x : OrientedPositivePlanes Q) (z : ℂ) :
    planeCplx Q x z = z.re • (1 : CliffordAlgebra Q) + z.im • planeJ Q x := by
  rw [planeCplx, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]

theorem planeCplx_I (x : OrientedPositivePlanes Q) : planeCplx Q x Complex.I = planeJ Q x := by
  simp [planeCplx]

theorem planeCplx_mem_even (x : OrientedPositivePlanes Q) (z : ℂ) : planeCplx Q x z ∈ even Q := by
  rw [planeCplx_apply]
  exact add_mem (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
    (Subalgebra.smul_mem _ (planeJ_mem_even x) _)

theorem planeCplx_conj_mem (x : OrientedPositivePlanes Q) (z : ℂˣ) {y : CliffordAlgebra Q}
    (hy : y ∈ LinearMap.range (ι Q)) :
    planeCplx Q x z * y * planeCplx Q x ((z⁻¹ : ℂˣ) : ℂ) ∈ LinearMap.range (ι Q) := by
  obtain ⟨w, rfl⟩ := hy
  have hxy := congrArg (planeCplx Q x) (Units.mul_inv z)
  rw [map_mul, map_one] at hxy
  rw [planeCplx_apply, planeCplx_apply] at hxy ⊢
  haveI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact mul_mul_mem_of_mul_self_eq_neg_one (LinearMap.range (ι Q)) (planeJ_mul_self x)
    (LinearMap.mem_range_self _ w)
    (planeJ_mul_ι_mul_planeJ x w) (ι_mul_planeJ_sub x w) hxy

variable (Q) in
/-- `a + bi ↦ a + b J_x` on units, valued in `GSpin(Q)(ℝ)`. -/
def planeUnitHom (x : OrientedPositivePlanes Q) : ℂˣ →* GSpin Q :=
  (Units.map (planeCplx Q x).toMonoidHom).codRestrict (GSpin Q) fun z => by
    refine ⟨planeCplx_mem_even x z, ?_, fun y hy => ?_, fun y hy => ?_⟩
    · simpa using planeCplx_mem_even x ((z⁻¹ : ℂˣ) : ℂ)
    · simpa [cliffordAdjoint] using planeCplx_conj_mem x z hy
    · simpa [cliffordAdjoint] using planeCplx_conj_mem x z⁻¹ hy

variable (Q) in
/-- **`h_x` on real points.** For an oriented positive plane `x` with oriented orthonormal basis
`(f₁, f₂)`, `h_x : ℂˣ → GSpin(Q)(ℝ)`, `a + bi ↦ a - b f₁ f₂` (the sign convention of `psiR`:
`h_x(z) = planeCplx x z̄`). -/
def deligneReal (x : OrientedPositivePlanes Q) : ℂˣ →* GSpin Q :=
  (planeUnitHom Q x).comp (Units.map (starRingEnd ℂ).toMonoidHom)

theorem coe_deligneReal (x : OrientedPositivePlanes Q) (z : ℂˣ) :
    (((deligneReal Q x z : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      (z : ℂ).re • (1 : CliffordAlgebra Q) - (z : ℂ).im • planeJ Q x := by
  change planeCplx Q x (starRingEnd ℂ (z : ℂ)) = _
  rw [planeCplx_apply, Complex.conj_re, Complex.conj_im, neg_smul, ← sub_eq_add_neg]

/-- `h_x(i) = -J_x`. -/
theorem coe_deligneReal_I (x : OrientedPositivePlanes Q) :
    (((deligneReal Q x (Units.mk0 Complex.I Complex.I_ne_zero) : GSpin Q) :
      (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = -planeJ Q x := by
  rw [coe_deligneReal]
  simp

/-- On the diagonal `ℝˣ ⊆ ℂˣ`, `h_x` is the central embedding `r ↦ r`. -/
theorem coe_deligneReal_ofReal (x : OrientedPositivePlanes Q) (r : ℝˣ) :
    (((deligneReal Q x (Units.map Complex.ofRealHom.toMonoidHom r) : GSpin Q) :
      (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = algebraMap ℝ (CliffordAlgebra Q) r := by
  rw [coe_deligneReal, Algebra.algebraMap_eq_smul_one]
  simp

/-- **Orientation reversal is complex conjugation:** `h_{x̄}(z) = h_x(z̄)`. -/
theorem deligneReal_conj (x : OrientedPositivePlanes Q) (z : ℂˣ) :
    deligneReal Q (conj Q x) z = deligneReal Q x (Units.map (starRingEnd ℂ).toMonoidHom z) := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_deligneReal, coe_deligneReal, planeJ_conj]
  simp

end Generic

section Equivariance

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

theorem ι_adIso (g : GSpin Q) (v : V) :
    ι Q (((adIso Q g : isometryGroup Q) : V ≃ₗ[ℝ] V) v) =
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v * (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  rw [adIso_apply, ι_vectorAdjointLinear]
  rfl

theorem wedge_adIso (g : GSpin Q) (u v : V) :
    wedge Q (((adIso Q g : isometryGroup Q) : V ≃ₗ[ℝ] V) u)
        (((adIso Q g : isometryGroup Q) : V ≃ₗ[ℝ] V) v) =
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * wedge Q u v * (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  have hinv : (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 := by
    change (((g⁻¹ * g : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1
    simp
  simp only [wedge, ι_adIso, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  congr 2 <;> simp only [mul_assoc, ← mul_assoc (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q), hinv,
    one_mul]

/-- **Equivariance of `J`:** `J_{g x} = g J_x g⁻¹`. -/
theorem planeJ_adIso_smul (g : GSpin Q) (x : OrientedPositivePlanes Q) :
    planeJ Q (adIso Q g • x) =
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * planeJ Q x * (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  induction x using Quotient.inductionOn' with
  | h p =>
    rw [smul_mk, planeJ_mk, planeJ_mk]
    change frameJ Q (((adIso Q g : isometryGroup Q) : V ≃ₗ[ℝ] V) p.1.1,
      ((adIso Q g : isometryGroup Q) : V ≃ₗ[ℝ] V) p.1.2) = _
    have hg : ∀ v, Q (((adIso Q g : isometryGroup Q) : V ≃ₗ[ℝ] V) v) = Q v :=
      (mem_isometryGroup Q).mp (adIso Q g).2
    rw [frameJ, frameJ]
    dsimp only
    rw [wedge_adIso, gram_map ((adIso Q g : isometryGroup Q) : V ≃ₗ[ℝ] V) hg,
      mul_smul_comm, smul_mul_assoc]

/-- **Equivariance of `h`:** `h_{g x} = g h_x g⁻¹`, i.e. `x ↦ h_x` intertwines the action of
`G(ℝ)` on `𝒟` with conjugation. -/
theorem deligneReal_adIso_smul (g : GSpin Q) (x : OrientedPositivePlanes Q) (z : ℂˣ) :
    deligneReal Q (adIso Q g • x) z = g * deligneReal Q x z * g⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  have hinv : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 := by
    change (((g * g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1
    simp
  rw [coe_deligneReal, planeJ_adIso_smul]
  change _ = ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
    (((deligneReal Q x z : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  rw [coe_deligneReal, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hinv,
    mul_smul_comm, smul_mul_assoc]

/-- `a + b J_{g x} = g (a + b J_x) g⁻¹`. -/
theorem planeCplx_adIso_smul (g : GSpin Q) (x : OrientedPositivePlanes Q) (z : ℂ) :
    planeCplx Q (adIso Q g • x) z =
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * planeCplx Q x z *
        (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  have hinv : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 := by
    change (((g * g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1
    simp
  rw [planeCplx_apply, planeCplx_apply, planeJ_adIso_smul, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, mul_one, hinv, mul_smul_comm, smul_mul_assoc]

end Equivariance

section Injectivity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

theorem ι_fst_anticomm (u v : V) : ι Q u * wedge Q u v + wedge Q u v * ι Q u = 0 := by
  have h1 := ι_mul_wedge_sub (Q := Q) u u v
  have e : wedge Q u v * ι Q u =
      ι Q u * wedge Q u v - ι Q (polar Q u u • v - polar Q u v • u) := by
    rw [← h1]; abel
  rw [e, ι_fst_mul_wedge, ← map_sub, ← map_add, polar_self, ← map_zero (ι Q)]
  congr 1
  module

theorem ι_snd_anticomm (u v : V) : ι Q v * wedge Q u v + wedge Q u v * ι Q v = 0 := by
  have h1 := ι_mul_wedge_sub (Q := Q) v u v
  have e : wedge Q u v * ι Q v =
      ι Q v * wedge Q u v - ι Q (polar Q v u • v - polar Q v v • u) := by
    rw [← h1]; abel
  rw [e, ι_snd_mul_wedge, ← map_sub, ← map_add, polar_self, polar_comm Q v u, ← map_zero (ι Q)]
  congr 1
  module

/-- Vectors of the plane anticommute with `u ∧ v`. -/
theorem wedge_mul_ι_combo_eq (s t : ℝ) (u v : V) :
    wedge Q u v * ι Q (s • u + t • v) = -(ι Q (s • u + t • v) * wedge Q u v) := by
  refine eq_neg_of_add_eq_zero_right ?_
  rw [map_add, map_smul, map_smul, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm]
  have h1 := ι_fst_anticomm (Q := Q) u v
  have h2 := ι_snd_anticomm (Q := Q) u v
  calc s • (ι Q u * wedge Q u v) + t • (ι Q v * wedge Q u v) +
        (s • (wedge Q u v * ι Q u) + t • (wedge Q u v * ι Q v))
      = s • (ι Q u * wedge Q u v + wedge Q u v * ι Q u) +
          t • (ι Q v * wedge Q u v + wedge Q u v * ι Q v) := by
        rw [smul_add, smul_add]; abel
    _ = 0 := by rw [h1, h2, smul_zero, smul_zero, add_zero]

theorem frameJ_ne_zero {p : V × V} (hp : IsPositiveFrame Q p) : frameJ Q p ≠ 0 := by
  intro h
  have h1 := frameJ_mul_self hp
  rw [h, zero_mul] at h1
  have h2 : algebraMap ℝ (CliffordAlgebra Q) 0 = algebraMap ℝ (CliffordAlgebra Q) (-1) := by
    rw [map_zero, map_neg, map_one]; exact h1
  exact absurd (algebraMap_injective Q h2) (by norm_num)

/-- **A plane is the `(-1)`-eigenspace of `Ad(J)`:** `J w J = w` iff `w` lies in the plane. -/
theorem frameJ_mul_ι_mul_frameJ_eq_iff {p : V × V} (hp : IsPositiveFrame Q p) (w : V) :
    frameJ Q p * ι Q w * frameJ Q p = ι Q w ↔ InSpan p w := by
  have hJ := frameJ_mul_self hp
  have hanti (s t : ℝ) : frameJ Q p * ι Q (s • p.1 + t • p.2) =
      -(ι Q (s • p.1 + t • p.2) * frameJ Q p) := by
    rw [frameJ, smul_mul_assoc, mul_smul_comm, wedge_mul_ι_combo_eq, smul_neg]
  have hplane (s t : ℝ) : frameJ Q p * ι Q (s • p.1 + t • p.2) * frameJ Q p =
      ι Q (s • p.1 + t • p.2) := by
    rw [hanti, neg_mul, mul_assoc, hJ, mul_neg, mul_one, neg_neg]
  constructor
  · intro h
    have hg := hp.gram_pos
    set u := p.1
    set v := p.2
    set s := (2 * Q v * polar Q w u - polar Q u v * polar Q w v) / (4 * gram Q u v)
    set t := (2 * Q u * polar Q w v - polar Q u v * polar Q w u) / (4 * gram Q u v)
    set w' := w - (s • u + t • v)
    have hu : polar Q w' u = 0 := by
      simp only [w', s, t, polar_sub_left, polar_add_left, polar_smul_left, polar_self,
        polar_comm Q v u, smul_eq_mul]
      field_simp
      unfold gram
      ring
    have hv : polar Q w' v = 0 := by
      simp only [w', s, t, polar_sub_left, polar_add_left, polar_smul_left, polar_self,
        smul_eq_mul]
      field_simp
      unfold gram
      ring
    have hcomm : ι Q w' * frameJ Q p = frameJ Q p * ι Q w' := by
      have := ι_mul_wedge_sub (Q := Q) w' u v
      rw [hu, hv, zero_smul, zero_smul, sub_zero, map_zero, sub_eq_zero] at this
      rw [frameJ, mul_smul_comm, smul_mul_assoc, this]
    have hperp : frameJ Q p * ι Q w' * frameJ Q p = -ι Q w' := by
      rw [← hcomm, mul_assoc, hJ, mul_neg, mul_one]
    have hw : w = (s • u + t • v) + w' := by simp only [w']; abel
    rw [hw, map_add, mul_add, add_mul, hplane, hperp] at h
    have h0 : ι Q w' = 0 := by
      have h3 : -ι Q w' = ι Q w' := add_left_cancel h
      have h2 : (2 : ℝ) • ι Q w' = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h3]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hw0 : w' = 0 := ι_injective Q (by rw [h0, map_zero])
    exact ⟨s, t, by rw [hw, hw0, add_zero]⟩
  · rintro ⟨s, t, rfl⟩
    exact hplane s t

/-- **Change of frame inside a plane:** `J` changes by the sign of the determinant. -/
theorem frameJ_combo (p : V × V) (α β γ δ : ℝ) :
    frameJ Q (α • p.1 + β • p.2, γ • p.1 + δ • p.2) =
      ((α * δ - β * γ) / |α * δ - β * γ|) • frameJ Q p := by
  rw [frameJ, frameJ]
  dsimp only
  rw [wedge_combo, gram_combo, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, smul_smul,
    smul_smul, mul_inv]
  congr 1
  ring

/-- **`x ↦ J_x` is injective**, hence so is `x ↦ h_x`: the plane and its orientation are
recovered from `J`. -/
theorem planeJ_injective : Function.Injective (planeJ Q) := by
  intro x y hxy
  induction x using Quotient.inductionOn' with
  | h p =>
  induction y using Quotient.inductionOn' with
  | h q =>
  rw [planeJ_mk, planeJ_mk] at hxy
  have hmem (w : V) (hw : InSpan q.1 w) : InSpan p.1 w := by
    rw [← frameJ_mul_ι_mul_frameJ_eq_iff p.2, hxy]
    exact (frameJ_mul_ι_mul_frameJ_eq_iff q.2 w).mpr hw
  obtain ⟨α, β, h1⟩ := hmem q.1.1 ⟨1, 0, by simp⟩
  obtain ⟨γ, δ, h2⟩ := hmem q.1.2 ⟨0, 1, by simp⟩
  have hJ : frameJ Q q.1 = ((α * δ - β * γ) / |α * δ - β * γ|) • frameJ Q p.1 := by
    have e : q.1 = (α • p.1.1 + β • p.1.2, γ • p.1.1 + δ • p.1.2) := Prod.ext h1 h2
    rw [e, frameJ_combo]
  apply Quotient.sound'
  refine ⟨α, β, γ, δ, ?_, h1, h2⟩
  have hne := frameJ_ne_zero p.2
  by_contra hd
  push_neg at hd
  rcases hd.lt_or_eq with hd | hd
  · rw [abs_of_neg hd, div_neg, div_self hd.ne, neg_smul, one_smul] at hJ
    rw [hJ] at hxy
    apply hne
    have h2 : (2 : ℝ) • frameJ Q p.1 = 0 := by
      rw [two_smul]
      nth_rewrite 2 [hxy]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rw [hd, zero_div, zero_smul] at hJ
    exact hne (hxy.trans hJ)

theorem deligneReal_injective : Function.Injective (deligneReal Q) := by
  intro x y h
  apply planeJ_injective
  have := congrArg (fun f : ℂˣ →* GSpin Q =>
    (((f (Units.mk0 Complex.I Complex.I_ne_zero) : GSpin Q) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q)) h
  simpa only [coe_deligneReal_I, neg_inj] using this

end Injectivity

/-! ### Transitivity of `G(ℝ)` on oriented positive planes

The argument is the reflection proof of Witt's extension theorem, done by hand for one plane:
(1) every oriented positive plane has an orthonormal oriented frame (Gram–Schmidt);
(2) if `Q u = Q u' ≠ 0`, then `r_{u-u'}` or `r_{u'} r_{u+u'}` sends `u` to `u'`, and every
reflection vector used is orthogonal to whatever is orthogonal to both `u` and `u'`;
(3) moving `f₁ ↦ g₁` and then `σ f₂ ↦ g₂` inside `g₁^⊥` gives an isometry built from reflections
sending one frame to the other; a reflection in a negative vector orthogonal to the target plane
fixes the parity; (4) an even product of anisotropic vectors lies in `GSpin`, and its adjoint
action is the product of the reflections (`adIso_eq_prod_reflIso`). -/

section Transitivity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

theorem polar_self_eq (x : V) : polar Q x x = 2 * Q x := by
  rw [polar_self, two_nsmul, two_mul]

/-- **Gram–Schmidt:** every oriented positive plane has an orthonormal oriented frame. -/
theorem exists_orthonormal_mk (x : OrientedPositivePlanes Q) :
    ∃ p : PositiveFrame Q, x = Quotient.mk'' p ∧ Q p.1.1 = 1 ∧ Q p.1.2 = 1 ∧
      polar Q p.1.1 p.1.2 = 0 := by
  induction x using Quotient.inductionOn' with
  | h p =>
  set u := p.1.1
  set v := p.1.2
  have hu : 0 < Q u := p.2.fst_pos
  set c := polar Q u v / (2 * Q u)
  set w := (-c) • u + (1 : ℝ) • v
  have hw : 0 < Q w := p.2 (-c) 1 (Or.inr one_ne_zero)
  set α := (Real.sqrt (Q u))⁻¹
  set δ := (Real.sqrt (Q w))⁻¹
  have hα : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr hu)
  have hδ : 0 < δ := inv_pos.mpr (Real.sqrt_pos.mpr hw)
  have hrel : FrameRel p.1 (α • u, δ • w) := by
    refine ⟨α, 0, δ * -c, δ, by nlinarith [mul_pos hα hδ], ?_, ?_⟩
    · show α • u = α • u + (0 : ℝ) • v
      simp
    · show δ • w = (δ * -c) • u + δ • v
      simp only [w]
      module
  refine ⟨⟨(α • u, δ • w), p.2.of_frameRel hrel⟩, Quotient.sound' hrel, ?_, ?_, ?_⟩
  · change Q (α • u) = 1
    rw [QuadraticMap.map_smul, smul_eq_mul, show α * α = α ^ 2 by ring, inv_pow,
      Real.sq_sqrt hu.le, inv_mul_cancel₀ hu.ne']
  · change Q (δ • w) = 1
    rw [QuadraticMap.map_smul, smul_eq_mul, show δ * δ = δ ^ 2 by ring, inv_pow,
      Real.sq_sqrt hw.le, inv_mul_cancel₀ hw.ne']
  · change polar Q (α • u) (δ • w) = 0
    have h0 : polar Q u w = 0 := by
      simp only [w, polar_add_right, polar_smul_right, polar_self_eq, smul_eq_mul, one_mul, c]
      field_simp
      try ring
    rw [polar_smul_left, polar_smul_right, h0, smul_zero, smul_zero]

theorem polar_isometry (g : isometryGroup Q) (a b : V) :
    polar Q ((g : V ≃ₗ[ℝ] V) a) ((g : V ≃ₗ[ℝ] V) b) = polar Q a b := by
  simp only [polar, ← map_add, (mem_isometryGroup Q).mp g.2]

theorem reflIso_apply_of_polar {w z : V} (h : polar Q w z = 0) :
    (reflIso Q w : V ≃ₗ[ℝ] V) z = z := by
  by_cases hw : Q w = 0
  · simp [reflIso, hw]
  · rw [reflIso_apply Q hw, h, mul_zero, zero_smul, sub_zero]

theorem prod_reflIso_apply_of_polar (l : List V) {z : V} (h : ∀ w ∈ l, polar Q w z = 0) :
    (((l.map (reflIso Q)).prod : isometryGroup Q) : V ≃ₗ[ℝ] V) z = z := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [coe_isometry_mul_apply, ih (fun w' hw' => h w' (List.mem_cons_of_mem w hw')),
      reflIso_apply_of_polar (h w List.mem_cons_self)]

/-- `Q(u - u') = Q u + Q u' - polar(u, u')`. -/
theorem quad_sub (u u' : V) : Q (u - u') = Q u + Q u' - polar Q u u' := by
  have := quad_combo (Q := Q) 1 (-1) u u'
  rw [show (1 : ℝ) • u + (-1 : ℝ) • u' = u - u' by module] at this
  rw [this]; ring

theorem quad_add (u u' : V) : Q (u + u') = Q u + Q u' + polar Q u u' := by
  have := quad_combo (Q := Q) 1 1 u u'
  rw [show (1 : ℝ) • u + (1 : ℝ) • u' = u + u' by module] at this
  rw [this]; ring

/-- **One vector to another of the same length by at most two reflections.** -/
theorem exists_refl_list {u u' : V} (h : Q u = Q u') (hu : Q u ≠ 0) :
    ∃ l : List V, (∀ w ∈ l, Q w ≠ 0) ∧
      (∀ z, polar Q u z = 0 → polar Q u' z = 0 → ∀ w ∈ l, polar Q w z = 0) ∧
      (((l.map (reflIso Q)).prod : isometryGroup Q) : V ≃ₗ[ℝ] V) u = u' := by
  by_cases hd : Q (u - u') = 0
  · have hp : polar Q u u' = 2 * Q u := by rw [quad_sub, ← h] at hd; linarith
    have hs : Q (u + u') = 4 * Q u := by rw [quad_add, ← h, hp]; ring
    have hs0 : Q (u + u') ≠ 0 := by rw [hs]; exact mul_ne_zero (by norm_num) hu
    have hu' : Q u' ≠ 0 := h ▸ hu
    refine ⟨[u', u + u'], ?_, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hu'
      · exact hs0
    · intro z h1 h2 w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact h2
      · rw [polar_add_left, h1, h2, add_zero]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [coe_isometry_mul_apply, reflIso_apply Q hs0, polar_add_left, polar_self_eq,
        polar_comm Q u' u, hp, hs]
      have e1 : u - ((4 * Q u)⁻¹ * (2 * Q u + 2 * Q u)) • (u + u') = -u' := by
        rw [show (4 * Q u)⁻¹ * (2 * Q u + 2 * Q u) = 1 by field_simp; try ring, one_smul]
        abel
      rw [e1, reflIso_apply Q hu', polar_neg_right, polar_self_eq,
        show (Q u')⁻¹ * -(2 * Q u') = -2 by field_simp]
      module
  · refine ⟨[u - u'], ?_, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rw [hw]; exact hd
    · intro z h1 h2 w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rw [hw, polar_sub_left, h1, h2, sub_zero]
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have hpol : polar Q (u - u') u = Q (u - u') := by
        rw [polar_sub_left, polar_self_eq, polar_comm, quad_sub, ← h]; ring
      rw [reflIso_apply Q hd, hpol, inv_mul_cancel₀ hd, one_smul]
      abel

theorem prod_ι_mem_even : ∀ l : List V, Even l.length → (l.map (ι Q)).prod ∈ even Q
  | [], _ => by simp
  | [_], h => by simp at h
  | u :: v :: l, h => by
    have hl : Even l.length := by
      simp only [List.length_cons, Nat.even_add_one, not_not] at h
      exact h
    have huv : ι Q u * ι Q v ∈ even Q := by
      have := ι_mul_ι_mem_evenOdd_zero Q u v
      rw [← even_toSubmodule] at this
      exact this
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    exact (even Q).mul_mem huv (prod_ι_mem_even l hl)

variable [FiniteDimensional ℝ V]

/-- **An even product of anisotropic vectors lies in `GSpin`.** -/
theorem exists_GSpin_eq_prod (hQ : Q.Nondegenerate) (hv : ∃ v, IsUnit (Q v)) (l : List V)
    (hl : ∀ u ∈ l, Q u ≠ 0) (he : Even l.length) :
    ∃ g : GSpin Q, ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  have hunit : IsUnit (l.map (ι Q)).prod := by
    apply List.prod_isUnit
    intro m hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    refine ⟨⟨ι Q u, (Q u)⁻¹ • ι Q u, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, ι_mul_self, smul_smul, inv_mul_cancel₀ (hl u hu), one_smul]
    · rw [smul_mul_assoc, ι_mul_self, smul_smul, inv_mul_cancel₀ (hl u hu), one_smul]
  have hlip : hunit.unit ∈ lipschitzGroup Q :=
    mem_lipschitzGroup_iff_exists_list.mpr
      ⟨l, fun u hu => isUnit_iff_ne_zero.mpr (hl u hu), hunit.unit_spec⟩
  have hg : hunit.unit ∈ gSpinGroup Q :=
    mem_gSpinGroup_iff.mpr ⟨hlip, prod_ι_mem_even l he⟩
  exact ⟨⟨hunit.unit, by rw [GSpin_eq_gSpinGroup Q hQ hv]; exact hg⟩, hunit.unit_spec⟩

omit [FiniteDimensional ℝ V] in
/-- A positive plane with an orthonormal frame has a negative vector orthogonal to it, as soon as
the space has some negative vector. -/
theorem exists_neg_perp (hneg : ∃ w, Q w < 0) {g₁ g₂ : V} (h1 : Q g₁ = 1) (h2 : Q g₂ = 1)
    (h12 : polar Q g₁ g₂ = 0) :
    ∃ n, Q n < 0 ∧ polar Q n g₁ = 0 ∧ polar Q n g₂ = 0 := by
  obtain ⟨w, hw⟩ := hneg
  set b₁ := polar Q w g₁ / 2
  set b₂ := polar Q w g₂ / 2
  set m := b₁ • g₁ + b₂ • g₂
  set n := w - m
  have hp1 : polar Q g₁ g₁ = 2 := by rw [polar_self_eq, h1]; ring
  have hp2 : polar Q g₂ g₂ = 2 := by rw [polar_self_eq, h2]; ring
  have h21 : polar Q g₂ g₁ = 0 := by rw [polar_comm, h12]
  have hn1 : polar Q n g₁ = 0 := by
    simp only [n, m, polar_sub_left, polar_add_left, polar_smul_left, smul_eq_mul, hp1, h21, b₁]
    ring
  have hn2 : polar Q n g₂ = 0 := by
    simp only [n, m, polar_sub_left, polar_add_left, polar_smul_left, smul_eq_mul, hp2, h12, b₂]
    ring
  have hnm : polar Q n m = 0 := by
    simp only [m, polar_add_right, polar_smul_right, hn1, hn2, smul_zero, add_zero]
  have hQm : Q m = b₁ ^ 2 + b₂ ^ 2 := by
    simp only [m, quad_combo, h1, h2, h12]; ring
  have hsum : Q w = Q n + Q m := by
    have := quad_add (Q := Q) n m
    rw [show n + m = w by simp [n]] at this
    rw [this, hnm, add_zero]
  refine ⟨n, ?_, hn1, hn2⟩
  nlinarith [sq_nonneg b₁, sq_nonneg b₂]

/-- **Transitivity.** If `Q` is nondegenerate and takes a negative value, `GSpin(Q)` acts
transitively, through `Ad`, on the oriented positive planes of `Q`. -/
theorem exists_GSpin_smul_eq (hQ : Q.Nondegenerate) (hneg : ∃ w, Q w < 0)
    (x y : OrientedPositivePlanes Q) : ∃ g : GSpin Q, adIso Q g • x = y := by
  have hv : ∃ v, IsUnit (Q v) := by
    obtain ⟨w, hw⟩ := hneg
    exact ⟨w, isUnit_iff_ne_zero.mpr hw.ne⟩
  obtain ⟨p, rfl, hp1, hp2, hp12⟩ := exists_orthonormal_mk x
  obtain ⟨q, rfl, hq1, hq2, hq12⟩ := exists_orthonormal_mk y
  -- step 1: `p₁ ↦ q₁`
  obtain ⟨l₁, hl₁, -, hσ₁⟩ := exists_refl_list (Q := Q) (u := p.1.1) (u' := q.1.1)
    (by rw [hp1, hq1]) (by rw [hp1]; exact one_ne_zero)
  have hf : Q ((((l₁.map (reflIso Q)).prod : isometryGroup Q) : V ≃ₗ[ℝ] V) p.1.2) = 1 := by
    rw [(mem_isometryGroup Q).mp (l₁.map (reflIso Q)).prod.2, hp2]
  have hfq : polar Q ((((l₁.map (reflIso Q)).prod : isometryGroup Q) : V ≃ₗ[ℝ] V) p.1.2)
      q.1.1 = 0 := by
    rw [← hσ₁, polar_isometry, polar_comm, hp12]
  -- step 2: `σ₁ p₂ ↦ q₂`, fixing `q₁`
  obtain ⟨l₂, hl₂, hl₂o, hσ₂⟩ := exists_refl_list (Q := Q)
    (u := (((l₁.map (reflIso Q)).prod : isometryGroup Q) : V ≃ₗ[ℝ] V) p.1.2) (u' := q.1.2)
    (by rw [hf, hq2]) (by rw [hf]; exact one_ne_zero)
  have hfix : (((l₂.map (reflIso Q)).prod : isometryGroup Q) : V ≃ₗ[ℝ] V) q.1.1 = q.1.1 :=
    prod_reflIso_apply_of_polar l₂ (hl₂o q.1.1 hfq (by rw [polar_comm, hq12]))
  -- step 3: fix the parity with a negative vector orthogonal to the target plane
  obtain ⟨n, hn, hn1, hn2⟩ := exists_neg_perp hneg hq1 hq2 hq12
  have key : ∃ L : List V, (∀ u ∈ L, Q u ≠ 0) ∧ Even L.length ∧
      (((L.map (reflIso Q)).prod : isometryGroup Q) : V ≃ₗ[ℝ] V) p.1.1 = q.1.1 ∧
      (((L.map (reflIso Q)).prod : isometryGroup Q) : V ≃ₗ[ℝ] V) p.1.2 = q.1.2 := by
    have hL : ∀ u ∈ l₂ ++ l₁, Q u ≠ 0 := by
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact hl₂ u h
      · exact hl₁ u h
    have h1 : ((((l₂ ++ l₁).map (reflIso Q)).prod : isometryGroup Q) : V ≃ₗ[ℝ] V) p.1.1 =
        q.1.1 := by
      rw [List.map_append, List.prod_append, coe_isometry_mul_apply, hσ₁, hfix]
    have h2 : ((((l₂ ++ l₁).map (reflIso Q)).prod : isometryGroup Q) : V ≃ₗ[ℝ] V) p.1.2 =
        q.1.2 := by
      rw [List.map_append, List.prod_append, coe_isometry_mul_apply, hσ₂]
    by_cases he : Even (l₂ ++ l₁).length
    · exact ⟨l₂ ++ l₁, hL, he, h1, h2⟩
    · refine ⟨n :: (l₂ ++ l₁), ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | h
        · exact hn.ne
        · exact hL u h
      · rw [List.length_cons, Nat.even_add_one]; exact he
      · rw [List.map_cons, List.prod_cons, coe_isometry_mul_apply, h1,
          reflIso_apply_of_polar hn1]
      · rw [List.map_cons, List.prod_cons, coe_isometry_mul_apply, h2,
          reflIso_apply_of_polar hn2]
  obtain ⟨L, hL, he, h1, h2⟩ := key
  obtain ⟨g, hg⟩ := exists_GSpin_eq_prod hQ hv L hL he
  refine ⟨g, ?_⟩
  rw [adIso_eq_prod_reflIso Q g L hL hg, smul_mk]
  congr 1
  apply Subtype.ext
  exact Prod.ext h1 h2

end Transitivity


/-! ### Real points in Tau Ceti's vocabulary -/

/-! ### SV2: the reflection `Ad(J_x) = s_x` and positivity of `-B(w, s_x w)` -/

section SV2Generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}

/-- **`J w J` for an orthonormal frame.** For an oriented orthonormal frame `(f₁, f₂)` of a positive
plane, `J = f₁ f₂` satisfies `J w J = B(w,f₁) f₁ + B(w,f₂) f₂ - w` (with `B = polar`), i.e.
`Ad(J) = J (·) J⁻¹` is `-1` on the plane and `+1` on its orthogonal complement. -/
theorem frameJ_mul_ι_mul_frameJ_of_orthonormal {p : V × V} (hp : IsPositiveFrame Q p)
    (h1 : Q p.1 = 1) (h2 : Q p.2 = 1) (h12 : polar Q p.1 p.2 = 0) (w : V) :
    frameJ Q p * ι Q w * frameJ Q p =
      ι Q (polar Q w p.1 • p.1 + polar Q w p.2 • p.2 - w) := by
  have hJ := frameJ_mul_self hp
  have hanti (s t : ℝ) : frameJ Q p * ι Q (s • p.1 + t • p.2) =
      -(ι Q (s • p.1 + t • p.2) * frameJ Q p) := by
    rw [frameJ, smul_mul_assoc, mul_smul_comm, wedge_mul_ι_combo_eq, smul_neg]
  have hplane (s t : ℝ) : frameJ Q p * ι Q (s • p.1 + t • p.2) * frameJ Q p =
      ι Q (s • p.1 + t • p.2) := by
    rw [hanti, neg_mul, mul_assoc, hJ, mul_neg, mul_one, neg_neg]
  have hp1 : polar Q p.1 p.1 = 2 := by rw [polar_self_eq, h1]; ring
  have hp2 : polar Q p.2 p.2 = 2 := by rw [polar_self_eq, h2]; ring
  have h21 : polar Q p.2 p.1 = 0 := by rw [polar_comm, h12]
  set s := polar Q w p.1 / 2
  set t := polar Q w p.2 / 2
  set w' := w - (s • p.1 + t • p.2)
  have hu : polar Q w' p.1 = 0 := by
    simp only [w', s, t, polar_sub_left, polar_add_left, polar_smul_left, smul_eq_mul, hp1, h21]
    ring
  have hv : polar Q w' p.2 = 0 := by
    simp only [w', s, t, polar_sub_left, polar_add_left, polar_smul_left, smul_eq_mul, hp2, h12]
    ring
  have hcomm : ι Q w' * frameJ Q p = frameJ Q p * ι Q w' := by
    have := ι_mul_wedge_sub (Q := Q) w' p.1 p.2
    rw [hu, hv, zero_smul, zero_smul, sub_zero, map_zero, sub_eq_zero] at this
    rw [frameJ, mul_smul_comm, smul_mul_assoc, this]
  have hperp : frameJ Q p * ι Q w' * frameJ Q p = -ι Q w' := by
    rw [← hcomm, mul_assoc, hJ, mul_neg, mul_one]
  have hw : w = (s • p.1 + t • p.2) + w' := by simp only [w']; abel
  conv_lhs => rw [hw, map_add, mul_add, add_mul, hplane, hperp]
  rw [← map_neg, ← map_add]
  congr 1
  simp only [w', s, t]
  module

/-- For an orthonormal frame, `J = f₁ f₂`. -/
theorem frameJ_eq_of_orthonormal {p : V × V} (h1 : Q p.1 = 1) (h2 : Q p.2 = 1) (h12 : polar Q p.1 p.2 = 0) :
    frameJ Q p = ι Q p.1 * ι Q p.2 := by
  rw [frameJ, gram, h1, h2, h12, wedge_eq, h12]
  simp

variable [FiniteDimensional ℝ V]

/-- **The orthogonal complement of a positive plane is negative definite** when the positive
index of the nondegenerate form `Q` is at most `2`. -/
theorem neg_of_perp_of_sigPos_le_two (hQ : Q.Nondegenerate) (hsig : sigPos Q ≤ 2) {f₁ f₂ : V}
    (h1 : Q f₁ = 1) (h2 : Q f₂ = 1) (h12 : polar Q f₁ f₂ = 0) {u : V}
    (hu1 : polar Q u f₁ = 0) (hu2 : polar Q u f₂ = 0) (hu : u ≠ 0) : Q u < 0 := by
  have h21 : polar Q f₂ f₁ = 0 := by rw [polar_comm, h12]
  -- A vector `⊥` to the plane with `Q > 0` spans, with the plane, a positive `3`-space.
  have key : ∀ y : V, polar Q y f₁ = 0 → polar Q y f₂ = 0 → ¬ 0 < Q y := by
    intro y hy1 hy2 hy
    let φ : (Fin 3 → ℝ) →ₗ[ℝ] V :=
      (LinearMap.proj 0).smulRight f₁ + (LinearMap.proj 1).smulRight f₂ +
        (LinearMap.proj 2).smulRight y
    have hφ (c : Fin 3 → ℝ) : φ c = c 0 • f₁ + c 1 • f₂ + c 2 • y := rfl
    have hQφ (c : Fin 3 → ℝ) : Q (φ c) = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 * Q y := by
      have hy1' : polar Q f₁ y = 0 := by rw [polar_comm, hy1]
      have hy2' : polar Q f₂ y = 0 := by rw [polar_comm, hy2]
      simp only [hφ, quad_add, QuadraticMap.map_smul, polar_add_left, polar_smul_left,
        polar_smul_right, h1, h2, h12, hy1', hy2', smul_eq_mul]
      ring
    have hpos (c : Fin 3 → ℝ) (hc : c ≠ 0) : 0 < Q (φ c) := by
      rw [hQφ]
      have : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hc (funext fun i => by fin_cases i <;> simp [h.1, h.2.1, h.2.2])
      rcases this with h | h | h
      · have := sq_pos_of_ne_zero h; positivity
      · have := sq_pos_of_ne_zero h; positivity
      · have := mul_pos (sq_pos_of_ne_zero h) hy; positivity
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      by_contra hne
      have := hpos c hne
      rw [hc, QuadraticMap.map_zero] at this
      exact lt_irrefl 0 this
    have hW : (Q.restrict (LinearMap.range φ)).PosDef := by
      rintro ⟨_, c, rfl⟩ hne
      have hc : c ≠ 0 := by
        rintro rfl
        exact hne (Subtype.ext (map_zero φ))
      exact hpos c hc
    have h3 := le_sigPos_of_posDef Q hW
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at h3
    omega
  rcases lt_trichotomy (Q u) 0 with h | h | h
  · exact h
  · -- `Q u = 0`: nondegeneracy gives `z` with `B(u, z) ≠ 0`; perturb `u` inside the complement.
    exfalso
    have hrad : u ∉ Q.radical := by rw [hQ.radical_eq_bot]; simpa using hu
    have hpol : QuadraticMap.polarBilin Q u ≠ 0 := fun h0 => hrad ⟨h, h0⟩
    obtain ⟨z, hz⟩ : ∃ z, polar Q u z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hpol (LinearMap.ext fun z => by simpa using hcon z)
    have hp1 : polar Q f₁ f₁ = 2 := by rw [polar_self_eq, h1]; ring
    have hp2 : polar Q f₂ f₂ = 2 := by rw [polar_self_eq, h2]; ring
    set z' := z - (polar Q z f₁ / 2) • f₁ - (polar Q z f₂ / 2) • f₂
    have hz1 : polar Q z' f₁ = 0 := by
      simp only [z', polar_sub_left, polar_smul_left, smul_eq_mul, hp1, h21]; ring
    have hz2 : polar Q z' f₂ = 0 := by
      simp only [z', polar_sub_left, polar_smul_left, smul_eq_mul, hp2, h12]; ring
    set c := polar Q u z'
    have hc : c = polar Q u z := by
      simp only [c, z', polar_sub_right, polar_smul_right, hu1, hu2, smul_eq_mul]; ring
    have hc0 : c ≠ 0 := hc ▸ hz
    set ε := 1 / (2 * (|Q z'| + 1))
    have hε : 0 < ε := by positivity
    have hεQ : |ε * Q z'| < 1 := by
      rw [abs_mul, abs_of_pos hε]
      have : 0 ≤ |Q z'| := abs_nonneg _
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
      linarith
    set y := u + (ε * c) • z'
    apply key y
    · simp only [y, polar_add_left, polar_smul_left, hu1, hz1, smul_zero, add_zero]
    · simp only [y, polar_add_left, polar_smul_left, hu2, hz2, smul_zero, add_zero]
    · have hQy : Q y = ε * c ^ 2 * (1 + ε * Q z') := by
        simp only [y, quad_add, QuadraticMap.map_smul, polar_smul_right, h, smul_eq_mul]
        ring
      rw [hQy]
      have : 0 < 1 + ε * Q z' := by
        have := neg_abs_le (ε * Q z')
        linarith
      have := sq_pos_of_ne_zero hc0
      positivity
  · exact absurd h (key u hu1 hu2)

/-- **Positivity of `-B(w, s_x w)`.** For an orthonormal frame `(f₁, f₂)` of a positive plane `x`
of a nondegenerate real form of positive index `≤ 2`, the reflection `s_x w = w - B(w,f₁)f₁ -
B(w,f₂)f₂` (`-1` on `x`, `+1` on `x^⊥`) makes `w ↦ -B(w, s_x w)` positive definite. -/
theorem neg_polar_reflect_pos (hQ : Q.Nondegenerate) (hsig : sigPos Q ≤ 2) {f₁ f₂ : V}
    (h1 : Q f₁ = 1) (h2 : Q f₂ = 1) (h12 : polar Q f₁ f₂ = 0) {w : V} (hw : w ≠ 0) :
    0 < -polar Q w (w - polar Q w f₁ • f₁ - polar Q w f₂ • f₂) := by
  have h21 : polar Q f₂ f₁ = 0 := by rw [polar_comm, h12]
  have hp1 : polar Q f₁ f₁ = 2 := by rw [polar_self_eq, h1]; ring
  have hp2 : polar Q f₂ f₂ = 2 := by rw [polar_self_eq, h2]; ring
  set α := polar Q w f₁
  set β := polar Q w f₂
  set u := w - (α / 2) • f₁ - (β / 2) • f₂
  have hu1 : polar Q u f₁ = 0 := by
    simp only [u, polar_sub_left, polar_smul_left, smul_eq_mul, hp1, h21]; ring
  have hu2 : polar Q u f₂ = 0 := by
    simp only [u, polar_sub_left, polar_smul_left, smul_eq_mul, hp2, h12]; ring
  have hwu : w = u + ((α / 2) • f₁ + (β / 2) • f₂) := by simp only [u]; abel
  have hQw : Q w = Q u + (α ^ 2 + β ^ 2) / 4 := by
    conv_lhs => rw [hwu]
    rw [quad_add, quad_combo, polar_add_right, polar_smul_right, polar_smul_right, hu1, hu2, h1,
      h2, h12]
    simp only [smul_eq_mul]
    ring
  have hexp : -polar Q w (w - α • f₁ - β • f₂) = (α ^ 2 + β ^ 2) / 2 - 2 * Q u := by
    rw [polar_sub_right, polar_sub_right, polar_smul_right, polar_smul_right, polar_self_eq, hQw]
    simp only [smul_eq_mul, α, β]
    ring
  rw [hexp]
  by_cases hu0 : u = 0
  · have hab : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h
      push Not at h
      apply hw
      rw [hwu, hu0, h.1, h.2]
      simp
    have hu00 : Q u = 0 := by rw [hu0, QuadraticMap.map_zero]
    rw [hu00]
    rcases hab with h | h
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg β]
    · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg α]
  · have := neg_of_perp_of_sigPos_le_two hQ hsig h1 h2 h12 hu1 hu2 hu0
    nlinarith [sq_nonneg α, sq_nonneg β]

end SV2Generic

section TauCetiRealPoints

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-- `h_x` on the real points `𝕊(ℝ) = ℂˣ` of Tau Ceti's Deligne torus. -/
def deligneRealPoints (x : OrientedPositivePlanes Q) :
    WithConv (TauCeti.DeligneTorus.S →ₐ[ℝ] ℝ) →* GSpin Q :=
  (deligneReal Q x).comp TauCeti.DeligneTorus.realPointsMulEquiv.toMonoidHom

/-- The imaginary-unit point of `𝕊` goes to `-J_x`. -/
theorem deligneRealPoints_imaginaryUnitPoint (x : OrientedPositivePlanes Q) :
    (((deligneRealPoints Q x TauCeti.DeligneTorus.imaginaryUnitPoint : GSpin Q) :
      (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = -planeJ Q x := by
  simp only [deligneRealPoints, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply, TauCeti.DeligneTorus.realPointsMulEquiv_imaginaryUnitPoint]
  exact coe_deligneReal_I (Q := Q) x

end TauCetiRealPoints

/-! ### The real Clifford algebra as `ℝ ⊗[ℚ] C(Q̃_a)` -/

namespace Concrete

open TensorProduct

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

variable (D : Datum) (a : ℚ)

/-- `ℝ ⊗[ℚ] ℚ ≃ ℝ`. -/
abbrev ridℝ : ℝ ⊗[ℚ] ℚ ≃ₗ[ℝ] ℝ := TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ

/-- **`ℝ ⊗[ℚ] M̃_a ≃ M̃_{a,ℝ}`** in the coordinates of `RealQuadraticSpace.lean`. -/
def realTensorEquiv : ℝ ⊗[ℚ] Mtilde D ≃ₗ[ℝ] RealMtilde D :=
  (TensorProduct.prodRight ℚ ℝ ℝ (M D) ℚ).trans <|
    LinearEquiv.prodCongr
      ((TensorProduct.prodRight ℚ ℝ ℝ (ℚ × ℚ) (VectorCoords D)).trans <|
        LinearEquiv.prodCongr
          ((TensorProduct.prodRight ℚ ℝ ℝ ℚ ℚ).trans (LinearEquiv.prodCongr ridℝ ridℝ))
          ((TensorProduct.prodRight ℚ ℝ ℝ ℚ (Fin D.rank → ℚ)).trans
            (LinearEquiv.prodCongr ridℝ (TensorProduct.piScalarRight ℚ ℝ ℝ (Fin D.rank)))))
      ridℝ

theorem realTensorEquiv_tmul (r : ℝ) (m : Mtilde D) :
    realTensorEquiv D (r ⊗ₜ m) = r • MtildeToReal D m := by
  ext <;> simp [realTensorEquiv, MtildeToReal, MToReal, vectorCoordsToReal, Rat.smul_def, mul_comm]

theorem realTensorEquiv_one_tmul (m : Mtilde D) :
    realTensorEquiv D (1 ⊗ₜ m) = MtildeToReal D m := by
  rw [realTensorEquiv_tmul, one_smul]

theorem realTensorEquiv_symm_MtildeToReal (m : Mtilde D) :
    (realTensorEquiv D).symm (MtildeToReal D m) = 1 ⊗ₜ m := by
  rw [LinearEquiv.symm_apply_eq, realTensorEquiv_one_tmul]

/-- The real form is the base change of `Q̃_a`. -/
theorem realFormMtilde_comp_realTensorEquiv :
    (realFormMtilde D a).comp (realTensorEquiv D).toLinearMap =
      (formMtilde D a).baseChange ℝ := by
  apply _root_.baseChange_ext
  intro m
  rw [QuadraticMap.comp_apply, LinearEquiv.coe_coe, realTensorEquiv_one_tmul,
    realFormMtilde_rat, QuadraticForm.baseChange_tmul, mul_one, Rat.smul_one_eq_cast]

/-- `M̃_{a,ℝ} → ℝ ⊗[ℚ] M̃_a` as an isometry. -/
def realTensorIsometry :
    (realFormMtilde D a) →qᵢ ((formMtilde D a).baseChange ℝ) where
  toLinearMap := (realTensorEquiv D).symm.toLinearMap
  map_app' v := by
    rw [← realFormMtilde_comp_realTensorEquiv, QuadraticMap.comp_apply]
    simp

/-- **The comparison `C(Q̃_{a,ℝ}) → ℝ ⊗[ℚ] C(Q̃_a)`**, `ι(v) ↦ (id ⊗ ι)(v)`. -/
def cliffBridge :
    CliffordAlgebra (realFormMtilde D a) →ₐ[ℝ] ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a) :=
  (CliffordAlgebra.toBaseChange ℝ (formMtilde D a)).comp
    (CliffordAlgebra.map (realTensorIsometry D a))

theorem cliffBridge_ι_MtildeToReal (m : Mtilde D) :
    cliffBridge D a (ι _ (MtildeToReal D m)) = 1 ⊗ₜ ι (formMtilde D a) m := by
  simp only [cliffBridge, AlgHom.comp_apply, CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.toBaseChange ℝ (formMtilde D a)
    (ι _ ((realTensorEquiv D).symm (MtildeToReal D m))) = _
  rw [realTensorEquiv_symm_MtildeToReal, CliffordAlgebra.toBaseChange_ι]

/-- `M̃_{a,ℝ} ≃ ℝ ⊗[ℚ] M̃_a` as an isometry equivalence for the base-changed form. -/
def realTensorIsometryEquiv :
    (realFormMtilde D a).IsometryEquiv ((formMtilde D a).baseChange ℝ) where
  toLinearEquiv := (realTensorEquiv D).symm
  map_app' := (realTensorIsometry D a).map_app'

/-- **`C(Q̃_{a,ℝ}) ≃ ℝ ⊗[ℚ] C(Q̃_a)`** as `ℝ`-algebras: the Clifford functor applied to
`realTensorIsometryEquiv`, followed by Mathlib's `CliffordAlgebra.equivBaseChange`. -/
def cliffBridgeEquiv :
    CliffordAlgebra (realFormMtilde D a) ≃ₐ[ℝ] ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a) :=
  (CliffordAlgebra.equivOfIsometry (realTensorIsometryEquiv D a)).trans
    (CliffordAlgebra.equivBaseChange ℝ (formMtilde D a))

/-- The equivalence upgrades `cliffBridge`. -/
theorem cliffBridgeEquiv_apply (z : CliffordAlgebra (realFormMtilde D a)) :
    cliffBridgeEquiv D a z = cliffBridge D a z := by
  simp only [cliffBridgeEquiv, AlgEquiv.trans_apply, CliffordAlgebra.equivOfIsometry_apply,
    CliffordAlgebra.equivBaseChange_apply, cliffBridge, AlgHom.comp_apply]
  rfl

/-! ### `h_x` on `R`-points, for every real algebra `R` -/

section Points

open RealLocus.GSpinScheme

variable {R : Type} [CommRing R] [Algebra ℝ R] [Algebra ℚ R] [IsScalarTower ℚ ℝ R]

/-- `ℝ ⊗[ℚ] C → R ⊗[ℚ] C`. -/
abbrev toR : ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a) →ₐ[ℝ] R ⊗[ℚ] CliffordAlgebra (formMtilde D a) :=
  Algebra.TensorProduct.map (Algebra.ofId ℝ R) (AlgHom.id ℚ (CliffordAlgebra (formMtilde D a)))

/-- `C(Q̃_{a,ℝ}) → R ⊗[ℚ] C(Q̃_a)`. -/
def gammaR : CliffordAlgebra (realFormMtilde D a) →ₐ[ℝ] R ⊗[ℚ] CliffordAlgebra (formMtilde D a) :=
  (toR D a).comp (cliffBridge D a)

theorem gammaR_ι_MtildeToReal (m : Mtilde D) :
    gammaR D a (R := R) (ι _ (MtildeToReal D m)) = 1 ⊗ₜ ι (formMtilde D a) m := by
  rw [gammaR, AlgHom.comp_apply, cliffBridge_ι_MtildeToReal, Algebra.TensorProduct.map_tmul,
    map_one, AlgHom.id_apply]

theorem gammaR_ι_mem (w : RealMtilde D) :
    gammaR D a (R := R) (ι _ w) ∈ tensorVectors (formMtilde D a) R := by
  rw [gammaR, AlgHom.comp_apply, cliffBridge, AlgHom.comp_apply, CliffordAlgebra.map_apply_ι]
  generalize (realTensorIsometry D a) w = t
  induction t with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add]; exact add_mem h₁ h₂
  | tmul r m =>
    rw [CliffordAlgebra.toBaseChange_ι, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact ⟨algebraMap ℝ R r ⊗ₜ ⟨ι _ m, m, rfl⟩, rfl⟩

theorem algebraMap_mul_mem_tensorEven (r : R) {x : R ⊗[ℚ] CliffordAlgebra (formMtilde D a)}
    (hx : x ∈ tensorEven (formMtilde D a) R) :
    algebraMap R _ r * x ∈ tensorEven (formMtilde D a) R := by
  obtain ⟨t, rfl⟩ := hx
  induction t with
  | add t₁ t₂ h₁ h₂ => rw [map_add, mul_add]; exact add_mem h₁ h₂
  | tmul r' e =>
    refine ⟨(r * r') ⊗ₜ e, ?_⟩
    change (r * r') ⊗ₜ (e : CliffordAlgebra (formMtilde D a)) =
      algebraMap R _ r * (r' ⊗ₜ (e : CliffordAlgebra (formMtilde D a)))
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Algebra.algebraMap_self, RingHom.id_apply]

theorem smul_mem_tensorEven (c : ℝ) {x : R ⊗[ℚ] CliffordAlgebra (formMtilde D a)}
    (hx : x ∈ tensorEven (formMtilde D a) R) : c • x ∈ tensorEven (formMtilde D a) R := by
  rw [← algebraMap_smul R c x, Algebra.smul_def]
  exact algebraMap_mul_mem_tensorEven D a _ hx

theorem mul_mem_tensorEven_of_mem_tensorVectors {x y : R ⊗[ℚ] CliffordAlgebra (formMtilde D a)}
    (hx : x ∈ tensorVectors (formMtilde D a) R) (hy : y ∈ tensorVectors (formMtilde D a) R) :
    x * y ∈ tensorEven (formMtilde D a) R := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨t', rfl⟩ := hy
  induction t with
  | add t₁ t₂ h₁ h₂ => rw [map_add, add_mul]; exact add_mem h₁ h₂
  | tmul r e =>
    induction t' with
    | add t₁ t₂ h₁ h₂ => rw [map_add, mul_add]; exact add_mem h₁ h₂
    | tmul r' e' =>
      obtain ⟨_, m, rfl⟩ := e
      obtain ⟨_, m', rfl⟩ := e'
      have hm : ι (formMtilde D a) m * ι (formMtilde D a) m' ∈ even (formMtilde D a) := by
        have := ι_mul_ι_mem_evenOdd_zero (formMtilde D a) m m'
        rw [← even_toSubmodule] at this
        exact this
      refine ⟨(r * r') ⊗ₜ ⟨_, hm⟩, ?_⟩
      change (r * r') ⊗ₜ (ι (formMtilde D a) m * ι (formMtilde D a) m') =
        (r ⊗ₜ ι (formMtilde D a) m) * (r' ⊗ₜ ι (formMtilde D a) m')
      rw [Algebra.TensorProduct.tmul_mul_tmul]

/-- `J_x` transported to `R ⊗[ℚ] C(Q̃_a)`. -/
def JR (x : RealDomain D a) : R ⊗[ℚ] CliffordAlgebra (formMtilde D a) :=
  gammaR D a (planeJ _ x)

theorem JR_mul_self (x : RealDomain D a) : JR D a (R := R) x * JR D a x = -1 := by
  rw [JR, ← map_mul, planeJ_mul_self, map_neg, map_one]

theorem JR_mem_tensorEven (x : RealDomain D a) :
    JR D a (R := R) x ∈ tensorEven (formMtilde D a) R := by
  induction x using Quotient.inductionOn' with
  | h p =>
    rw [JR, planeJ_mk, frameJ, wedge, map_smul, map_smul, map_sub, map_mul, map_mul]
    exact smul_mem_tensorEven D a _ (smul_mem_tensorEven D a _ (sub_mem
      (mul_mem_tensorEven_of_mem_tensorVectors D a (gammaR_ι_mem D a _) (gammaR_ι_mem D a _))
      (mul_mem_tensorEven_of_mem_tensorVectors D a (gammaR_ι_mem D a _) (gammaR_ι_mem D a _))))

theorem JR_conj_mem (x : RealDomain D a) (m : Mtilde D) :
    JR D a (R := R) x * (1 ⊗ₜ ι (formMtilde D a) m) * JR D a x ∈
      tensorVectors (formMtilde D a) R := by
  obtain ⟨z, hz⟩ := planeJ_mul_ι_mul_planeJ x (MtildeToReal D m)
  rw [JR, ← gammaR_ι_MtildeToReal, ← map_mul, ← map_mul, ← hz]
  exact gammaR_ι_mem D a z

theorem JR_comm_mem (x : RealDomain D a) (m : Mtilde D) :
    (1 ⊗ₜ ι (formMtilde D a) m) * JR D a (R := R) x - JR D a x * (1 ⊗ₜ ι (formMtilde D a) m) ∈
      tensorVectors (formMtilde D a) R := by
  obtain ⟨z, hz⟩ := ι_mul_planeJ_sub x (MtildeToReal D m)
  rw [JR, ← gammaR_ι_MtildeToReal, ← map_mul, ← map_mul, ← map_sub, ← hz]
  exact gammaR_ι_mem D a z

/-- **`h_x` on `R`-points**, as an algebra map `ℂ ⊗[ℝ] R → R ⊗[ℚ] C(Q̃_a)`,
`z ⊗ r ↦ r · (Re z - Im z · J_x)`, i.e. `z ⊗ r ↦ r · planeCplx x z̄`. The conjugate `z̄` is
the sign convention (fix A, Taylor 2026-12-22): with it the chart `τ ↦ h_{ψ⁻¹τ}` is
holomorphic, i.e. `F¹ = ℂ · Φ(τ)` (see the module docstring). -/
def psiR (x : RealDomain D a) :
    ℂ ⊗[ℝ] R →ₐ[ℝ] R ⊗[ℚ] CliffordAlgebra (formMtilde D a) :=
  Algebra.TensorProduct.lift ((gammaR D a).comp
      ((planeCplx _ x).comp (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ).toAlgHom))
    (Algebra.TensorProduct.includeLeft (S := ℝ)) fun z r => by
      rw [Algebra.TensorProduct.includeLeft_apply]
      have e : (r ⊗ₜ[ℚ] (1 : CliffordAlgebra (formMtilde D a))) =
          algebraMap R (R ⊗[ℚ] CliffordAlgebra (formMtilde D a)) r := by
        simp [Algebra.TensorProduct.algebraMap_apply]
      rw [e]
      exact (Algebra.commutes r _).symm

theorem psiR_tmul (x : RealDomain D a) (z : ℂ) (r : R) :
    psiR D a x (z ⊗ₜ r) = gammaR D a (planeCplx _ x (star z)) * (r ⊗ₜ 1) := by
  simp [psiR, Algebra.TensorProduct.lift_tmul, Complex.star_def]

theorem gammaR_planeCplx (x : RealDomain D a) (z : ℂ) :
    gammaR D a (R := R) (planeCplx _ x z) = z.re • (1 : R ⊗[ℚ] _) + z.im • JR D a x := by
  rw [planeCplx_apply, map_add, map_smul, map_smul, map_one, JR]

/-- Every value of `psiR` has the form `b + c J_x` with `b, c ∈ R`. -/
theorem psiR_eq (x : RealDomain D a) (t : ℂ ⊗[ℝ] R) :
    ∃ b c : R, psiR D a x t =
      b • (1 : R ⊗[ℚ] CliffordAlgebra (formMtilde D a)) + c • JR D a x := by
  induction t with
  | tmul z r =>
    refine ⟨algebraMap ℝ R (star z).re * r, algebraMap ℝ R (star z).im * r, ?_⟩
    rw [psiR_tmul, gammaR_planeCplx, ← algebraMap_smul R (star z).re,
      ← algebraMap_smul R (star z).im]
    have e : (r ⊗ₜ[ℚ] (1 : CliffordAlgebra (formMtilde D a))) =
        r • (1 : R ⊗[ℚ] CliffordAlgebra (formMtilde D a)) := by
      rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
      smul_smul, smul_smul]
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨b₁, c₁, e₁⟩ := h₁
    obtain ⟨b₂, c₂, e₂⟩ := h₂
    exact ⟨b₁ + b₂, c₁ + c₂, by rw [map_add, e₁, e₂, add_smul, add_smul]; abel⟩

/-- `R ⊗ ι(M̃_a)` as an `R`-submodule. -/
def vectorsR : Submodule R (R ⊗[ℚ] CliffordAlgebra (formMtilde D a)) where
  carrier := tensorVectors (formMtilde D a) R
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' r v hv := by
    rw [Algebra.smul_def]
    exact algebraMap_mul_mem_tensorVectors r hv

/-- `2` is invertible in a real algebra. -/
def invertibleTwoR : Invertible (2 : R) where
  invOf := algebraMap ℝ R (1 / 2)
  invOf_mul_self := by
    rw [← map_ofNat (algebraMap ℝ R) 2, ← map_mul]; norm_num
  mul_invOf_self := by
    rw [← map_ofNat (algebraMap ℝ R) 2, ← map_mul]; norm_num

theorem psiR_unit_mem (x : RealDomain D a) (u : (ℂ ⊗[ℝ] R)ˣ) :
    Units.map (psiR (R := R) D a x : ℂ ⊗[ℝ] R →* R ⊗[ℚ] CliffordAlgebra (formMtilde D a)) u ∈
      pointsGroup (formMtilde D a) R := by
  let _ := invertibleTwoR (R := R)
  rw [mem_pointsGroup_iff]
  have hev (t : ℂ ⊗[ℝ] R) : psiR D a x t ∈ tensorEven (formMtilde D a) R := by
    obtain ⟨b, c, e⟩ := psiR_eq D a x t
    rw [e, Algebra.smul_def, Algebra.smul_def, mul_one]
    have h1 := algebraMap_mul_mem_tensorEven D a b (one_mem_tensorEven (Q := formMtilde D a))
    rw [mul_one] at h1
    exact add_mem h1
      (algebraMap_mul_mem_tensorEven D a c (JR_mem_tensorEven D a x))
  have hconj (u : (ℂ ⊗[ℝ] R)ˣ) (m : Mtilde D) :
      psiR D a x (u : ℂ ⊗[ℝ] R) * (1 ⊗ₜ ι (formMtilde D a) m) *
        psiR D a x ((u⁻¹ : (ℂ ⊗[ℝ] R)ˣ) : ℂ ⊗[ℝ] R) ∈
        tensorVectors (formMtilde D a) R := by
    obtain ⟨b, c, e⟩ := psiR_eq D a x (u : ℂ ⊗[ℝ] R)
    obtain ⟨b', c', e'⟩ := psiR_eq D a x ((u⁻¹ : (ℂ ⊗[ℝ] R)ˣ) : ℂ ⊗[ℝ] R)
    have hxy : psiR D a x (u : ℂ ⊗[ℝ] R) * psiR D a x ((u⁻¹ : (ℂ ⊗[ℝ] R)ˣ) : ℂ ⊗[ℝ] R) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [e, e'] at hxy ⊢
    exact mul_mul_mem_of_mul_self_eq_neg_one (vectorsR D a) (JR_mul_self D a x)
      (one_tmul_ι_mem_tensorVectors m) (JR_conj_mem D a x m) (JR_comm_mem D a x m) hxy
  refine ⟨?_, ?_, fun m => ?_, fun m => ?_⟩
  · exact hev _
  · exact hev _
  · exact hconj u m
  · simpa using hconj u⁻¹ m

/-- **`h_x` on `R`-points:** `(ℂ ⊗[ℝ] R)ˣ → GSpin(Q̃_a)(R)`. -/
def deligneR (x : RealDomain D a) : (ℂ ⊗[ℝ] R)ˣ →* pointsGroup (formMtilde D a) R :=
  (Units.map (psiR (R := R) D a x : ℂ ⊗[ℝ] R →* R ⊗[ℚ] CliffordAlgebra (formMtilde D a))).codRestrict
    _ (psiR_unit_mem D a x)

theorem coe_deligneR (x : RealDomain D a) (u : (ℂ ⊗[ℝ] R)ˣ) :
    (((deligneR D a x u : pointsGroup (formMtilde D a) R) :
      (R ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) : R ⊗[ℚ] CliffordAlgebra (formMtilde D a)) =
      psiR D a x u := rfl

section Naturality

variable {R' : Type} [CommRing R'] [Algebra ℝ R'] [Algebra ℚ R'] [IsScalarTower ℚ ℝ R']

theorem tmap_toR (φ : R →ₐ[ℝ] R') (y : ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) :
    tmap (formMtilde D a) (φ.restrictScalars ℚ) (toR D a (R := R) y) = toR D a (R := R') y := by
  induction y with
  | tmul c e => simp [Algebra.TensorProduct.map_tmul]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]

theorem tmap_psiR (φ : R →ₐ[ℝ] R') (x : RealDomain D a) (t : ℂ ⊗[ℝ] R) :
    tmap (formMtilde D a) (φ.restrictScalars ℚ) (psiR D a x t) =
      psiR D a x (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) φ t) := by
  induction t with
  | tmul z r =>
    rw [Algebra.TensorProduct.map_tmul, psiR_tmul, psiR_tmul, map_mul, gammaR, AlgHom.comp_apply,
      tmap_toR, AlgHom.id_apply]
    simp [gammaR, Algebra.TensorProduct.map_tmul]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]

theorem pointsMap_deligneR (φ : R →ₐ[ℝ] R') (x : RealDomain D a) (u : (ℂ ⊗[ℝ] R)ˣ) :
    pointsMap (formMtilde D a) (φ.restrictScalars ℚ) (deligneR D a x u) =
      deligneR D a x (Units.map (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) φ :
        ℂ ⊗[ℝ] R →* ℂ ⊗[ℝ] R') u) := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_pointsMap, coe_deligneR, coe_deligneR, tmap_psiR]
  rfl

end Naturality

end Points

/-! ### `G(ℝ)` as the real points of the group scheme `G` -/

section RealPoints

open RealLocus.GSpinScheme

local notation "Φ" => cliffBridgeEquiv D a

theorem cliffBridge_ι_mem (w : RealMtilde D) :
    cliffBridge D a (ι _ w) ∈ tensorVectors (formMtilde D a) ℝ := by
  rw [cliffBridge, AlgHom.comp_apply, CliffordAlgebra.map_apply_ι]
  generalize (realTensorIsometry D a) w = t
  induction t with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
  | tmul r m =>
    rw [CliffordAlgebra.toBaseChange_ι]
    exact ⟨r ⊗ₜ ⟨ι _ m, m, rfl⟩, rfl⟩

theorem symm_one_tmul_ι (m : Mtilde D) :
    (Φ).symm (1 ⊗ₜ ι (formMtilde D a) m) = ι _ (MtildeToReal D m) := by
  rw [AlgEquiv.symm_apply_eq, cliffBridgeEquiv_apply, cliffBridge_ι_MtildeToReal]

/-- **Vectors correspond:** `Φ z ∈ ℝ ⊗ ι(M̃_a)` iff `z ∈ ι(M̃_{a,ℝ})`. -/
theorem cliffBridgeEquiv_mem_tensorVectors_iff (z : CliffordAlgebra (realFormMtilde D a)) :
    Φ z ∈ tensorVectors (formMtilde D a) ℝ ↔ z ∈ LinearMap.range (ι (realFormMtilde D a)) := by
  constructor
  · intro hz
    suffices h : ∀ y ∈ tensorVectors (formMtilde D a) ℝ,
        (Φ).symm y ∈ LinearMap.range (ι (realFormMtilde D a)) by
      simpa using h _ hz
    rintro _ ⟨t, rfl⟩
    induction t with
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
    | tmul r w =>
      obtain ⟨_, m, rfl⟩ := w
      have e : (LinearMap.range (ι (formMtilde D a))).subtype.lTensor ℝ
          (r ⊗ₜ ⟨ι (formMtilde D a) m, m, rfl⟩) = r • ((1 : ℝ) ⊗ₜ ι (formMtilde D a) m) := by
        rw [LinearMap.lTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl
      rw [e, map_smul, symm_one_tmul_ι]
      exact ⟨r • MtildeToReal D m, map_smul _ _ _⟩
  · rintro ⟨w, rfl⟩
    rw [cliffBridgeEquiv_apply]
    exact cliffBridge_ι_mem D a w

/-- **Even parts correspond:** `Φ z ∈ ℝ ⊗ C₀(Q̃_a)` iff `z ∈ C₀(Q̃_{a,ℝ})`. -/
theorem cliffBridgeEquiv_mem_tensorEven_iff (z : CliffordAlgebra (realFormMtilde D a)) :
    Φ z ∈ tensorEven (formMtilde D a) ℝ ↔ z ∈ even (realFormMtilde D a) := by
  constructor
  · intro hz
    suffices h : ∀ y ∈ tensorEven (formMtilde D a) ℝ, (Φ).symm y ∈ even (realFormMtilde D a) by
      simpa using h _ hz
    have h1 : ∀ c ∈ even (formMtilde D a), (Φ).symm ((1 : ℝ) ⊗ₜ c) ∈ even (realFormMtilde D a) := by
      intro c hc
      rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hc
      refine CliffordAlgebra.even_induction (Q := formMtilde D a)
        (motive := fun c _ => (Φ).symm ((1 : ℝ) ⊗ₜ c) ∈ even (realFormMtilde D a))
        ?_ ?_ ?_ c hc
      · intro q
        rw [← Algebra.TensorProduct.algebraMap_apply',
          IsScalarTower.algebraMap_apply ℚ ℝ (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)),
          AlgEquiv.commutes]
        exact (even _).algebraMap_mem _
      · intro x y _ _ hx hy
        rw [TensorProduct.tmul_add, map_add]
        exact add_mem hx hy
      · intro m₁ m₂ x _ hx
        have e : (1 : ℝ) ⊗ₜ[ℚ] (ι (formMtilde D a) m₁ * ι (formMtilde D a) m₂ * x) =
            ((1 : ℝ) ⊗ₜ ι (formMtilde D a) m₁) * ((1 : ℝ) ⊗ₜ ι (formMtilde D a) m₂) *
              ((1 : ℝ) ⊗ₜ x) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            one_mul, one_mul]
        rw [e, map_mul, map_mul, symm_one_tmul_ι, symm_one_tmul_ι]
        refine (even _).mul_mem ?_ hx
        have := ι_mul_ι_mem_evenOdd_zero (realFormMtilde D a) (MtildeToReal D m₁)
          (MtildeToReal D m₂)
        rw [← even_toSubmodule] at this
        exact this
    rintro _ ⟨t, rfl⟩
    induction t with
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
    | tmul r c =>
      have e : (Subalgebra.toSubmodule (even (formMtilde D a))).subtype.lTensor ℝ (r ⊗ₜ c) =
          r • ((1 : ℝ) ⊗ₜ (c : CliffordAlgebra (formMtilde D a))) := by
        rw [LinearMap.lTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rfl
      rw [e, map_smul]
      exact Subalgebra.smul_mem _ (h1 c c.2) r
  · intro hz
    rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hz
    refine CliffordAlgebra.even_induction (Q := realFormMtilde D a)
      (motive := fun z _ => Φ z ∈ tensorEven (formMtilde D a) ℝ) ?_ ?_ ?_ z hz
    · intro r
      rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
      exact smul_mem_tensorEven D a r one_mem_tensorEven
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro m₁ m₂ x _ hx
      rw [map_mul, map_mul]
      refine mul_mem_tensorEven (mul_mem_tensorEven_of_mem_tensorVectors D a ?_ ?_) hx
      · rw [cliffBridgeEquiv_apply]; exact cliffBridge_ι_mem D a m₁
      · rw [cliffBridgeEquiv_apply]; exact cliffBridge_ι_mem D a m₂

theorem mem_pointsGroup_real_iff (g : (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
    g ∈ pointsGroup (formMtilde D a) ℝ ↔
      Units.map ((Φ).symm : ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a) →*
        CliffordAlgebra (realFormMtilde D a)) g ∈ RealG D a := by
  set e := (Φ).symm
  have hE (z : ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) :
      z ∈ tensorEven (formMtilde D a) ℝ ↔ e z ∈ even (realFormMtilde D a) := by
    rw [← cliffBridgeEquiv_mem_tensorEven_iff D a (e z)]
    simp [e]
  have hV (z : ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) :
      z ∈ tensorVectors (formMtilde D a) ℝ ↔ e z ∈ LinearMap.range (ι (realFormMtilde D a)) := by
    rw [← cliffBridgeEquiv_mem_tensorVectors_iff D a (e z)]
    simp [e]
  have hconj (x y : ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) :
      (∀ v ∈ tensorVectors (formMtilde D a) ℝ, x * v * y ∈ tensorVectors (formMtilde D a) ℝ) ↔
        ∀ c ∈ LinearMap.range (ι (realFormMtilde D a)),
          e x * c * e y ∈ LinearMap.range (ι (realFormMtilde D a)) := by
    constructor
    · intro h c hc
      have := (hV _).mp (h (e.symm c) ((hV _).mpr (by simpa using hc)))
      simpa using this
    · intro h v hv
      rw [hV]
      simpa using h (e v) ((hV v).mp hv)
  change _ ∧ _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _ ∧ _
  rw [hE, hE, hconj, hconj]
  simp [RealLocus.PreservesVectors, RealLocus.cliffordAdjoint, e]

/-- **`G(ℝ)` is the group of real points of `G`**: the `ℝ`-points `GSpin(Q̃_a)(ℝ)` of the group
scheme (`pointsGroup`, inside `(ℝ ⊗[ℚ] C(Q̃_a))ˣ`) are the workspace's
`G(ℝ) = GSpin(Q̃_{a,ℝ})`, through `cliffBridgeEquiv`. -/
def realPointsMulEquiv : pointsGroup (formMtilde D a) ℝ ≃* RealG D a where
  toFun g := ⟨Units.map ((Φ).symm : ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a) →*
      CliffordAlgebra (realFormMtilde D a)) (g : (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ),
    (mem_pointsGroup_real_iff D a _).mp g.2⟩
  invFun x := ⟨Units.map ((Φ : CliffordAlgebra (realFormMtilde D a) →*
      ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))) (x : (CliffordAlgebra (realFormMtilde D a))ˣ),
    (mem_pointsGroup_real_iff D a _).mpr (by
      convert x.2
      ext
      simp)⟩
  left_inv g := by ext; simp
  right_inv x := by ext; simp
  map_mul' g h := by ext; simp

theorem coe_realPointsMulEquiv (g : pointsGroup (formMtilde D a) ℝ) :
    (((realPointsMulEquiv D a g : RealG D a) : (CliffordAlgebra (realFormMtilde D a))ˣ) :
      CliffordAlgebra (realFormMtilde D a)) =
      (Φ).symm ((g : (ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
        ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) := rfl

/-- **`G_ℝ(ℝ) ≃* G(ℝ)`**: the real points of the Hopf algebra `ℝ ⊗[ℚ] 𝒪(G)` (Tau Ceti's base
change, with the convolution product) are the workspace's `G(ℝ) = GSpin(Q̃_{a,ℝ})`. -/
def hopfRealPointsMulEquiv :
    WithConv (TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a) →ₐ[ℝ] ℝ) ≃*
      RealG D a :=
  (TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a)
    (R := ℝ)).symm.trans
    ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℝ)).trans (realPointsMulEquiv D a))

end RealPoints

/-! ### Equivariance of `h_x` on `R`-points -/

section PointsEquivariance

open RealLocus.GSpinScheme

variable {R : Type} [CommRing R] [Algebra ℝ R] [Algebra ℚ R] [IsScalarTower ℚ ℝ R]

theorem tmap_ofId_eq_toR (y : ℝ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) :
    tmap (formMtilde D a) ((Algebra.ofId ℝ R).restrictScalars ℚ) y = toR D a (R := R) y := by
  induction y with
  | tmul c e => simp [Algebra.TensorProduct.map_tmul]
  | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-- `h_{g x} = g h_x g⁻¹` in `R ⊗[ℚ] C(Q̃_a)`. -/
theorem psiR_adIso_smul (g : RealG D a) (x : RealDomain D a) (t : ℂ ⊗[ℝ] R) :
    psiR D a (adIso (realFormMtilde D a) g • x) t =
      toR D a (cliffBridgeEquiv D a ((g : (CliffordAlgebra (realFormMtilde D a))ˣ) :
          CliffordAlgebra (realFormMtilde D a))) * psiR D a x t *
        toR D a (cliffBridgeEquiv D a (((g⁻¹ : RealG D a) :
          (CliffordAlgebra (realFormMtilde D a))ˣ) : CliffordAlgebra (realFormMtilde D a))) := by
  induction t with
  | tmul z r =>
    rw [psiR_tmul, psiR_tmul, planeCplx_adIso_smul, map_mul, map_mul, gammaR, AlgHom.comp_apply,
      AlgHom.comp_apply, AlgHom.comp_apply, ← cliffBridgeEquiv_apply, ← cliffBridgeEquiv_apply,
      ← cliffBridgeEquiv_apply]
    have hc : (r ⊗ₜ[ℚ] (1 : CliffordAlgebra (formMtilde D a))) =
        algebraMap R (R ⊗[ℚ] CliffordAlgebra (formMtilde D a)) r := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [hc, mul_assoc _ _ (algebraMap R _ r), mul_assoc, mul_assoc, mul_assoc,
      ← Algebra.commutes r]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, mul_add, add_mul]

/-- **`h_{g x} = g h_x g⁻¹` on `R`-points**, with `g ∈ G(ℝ)` mapped to `G(R)`. -/
theorem deligneR_adIso_smul (g : RealG D a) (x : RealDomain D a) (u : (ℂ ⊗[ℝ] R)ˣ) :
    deligneR D a (adIso (realFormMtilde D a) g • x) u =
      pointsMap (formMtilde D a) ((Algebra.ofId ℝ R).restrictScalars ℚ)
          ((realPointsMulEquiv D a).symm g) * deligneR D a x u *
        (pointsMap (formMtilde D a) ((Algebra.ofId ℝ R).restrictScalars ℚ)
          ((realPointsMulEquiv D a).symm g))⁻¹ := by
  rw [← map_inv, ← map_inv]
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul]
  rw [coe_pointsMap, coe_pointsMap, coe_deligneR, coe_deligneR, tmap_ofId_eq_toR,
    tmap_ofId_eq_toR, psiR_adIso_smul]
  rfl

end PointsEquivariance

/-! ### Transitivity on `𝒟` and `X ≅ 𝒟` -/

section DomainOrbit

variable {D a}

theorem realFormMtilde_negVector :
    realFormMtilde D a ((((1 : ℝ), (-1 : ℝ)), 0), 0) < 0 := by
  rw [realFormMtilde_apply, realFormM_apply]
  simp

/-- **`G(ℝ)` acts transitively on `𝒟`.** -/
theorem exists_realG_smul_eq (ha : a ≠ 0) (x y : RealDomain D a) :
    ∃ g : RealG D a, adIso (realFormMtilde D a) g • x = y :=
  exists_GSpin_smul_eq (realFormMtilde_nondegenerate D a ha) ⟨_, realFormMtilde_negVector⟩ x y

/-- **`G(ℝ)₊` acts transitively on `𝒟⁺`.** (Any `g` with `g x = y`, `x, y ∈ 𝒟⁺`, has
`Ns(g) > 0` by Lemma 3.1(4).) -/
theorem exists_GPlus_smul_eq (ha : 0 < a) {x y : RealDomain D a} (hx : x ∈ domainPlus D a)
    (hy : y ∈ domainPlus D a) : ∃ g ∈ GPlus ha.ne', adIso (realFormMtilde D a) g • x = y := by
  obtain ⟨g, rfl⟩ := exists_realG_smul_eq ha.ne' x y
  exact ⟨g, ((adIso_smul_mem_domainPlus_iff ha g x).mp hy).mp hx, rfl⟩

/-- **`X`**: the `G(ℝ)`-conjugacy class of `h_{x₀}` (on real points). -/
def deligneOrbit (x₀ : RealDomain D a) : Set (ℂˣ →* RealG D a) :=
  {h | ∃ g : RealG D a, h = (MulAut.conj g).toMonoidHom.comp (deligneReal _ x₀)}

theorem conj_comp_deligneReal (g : RealG D a) (x : RealDomain D a) :
    (MulAut.conj g).toMonoidHom.comp (deligneReal _ x) = deligneReal _ (adIso (realFormMtilde D a) g • x) := by
  ext1 z
  rw [deligneReal_adIso_smul]
  rfl

/-- The image of `x ↦ h_x` is the conjugacy class of any `h_{x₀}`. -/
theorem range_deligneReal (ha : a ≠ 0) (x₀ : RealDomain D a) :
    Set.range (deligneReal (realFormMtilde D a)) = deligneOrbit x₀ := by
  ext h
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := exists_realG_smul_eq ha x₀ x
    exact ⟨g, (conj_comp_deligneReal g x₀).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨adIso (realFormMtilde D a) g • x₀, (conj_comp_deligneReal g x₀).symm⟩

/-- **`𝒟 ≅ X`**: `x ↦ h_x` is a bijection from `𝒟` onto the `G(ℝ)`-conjugacy class of `h_{x₀}`. -/
def domainEquivDeligneOrbit (ha : a ≠ 0) (x₀ : RealDomain D a) :
    RealDomain D a ≃ deligneOrbit x₀ :=
  (Equiv.ofInjective _ deligneReal_injective).trans (Equiv.subtypeEquivRight fun h => Set.ext_iff.mp (range_deligneReal ha x₀) h)

theorem coe_domainEquivDeligneOrbit (ha : a ≠ 0) (x₀ x : RealDomain D a) :
    (domainEquivDeligneOrbit ha x₀ x : ℂˣ →* RealG D a) = deligneReal _ x := rfl

/-- **The bijection is `G(ℝ)`-equivariant:** `h_{g x} = g h_x g⁻¹`. -/
theorem domainEquivDeligneOrbit_smul (ha : a ≠ 0) (x₀ x : RealDomain D a) (g : RealG D a) :
    (domainEquivDeligneOrbit ha x₀ (adIso (realFormMtilde D a) g • x) : ℂˣ →* RealG D a) =
      (MulAut.conj g).toMonoidHom.comp (domainEquivDeligneOrbit ha x₀ x) :=
  (conj_comp_deligneReal g x).symm

end DomainOrbit

/-! ### `h_x` as a homomorphism of algebraic groups `𝕊 → G_ℝ` -/

section Hopf

open RealLocus.GSpinScheme TauCeti

/-- The `ℚ`-algebra structure of a real algebra. -/
abbrev ratAlgebra (A : Type) [CommRing A] [Algebra ℝ A] : Algebra ℚ A :=
  ((algebraMap ℝ A).comp (algebraMap ℚ ℝ)).toAlgebra

theorem ratAlgebra_isScalarTower (A : Type) [CommRing A] [Algebra ℝ A] :
    letI := ratAlgebra A
    IsScalarTower ℚ ℝ A :=
  letI := ratAlgebra A
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local notation "S₀" => CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Gℝ" => TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a)

/-- The component of `h_x` at a real algebra `A`: `𝕊(A) → G(A)`. -/
def deligneComp (x : RealDomain D a) (A : CommAlgCat.{0} ℝ) :
    WithConv (DeligneTorus.S →ₐ[ℝ] A) →* WithConv (Gℝ →ₐ[ℝ] A) :=
  letI := ratAlgebra A
  haveI := ratAlgebra_isScalarTower A
  (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := A)).toMonoidHom.comp
    ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ A)).symm.toMonoidHom.comp
      ((deligneR D a x (R := A)).comp (DeligneTorus.pointsMulEquiv A).toMonoidHom))

theorem deligneComp_natural (x : RealDomain D a) {A B : CommAlgCat.{0} ℝ} (φ : A ⟶ B)
    (p : WithConv (DeligneTorus.S →ₐ[ℝ] A)) :
    deligneComp D a x B (AlgHom.mapValue φ.hom p) =
      AlgHom.mapValue φ.hom (deligneComp D a x A p) := by
  letI := ratAlgebra A
  haveI := ratAlgebra_isScalarTower A
  letI := ratAlgebra B
  haveI := ratAlgebra_isScalarTower B
  simp only [deligneComp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
  rw [AlgHom.mapValue_baseChangePointsMulEquiv, DeligneTorus.pointsMulEquiv_mapValue]
  congr 1
  rw [MulEquiv.symm_apply_eq]
  have h := map_pointsMulEquiv (Q := formMtilde D a)
    (A := CommAlgCat.of ℚ A) (B := CommAlgCat.of ℚ B) (CommAlgCat.ofHom (φ.hom.restrictScalars ℚ))
    ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ A)).symm
      (deligneR D a x (DeligneTorus.pointsMulEquiv A p)))
  rw [MulEquiv.apply_symm_apply, CommAlgCat.hom_ofHom] at h
  rw [← h]
  exact (pointsMap_deligneR D a φ.hom x _).symm

/-- `h_x` as a natural transformation of functors of points `𝕊 ⟶ G_ℝ`. -/
def deligneNat (x : RealDomain D a) :
    HopfAlgebra.pointsFunctor (R := ℝ) (H := S₀) ⟶ HopfAlgebra.pointsFunctor (R := ℝ) (H := Gℝ) where
  app A := GrpCat.ofHom (deligneComp D a x A)
  naturality A B φ := by
    ext p
    exact deligneComp_natural D a x φ p

/-- **The Deligne homomorphism `h_x : 𝕊 → G_ℝ`** of the oriented positive plane `x`, as a
morphism of commutative Hopf `ℝ`-algebras `ℝ ⊗[ℚ] 𝒪(G) ⟶ 𝒪(𝕊)` (Tau Ceti's convention for
`TauCeti.Shimura.PureDatum.X`). On `A`-points it is `z ↦ Re z - Im z · J_x` (`deligneHom_points`). -/
def deligneHom (x : RealDomain D a) : Gℝ ⟶ S₀ :=
  CommHopfAlgCat.homOfPointsMap (deligneNat D a x)

/-- On `A`-points, `h_x` is `deligneComp`. -/
theorem deligneHom_points (x : RealDomain D a) (A : CommAlgCat.{0} ℝ)
    (p : WithConv (DeligneTorus.S →ₐ[ℝ] A)) :
    (CommHopfAlgCat.Hom.mapPointsFunctor (deligneHom D a x)).app A p = deligneComp D a x A p := by
  rw [deligneHom, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap]
  rfl

/-- The conjugation action of `G_ℝ(ℝ)` on homomorphisms `𝕊 → G_ℝ` (as in Tau Ceti's
`ShimuraData/Pure.lean`, where the point type must be unfolded for instance search). -/
noncomputable local instance :
    MulAction (HopfAlgebra.points (R := ℝ) (H := ℝ ⊗[ℚ] (gspinHopf D a)) (CommAlgCat.of ℝ ℝ))
      (Gℝ ⟶ S₀) :=
  CommHopfAlgCat.instMulActionHom (H := Gℝ) (L := S₀)

/-- **The real conjugacy class `X` of `h_x`** (Tau Ceti's `ShimuraData.ConjugacyClass`), the
candidate `X` field of the GSpin Shimura datum. -/
def deligneClass (x : RealDomain D a) : ShimuraData.ConjugacyClass Gℝ :=
  ShimuraData.ConjugacyClass.ofHom (deligneHom D a x)

theorem deligneHom_mem_deligneClass (x : RealDomain D a) :
    deligneHom D a x ∈ (deligneClass D a x).orbit :=
  ShimuraData.ConjugacyClass.mem_orbit_iff.mpr rfl

/-- **Compatibility with the `𝒟`-action.** Under `G_ℝ(ℝ) ≃* G(ℝ)` (`hopfRealPointsMulEquiv`),
conjugating the Hopf morphism `h_x` by `g` is `h_{g x}`. -/
theorem smul_deligneHom (g : RealG D a) (x : RealDomain D a) :
    ((hopfRealPointsMulEquiv D a).symm g) • deligneHom D a x =
      deligneHom D a (adIso (realFormMtilde D a) g • x) := by
  rw [← CommHopfAlgCat.homOfPointsMap_mapPointsFunctor (_ • deligneHom D a x)]
  conv_rhs => rw [deligneHom]
  congr 1
  ext A p
  change _ = deligneComp D a (adIso (realFormMtilde D a) g • x) A p
  have hmap (h : Gℝ ⟶ S₀) (s : WithConv (DeligneTorus.S →ₐ[ℝ] A)) :
      (CommHopfAlgCat.Hom.mapPointsFunctor h).app A s = BialgHom.mapDomain h.hom s :=
    ((BialgHom.mapDomain_apply h.hom s).trans (h.mapPointsFunctor_app_apply A s).symm).symm
  rw [hmap, CommHopfAlgCat.Hom.mapDomain_smul_apply, ← hmap, deligneHom_points]
  letI := ratAlgebra A
  haveI := ratAlgebra_isScalarTower A
  simp only [deligneComp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
  have key : TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a)
      (R := A) ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ A)).symm
        (pointsMap (formMtilde D a) ((Algebra.ofId ℝ A).restrictScalars ℚ)
          ((realPointsMulEquiv D a).symm g))) =
      HopfAlgebra.extendPoint _ A ((hopfRealPointsMulEquiv D a).symm g) := by
    change _ = AlgHom.mapValue (Algebra.ofId ℝ A)
      (TauCeti.AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℝ)
        ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℝ)).symm
          ((realPointsMulEquiv D a).symm g)))
    rw [AlgHom.mapValue_baseChangePointsMulEquiv]
    congr 1
    rw [MulEquiv.symm_apply_eq]
    have h := map_pointsMulEquiv (Q := formMtilde D a)
      (A := CommAlgCat.of ℚ ℝ) (B := CommAlgCat.of ℚ A)
      (CommAlgCat.ofHom ((Algebra.ofId ℝ A).restrictScalars ℚ))
      ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℝ)).symm
        ((realPointsMulEquiv D a).symm g))
    rw [MulEquiv.apply_symm_apply, CommAlgCat.hom_ofHom] at h
    exact h
  rw [deligneR_adIso_smul, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, key]

/-- **The Hopf-level class `X` is `{h_x : x ∈ 𝒟}`** (one direction): every `h_x` is conjugate to
`h_{x₀}` under `G_ℝ(ℝ)`. -/
theorem exists_smul_deligneHom_eq (ha : a ≠ 0) (x₀ x : RealDomain D a) :
    ∃ g : WithConv (TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a) →ₐ[ℝ] ℝ),
      g • deligneHom D a x₀ = deligneHom D a x := by
  obtain ⟨g, hg⟩ := exists_realG_smul_eq ha x₀ x
  exact ⟨(hopfRealPointsMulEquiv D a).symm g, by rw [smul_deligneHom, hg]⟩

/-- (Other direction) every `G_ℝ(ℝ)`-conjugate of `h_x` is some `h_y`. -/
theorem smul_deligneHom_eq_deligneHom
    (g : WithConv (TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a) →ₐ[ℝ] ℝ))
    (x : RealDomain D a) :
    g • deligneHom D a x =
      deligneHom D a (adIso (realFormMtilde D a) (hopfRealPointsMulEquiv D a g) • x) := by
  rw [← smul_deligneHom, MulEquiv.symm_apply_apply]

end Hopf

/-! ### SV1: the adjoint Hodge types of `h_x`

The proof embeds `Lie(G_ℝ)` into `C(Q̃_a)`: a tangent vector `d` (a counit derivation of
`ℝ ⊗[ℚ] 𝒪(G)` with values in `B`) has dual-number point `1 + ε X_d ∈ GSpin(B[ε]) ⊆ (B[ε] ⊗ C)ˣ`,
and `tangentElt d := X_d ∈ B ⊗[ℚ] C(Q̃_a)`. This is injective (`eq_zero_of_tangentElt_eq_zero`),
`B`-linear for scalars (`tangentElt_smul`) and turns Tau Ceti's adjoint action into conjugation
(`tangentElt_adDerivation`). On `E ⊗[ℚ] C` for a complex algebra `E`, `h_x(t) = z₂ e₊ + z₁ e₋`
with `e_± = (1 ∓ iJ_x)/2` complementary idempotents (`psiR_eq_split`), so conjugation by `h_x(t)`
has eigenvalues `z_j / z_k ∈ {1, z₁/z₂, z₂/z₁}` (`eq_zero_of_psiR_comm`). At Tau Ceti's universal
point `splittingPoint` of `𝕊` over `ℂ[ℤ²]` these are the characters of types `(0,0)`, `(-1,1)`,
`(1,-1)`, which gives `hasShimuraAdjointHodgeTypes_deligneHom`. -/

section ShimuraSV1

open CategoryTheory TauCeti RealLocus.GSpinScheme TensorProduct Polynomial

set_option linter.unusedSectionVars false

/-- `ℂ ⊗[ℝ] E`, elaborated before any `ℂ`-algebra structure on `E` is in scope (this fixes the
`ℝ`-module structure on `E` to the one from `Algebra ℝ E`). -/
abbrev CtE (E : Type) [CommRing E] [Algebra ℝ E] : Type := ℂ ⊗[ℝ] E

section Blocks

variable {E A' : Type*} [CommRing E] [Ring A'] [Algebra E A']

/-- **Block decomposition for a split operator.** Let `e₊, e₋` be complementary orthogonal
idempotents of an `E`-algebra `A'` without `E`-torsion, and let `u = z₁ e₊ + z₂ e₋`. If
`χ Y u = u Y` and `z_j ≠ χ z_k` for all `j, k`, then `Y = 0`. -/
theorem eq_zero_of_smul_mul_eq_mul {eP eM u Y : A'} {z₁ z₂ χ : E}
    (hsum : eP + eM = 1) (hPP : eP * eP = eP) (hMM : eM * eM = eM) (hPM : eP * eM = 0)
    (hMP : eM * eP = 0)
    (htors : ∀ r : E, r ≠ 0 → ∀ Z : A', algebraMap E A' r * Z = 0 → Z = 0)
    (hu : u = algebraMap E A' z₁ * eP + algebraMap E A' z₂ * eM)
    (hY : algebraMap E A' χ * Y * u = u * Y)
    (h₁₁ : z₁ ≠ χ * z₁) (h₁₂ : z₁ ≠ χ * z₂) (h₂₁ : z₂ ≠ χ * z₁) (h₂₂ : z₂ ≠ χ * z₂) :
    Y = 0 := by
  have comm (r : E) (b : A') : b * algebraMap E A' r = algebraMap E A' r * b :=
    (Algebra.commutes r b).symm
  have hPu : eP * u = algebraMap E A' z₁ * eP := by
    rw [hu, mul_add, ← mul_assoc, ← mul_assoc, comm, comm, mul_assoc, mul_assoc, hPP, hPM,
      mul_zero, add_zero]
  have hMu : eM * u = algebraMap E A' z₂ * eM := by
    rw [hu, mul_add, ← mul_assoc, ← mul_assoc, comm, comm, mul_assoc, mul_assoc, hMP, hMM,
      mul_zero, zero_add]
  have huP : u * eP = algebraMap E A' z₁ * eP := by
    rw [hu, add_mul, mul_assoc, mul_assoc, hPP, hMP, mul_zero, add_zero]
  have huM : u * eM = algebraMap E A' z₂ * eM := by
    rw [hu, add_mul, mul_assoc, mul_assoc, hPM, hMM, mul_zero, zero_add]
  have block {f g : A'} {z w : E} (hf : f * u = algebraMap E A' z * f)
      (hg : u * g = algebraMap E A' w * g) (hne : z ≠ χ * w) : f * Y * g = 0 := by
    apply htors (z - χ * w) (sub_ne_zero.mpr hne)
    have e1 : f * (u * Y) * g = algebraMap E A' z * (f * Y * g) := by
      rw [← mul_assoc f, hf]; noncomm_ring
    have e2 : f * (algebraMap E A' χ * Y * u) * g = algebraMap E A' (χ * w) * (f * Y * g) := by
      calc f * (algebraMap E A' χ * Y * u) * g = f * algebraMap E A' χ * Y * (u * g) := by
            noncomm_ring
        _ = _ := by
          rw [hg, comm, map_mul]
          rw [show algebraMap E A' χ * f * Y * (algebraMap E A' w * g) =
              algebraMap E A' χ * (f * Y * algebraMap E A' w) * g by noncomm_ring, comm]
          noncomm_ring
    rw [map_sub, sub_mul, ← e1, ← e2, hY, sub_self]
  have hY' : Y = (eP + eM) * Y * (eP + eM) := by rw [hsum, one_mul, mul_one]
  rw [hY', add_mul, add_mul, mul_add, mul_add, block hPu huP h₁₁, block hPu huM h₁₂,
    block hMu huP h₂₁, block hMu huM h₂₂, add_zero, add_zero]

end Blocks

section PsiTmul

variable {E : Type} [CommRing E] [Algebra ℝ E] [Algebra ℚ E] [IsScalarTower ℚ ℝ E]

/-- `h_x(c ⊗ r) = (Re c) r - (Im c) r J_x`, with all scalars written through `E`. -/
theorem psiR_tmul_eq (x : RealDomain D a) (c : ℂ) (r : E) :
    psiR D a x (c ⊗ₜ r) =
      algebraMap E _ (algebraMap ℝ E c.re * r) -
        algebraMap E _ (algebraMap ℝ E c.im * r) * JR D a x := by
  have hr : (r ⊗ₜ[ℚ] (1 : CliffordAlgebra (formMtilde D a))) = algebraMap E _ r := by
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hR (s : ℝ) : algebraMap ℝ (E ⊗[ℚ] CliffordAlgebra (formMtilde D a)) s =
      algebraMap E _ (algebraMap ℝ E s) := by
    simp [Algebra.TensorProduct.algebraMap_apply]
  rw [psiR_tmul, gammaR_planeCplx, hr, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Algebra.smul_def c.re, Algebra.smul_def (-c.im), hR, hR, map_neg, map_neg, neg_mul,
    ← sub_eq_add_neg, mul_one, sub_mul, mul_assoc, ← Algebra.commutes r (JR D a x), ← mul_assoc,
    map_mul, map_mul]

end PsiTmul

section Eigen

variable {E : Type} [CommRing E] [Algebra ℝ E] [Algebra ℚ E] [IsScalarTower ℚ ℝ E]
  [Algebra ℂ E] [IsScalarTower ℝ ℂ E]

local notation "Cl" => CliffordAlgebra (formMtilde D a)

/-- Evaluation of `E`-polynomials at `J_x ∈ E ⊗[ℚ] C(Q̃_a)`. -/
abbrev evJ (x : RealDomain D a) : E[X] →ₐ[E] E ⊗[ℚ] Cl := Polynomial.aeval (JR D a (R := E) x)

theorem evJ_X_sq_add_one (x : RealDomain D a) : evJ D a x ((X : E[X]) ^ 2 + 1) = 0 := by
  simp [pow_two, JR_mul_self]

theorem evJ_eq_of_eq (x : RealDomain D a) {P P' Rm : E[X]} (h : P = P' + Rm * (X ^ 2 + 1)) :
    evJ D a x P = evJ D a x P' := by
  rw [h, map_add, map_mul, evJ_X_sq_add_one, mul_zero, add_zero]

/-- `i ∈ E`. -/
abbrev iE : E := algebraMap ℂ E Complex.I
/-- `1/2 ∈ E`. -/
abbrev hE : E := algebraMap ℝ E (1 / 2)

theorem iE_mul_self : (iE : E) * iE = -1 := by
  rw [← map_mul, Complex.I_mul_I, map_neg, map_one]

theorem two_mul_hE : (2 : E) * hE = 1 := by
  rw [hE, ← map_ofNat (algebraMap ℝ E) 2, ← map_mul]; norm_num

/-- The polynomials of the idempotents `(1 ∓ i J)/2`. -/
abbrev pPlus : E[X] := C hE * (1 - C iE * X)
abbrev pMinus : E[X] := C hE * (1 + C iE * X)

theorem C_iE_sq : (C (iE : E)) * C iE = -1 := by rw [← C_mul, iE_mul_self, C_neg, C_1]
theorem C_two_hE : (2 : E[X]) * C hE = 1 := by
  rw [show (2 : E[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul, two_mul_hE, C_1]

/-- `e₊ = (1 - iJ)/2`, `e₋ = (1 + iJ)/2`. -/
abbrev ePlus (x : RealDomain D a) : E ⊗[ℚ] Cl := evJ D a x pPlus
abbrev eMinus (x : RealDomain D a) : E ⊗[ℚ] Cl := evJ D a x pMinus

theorem ePlus_add_eMinus (x : RealDomain D a) : ePlus D a (E := E) x + eMinus D a x = 1 := by
  rw [ePlus, eMinus, ← map_add, ← map_one (evJ D a x)]
  congr 1
  linear_combination (C_two_hE (E := E))

theorem ePlus_mul_eMinus (x : RealDomain D a) : ePlus D a (E := E) x * eMinus D a x = 0 := by
  rw [ePlus, eMinus, ← map_mul, ← map_zero (evJ D a x)]
  refine evJ_eq_of_eq D a x (Rm := C hE * C hE) ?_
  linear_combination (-(C hE * C hE * X ^ 2)) * (C_iE_sq (E := E))

theorem eMinus_mul_ePlus (x : RealDomain D a) : eMinus D a (E := E) x * ePlus D a x = 0 := by
  rw [ePlus, eMinus, ← map_mul, ← map_zero (evJ D a x)]
  refine evJ_eq_of_eq D a x (Rm := C hE * C hE) ?_
  linear_combination (-(C hE * C hE * X ^ 2)) * (C_iE_sq (E := E))

theorem ePlus_mul_self (x : RealDomain D a) : ePlus D a (E := E) x * ePlus D a x = ePlus D a x := by
  rw [ePlus, ← map_mul]
  refine evJ_eq_of_eq D a x (Rm := -(C hE * C hE)) ?_
  linear_combination (C hE * C hE * X ^ 2) * (C_iE_sq (E := E)) +
    (C hE * (1 - C iE * X)) * (C_two_hE (E := E))

theorem eMinus_mul_self (x : RealDomain D a) :
    eMinus D a (E := E) x * eMinus D a x = eMinus D a x := by
  rw [eMinus, ← map_mul]
  refine evJ_eq_of_eq D a x (Rm := -(C hE * C hE)) ?_
  linear_combination (C hE * C hE * X ^ 2) * (C_iE_sq (E := E)) +
    (C hE * (1 + C iE * X)) * (C_two_hE (E := E))


theorem evJ_C (x : RealDomain D a) (r : E) :
    evJ D a x (C r) = algebraMap E (E ⊗[ℚ] Cl) r := Polynomial.aeval_C _ _

/-- `h_x(t) = z₂ e₊ + z₁ e₋` where `(z₁, z₂)` is the splitting of `t ∈ ℂ ⊗[ℝ] E`. -/
theorem psiR_eq_split (x : RealDomain D a) (t : CtE E) :
    psiR D a x t = algebraMap E (E ⊗[ℚ] Cl) (complexTensorProductEquivProd E t).2 * ePlus D a x +
      algebraMap E (E ⊗[ℚ] Cl) (complexTensorProductEquivProd E t).1 * eMinus D a x := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t₁ t₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, add_mul, add_mul]; abel
  | tmul c r =>
    rw [complexTensorProductEquivProd_tmul]
    set α : E := algebraMap ℝ E c.re
    set β : E := algebraMap ℝ E c.im
    have e1 : α = algebraMap ℂ E (c.re : ℂ) := IsScalarTower.algebraMap_apply ℝ ℂ E c.re
    have e2 : β = algebraMap ℂ E (c.im : ℂ) := IsScalarTower.algebraMap_apply ℝ ℂ E c.im
    have hc : algebraMap ℂ E c = α + iE * β := by
      rw [e1, e2, iE, ← map_mul, ← map_add]; congr 1; apply Complex.ext <;> simp
    have hcc : algebraMap ℂ E (starRingEnd ℂ c) = α - iE * β := by
      rw [e1, e2, iE, ← map_mul, ← map_sub]; congr 1; apply Complex.ext <;> simp
    rw [psiR_tmul_eq]
    have hl : algebraMap E (E ⊗[ℚ] Cl) (α * r) - algebraMap E (E ⊗[ℚ] Cl) (β * r) * JR D a x =
        evJ D a x (C (α * r) - C (β * r) * X) := by
      simp only [map_sub, map_mul, evJ_C, aeval_X]
    rw [hl]
    dsimp only
    rw [Algebra.smul_def c r, Algebra.smul_def (starRingEnd ℂ c) r, hc, hcc, ePlus, eMinus, ← evJ_C D a x,
      ← evJ_C D a x, ← map_mul, ← map_mul, ← map_add]
    congr 1
    simp only [map_mul, map_add, map_sub]
    linear_combination (-(C r * C α - C r * C β * X)) * (C_two_hE (E := E)) +
      (-(2 * C hE * C r * C β * X)) * (C_iE_sq (E := E))


omit [Algebra ℂ E] [IsScalarTower ℝ ℂ E] in
/-- `E ⊗[ℚ] C(Q̃_a)` has no `E`-torsion when `E` is a domain (it is free over `E`). -/
theorem tensor_torsionFree [IsDomain E] (r : E) (hr : r ≠ 0) (Z : E ⊗[ℚ] Cl)
    (h : algebraMap E (E ⊗[ℚ] Cl) r * Z = 0) : Z = 0 := by
  rw [← Algebra.smul_def] at h
  refine (eq_zero_iff_coords Z).2 fun i => ?_
  have := congrArg (fun z => coords (formMtilde D a) E z i) h
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply] at this
  exact (mul_eq_zero.mp this).resolve_left hr

/-- **The eigenvalues of conjugation by `h_x(t)` on `E ⊗[ℚ] C(Q̃_a)`.** If
`χ Y h_x(t) = h_x(t) Y` and `z_j ≠ χ z_k` for the splitting `(z₁, z₂)` of `t`, then `Y = 0`.
(Conjugation by `h_x(t)` has eigenvalues `z_j / z_k`.) -/
theorem eq_zero_of_psiR_comm [IsDomain E] (x : RealDomain D a) (t : CtE E) (χ : E)
    (Y : E ⊗[ℚ] Cl) (hY : algebraMap E _ χ * Y * psiR D a x t = psiR D a x t * Y)
    (h₁₁ : (complexTensorProductEquivProd E t).1 ≠ χ * (complexTensorProductEquivProd E t).1)
    (h₁₂ : (complexTensorProductEquivProd E t).1 ≠ χ * (complexTensorProductEquivProd E t).2)
    (h₂₁ : (complexTensorProductEquivProd E t).2 ≠ χ * (complexTensorProductEquivProd E t).1)
    (h₂₂ : (complexTensorProductEquivProd E t).2 ≠ χ * (complexTensorProductEquivProd E t).2) :
    Y = 0 :=
  eq_zero_of_smul_mul_eq_mul (ePlus_add_eMinus D a x) (ePlus_mul_self D a x)
    (eMinus_mul_self D a x) (ePlus_mul_eMinus D a x) (eMinus_mul_ePlus D a x)
    (tensor_torsionFree D a) (psiR_eq_split D a x t) hY h₂₂ h₂₁ h₁₂ h₁₁

end Eigen


/-! ### Tangent vectors of `G_ℝ` inside `B ⊗[ℚ] C(Q̃_a)` -/

/-- The coordinate algebra `ℝ ⊗[ℚ] 𝒪(G)` of `G_ℝ`, as a type. -/
abbrev HR : Type := TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a)

section Tangent

open WithConv TrivSqZeroExt Bialgebra

local notation "Cl" => CliffordAlgebra (formMtilde D a)
local notation "Gℝ" => TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a)

section Nu

variable {E : Type} [CommRing E] [Algebra ℝ E] [Algebra ℚ E] [IsScalarTower ℚ ℝ E]

/-- A point of `G_ℝ` with values in a real algebra `E`, as a unit of `E ⊗[ℚ] C(Q̃_a)`. -/
def pointUnit : WithConv (HR D a →ₐ[ℝ] E) →* (E ⊗[ℚ] Cl)ˣ :=
  (pointsGroup (formMtilde D a) E).subtype.comp
    ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ E)).toMonoidHom.comp
      (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a)
        (R := E)).symm.toMonoidHom)

theorem pointUnit_injective :
    Function.Injective (pointUnit D a : WithConv (HR D a →ₐ[ℝ] E) →* _) := by
  intro p q h
  simpa [pointUnit] using h

theorem pointUnit_baseChange (f : WithConv (gspinHopf D a →ₐ[ℚ] E)) :
    pointUnit D a (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := E) f) =
      (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ E) f : (E ⊗[ℚ] Cl)ˣ) := by
  simp [pointUnit]

variable {E' : Type} [CommRing E'] [Algebra ℝ E'] [Algebra ℚ E'] [IsScalarTower ℚ ℝ E']

theorem coe_pointUnit_mapValue (φ : E →ₐ[ℝ] E') (p : WithConv (HR D a →ₐ[ℝ] E)) :
    (pointUnit D a (AlgHom.mapValue φ p) : E' ⊗[ℚ] Cl) =
      tmap (formMtilde D a) (φ.restrictScalars ℚ) (pointUnit D a p : E ⊗[ℚ] Cl) := by
  obtain ⟨f, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a)
    (R := E)).surjective p
  rw [AlgHom.mapValue_baseChangePointsMulEquiv, pointUnit_baseChange, pointUnit_baseChange]
  have h := map_pointsMulEquiv (Q := formMtilde D a)
    (A := CommAlgCat.of ℚ E) (B := CommAlgCat.of ℚ E') (CommAlgCat.ofHom (φ.restrictScalars ℚ)) f
  rw [CommAlgCat.hom_ofHom] at h
  rw [← h, coe_pointsMap]

end Nu

section TangentVector

variable {B : Type} [CommRing B] [Algebra ℝ B]

local notation "Ct" => Bialgebra.CounitAlgebra ℝ (HR D a) B

/-- The `ℚ`-algebra structure of the counit coefficient algebra (through `ℝ`). -/
local instance instRatCounit : Algebra ℚ Ct := ratAlgebra _
local instance instTowerCounit : IsScalarTower ℚ ℝ Ct := ratAlgebra_isScalarTower _

/-- `snd ⊗ id : Ct[ε] ⊗[ℚ] C → Ct ⊗[ℚ] C`. -/
abbrev sndT : DualNumber Ct ⊗[ℚ] Cl →ₗ[ℚ] Ct ⊗[ℚ] Cl :=
  TensorProduct.map ((sndHom Ct Ct).restrictScalars ℚ) LinearMap.id

/-- `inl ⊗ id`. -/
abbrev inlT : Ct ⊗[ℚ] Cl →ₐ[ℚ] DualNumber Ct ⊗[ℚ] Cl :=
  tmap (formMtilde D a) ((inlAlgHom ℝ Ct Ct).restrictScalars ℚ)

/-- `fst ⊗ id`. -/
abbrev fstT : DualNumber Ct ⊗[ℚ] Cl →ₐ[ℚ] Ct ⊗[ℚ] Cl :=
  tmap (formMtilde D a) ((fstHom ℝ Ct Ct).restrictScalars ℚ)

theorem sndT_tmul (t : DualNumber Ct) (c : Cl) : sndT D a (B := B) (t ⊗ₜ c) = t.snd ⊗ₜ c := rfl

theorem sndT_inlT_mul (A A' : Ct ⊗[ℚ] Cl) (Y : DualNumber Ct ⊗[ℚ] Cl) :
    sndT D a (inlT D a A * Y * inlT D a A') = A * sndT D a Y * A' := by
  induction A using TensorProduct.induction_on with
  | zero => simp
  | add A₁ A₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  | tmul r c =>
    induction A' using TensorProduct.induction_on with
    | zero => simp
    | add A₁ A₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | tmul r' c' =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add Y₁ Y₂ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
      | tmul t c'' =>
        simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          AlgHom.coe_restrictScalars', inlAlgHom_apply, AlgHom.id_apply, sndT_tmul]
        congr 1
        simp [mul_comm]

theorem dualTensor_decomp (Y : DualNumber Ct ⊗[ℚ] Cl) :
    Y = inlT D a (fstT D a Y) + ((inr 1 : DualNumber Ct) ⊗ₜ (1 : Cl)) * inlT D a (sndT D a Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add Y₁ Y₂ h₁ h₂ =>
    conv_lhs => rw [h₁, h₂]
    simp only [map_add, mul_add]; abel
  | tmul t c =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      AlgHom.coe_restrictScalars', inlAlgHom_apply, fstHom_apply, AlgHom.id_apply, sndT_tmul,
      one_mul, ← TensorProduct.add_tmul]
    congr 1
    ext <;> simp

/-- The dual-number point of a tangent vector `d` of `G_ℝ`. -/
abbrev tangentPt (d : Derivation ℝ (HR D a) Ct) : WithConv (HR D a →ₐ[ℝ] DualNumber Ct) :=
  (derivationMulEquivTangentKer ℝ (HR D a) B (Multiplicative.ofAdd d)).val

/-- **A tangent vector of `G_ℝ` as an element of `Ct ⊗[ℚ] C(Q̃_a)`**: the `ε`-part of its
dual-number point `1 + ε X ∈ GSpin(Ct[ε])`. -/
def tangentElt (d : Derivation ℝ (HR D a) Ct) : Ct ⊗[ℚ] Cl :=
  sndT D a (pointUnit D a (tangentPt D a d) : DualNumber Ct ⊗[ℚ] Cl)

theorem mapValue_fst_tangentPt (d : Derivation ℝ (HR D a) Ct) :
    AlgHom.mapValue (fstHom ℝ Ct Ct) (tangentPt D a d) = 1 := by
  have h : tangentPt D a d ∈ (dualNumberReduction ℝ (HR D a) B).ker := by
    rw [← tangentKer_def]
    exact (derivationMulEquivTangentKer ℝ (HR D a) B (Multiplicative.ofAdd d)).property
  rw [MonoidHom.mem_ker, dualNumberReduction_def] at h
  exact h

theorem eq_zero_of_tangentElt_eq_zero (d : Derivation ℝ (HR D a) Ct) : tangentElt D a d = 0 → d = 0 := by
  intro h
  have hfst : fstT D a (pointUnit D a (tangentPt D a d) : DualNumber Ct ⊗[ℚ] Cl) = 1 := by
    rw [← coe_pointUnit_mapValue, mapValue_fst_tangentPt, map_one, Units.val_one]
  have hY := dualTensor_decomp D a (pointUnit D a (tangentPt D a d) : DualNumber Ct ⊗[ℚ] Cl)
  rw [hfst, show sndT D a (pointUnit D a (tangentPt D a d) : DualNumber Ct ⊗[ℚ] Cl) = 0 from h, map_zero,
    mul_zero, add_zero, map_one] at hY
  have h1 : pointUnit D a (tangentPt D a d) = pointUnit D a 1 := by rw [map_one]; exact Units.ext hY
  have h2 := pointUnit_injective D a h1
  have h3 : derivationMulEquivTangentKer ℝ (HR D a) B (Multiplicative.ofAdd d) = 1 :=
    Subtype.ext h2
  have h4 := (MulEquiv.map_eq_one_iff _).mp h3
  exact h4

theorem tangentPt_adDerivation (g : WithConv (HR D a →ₐ[ℝ] Ct)) (d : Derivation ℝ (HR D a) Ct) :
    tangentPt D a (Derivation.adDerivation B g d) =
      AlgHom.mapValue (inlAlgHom ℝ Ct Ct) g * tangentPt D a d *
        (AlgHom.mapValue (inlAlgHom ℝ Ct Ct) g)⁻¹ := by
  have hN : (tangentKer ℝ (HR D a) B).Normal := by
    rw [tangentKer_def]
    infer_instance
  have hmem := hN.conj_mem _
    (derivationMulEquivTangentKer ℝ (HR D a) B (Multiplicative.ofAdd d)).property
    (AlgHom.mapValue (inlAlgHom ℝ Ct Ct) g)
  let ψ : tangentKer ℝ (HR D a) B := ⟨_, hmem⟩
  have hψ : (derivationMulEquivTangentKer ℝ (HR D a) B).symm ψ =
      Multiplicative.ofAdd (Derivation.adDerivation B g d) := by
    apply Multiplicative.toAdd.injective
    refine Derivation.ext fun x => ?_
    rw [derivationMulEquivTangentKer_symm_apply]
    exact Derivation.snd_conjugate_tangentPoint d g x
  have := congrArg (fun m => (derivationMulEquivTangentKer ℝ (HR D a) B m).val) hψ
  simp only [MulEquiv.apply_symm_apply] at this
  exact this.symm

theorem tangentElt_adDerivation (g : WithConv (HR D a →ₐ[ℝ] Ct)) (d : Derivation ℝ (HR D a) Ct) :
    tangentElt D a (Derivation.adDerivation B g d) =
      (pointUnit D a g : Ct ⊗[ℚ] Cl) * tangentElt D a d * (pointUnit D a g⁻¹ : Ct ⊗[ℚ] Cl) := by
  rw [tangentElt, tangentPt_adDerivation, ← map_inv (AlgHom.mapValue (inlAlgHom ℝ Ct Ct)) g, map_mul,
    map_mul, Units.val_mul, Units.val_mul, coe_pointUnit_mapValue, coe_pointUnit_mapValue, sndT_inlT_mul, tangentElt]


theorem tangentElt_adDerivation_mul (g : WithConv (HR D a →ₐ[ℝ] Ct))
    (d : Derivation ℝ (HR D a) Ct) :
    tangentElt D a (Derivation.adDerivation B g d) * (pointUnit D a g : Ct ⊗[ℚ] Cl) =
      (pointUnit D a g : Ct ⊗[ℚ] Cl) * tangentElt D a d := by
  rw [tangentElt_adDerivation, mul_assoc, ← Units.val_mul, ← map_mul]
  erw [inv_mul_cancel g]
  rw [map_one, Units.val_one, mul_one]

/-- Multiplication of the `ε`-part by `c`, an algebra endomorphism of `Ct[ε]`. -/
abbrev scaleEps (c : Ct) : DualNumber Ct →ₐ[ℝ] DualNumber Ct :=
  (TrivSqZeroExt.map (c • LinearMap.id : Ct →ₗ[Ct] Ct)).restrictScalars ℝ

theorem sndT_tmap_scaleEps (c : Ct) (Y : DualNumber Ct ⊗[ℚ] Cl) :
    sndT D a (tmap (formMtilde D a) ((scaleEps (B := B) D a c).restrictScalars ℚ) Y) =
      algebraMap Ct (Ct ⊗[ℚ] Cl) c * sndT D a Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add Y₁ Y₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
  | tmul t c' =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_restrictScalars', AlgHom.id_apply,
      sndT_tmul, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]
    congr 1
    simp

theorem tangentPt_smul (b : B) (d : Derivation ℝ (HR D a) Ct) :
    tangentPt D a (b • d) =
      AlgHom.mapValue (scaleEps D a ((Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) B).symm b))
        (tangentPt D a d) := by
  set c : Ct := (Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) B).symm b
  have hmem : AlgHom.mapValue (scaleEps D a c) (tangentPt D a d) ∈ tangentKer ℝ (HR D a) B := by
    rw [mem_tangentKer_iff]
    have h0 := (mem_tangentKer_iff ℝ (HR D a) B).mp
      (derivationMulEquivTangentKer ℝ (HR D a) B (Multiplicative.ofAdd d)).property
    rw [← h0]
    refine AlgHom.ext fun x => ?_
    simp only [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
      AlgHom.coe_restrictScalars', fstHom_apply, TrivSqZeroExt.fst_map]
  let ψ : tangentKer ℝ (HR D a) B := ⟨_, hmem⟩
  have hψ : (derivationMulEquivTangentKer ℝ (HR D a) B).symm ψ = Multiplicative.ofAdd (b • d) := by
    apply Multiplicative.toAdd.injective
    refine Derivation.ext fun x => ?_
    rw [derivationMulEquivTangentKer_symm_apply]
    simp only [ψ, AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
      AlgHom.coe_restrictScalars', toAdd_ofAdd]
    simp only [TrivSqZeroExt.snd_map, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      derivationMulEquivTangentKer_apply_snd, toAdd_ofAdd]
    rfl
  have := congrArg (fun m => (derivationMulEquivTangentKer ℝ (HR D a) B m).val) hψ
  simp only [MulEquiv.apply_symm_apply] at this
  exact this.symm

theorem tangentElt_smul (b : B) (d : Derivation ℝ (HR D a) Ct) :
    tangentElt D a (b • d) =
      algebraMap Ct (Ct ⊗[ℚ] Cl) ((Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) B).symm b) *
        tangentElt D a d := by
  rw [tangentElt, tangentPt_smul, coe_pointUnit_mapValue, sndT_tmap_scaleEps, tangentElt]

end TangentVector

/-! ### SV1 -/

section SV1

open WithConv Bialgebra

theorem pointUnit_deligneComp (x : RealDomain D a) (A : CommAlgCat.{0} ℝ)
    (s : WithConv (DeligneTorus.S →ₐ[ℝ] A)) :
    letI := ratAlgebra A
    haveI := ratAlgebra_isScalarTower A
    (pointUnit D a (deligneComp D a x A s) : A ⊗[ℚ] Cl) =
      psiR D a x (DeligneTorus.pointsMulEquiv A s : ℂ ⊗[ℝ] A) := by
  letI := ratAlgebra A
  haveI := ratAlgebra_isScalarTower A
  simp only [deligneComp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    pointUnit_baseChange, MulEquiv.apply_symm_apply]
  rfl


/-- `X^{g}` in `ℂ[ℤ²]`. -/
abbrev monoZ2 (g : ℤ × ℤ) : MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)) :=
  MonoidAlgebra.single (Multiplicative.ofAdd g) 1

theorem monoZ2_mul (g h : ℤ × ℤ) : monoZ2 g * monoZ2 h = monoZ2 (g + h) := by
  simp [monoZ2, MonoidAlgebra.single_mul_single, ofAdd_add]

theorem monoZ2_injective : Function.Injective monoZ2 := by
  intro g h e
  have := MonoidAlgebra.single_left_injective (R := ℂ) (M := Multiplicative (ℤ × ℤ))
    one_ne_zero e
  exact Multiplicative.ofAdd.injective this

/-- `A ⊗[ℝ] Lie(G_ℝ)`, elaborated before any `ℂ`-algebra structure on `A` is in scope. -/
abbrev LieT (A : Type) [CommRing A] [Algebra ℝ A] : Type :=
  A ⊗[ℝ] Module.Dual ℝ (Bialgebra.CotangentSpace ℝ (HR D a))

/-- **Core of SV1.** Let `A` be a complex algebra without zero divisors and `s ∈ 𝕊(A)`. If a
vector `w ∈ A ⊗[ℝ] Lie(G_ℝ)` satisfies `Ad(h_x(s)) w = χ w`, and `χ` differs from all four
products `z_j(s) z_k(s⁻¹)` of the splitting coordinates of `s` and `s⁻¹`, then `w = 0`.
(The products are the eigenvalues `1, z₁/z₂, z₂/z₁` of conjugation by `h_x(s)` on
`A ⊗[ℚ] C(Q̃_a)`, into which `Lie(G_ℝ)` embeds by `tangentElt`.) -/
theorem eq_zero_of_adjoint_eq_smul (x : RealDomain D a) {A : CommAlgCat.{0} ℝ}
    [Algebra ℂ A] [IsScalarTower ℝ ℂ A] [IsDomain A]
    (s : WithConv (DeligneTorus.S →ₐ[ℝ] A)) (χ : A)
    (w : LieT D a A)
    (hw : (Derivation.adjointActionHom A
      ((CommHopfAlgCat.Hom.mapPointsFunctor (deligneHom D a x)).app A s)).val w = χ • w)
    (h₁₁ : (complexTensorProductEquivProd A (DeligneTorus.pointsMulEquiv A s : CtE A)).1 ≠
      χ * (complexTensorProductEquivProd A (DeligneTorus.pointsMulEquiv A s : CtE A)).1)
    (h₁₂ : (complexTensorProductEquivProd A (DeligneTorus.pointsMulEquiv A s : CtE A)).1 ≠
      χ * (complexTensorProductEquivProd A (DeligneTorus.pointsMulEquiv A s : CtE A)).2)
    (h₂₁ : (complexTensorProductEquivProd A (DeligneTorus.pointsMulEquiv A s : CtE A)).2 ≠
      χ * (complexTensorProductEquivProd A (DeligneTorus.pointsMulEquiv A s : CtE A)).1)
    (h₂₂ : (complexTensorProductEquivProd A (DeligneTorus.pointsMulEquiv A s : CtE A)).2 ≠
      χ * (complexTensorProductEquivProd A (DeligneTorus.pointsMulEquiv A s : CtE A)).2) :
    w = 0 := by
  letI := ratAlgebra A
  haveI := ratAlgebra_isScalarTower A
  letI : Algebra ℚ (Bialgebra.CounitAlgebra ℝ (HR D a) A) := instRatCounit D a
  haveI : IsScalarTower ℚ ℝ (Bialgebra.CounitAlgebra ℝ (HR D a) A) := instTowerCounit D a
  have hd := Derivation.tangentScalarExtensionEquiv_adjointActionHom (R := ℝ) (H := HR D a)
    A ((CommHopfAlgCat.Hom.mapPointsFunctor (deligneHom D a x)).app A s) w
  erw [hw, map_smul] at hd
  have hΦ := congrArg (fun d => tangentElt D a d *
    ((pointUnit D a (Derivation.pointInCounitAlgebra A
      ((CommHopfAlgCat.Hom.mapPointsFunctor (deligneHom D a x)).app A s))).val)) hd
  simp only at hΦ
  rw [tangentElt_adDerivation_mul, tangentElt_smul] at hΦ
  have hg := deligneHom_points D a x A s
  let τ := tmap (formMtilde D a)
    ((Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) A).toAlgHom.restrictScalars ℚ)
  let τ' := tmap (formMtilde D a)
    ((Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) A).symm.toAlgHom.restrictScalars ℚ)
  have hττ (z : Bialgebra.CounitAlgebra ℝ (HR D a) A ⊗[ℚ] Cl) : τ' (τ z) = z := by
    simp only [τ, τ', ← tmap_comp]
    have e2 : ((Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) A).symm.toAlgHom.restrictScalars
        ℚ).comp ((Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) A).toAlgHom.restrictScalars ℚ) =
        AlgHom.id ℚ (Bialgebra.CounitAlgebra ℝ (HR D a) A) := by
      ext z
      exact AlgEquiv.symm_apply_apply (Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) A) z
    rw [e2, tmap, Algebra.TensorProduct.map_id, AlgHom.id_apply]
  have hτ1 (h : WithConv (HR D a →ₐ[ℝ] A)) :
      τ ((pointUnit D a (Derivation.pointInCounitAlgebra A h)).val) = (pointUnit D a h).val := by
    have e : Derivation.pointInCounitAlgebra A h = AlgHom.mapValue
        (Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) A).symm.toAlgHom h := rfl
    rw [e, coe_pointUnit_mapValue]
    simp only [τ, ← tmap_comp]
    have e2 : ((Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) A).toAlgHom.restrictScalars ℚ).comp
        ((Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) A).symm.toAlgHom.restrictScalars ℚ) =
        AlgHom.id ℚ A := by
      ext z
      exact AlgEquiv.apply_symm_apply (Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) A) z
    rw [e2, tmap, Algebra.TensorProduct.map_id, AlgHom.id_apply]
  have hτ2 (r : A) : τ (algebraMap _ (Bialgebra.CounitAlgebra ℝ (HR D a) A ⊗[ℚ] Cl)
      ((Bialgebra.CounitAlgebra.algEquivSelf ℝ (HR D a) A).symm r)) =
      algebraMap A (A ⊗[ℚ] Cl) r := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
    simp only [τ, Algebra.TensorProduct.map_tmul, AlgHom.coe_restrictScalars', map_one]
    congr 1
  have hΦ' := congrArg τ hΦ
  rw [map_mul, map_mul, map_mul, hτ2] at hΦ'
  erw [hτ1] at hΦ'
  erw [hg] at hΦ'
  erw [pointUnit_deligneComp] at hΦ'
  have hY := eq_zero_of_psiR_comm D a x (E := A) (DeligneTorus.pointsMulEquiv A s : CtE A) χ _
    hΦ' h₁₁ h₁₂ h₂₁ h₂₂
  have hΦ0 := eq_zero_of_tangentElt_eq_zero D a _ (by rw [← hττ (tangentElt D a _), hY, map_zero])
  exact (Derivation.tangentScalarExtensionEquiv (R := ℝ) (A := HR D a) (B := A)).map_eq_zero_iff.mp
    hΦ0

/-- **SV1 for `h_x`** (Milne, *Introduction to Shimura varieties*, Def. 5.5, in Tau Ceti's form
`DeligneTorus.HasShimuraAdjointHodgeTypes`): every adjoint Hodge component of `h_x` on
`Lie(G_ℝ)_ℂ` of type outside `{(-1,1), (0,0), (1,-1)}` vanishes. -/
theorem hasShimuraAdjointHodgeTypes_deligneHom (x : RealDomain D a) :
    DeligneTorus.HasShimuraAdjointHodgeTypes (deligneHom D a x) := by
  intro p q hpq
  rw [Submodule.eq_bot_iff]
  intro v hv
  have key := DeligneTorus.adjointActionHom_of_mem_adjointHodgeComponent (deligneHom D a x)
    DeligneTorus.splittingPoint hv
  rw [DeligneTorus.characterGroup_splittingPoint] at key
  have hz := DeligneTorus.complexTensorProductEquivProd_pointsMulEquiv_splittingPoint
  have ne (g h k : ℤ × ℤ) (hne : g ≠ h + k) : monoZ2 g ≠ monoZ2 h * monoZ2 k := by
    rw [monoZ2_mul]; exact fun e => hne (monoZ2_injective e)
  have hw0 := eq_zero_of_adjoint_eq_smul D a x
    (A := CommAlgCat.of ℝ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ))))
    DeligneTorus.splittingPoint (monoZ2 (-p, -q)) _ key
    (by erw [hz]; exact ne _ _ _ (by simp only [ne_eq, Prod.mk_add_mk, Prod.mk.injEq]; omega))
    (by erw [hz]; exact ne _ _ _ (by simp only [ne_eq, Prod.mk_add_mk, Prod.mk.injEq]; omega))
    (by erw [hz]; exact ne _ _ _ (by simp only [ne_eq, Prod.mk_add_mk, Prod.mk.injEq]; omega))
    (by erw [hz]; exact ne _ _ _ (by simp only [ne_eq, Prod.mk_add_mk, Prod.mk.injEq]; omega))
  have hinj : Function.Injective (LinearMap.rTensor
      (Module.Dual ℝ (Bialgebra.CotangentSpace ℝ (HR D a)))
      (IsScalarTower.toAlgHom ℝ ℂ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))).toLinearMap) :=
    Module.Flat.rTensor_preserves_injective_linearMap _
      (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))).injective
  exact hinj (hw0.trans (map_zero _).symm)

end SV1

end Tangent
end ShimuraSV1

/-! ### SV2 for the GSpin datum -/

section ShimuraSV2

open CategoryTheory RealLocus.GSpinScheme RealLocus.GSpinStructure RealLocus.SOScheme TauCeti WithConv

variable {D a}

local notation "Cl" => CliffordAlgebra (formMtilde D a)

/-- `h_x` on points, read in `E ⊗[ℚ] C(Q̃_a)`, for any `ℚ`-algebra structure on `E`. -/
theorem coe_pointsMulEquiv_symm_deligneComp {E : Type} [CommRing E] [Algebra ℝ E]
    [inst : Algebra ℚ E] [IsScalarTower ℚ ℝ E] (x : RealDomain D a)
    (s : WithConv (DeligneTorus.S →ₐ[ℝ] E)) :
    ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ E)
      ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := E)).symm
        (deligneComp D a x (CommAlgCat.of ℝ E) s)) : (E ⊗[ℚ] Cl)ˣ) : E ⊗[ℚ] Cl) =
      psiR D a x (DeligneTorus.pointsMulEquiv E s : ℂ ⊗[ℝ] E) := by
  obtain rfl : inst = ratAlgebra E := Subsingleton.elim _ _
  exact pointUnit_deligneComp D a x (CommAlgCat.of ℝ E) s

theorem toR_real (y : ℝ ⊗[ℚ] Cl) : toR D a (R := ℝ) y = y := by
  induction y with
  | tmul r c => simp [Algebra.TensorProduct.map_tmul]
  | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂]

/-- **`h_x(i) = -J_x`** on Hopf points: the real point `h_x(i)` of `G` is
`-J_x ∈ ℝ ⊗[ℚ] C(Q̃_a)` (sign convention `h_x(z) = Re z - Im z · J_x`, see `psiR`). -/
theorem coe_pointsMulEquiv_symm_deligneComp_I (x : RealDomain D a) :
    ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℝ)
      ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℝ)).symm
        (deligneComp D a x (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint)) :
          (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl) = -cliffBridge D a (planeJ _ x) := by
  rw [coe_pointsMulEquiv_symm_deligneComp]
  have hI : (DeligneTorus.pointsMulEquiv ℝ DeligneTorus.imaginaryUnitPoint : ℂ ⊗[ℝ] ℝ) =
      Complex.I ⊗ₜ 1 := by
    rw [DeligneTorus.imaginaryUnitPoint, DeligneTorus.pointsMulEquiv_realPointsMulEquiv_symm]
    simp
  rw [hI, psiR_tmul, Complex.star_def, Complex.conj_I, map_neg, planeCplx_I,
    ← Algebra.TensorProduct.one_def, mul_one, map_neg, gammaR, AlgHom.comp_apply, toR_real]

/-- `C(Q̃_{a,ℝ}) → ℝ ⊗ C(Q̃_a) → C((Q̃_a)_ℝ)` is the Clifford functor of `M̃_{a,ℝ} ≃ ℝ ⊗ M̃_a`. -/
theorem cliffEquiv_cliffBridge (z : CliffordAlgebra (realFormMtilde D a)) :
    cliffEquiv (formMtilde D a) ℝ (cliffBridge D a z) = CliffordAlgebra.map (realTensorIsometry D a) z := by
  rw [cliffBridge, AlgHom.comp_apply, cliffEquiv, ← CliffordAlgebra.equivBaseChange_apply,
    AlgEquiv.symm_apply_apply]


/-- `Ad(h_x(i))` on `ℝ ⊗ M̃_a ≅ M̃_{a,ℝ}` is the reflection `s_x` (`-1` on `x`, `+1` on `x^⊥`). -/
theorem adPoints_deligneComp_I (x : RealDomain D a) (p : PositiveFrame (realFormMtilde D a))
    (hx : x = Quotient.mk'' p) (h1 : realFormMtilde D a p.1.1 = 1)
    (h2 : realFormMtilde D a p.1.2 = 1) (h12 : polar (realFormMtilde D a) p.1.1 p.1.2 = 0)
    (v : RealMtilde D) :
    ((adPoints (formMtilde D a) ℝ (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℝ)
      ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℝ)).symm
        (deligneComp D a x (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint))) :
          TauCeti.QuadraticMap.orthogonalGroup ((formMtilde D a).baseChange ℝ)) :
          (ℝ ⊗[ℚ] Mtilde D) ≃ₗ[ℝ] (ℝ ⊗[ℚ] Mtilde D)) (realTensorIsometry D a v) =
      realTensorIsometry D a (v - polar (realFormMtilde D a) v p.1.1 • p.1.1 -
        polar (realFormMtilde D a) v p.1.2 • p.1.2) := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  apply CliffordAlgebra.ι_injective ((formMtilde D a).baseChange ℝ)
  rw [ι_adPoints]
  set g := pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℝ)
      ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℝ)).symm
        (deligneComp D a x (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint))
  have hg : ((g : (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl) = -cliffBridge D a (planeJ _ x) :=
    coe_pointsMulEquiv_symm_deligneComp_I x
  have hJJ : cliffBridge D a (planeJ _ x) * cliffBridge D a (planeJ _ x) = -1 := by
    rw [← map_mul, planeJ_mul_self, map_neg, map_one]
  have hginv : (((g : (ℝ ⊗[ℚ] Cl)ˣ)⁻¹ : (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl) =
      cliffBridge D a (planeJ _ x) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hg, neg_mul, hJJ, neg_neg])
  rw [hg, hginv, map_neg, cliffEquiv_cliffBridge,
    ← CliffordAlgebra.map_apply_ι (realTensorIsometry D a) v, neg_mul, neg_mul, ← map_mul,
    ← map_mul, hx,
    planeJ_mk, frameJ_mul_ι_mul_frameJ_of_orthonormal p.2 h1 h2 h12, CliffordAlgebra.map_apply_ι,
    ← map_neg (ι _), ← map_neg (realTensorIsometry D a)]
  congr 2
  abel

local notation "Gℝ" => TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a)

/-- The point `Ad(h_x(i))` of `SO(M̃_a)_ℝ` has the matrix of `Ad(J_x)`. -/
theorem soMat_adMtilde_deligneHom_I (ha : a ≠ 0) (x : RealDomain D a) :
    soMat (formMtilde D a) ℝ
      ((CommHopfAlgCat.Hom.mapPointsFunctor
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adMtilde D ha) ≫ deligneHom D a x)).app
          (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint) =
      adMat (formMtilde D a) ℝ (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℝ)
        ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℝ)).symm
          (deligneComp D a x (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint))) := by
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, deligneHom_points,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  exact soMat_mapPoints_adSO _ _ _ ℝ _

/-- `Ad(h_x(i))² = 1`: `h_x(i)² = J_x² = -1` is central. -/
theorem adMat_deligneComp_I_sq (ha : a ≠ 0) (x : RealDomain D a) :
    adMat (formMtilde D a) ℝ (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℝ)
        ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℝ)).symm
          (deligneComp D a x (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint))) *
      adMat (formMtilde D a) ℝ (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℝ)
        ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℝ)).symm
          (deligneComp D a x (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint))) = 1 := by
  set g := pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℝ)
      ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℝ)).symm
        (deligneComp D a x (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint))
  have hg : ((g : (ℝ ⊗[ℚ] Cl)ˣ) : ℝ ⊗[ℚ] Cl) = -cliffBridge D a (planeJ _ x) :=
    coe_pointsMulEquiv_symm_deligneComp_I x
  have hsq : g * g = scalarPoints (formMtilde D a) ℝ (-1) := by
    apply Subtype.ext
    apply Units.ext
    rw [Subgroup.coe_mul, Units.val_mul, hg, neg_mul_neg, ← map_mul, planeJ_mul_self, map_neg, map_one,
      coe_scalarPoints, Units.val_neg, Units.val_one, map_neg, map_one]
  have hker : g * g ∈ (adPoints (formMtilde D a) ℝ).ker := by
    rw [ker_adPoints (formMtilde_nondegenerate D ha), hsq]
    exact ⟨-1, rfl⟩
  rw [← map_mul, adMat_apply, MonoidHom.mem_ker.mp hker]
  simp

theorem polar_isometry_apply {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂]
    [Module ℝ V₂] {Q₁ : QuadraticForm ℝ V₁} {Q₂ : QuadraticForm ℝ V₂} (f : Q₁ →qᵢ Q₂) (u w : V₁) :
    polar Q₂ (f u) (f w) = polar Q₁ u w := by
  simp only [polar, ← map_add, QuadraticMap.Isometry.map_app]

/-- `Ad(h_x(i))² = 1` as a real point of `SO(M̃_a)_ℝ`. -/
theorem adMtilde_deligneHom_I_mul_self (ha : a ≠ 0) (x : RealDomain D a) :
    (CommHopfAlgCat.Hom.mapPointsFunctor
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adMtilde D ha) ≫ deligneHom D a x)).app
          (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint *
      (CommHopfAlgCat.Hom.mapPointsFunctor
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adMtilde D ha) ≫ deligneHom D a x)).app
          (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint = 1 := by
  have key : ∀ y : HopfAlgebra.points (R := ℝ)
      (H := TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (soHopf (formMtilde D a)))
      (CommAlgCat.of ℝ ℝ),
      soMat (formMtilde D a) ℝ y = adMat (formMtilde D a) ℝ (pointsMulEquiv (formMtilde D a)
        (CommAlgCat.of ℚ ℝ) ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
          (A := gspinHopf D a) (R := ℝ)).symm
            (deligneComp D a x (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint))) →
        y * y = 1 := by
    intro y hy
    apply soMat_injective (formMtilde D a) ℝ
    rw [map_mul, map_one, hy, adMat_deligneComp_I_sq ha x]
  exact key _ (soMat_adMtilde_deligneHom_I ha x)

/-- Positivity for SV2 (`a > 0`): `-G S` is positive definite, `S` the matrix of `Ad(h_x(i)) = s_x`
(`-B(w, s_x w) > 0` for `w ≠ 0`, as `x^⊥` is negative definite). -/
theorem posDef_adMtilde_deligneHom_I (ha : 0 < a) (x : RealDomain D a) :
    (-(gramMat (coordForm (formMtilde D a)) ℝ * (soMat (formMtilde D a) ℝ
      ((CommHopfAlgCat.Hom.mapPointsFunctor
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adMtilde D ha.ne') ≫ deligneHom D a x)).app
          (CommAlgCat.of ℝ ℝ) DeligneTorus.imaginaryUnitPoint) :
        Matrix (Fin (dim ℚ (Mtilde D))) (Fin (dim ℚ (Mtilde D))) ℝ))).PosDef := by
  rw [soMat_adMtilde_deligneHom_I]
  refine posDef_neg_gramMat_mul_adMat (formMtilde D a) _ (adMat_deligneComp_I_sq ha.ne' x) ?_
  intro w hw
  obtain ⟨p, hx, h1, h2, h12⟩ := exists_orthonormal_mk x
  obtain ⟨v, rfl⟩ : ∃ v, realTensorIsometry D a v = w :=
    ⟨realTensorEquiv D w, (realTensorEquiv D).symm_apply_apply w⟩
  have hv : v ≠ 0 := by rintro rfl; exact hw (map_zero _)
  rw [adPoints_deligneComp_I x p hx h1 h2 h12, polar_isometry_apply]
  have hsig : sigPos (realFormMtilde D a) ≤ 2 := (realFormMtilde_signature D a ha).1.le
  exact neg_polar_reflect_pos (realFormMtilde_nondegenerate D a ha.ne') hsig h1 h2 h12 hv

/-- **SV2 for `Ad ∘ h_x : 𝕊 → SO(M̃_a)_ℝ`**, `a > 0`: conjugation by `Ad(h_x(i)) = s_x` is a
Cartan involution of `SO(M̃_a)_ℝ`. -/
theorem isCartanInvolutionAtI_adMtilde_deligneHom (ha : 0 < a) (x : RealDomain D a) :
    DeligneTorus.IsCartanInvolutionAtI
      (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (adMtilde D ha.ne') ≫ deligneHom D a x) := by
  rw [DeligneTorus.IsCartanInvolutionAtI.iff_innerConjugationIso]
  exact isCartanInvolution_innerConjugationIso_of_posDef (formMtilde D a) _
    (adMtilde_deligneHom_I_mul_self ha.ne' x) (posDef_adMtilde_deligneHom_I ha x)

theorem finrank_Mtilde_eq (D : Datum) : Module.finrank ℚ (Mtilde D) = D.rank + 4 := by
  simp [Module.finrank_prod]; omega

/-- **SV2 for the GSpin datum in every dimension** (`a > 0`, `dim M̃_a = D.rank + 4 ≥ 4`, both
parities; for even `dim M̃_a`, e.g. Hurwitz `D.rank = 2` or `D.rank = 0`, `G^ad = PSO(M̃_a)`):
conjugation by `h_x(i)` is a Cartan involution of `G^ad_ℝ`, the field `PureDatum.sv2`. From
`SOScheme.isCartanInvolutionAtI_centerQuotientι_of_posDef`: a twisted real point of `G^ad` lifts to
`T ∈ SO(M̃_ℂ)` with `T̄ = ± s_x T s_x`, and the sign `-` contradicts positivity of `-B(s_x ·, ·)`. -/
theorem isCartanInvolutionAtI_centerQuotientι_deligneHom (ha : 0 < a) (x : RealDomain D a) :
    DeligneTorus.IsCartanInvolutionAtI
      (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (hopfFT (formMtilde D a)).centerQuotientι ≫
        deligneHom D a x) :=
  isCartanInvolutionAtI_centerQuotientι_of_posDef (formMtilde_nondegenerate D ha.ne')
    (formMtilde_anisotropic D ha.ne') (by rw [finrank_Mtilde_eq]; omega) _
    (adMtilde_deligneHom_I_mul_self ha.ne' x) (posDef_adMtilde_deligneHom_I ha x)

/-- **SV2 for the GSpin datum, odd `dim M̃_a`** (e.g. the GT case `dim = 5`), `a > 0`: for every
oriented positive plane `x`, conjugation by `h_x(i)` is a Cartan involution of `G^ad_ℝ`, the field
`PureDatum.sv2`. Here `G^ad ≅ SO(M̃_a)` (`SOScheme.isIso_adQuotHom`), `Ad(h_x(i)) = s_x`, and the
twisted real form `{T ∈ SO(M̃_ℂ) : T̄ = s_x T s_x}` preserves the definite hermitian form
`-B(s_x v̄, w)`. -/
theorem isCartanInvolutionAtI_centerQuotientι_deligneHom_of_odd (ha : 0 < a)
    (hodd : Odd (Module.finrank ℚ (Mtilde D))) (x : RealDomain D a) :
    DeligneTorus.IsCartanInvolutionAtI
      (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (hopfFT (formMtilde D a)).centerQuotientι ≫
        deligneHom D a x) :=
  (isCartanInvolutionAtI_centerQuotientι_iff (formMtilde_nondegenerate D ha.ne')
    (formMtilde_anisotropic D ha.ne') hodd _).2 (isCartanInvolutionAtI_adMtilde_deligneHom ha x)

end ShimuraSV2

/-! ### SV3 and the GSpin pure Shimura datum -/

section ShimuraSV3

open CategoryTheory RealLocus.GSpinScheme RealLocus.GSpinStructure RealLocus.SOScheme TauCeti WithConv

variable {D a}

local notation "Cl" => CliffordAlgebra (formMtilde D a)
local notation "S₀" => _root_.CommHopfAlgCat.of ℝ DeligneTorus.S

/-- `gammaR` on vectors, read in `C((Q̃_a)_ℂ)`. -/
theorem cliffEquiv_gammaR_ι (v : RealMtilde D) :
    cliffEquiv (formMtilde D a) ℂ (gammaR D a (R := ℂ) (ι _ v)) =
      ι ((formMtilde D a).baseChange ℂ)
        (((Algebra.ofId ℝ ℂ).restrictScalars ℚ).toLinearMap.rTensor (Mtilde D)
          (realTensorIsometry D a v)) := by
  rw [gammaR, AlgHom.comp_apply, cliffBridge, AlgHom.comp_apply, CliffordAlgebra.map_apply_ι]
  generalize realTensorIsometry D a v = t
  induction t with
  | tmul r m =>
    rw [CliffordAlgebra.toBaseChange_ι, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      LinearMap.rTensor_tmul, ← cliffEquiv_lTensor_ι, LinearMap.lTensor_tmul]
    rfl
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂, map_add, map_add]

theorem mapPoints_trivial (H : _root_.CommHopfAlgCat.{0} ℝ) (A : CommAlgCat.{0} ℝ)
    (s : HopfAlgebra.points (R := ℝ) (H := S₀) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor (_root_.CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom ℝ S₀).comp (Bialgebra.counitBialgHom ℝ H)))).app A s = 1 := by
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  apply WithConv.ext
  ext z
  simp
  rfl

/-- **SV3 core for `G = GSpin(M̃_a)`** (`a > 0`, `dim M̃_a ≥ 5`): if a rational quotient
`F : 𝒪(Q') ↪ 𝒪(G)` kills `h_x`, then `Q'` is trivial. The kernel `N` of `G(ℂ) → Q'(ℂ)` is normal,
contains `ℂˣ = h_x(1 ⊗ ℂˣ)` and `J_x = h_x(i)`, hence is `G(ℂ)` (`SOScheme.GSpin_le_of_conj`); so
`F(q) - ε(q)` vanishes at every `ℂ`-point of the reduced finite-type `𝒪(G)` and is `0`. -/
theorem augmentation_eq_bot_of_comp_deligneHom_eq (ha : 0 < a)
    (hdim : 5 ≤ Module.finrank ℚ (Mtilde D)) (x : RealDomain D a)
    (Q' : FiniteTypeCommHopfAlgCat.{0, 0} ℚ) (F : Q'.obj ⟶ gspinHopf D a)
    (hF : Function.Injective F.hom)
    (htriv : TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) F ≫ deligneHom D a x =
      _root_.CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom ℝ S₀).comp
        (Bialgebra.counitBialgHom ℝ (TauCeti.CommHopfAlgCat.baseChange (K := ℝ) Q'.obj)))) :
    HopfIdeal.augmentation ℚ Q'.obj = ⊥ := by
  set QC := (formMtilde D a).baseChange ℂ
  -- `ℂ`-points of `G` coming from `h_x` are killed by `F`.
  have hpt : ∀ s : HopfAlgebra.points (R := ℝ) (H := S₀) (CommAlgCat.of ℝ ℂ),
      BialgHom.mapDomain F.hom ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
        (A := gspinHopf D a) (R := ℂ)).symm (deligneComp D a x (CommAlgCat.of ℝ ℂ) s)) = 1 := by
    intro s
    have key : ∀ z, s.ofConv ((deligneHom D a x).hom z) =
        (deligneComp D a x (CommAlgCat.of ℝ ℂ) s).ofConv z := fun z => by
      rw [← deligneHom_points]
      exact (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply _ _ s z).symm
    apply WithConv.ext
    ext q
    have e1 := congrArg (fun φ : TauCeti.CommHopfAlgCat.baseChange (K := ℝ) Q'.obj ⟶ S₀ =>
      s.ofConv (φ.hom ((1 : ℝ) ⊗ₜ[ℚ] q))) htriv
    simp only [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom] at e1
    rw [BialgHom.comp_apply, key] at e1
    rw [BialgHom.mapDomain_apply_apply, AlgHom.baseChangePointsMulEquiv_symm_apply,
      AlgHom.convOne_apply]
    convert e1 using 1
    · simp
    · simp [AlgHom.commutes]
  -- the comparison `G(ℂ) ≃ GSpin(Q_ℂ)`
  let E : WithConv (gspinHopf D a →ₐ[ℚ] ℂ) →* (CliffordAlgebra QC)ˣ :=
    (RealLocus.GSpin QC).subtype.comp ((pointsGroupEquiv (formMtilde D a) ℂ).toMonoidHom.comp
      (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℂ)).toMonoidHom)
  have hEval (y : WithConv (gspinHopf D a →ₐ[ℚ] ℂ)) : ((E y : (CliffordAlgebra QC)ˣ) :
      CliffordAlgebra QC) = cliffEquiv (formMtilde D a) ℂ
        ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℂ) y : (ℂ ⊗[ℚ] Cl)ˣ) : ℂ ⊗[ℚ] Cl) :=
    coe_pointsGroupEquiv _
  have hEinj : Function.Injective E := by
    intro y z h
    apply (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℂ)).injective
    apply (pointsGroupEquiv (formMtilde D a) ℂ).injective
    exact Subtype.ext h
  have hEmem (y) : E y ∈ RealLocus.GSpin QC := (pointsGroupEquiv (formMtilde D a) ℂ _).2
  set K0 := (BialgHom.mapDomain (A := ℂ) F.hom).ker
  set N := K0.map E
  -- the `h_x`-points
  have hdel (u : (ℂ ⊗[ℝ] ℂ)ˣ) :
      ((E ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℂ)).symm
        (deligneComp D a x (CommAlgCat.of ℝ ℂ) ((DeligneTorus.pointsMulEquiv ℂ).symm u))) :
          (CliffordAlgebra QC)ˣ) : CliffordAlgebra QC) =
        cliffEquiv (formMtilde D a) ℂ (psiR D a x (u : ℂ ⊗[ℝ] ℂ)) := by
    rw [hEval, coe_pointsMulEquiv_symm_deligneComp, MulEquiv.apply_symm_apply]
  have hdelN (u : (ℂ ⊗[ℝ] ℂ)ˣ) :
      E ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := gspinHopf D a) (R := ℂ)).symm
        (deligneComp D a x (CommAlgCat.of ℝ ℂ) ((DeligneTorus.pointsMulEquiv ℂ).symm u))) ∈ N :=
    ⟨_, hpt _, rfl⟩
  obtain ⟨p, hx, h1, h2, h12⟩ := exists_orthonormal_mk x
  set φ := ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
  set y₁ := φ.toLinearMap.rTensor (Mtilde D) (realTensorIsometry D a p.1.1)
  set y₂ := φ.toLinearMap.rTensor (Mtilde D) (realTensorIsometry D a p.1.2)
  have hy₁ : QC y₁ = 1 := by
    rw [baseChange_rTensor, QuadraticMap.Isometry.map_app, h1, map_one]
  have hy₂ : QC y₂ = 1 := by
    rw [baseChange_rTensor, QuadraticMap.Isometry.map_app, h2, map_one]
  have hy₁₂ : polar QC y₁ y₂ = 0 := by
    rw [polar_baseChange_rTensor, polar_isometry_apply, h12, map_zero]
  have hGN : RealLocus.GSpin QC ≤ N := by
    refine GSpin_le_of_conj (F := ℂ) (Q := QC)
      (QuadraticForm.Nondegenerate.baseChange (formMtilde_nondegenerate D ha.ne'))
      (by rw [Module.finrank_baseChange]; exact hdim)
      (fun c => by obtain ⟨d, hd⟩ := IsAlgClosed.isSquare c; exact ⟨d, hd.symm⟩) N ?_ ?_
      hy₁ hy₂ hy₁₂ (J := E _) ?_
      (hdelN (Units.map (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toMonoidHom
        (Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero))))
    · rintro g hg n ⟨k, hk, rfl⟩
      obtain ⟨q, rfl⟩ : ∃ q, E q = g := ⟨(pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℂ)).symm
        ((pointsGroupEquiv (formMtilde D a) ℂ).symm ⟨g, hg⟩), by simp [E]⟩
      refine ⟨q * k * q⁻¹, (MonoidHom.normal_ker _).conj_mem k hk q, by simp [map_mul, map_inv]⟩
    · intro c
      have := hdelN (Units.map (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toMonoidHom c)
      convert this using 1
      apply Units.ext
      rw [hdel]
      simp [psiR_tmul, planeCplx_apply, gammaR]
      rfl
    · rw [hdel]
      change cliffEquiv (formMtilde D a) ℂ (psiR D a x ((-Complex.I) ⊗ₜ[ℝ] (1 : ℂ))) = _
      rw [psiR_tmul, Complex.star_def, map_neg, Complex.conj_I, neg_neg, planeCplx_I,
        ← Algebra.TensorProduct.one_def, mul_one, hx, planeJ_mk,
        frameJ_eq_of_orthonormal h1 h2 h12, map_mul, map_mul, cliffEquiv_gammaR_ι,
        cliffEquiv_gammaR_ι]
  -- every `ℂ`-point of `G` is killed by `F`
  have hall (y : WithConv (gspinHopf D a →ₐ[ℚ] ℂ)) : BialgHom.mapDomain F.hom y = 1 := by
    obtain ⟨k, hk, hkE⟩ := hGN (hEmem y)
    rw [← hEinj hkE]
    exact hk
  have hred : IsReduced (gspinHopf D a) := HopfAlgebra.isReduced_of_charZero ℚ _
  have hFq (q : Q'.obj) : F.hom q = algebraMap ℚ (gspinHopf D a) (Coalgebra.counit q) := by
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := ℚ) (K := ℂ)
    intro f
    have := congrArg (fun P => P.ofConv q) (hall (toConv f))
    simpa [AlgHom.convOne_apply] using this
  rw [eq_bot_iff]
  intro q hq
  rw [HopfIdeal.mem_augmentation] at hq
  have : q = 0 := hF (by rw [hFq, hq, map_zero, map_zero])
  rw [this]
  exact zero_mem _

/-- **SV3 for the GSpin datum** (`a > 0`, `dim M̃_a ≥ 5`): `h_x` projected to `G^ad` is nontrivial on
every nontrivial rational quotient (the field `PureDatum.sv3`). No simplicity black box: the
kernel of a rational quotient killing `h_x` has all of `G(ℂ)` as `ℂ`-points. -/
theorem isNontrivialOnRationalQuotients_deligneHom (ha : 0 < a)
    (hdim : 5 ≤ Module.finrank ℚ (Mtilde D)) (x : RealDomain D a) :
    Shimura.IsNontrivialOnRationalQuotients
      (TauCeti.CommHopfAlgCat.baseChangeMap (K := ℝ) (hopfFT (formMtilde D a)).centerQuotientι ≫
        deligneHom D a x) :=
  isNontrivialOnRationalQuotients_centerQuotientι _
    fun Q' F hF hQ' htriv => hQ' (augmentation_eq_bot_of_comp_deligneHom_eq ha hdim x Q' F hF htriv)

/-- **The GSpin pure Shimura datum** `(G, X)`, `G = GSpin(M̃_a)` (reductive, `GSpinStructure`),
`X` the `G(ℝ)`-conjugacy class of `h_{x₀}` (`deligneClass`), for `a > 0` and `dim M̃_a` odd and
`≥ 5`, i.e. `D.rank` odd (`gspinPureDatum_of_odd_rank`); this covers the GT case `dim M̃_a = 5`.
Tau Ceti's `PureDatum.ofHom` with SV1 (`hasShimuraAdjointHodgeTypes_deligneHom`), SV2
(`isCartanInvolutionAtI_centerQuotientι_deligneHom_of_odd`) and SV3
(`isNontrivialOnRationalQuotients_deligneHom`). -/
noncomputable def gspinPureDatum (ha : 0 < a) (hodd : Odd (Module.finrank ℚ (Mtilde D)))
    (hdim : 5 ≤ Module.finrank ℚ (Mtilde D)) (x₀ : RealDomain D a) : Shimura.PureDatum :=
  Shimura.PureDatum.ofHom ⟨hopfFT (formMtilde D a), gspinHopf_reductive D ha.ne'⟩
    (deligneHom D a x₀) (hasShimuraAdjointHodgeTypes_deligneHom D a x₀)
    (isCartanInvolutionAtI_centerQuotientι_deligneHom_of_odd ha hodd x₀)
    (isNontrivialOnRationalQuotients_deligneHom ha hdim x₀)

/-- The group of the GSpin datum is `GSpin(M̃_a)`. -/
theorem gspinPureDatum_G (ha : 0 < a) (hodd : Odd (Module.finrank ℚ (Mtilde D)))
    (hdim : 5 ≤ Module.finrank ℚ (Mtilde D)) (x₀ : RealDomain D a) :
    (gspinPureDatum ha hodd hdim x₀).G = ⟨hopfFT (formMtilde D a), gspinHopf_reductive D ha.ne'⟩ :=
  rfl

/-- The class of the GSpin datum is the real conjugacy class of `h_{x₀}`. -/
theorem gspinPureDatum_X (ha : 0 < a) (hodd : Odd (Module.finrank ℚ (Mtilde D)))
    (hdim : 5 ≤ Module.finrank ℚ (Mtilde D)) (x₀ : RealDomain D a) :
    (gspinPureDatum ha hodd hdim x₀).X = deligneClass D a x₀ :=
  rfl

/-- **The GSpin datum for odd `D.rank`** (`dim M̃_a = D.rank + 4` odd and `≥ 5`), e.g. the GT
case `D.rank = 1`. -/
noncomputable def gspinPureDatum_of_odd_rank (ha : 0 < a) (hrank : Odd D.rank)
    (x₀ : RealDomain D a) : Shimura.PureDatum :=
  gspinPureDatum ha (by rw [finrank_Mtilde_eq]; exact hrank.add_even ⟨2, rfl⟩)
    (by rw [finrank_Mtilde_eq]; obtain ⟨k, hk⟩ := hrank; omega) x₀

/-- **The GSpin pure Shimura datum in every dimension `≥ 5`** (`a > 0`, both parities of
`dim M̃_a`): `G = GSpin(M̃_a)`, `X` the `G(ℝ)`-class of `h_{x₀}`, with SV2 on `G^ad` from
`isCartanInvolutionAtI_centerQuotientι_deligneHom` (for even `dim M̃_a`, `G^ad = PSO(M̃_a)`). This
covers the GT case (`D.rank = 1`, `dim 5`) and the Hurwitz case (`D.rank = 2`, `dim 6`). It agrees
with `gspinPureDatum` in odd dimension (`gspinPureDatum_eq_gspinDatum`). -/
noncomputable def gspinDatum (ha : 0 < a) (hdim : 5 ≤ Module.finrank ℚ (Mtilde D))
    (x₀ : RealDomain D a) : Shimura.PureDatum :=
  Shimura.PureDatum.ofHom ⟨hopfFT (formMtilde D a), gspinHopf_reductive D ha.ne'⟩
    (deligneHom D a x₀) (hasShimuraAdjointHodgeTypes_deligneHom D a x₀)
    (isCartanInvolutionAtI_centerQuotientι_deligneHom ha x₀)
    (isNontrivialOnRationalQuotients_deligneHom ha hdim x₀)

/-- The group of `gspinDatum` is `GSpin(M̃_a)`. -/
theorem gspinDatum_G (ha : 0 < a) (hdim : 5 ≤ Module.finrank ℚ (Mtilde D)) (x₀ : RealDomain D a) :
    (gspinDatum ha hdim x₀).G = ⟨hopfFT (formMtilde D a), gspinHopf_reductive D ha.ne'⟩ :=
  rfl

/-- The class of `gspinDatum` is the real conjugacy class of `h_{x₀}`. -/
theorem gspinDatum_X (ha : 0 < a) (hdim : 5 ≤ Module.finrank ℚ (Mtilde D)) (x₀ : RealDomain D a) :
    (gspinDatum ha hdim x₀).X = deligneClass D a x₀ :=
  rfl

/-- In odd dimension the two constructions agree (the SV2 fields are propositions). -/
theorem gspinPureDatum_eq_gspinDatum (ha : 0 < a) (hodd : Odd (Module.finrank ℚ (Mtilde D)))
    (hdim : 5 ≤ Module.finrank ℚ (Mtilde D)) (x₀ : RealDomain D a) :
    gspinPureDatum ha hodd hdim x₀ = gspinDatum ha hdim x₀ :=
  rfl

/-- **The GSpin datum for `D.rank ≥ 1`** (`dim M̃_a = D.rank + 4 ≥ 5`), any parity; e.g. GT
(`D.rank = 1`) and Hurwitz (`D.rank = 2`). -/
noncomputable def gspinDatum_of_rank (ha : 0 < a) (hrank : 1 ≤ D.rank) (x₀ : RealDomain D a) :
    Shimura.PureDatum :=
  gspinDatum ha (by rw [finrank_Mtilde_eq]; omega) x₀

end ShimuraSV3

end Concrete

end

end RealLocus

#print axioms RealLocus.planeJ_mul_self
#print axioms RealLocus.frameJ_of_frameRel
#print axioms RealLocus.deligneReal
#print axioms RealLocus.deligneReal_conj
#print axioms RealLocus.deligneReal_adIso_smul
#print axioms RealLocus.deligneReal_injective
#print axioms RealLocus.deligneRealPoints_imaginaryUnitPoint
#print axioms RealLocus.neg_polar_reflect_pos
#print axioms RealLocus.Concrete.isCartanInvolutionAtI_adMtilde_deligneHom
#print axioms RealLocus.Concrete.isCartanInvolutionAtI_centerQuotientι_deligneHom_of_odd
#print axioms RealLocus.Concrete.augmentation_eq_bot_of_comp_deligneHom_eq
#print axioms RealLocus.Concrete.isNontrivialOnRationalQuotients_deligneHom
#print axioms RealLocus.Concrete.gspinPureDatum
#print axioms RealLocus.Concrete.gspinPureDatum_of_odd_rank
#print axioms RealLocus.Concrete.isCartanInvolutionAtI_centerQuotientι_deligneHom
#print axioms RealLocus.Concrete.gspinDatum
#print axioms RealLocus.Concrete.gspinDatum_of_rank
#print axioms RealLocus.Concrete.gspinPureDatum_eq_gspinDatum
#print axioms RealLocus.Concrete.realFormMtilde_comp_realTensorEquiv
#print axioms RealLocus.Concrete.cliffBridge_ι_MtildeToReal
#print axioms RealLocus.Concrete.deligneR
#print axioms RealLocus.Concrete.pointsMap_deligneR
#print axioms RealLocus.Concrete.deligneHom
#print axioms RealLocus.Concrete.deligneHom_points
#print axioms RealLocus.Concrete.deligneClass
#print axioms RealLocus.Concrete.deligneHom_mem_deligneClass
#print axioms RealLocus.exists_GSpin_smul_eq
#print axioms RealLocus.Concrete.cliffBridgeEquiv_apply
#print axioms RealLocus.Concrete.cliffBridgeEquiv_mem_tensorEven_iff
#print axioms RealLocus.Concrete.cliffBridgeEquiv_mem_tensorVectors_iff
#print axioms RealLocus.Concrete.realPointsMulEquiv
#print axioms RealLocus.Concrete.hopfRealPointsMulEquiv
#print axioms RealLocus.Concrete.deligneR_adIso_smul
#print axioms RealLocus.Concrete.smul_deligneHom
#print axioms RealLocus.Concrete.exists_realG_smul_eq
#print axioms RealLocus.Concrete.exists_GPlus_smul_eq
#print axioms RealLocus.Concrete.range_deligneReal
#print axioms RealLocus.Concrete.domainEquivDeligneOrbit
#print axioms RealLocus.Concrete.domainEquivDeligneOrbit_smul
#print axioms RealLocus.Concrete.exists_smul_deligneHom_eq
#print axioms RealLocus.Concrete.smul_deligneHom_eq_deligneHom
#print axioms RealLocus.Concrete.hasShimuraAdjointHodgeTypes_deligneHom
#print axioms RealLocus.Concrete.eq_zero_of_adjoint_eq_smul
#print axioms RealLocus.Concrete.eq_zero_of_psiR_comm
#print axioms RealLocus.Concrete.psiR_eq_split
#print axioms RealLocus.Concrete.tangentElt_adDerivation
#print axioms RealLocus.Concrete.tangentElt_smul
#print axioms RealLocus.Concrete.eq_zero_of_tangentElt_eq_zero
