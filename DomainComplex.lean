import DomainComponents
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The complex structure on the real domain `𝒟`

`latex/real-locus/gt-short.tex`, §1.1 ("Domain"): `𝒟` is a complex manifold, `x ↦ x̄` is
antiholomorphic. This file gives `𝒟 = RealDomain D a` (oriented positive planes in `M̃_ℝ`,
`RealDomain.lean`) a single global holomorphic chart onto a tube domain.

## The tube-domain chart

Write `M̃_ℝ = ℝy ⊕ ℝz ⊕ W` with `Q̃(y, z, w) = yz + q_W(w)`, where
`W = V_ℝ ⊕ ℝe` and `q_W(x, t) = a t² - nrd(x)` (`lorentzForm`, Lorentzian of signature
`(1, rank + 1)`). For `τ = σ + iη ∈ W_ℂ = TubeSpace D` put

* `tubeU τ = (1, q_W(η) - q_W(σ), σ)`, `tubeV τ = (0, -polar q_W σ η, η)`,

the real and imaginary parts of the isotropic vector `(1, -q_W(τ), τ) ∈ M̃_ℂ`. Then
`Q̃(s·tubeU τ + t·tubeV τ) = (s² + t²) q_W(η)` (`realFormMtilde_tube_combo`), so on the tube
`tubeSet = {τ : q_W(Im τ) > 0}` the pair `(tubeU τ, tubeV τ)` is a positive frame.
Conversely a positive frame `(u, v)` is first orthogonalised to `(p, r)` with
`Q̃(p) = Q̃(r)`, `polar(p, r) = 0` (`orthFrame`; `p + ir` spans the isotropic line of the
oriented plane), and then normalised so that its `y`-coordinate is `1` (`isoCoord`,
division by `y(p) + i y(r) ≠ 0`, `yPair_ne_zero`). The point `τ` with given oriented plane
is unique (`eq_of_frameRel_tube`), so this descends to `domainChart : 𝒟 → W_ℂ`.

## Main declarations

* `domainHomeomorph : RealDomain D a ≃ₜ tubeSet D a`; `isOpen_tubeSet`;
  `isOpenEmbedding_domainChart`.
* `instChartedSpaceRealDomain`, `instIsManifoldRealDomain` (assuming `[Fact (0 < a)]`, needed
  only for `Nonempty`): `𝒟` is an analytic (`ω`) manifold modelled on `𝓘(ℂ, W_ℂ)`, with
  the single chart `domainChart`; `𝒟^±` inherit this as open subsets (`domainPlusOpens`).
* `domainChart_conj`: in the chart, `x ↦ x̄` is `τ ↦ τ̄` (`star`), which is
  conjugate-linear (`starLinearEquiv ℂ`), i.e. antiholomorphic.
* `mem_domainPlus_iff_chart`, `domainChart_image_domainPlus`:
  `𝒟^+ ≅ {τ : q_W(Im τ) > 0, (Im τ)_e < 0}`, one of the two components of the tube.

* `domainChart_smul`, `contDiffOn_tubeAction`, `contMDiff_smul_domain`: every real isometry `g`
  of `M̃_ℝ` acts on `𝒟` by `τ ↦ (g_ℂ Φ τ)_W / (g_ℂ Φ τ)_y` with `Φ(τ) = (1, -q_W(τ), τ)`
  (`isoLift`) and `g_ℂ` the complexification (`complexify`), and this is analytic.
-/

namespace RealLocus

open OrientedPositivePlanes

section TubeAux

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

theorem quadForm_combo (s t : ℝ) (x y : V) :
    Q (s • x + t • y) = s ^ 2 * Q x + t ^ 2 * Q y + s * t * QuadraticMap.polar Q x y := by
  have h : Q (s • x + t • y) = Q (s • x) + Q (t • y) + QuadraticMap.polar Q (s • x) (t • y) := by
    unfold QuadraticMap.polar; ring
  rw [h, QuadraticMap.map_smul, QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]
  ring

theorem polarForm_combo (s t s' t' : ℝ) (x y : V) :
    QuadraticMap.polar Q (s • x + t • y) (s' • x + t' • y) =
      2 * s * s' * Q x + 2 * t * t' * Q y + (s * t' + t * s') * QuadraticMap.polar Q x y := by
  have hsum : (s • x + t • y) + (s' • x + t' • y) = (s + s') • x + (t + t') • y := by module
  rw [QuadraticMap.polar, hsum, quadForm_combo Q (s + s'), quadForm_combo Q s t,
    quadForm_combo Q s' t']
  ring

/-- Orthogonalisation of a frame `(u, v)`: with `A = Q u`, `C = Q v`, `P = polar u v`,
`(2C u - P v, √(4AC - P²) v)`. For a positive frame both vectors have norm `C(4AC - P²)` and
are orthogonal, so `p + ir` is isotropic. -/
noncomputable def orthFrame (p : V × V) : V × V :=
  ((2 * Q p.2) • p.1 + (-QuadraticMap.polar Q p.1 p.2) • p.2,
    (0 : ℝ) • p.1 + Real.sqrt (4 * Q p.1 * Q p.2 - QuadraticMap.polar Q p.1 p.2 ^ 2) • p.2)

variable {Q}

theorem IsPositiveFrame.snd_pos {p : V × V} (hp : IsPositiveFrame Q p) : 0 < Q p.2 := by
  have h := hp 0 1 (Or.inr one_ne_zero)
  simpa using h

theorem IsPositiveFrame.disc_pos {p : V × V} (hp : IsPositiveFrame Q p) :
    0 < 4 * Q p.1 * Q p.2 - QuadraticMap.polar Q p.1 p.2 ^ 2 := by
  have hC := hp.snd_pos
  have h := hp (2 * Q p.2) (-QuadraticMap.polar Q p.1 p.2) (Or.inl (mul_ne_zero two_ne_zero hC.ne'))
  rw [quadForm_combo] at h
  have h' : 0 < Q p.2 * (4 * Q p.1 * Q p.2 - QuadraticMap.polar Q p.1 p.2 ^ 2) := by
    have e : (2 * Q p.2) ^ 2 * Q p.1 + (-QuadraticMap.polar Q p.1 p.2) ^ 2 * Q p.2 +
        2 * Q p.2 * -QuadraticMap.polar Q p.1 p.2 * QuadraticMap.polar Q p.1 p.2 =
        Q p.2 * (4 * Q p.1 * Q p.2 - QuadraticMap.polar Q p.1 p.2 ^ 2) := by ring
    rw [e] at h
    exact h
  by_contra hcon
  push Not at hcon
  nlinarith

theorem frameRel_orthFrame {p : V × V} (hp : IsPositiveFrame Q p) :
    FrameRel p (orthFrame Q p) :=
  ⟨2 * Q p.2, -QuadraticMap.polar Q p.1 p.2, 0,
    Real.sqrt (4 * Q p.1 * Q p.2 - QuadraticMap.polar Q p.1 p.2 ^ 2),
    by
      have := Real.sqrt_pos.mpr hp.disc_pos
      have := hp.snd_pos
      nlinarith,
    rfl, rfl⟩

theorem orthFrame_fst {p : V × V} :
    Q (orthFrame Q p).1 =
      Q p.2 * (4 * Q p.1 * Q p.2 - QuadraticMap.polar Q p.1 p.2 ^ 2) := by
  simp only [orthFrame]
  rw [quadForm_combo]
  ring

theorem orthFrame_snd {p : V × V} (hp : IsPositiveFrame Q p) :
    Q (orthFrame Q p).2 =
      Q p.2 * (4 * Q p.1 * Q p.2 - QuadraticMap.polar Q p.1 p.2 ^ 2) := by
  simp only [orthFrame]
  rw [quadForm_combo, Real.sq_sqrt hp.disc_pos.le]
  ring

theorem orthFrame_polar {p : V × V} :
    QuadraticMap.polar Q (orthFrame Q p).1 (orthFrame Q p).2 = 0 := by
  simp only [orthFrame]
  rw [polarForm_combo]
  ring

theorem continuous_orthFrame [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] (hQ : Continuous Q) : Continuous (orthFrame Q) := by
  unfold orthFrame QuadraticMap.polar
  fun_prop

end TubeAux

namespace Concrete

variable (D : Datum) (a : ℚ)

/-! ### Coordinates `M̃_ℝ = ℝy ⊕ ℝz ⊕ W` -/

/-- `W = V_ℝ ⊕ ℝe`: the Clifford-vector coordinates and the `e`-coordinate. -/
abbrev LorentzCoords := RealVectorCoords D × ℝ

/-- `q_W(x, t) = a t² - nrd(x)`, so that `Q̃(y, z, w) = yz + q_W(w)`. -/
def lorentzForm : QuadraticForm ℝ (LorentzCoords D) :=
  (-(realVectorNorm D)).prod ((a : ℝ) • (QuadraticMap.sq : QuadraticForm ℝ ℝ))

theorem lorentzForm_apply (w : LorentzCoords D) :
    lorentzForm D a w = (a : ℝ) * w.2 ^ 2 - realVectorNorm D w.1 := by
  simp [lorentzForm, QuadraticMap.prod_apply, QuadraticMap.sq_apply, pow_two]
  ring

theorem continuous_lorentzForm : Continuous (lorentzForm D a) := by
  have h : (⇑(lorentzForm D a)) = fun w : LorentzCoords D =>
      (a : ℝ) * w.2 ^ 2 - (w.1.1 ^ 2 + ∑ i, (D.coefficient i : ℝ) * w.1.2 i ^ 2) := by
    funext w
    rw [lorentzForm_apply, realVectorNorm_apply, realSmallForm_apply]
  rw [h]
  fun_prop

theorem continuous_realFormMtilde : Continuous (realFormMtilde D a) := by
  have h : (⇑(realFormMtilde D a)) = fun v : RealMtilde D =>
      v.1.1.1 * v.1.1.2 - (v.1.2.1 ^ 2 + ∑ i, (D.coefficient i : ℝ) * v.1.2.2 i ^ 2) +
        (a : ℝ) * v.2 ^ 2 := by
    funext v
    rw [realFormMtilde_apply, realFormM_apply, realVectorNorm_apply, realSmallForm_apply]
  rw [h]
  fun_prop

theorem continuous_polar_lorentzForm {X : Type*} [TopologicalSpace X]
    {f g : X → LorentzCoords D} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => QuadraticMap.polar (lorentzForm D a) (f x) (g x) := by
  have h := continuous_lorentzForm D a
  unfold QuadraticMap.polar
  exact ((h.comp (hf.add hg)).sub (h.comp hf)).sub (h.comp hg)

/-- The point `(y, z, w)` of `M̃_ℝ`. -/
def mkPt (y z : ℝ) (w : LorentzCoords D) : RealMtilde D := (((y, z), w.1), w.2)

/-- The `W`-component of a point of `M̃_ℝ`. -/
def wPart (m : RealMtilde D) : LorentzCoords D := (m.1.2, m.2)

theorem eq_mkPt (m : RealMtilde D) : m = mkPt D m.1.1.1 m.1.1.2 (wPart D m) := rfl

theorem mkPt_combo (s t y z y' z' : ℝ) (w w' : LorentzCoords D) :
    s • mkPt D y z w + t • mkPt D y' z' w' =
      mkPt D (s * y + t * y') (s * z + t * z') (s • w + t • w') := rfl

theorem combo_eq_mkPt (s t : ℝ) (m m' : RealMtilde D) :
    s • m + t • m' = mkPt D (s * m.1.1.1 + t * m'.1.1.1) (s * m.1.1.2 + t * m'.1.1.2)
      (s • wPart D m + t • wPart D m') := rfl

theorem mkPt_inj {y z y' z' : ℝ} {w w' : LorentzCoords D}
    (h : mkPt D y z w = mkPt D y' z' w') : y = y' ∧ z = z' ∧ w = w' := by
  simp only [mkPt, Prod.mk.injEq] at h
  exact ⟨h.1.1.1, h.1.1.2, Prod.ext h.1.2 h.2⟩

theorem realFormMtilde_mkPt (y z : ℝ) (w : LorentzCoords D) :
    realFormMtilde D a (mkPt D y z w) = y * z + lorentzForm D a w := by
  simp only [realFormMtilde_apply, realFormM_apply, lorentzForm_apply, mkPt]
  ring

theorem polar_mkPt (y z y' z' : ℝ) (w w' : LorentzCoords D) :
    QuadraticMap.polar (realFormMtilde D a) (mkPt D y z w) (mkPt D y' z' w') =
      y * z' + z * y' + QuadraticMap.polar (lorentzForm D a) w w' := by
  have hadd : mkPt D y z w + mkPt D y' z' w' = mkPt D (y + y') (z + z') (w + w') := rfl
  simp only [QuadraticMap.polar, hadd, realFormMtilde_mkPt]
  ring

/-! ### The complex coordinates `W_ℂ` -/

/-- `W_ℂ = (ℂ × ℂ^rank) × ℂ`, the model space of the complex structure. -/
abbrev TubeSpace := (ℂ × (Fin D.rank → ℂ)) × ℂ

/-- Real part `σ ∈ W` of `τ ∈ W_ℂ`. -/
def reT (τ : TubeSpace D) : LorentzCoords D :=
  ((τ.1.1.re, fun i => (τ.1.2 i).re), τ.2.re)

/-- Imaginary part `η ∈ W` of `τ ∈ W_ℂ`. -/
def imT (τ : TubeSpace D) : LorentzCoords D :=
  ((τ.1.1.im, fun i => (τ.1.2 i).im), τ.2.im)

/-- `σ + iη`. -/
noncomputable def ofReIm (σ η : LorentzCoords D) : TubeSpace D :=
  (((σ.1.1 : ℂ) + η.1.1 * Complex.I, fun i => (σ.1.2 i : ℂ) + η.1.2 i * Complex.I),
    (σ.2 : ℂ) + η.2 * Complex.I)

@[simp] theorem reT_ofReIm (σ η : LorentzCoords D) : reT D (ofReIm D σ η) = σ := by
  simp [reT, ofReIm]

@[simp] theorem imT_ofReIm (σ η : LorentzCoords D) : imT D (ofReIm D σ η) = η := by
  simp [imT, ofReIm]

theorem ofReIm_reT_imT (τ : TubeSpace D) : ofReIm D (reT D τ) (imT D τ) = τ := by
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;>
    simp [reT, imT, ofReIm, Complex.re_add_im]

theorem reT_smul (ζ : ℂ) (τ : TubeSpace D) :
    reT D (ζ • τ) = ζ.re • reT D τ + (-ζ.im) • imT D τ := by
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;>
    simp [reT, imT, Complex.mul_re] <;> ring

theorem imT_smul (ζ : ℂ) (τ : TubeSpace D) :
    imT D (ζ • τ) = ζ.im • reT D τ + ζ.re • imT D τ := by
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;>
    simp [reT, imT, Complex.mul_im] <;> ring

theorem continuous_reT : Continuous (reT D) := by
  unfold reT
  fun_prop

theorem continuous_imT : Continuous (imT D) := by
  unfold imT
  fun_prop

theorem continuous_ofReIm : Continuous fun p : LorentzCoords D × LorentzCoords D =>
    ofReIm D p.1 p.2 := by
  unfold ofReIm
  fun_prop

/-! ### The frame of a tube point -/

/-- `Re (1, -q_W(τ), τ) = (1, q_W(η) - q_W(σ), σ)`. -/
def tubeU (τ : TubeSpace D) : RealMtilde D :=
  mkPt D 1 (lorentzForm D a (imT D τ) - lorentzForm D a (reT D τ)) (reT D τ)

/-- `Im (1, -q_W(τ), τ) = (0, -polar q_W σ η, η)`. -/
def tubeV (τ : TubeSpace D) : RealMtilde D :=
  mkPt D 0 (-QuadraticMap.polar (lorentzForm D a) (reT D τ) (imT D τ)) (imT D τ)

theorem realFormMtilde_tube_combo (τ : TubeSpace D) (s t : ℝ) :
    realFormMtilde D a (s • tubeU D a τ + t • tubeV D a τ) =
      (s ^ 2 + t ^ 2) * lorentzForm D a (imT D τ) := by
  rw [tubeU, tubeV, mkPt_combo, realFormMtilde_mkPt, quadForm_combo]
  ring

/-- The tube `{τ ∈ W_ℂ : q_W(Im τ) > 0}`. -/
def tubeSet : Set (TubeSpace D) := {τ | 0 < lorentzForm D a (imT D τ)}

theorem isOpen_tubeSet : IsOpen (tubeSet D a) :=
  isOpen_lt continuous_const ((continuous_lorentzForm D a).comp (continuous_imT D))

/-- `(tubeU τ, tubeV τ)` is a positive frame for `τ` in the tube. -/
def tubeFrame (τ : tubeSet D a) : PositiveFrame (realFormMtilde D a) :=
  ⟨(tubeU D a τ.1, tubeV D a τ.1), fun s t hst => by
    show 0 < realFormMtilde D a (s • tubeU D a τ.1 + t • tubeV D a τ.1)
    rw [realFormMtilde_tube_combo]
    have hst' : 0 < s ^ 2 + t ^ 2 := by
      rcases hst with h | h
      · have := sq_pos_of_ne_zero h; linarith [sq_nonneg t]
      · have := sq_pos_of_ne_zero h; linarith [sq_nonneg s]
    exact mul_pos hst' τ.2⟩

/-- The point of `𝒟` with tube coordinate `τ`. -/
def tubeToDomain (τ : tubeSet D a) : RealDomain D a := Quotient.mk'' (tubeFrame D a τ)

theorem continuous_tubeU : Continuous (tubeU D a) := by
  have hq := (continuous_lorentzForm D a)
  have hr := continuous_reT D
  have hi := continuous_imT D
  unfold tubeU mkPt
  fun_prop

theorem continuous_tubeV : Continuous (tubeV D a) := by
  have hP : Continuous fun τ : TubeSpace D =>
      QuadraticMap.polar (lorentzForm D a) (reT D τ) (imT D τ) :=
    continuous_polar_lorentzForm D a (continuous_reT D) (continuous_imT D)
  have hi := continuous_imT D
  show Continuous fun τ : TubeSpace D =>
    ((((0 : ℝ), -QuadraticMap.polar (lorentzForm D a) (reT D τ) (imT D τ)), (imT D τ).1),
      (imT D τ).2)
  exact ((continuous_const.prodMk hP.neg).prodMk hi.fst).prodMk hi.snd

theorem continuous_tubeToDomain : Continuous (tubeToDomain D a) :=
  continuous_quotient_mk'.comp
    ((((continuous_tubeU D a).comp continuous_subtypeVal).prodMk
      ((continuous_tubeV D a).comp continuous_subtypeVal)).subtype_mk _)

/-- Two tube points with the same oriented plane are equal. -/
theorem eq_of_frameRel_tube {τ τ' : TubeSpace D} (hτ : 0 < lorentzForm D a (imT D τ))
    (h : FrameRel (tubeU D a τ, tubeV D a τ) (tubeU D a τ', tubeV D a τ')) : τ = τ' := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  dsimp only at h1 h2
  have E1 := congrArg (realFormMtilde D a) h1
  have E2 := congrArg (realFormMtilde D a) h2
  have h12 : tubeU D a τ' + tubeV D a τ' =
      (α + γ) • tubeU D a τ + (β + δ) • tubeV D a τ := by
    rw [h1, h2]; module
  have E3 := congrArg (realFormMtilde D a) h12
  have hu' : tubeU D a τ' = (1 : ℝ) • tubeU D a τ' + (0 : ℝ) • tubeV D a τ' := by module
  have hv' : tubeV D a τ' = (0 : ℝ) • tubeU D a τ' + (1 : ℝ) • tubeV D a τ' := by module
  have hs' : tubeU D a τ' + tubeV D a τ' =
      (1 : ℝ) • tubeU D a τ' + (1 : ℝ) • tubeV D a τ' := by module
  rw [realFormMtilde_tube_combo] at E1 E2 E3
  rw [hu', realFormMtilde_tube_combo] at E1
  rw [hv', realFormMtilde_tube_combo] at E2
  rw [hs', realFormMtilde_tube_combo] at E3
  rw [tubeU, tubeU, tubeV, mkPt_combo] at h1
  rw [tubeV, tubeU, tubeV, mkPt_combo] at h2
  obtain ⟨hy1, -, hw1⟩ := mkPt_inj D h1
  obtain ⟨hy2, -, hw2⟩ := mkPt_inj D h2
  have hα : α = 1 := by linarith
  have hγ : γ = 0 := by linarith
  subst hα hγ
  have hδ : 0 < δ := by linarith
  set c := lorentzForm D a (imT D τ)
  set c' := lorentzForm D a (imT D τ')
  have key : 2 * β * δ * c = 0 := by linear_combination E1 + E2 - E3
  have hβ : β = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · exact h
      · exact absurd h hδ.ne'
    · exact absurd h hτ.ne'
  subst hβ
  have hδ1 : δ = 1 := by
    have h3 : (δ - 1) * (δ + 1) * c = 0 := by linear_combination E1 - E2
    rcases mul_eq_zero.mp h3 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · linarith
    · exact absurd h hτ.ne'
  subst hδ1
  rw [← ofReIm_reT_imT D τ, ← ofReIm_reT_imT D τ', hw1, hw2]
  simp

/-! ### The chart -/

/-- `y(p) + i y(r)` for a pair of vectors. -/
noncomputable def yPair (p : RealMtilde D × RealMtilde D) : ℂ :=
  (p.1.1.1.1 : ℂ) + p.2.1.1.1 * Complex.I

/-- The tube coordinate of an isotropic frame `(p, r)`: `(p + ir)_W / (p + ir)_y`. -/
noncomputable def isoCoord (p : RealMtilde D × RealMtilde D) : TubeSpace D :=
  (yPair D p)⁻¹ • ofReIm D (wPart D p.1) (wPart D p.2)

/-- A positive frame is not contained in `{y = 0}` (a positive plane meets the
`e`-hyperplane of the Lorentzian space `W`). -/
theorem yPair_ne_zero (p : RealMtilde D × RealMtilde D)
    (hp : IsPositiveFrame (realFormMtilde D a) p) : yPair D p ≠ 0 := by
  intro h0
  have hy1 : p.1.1.1.1 = 0 := by simpa [yPair] using congrArg Complex.re h0
  have hy2 : p.2.1.1.1 = 0 := by simpa [yPair] using congrArg Complex.im h0
  obtain ⟨s, t, hst, hzero⟩ : ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ s * p.1.2 + t * p.2.2 = 0 := by
    by_cases h1 : p.1.2 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h1]; ring⟩
    · exact ⟨p.2.2, -p.1.2, Or.inr (neg_ne_zero.mpr h1), by ring⟩
  have hpos := hp s t hst
  rw [combo_eq_mkPt, realFormMtilde_mkPt, lorentzForm_apply, hy1, hy2] at hpos
  have h2 : (s • wPart D p.1 + t • wPart D p.2).2 = 0 := by simpa [wPart] using hzero
  rw [h2] at hpos
  have := realVectorNorm_nonneg D (s • wPart D p.1 + t • wPart D p.2).1
  nlinarith

/-- For an isotropic positive frame `(p, r)` (`Q̃ p = Q̃ r`, `polar(p, r) = 0`),
`(p, r) = (α·u - β·v, β·u + α·v)` with `(u, v)` the frame of `τ = isoCoord (p, r)` and
`α + iβ = y(p) + i y(r)`. -/
theorem isoCoord_spec_aux (y₁ z₁ y₂ z₂ : ℝ) (w₁ w₂ : LorentzCoords D)
    (hζ : (y₁ : ℂ) + y₂ * Complex.I ≠ 0)
    (hQ : realFormMtilde D a (mkPt D y₁ z₁ w₁) = realFormMtilde D a (mkPt D y₂ z₂ w₂))
    (hP : QuadraticMap.polar (realFormMtilde D a) (mkPt D y₁ z₁ w₁) (mkPt D y₂ z₂ w₂) = 0)
    (hpos : 0 < realFormMtilde D a (mkPt D y₁ z₁ w₁)) :
    0 < lorentzForm D a
        (imT D (((y₁ : ℂ) + y₂ * Complex.I)⁻¹ • ofReIm D w₁ w₂)) ∧
      mkPt D y₁ z₁ w₁ =
        y₁ • tubeU D a (((y₁ : ℂ) + y₂ * Complex.I)⁻¹ • ofReIm D w₁ w₂) +
          (-y₂) • tubeV D a (((y₁ : ℂ) + y₂ * Complex.I)⁻¹ • ofReIm D w₁ w₂) ∧
      mkPt D y₂ z₂ w₂ =
        y₂ • tubeU D a (((y₁ : ℂ) + y₂ * Complex.I)⁻¹ • ofReIm D w₁ w₂) +
          y₁ • tubeV D a (((y₁ : ℂ) + y₂ * Complex.I)⁻¹ • ofReIm D w₁ w₂) := by
  have hs : ((y₁ : ℂ) + y₂ * Complex.I) • (((y₁ : ℂ) + y₂ * Complex.I)⁻¹ • ofReIm D w₁ w₂) =
      ofReIm D w₁ w₂ := by
    rw [smul_smul, mul_inv_cancel₀ hζ, one_smul]
  generalize ((y₁ : ℂ) + y₂ * Complex.I)⁻¹ • ofReIm D w₁ w₂ = τ at hs ⊢
  have hw1 : w₁ = y₁ • reT D τ + (-y₂) • imT D τ := by
    have := congrArg (reT D) hs
    rw [reT_smul, reT_ofReIm] at this
    simpa using this.symm
  have hw2 : w₂ = y₂ • reT D τ + y₁ • imT D τ := by
    have := congrArg (imT D) hs
    rw [imT_smul, imT_ofReIm] at this
    simpa using this.symm
  have hN : 0 < y₁ ^ 2 + y₂ ^ 2 := by
    by_contra hcon
    have h1 : y₁ = 0 := by nlinarith [sq_nonneg y₁, sq_nonneg y₂]
    have h2 : y₂ = 0 := by nlinarith [sq_nonneg y₁, sq_nonneg y₂]
    exact hζ (by simp [h1, h2])
  rw [realFormMtilde_mkPt, realFormMtilde_mkPt, hw1, hw2, quadForm_combo,
    quadForm_combo] at hQ
  rw [polar_mkPt, hw1, hw2, polarForm_combo] at hP
  set qσ := lorentzForm D a (reT D τ)
  set qη := lorentzForm D a (imT D τ)
  set P := QuadraticMap.polar (lorentzForm D a) (reT D τ) (imT D τ)
  have hz1 : z₁ = y₁ * (qη - qσ) + y₂ * P := by
    have h : (y₁ ^ 2 + y₂ ^ 2) * (z₁ - (y₁ * (qη - qσ) + y₂ * P)) = 0 := by
      linear_combination y₁ * hQ + y₂ * hP
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hN.ne'
    · linarith
  have hz2 : z₂ = y₂ * (qη - qσ) - y₁ * P := by
    have h : (y₁ ^ 2 + y₂ ^ 2) * (z₂ - (y₂ * (qη - qσ) - y₁ * P)) = 0 := by
      linear_combination y₁ * hP - y₂ * hQ
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hN.ne'
    · linarith
  have e1 : mkPt D y₁ z₁ w₁ = y₁ • tubeU D a τ + (-y₂) • tubeV D a τ := by
    rw [tubeU, tubeV, mkPt_combo, ← hw1, hz1]
    congr 1 <;> ring
  have e2 : mkPt D y₂ z₂ w₂ = y₂ • tubeU D a τ + y₁ • tubeV D a τ := by
    rw [tubeU, tubeV, mkPt_combo, ← hw2, hz2]
    congr 1 <;> ring
  refine ⟨?_, e1, e2⟩
  rw [e1, realFormMtilde_tube_combo] at hpos
  by_contra hcon
  push Not at hcon
  nlinarith

theorem isoCoord_spec (p : RealMtilde D × RealMtilde D)
    (hp : IsPositiveFrame (realFormMtilde D a) p)
    (hQ : realFormMtilde D a p.1 = realFormMtilde D a p.2)
    (hP : QuadraticMap.polar (realFormMtilde D a) p.1 p.2 = 0) :
    isoCoord D p ∈ tubeSet D a ∧
      FrameRel (tubeU D a (isoCoord D p), tubeV D a (isoCoord D p)) p := by
  have hζ := yPair_ne_zero D a p hp
  have hpos : 0 < realFormMtilde D a p.1 := by
    have := hp 1 0 (Or.inl one_ne_zero)
    simpa using this
  obtain ⟨hmem, e1, e2⟩ := isoCoord_spec_aux D a p.1.1.1.1 p.1.1.1.2 p.2.1.1.1 p.2.1.1.2
    (wPart D p.1) (wPart D p.2) hζ hQ hP hpos
  refine ⟨hmem, p.1.1.1.1, -p.2.1.1.1, p.2.1.1.1, p.1.1.1.1, ?_, e1, e2⟩
  have hN : 0 < p.1.1.1.1 ^ 2 + p.2.1.1.1 ^ 2 := by
    by_contra hcon
    have h1 : p.1.1.1.1 = 0 := by nlinarith [sq_nonneg p.1.1.1.1, sq_nonneg p.2.1.1.1]
    have h2 : p.2.1.1.1 = 0 := by nlinarith [sq_nonneg p.1.1.1.1, sq_nonneg p.2.1.1.1]
    exact hζ (by simp [yPair, h1, h2])
  nlinarith

/-- The tube coordinate of a positive frame. -/
noncomputable def chartFrame (p : PositiveFrame (realFormMtilde D a)) : TubeSpace D :=
  isoCoord D (orthFrame (realFormMtilde D a) p.1)

theorem orthFrame_isPositive (p : PositiveFrame (realFormMtilde D a)) :
    IsPositiveFrame (realFormMtilde D a) (orthFrame (realFormMtilde D a) p.1) :=
  p.2.of_frameRel (frameRel_orthFrame p.2)

theorem chartFrame_spec (p : PositiveFrame (realFormMtilde D a)) :
    chartFrame D a p ∈ tubeSet D a ∧
      FrameRel (tubeU D a (chartFrame D a p), tubeV D a (chartFrame D a p)) p.1 := by
  obtain ⟨hmem, hrel⟩ := isoCoord_spec D a _ (orthFrame_isPositive D a p)
    (by rw [orthFrame_fst, orthFrame_snd p.2]) orthFrame_polar
  exact ⟨hmem, hrel.trans (frameRel_orthFrame p.2).symm⟩

theorem chartFrame_eq_of_rel {p q : PositiveFrame (realFormMtilde D a)}
    (h : FrameRel p.1 q.1) : chartFrame D a p = chartFrame D a q := by
  obtain ⟨hp, hpr⟩ := chartFrame_spec D a p
  obtain ⟨-, hqr⟩ := chartFrame_spec D a q
  exact eq_of_frameRel_tube D a hp ((hpr.trans h).trans hqr.symm)

/-- The global chart `𝒟 → W_ℂ`, `x ↦ τ` with `x` the plane of `(1, -q_W(τ), τ)`. -/
noncomputable def domainChart : RealDomain D a → TubeSpace D :=
  Quotient.lift (chartFrame D a) (fun _ _ h => chartFrame_eq_of_rel D a h)

theorem domainChart_mk (p : PositiveFrame (realFormMtilde D a)) :
    domainChart D a (Quotient.mk'' p) = chartFrame D a p := rfl

theorem domainChart_mem (x : RealDomain D a) : domainChart D a x ∈ tubeSet D a := by
  induction x using Quotient.inductionOn with
  | h p => exact (chartFrame_spec D a p).1

theorem tubeToDomain_domainChart (x : RealDomain D a) :
    tubeToDomain D a ⟨domainChart D a x, domainChart_mem D a x⟩ = x := by
  induction x using Quotient.inductionOn with
  | h p => exact Quotient.sound' (chartFrame_spec D a p).2

theorem domainChart_tubeToDomain (τ : tubeSet D a) :
    domainChart D a (tubeToDomain D a τ) = τ.1 := by
  show chartFrame D a (tubeFrame D a τ) = τ.1
  obtain ⟨-, hrel⟩ := chartFrame_spec D a (tubeFrame D a τ)
  exact (eq_of_frameRel_tube D a τ.2 hrel.symm).symm

theorem continuous_chartFrame : Continuous (chartFrame D a) := by
  have hO : Continuous fun p : PositiveFrame (realFormMtilde D a) =>
      orthFrame (realFormMtilde D a) p.1 :=
    (continuous_orthFrame (continuous_realFormMtilde D a)).comp continuous_subtypeVal
  have hy : Continuous fun p : PositiveFrame (realFormMtilde D a) =>
      yPair D (orthFrame (realFormMtilde D a) p.1) := by
    unfold yPair
    fun_prop
  have hw' : Continuous fun p : PositiveFrame (realFormMtilde D a) =>
      (wPart D (orthFrame (realFormMtilde D a) p.1).1,
        wPart D (orthFrame (realFormMtilde D a) p.1).2) := by
    unfold wPart
    fun_prop
  have hw := (continuous_ofReIm D).comp hw'
  exact (hy.inv₀ fun p => yPair_ne_zero D a _ (orthFrame_isPositive D a p)).smul hw

theorem continuous_domainChart : Continuous (domainChart D a) :=
  (continuous_chartFrame D a).quotient_lift _

/-- `𝒟 ≃ₜ {τ ∈ W_ℂ : q_W(Im τ) > 0}`. -/
noncomputable def domainHomeomorph : RealDomain D a ≃ₜ tubeSet D a where
  toFun x := ⟨domainChart D a x, domainChart_mem D a x⟩
  invFun := tubeToDomain D a
  left_inv := tubeToDomain_domainChart D a
  right_inv τ := Subtype.ext (domainChart_tubeToDomain D a τ)
  continuous_toFun := (continuous_domainChart D a).subtype_mk _
  continuous_invFun := continuous_tubeToDomain D a

theorem isOpenEmbedding_domainChart : Topology.IsOpenEmbedding (domainChart D a) :=
  (isOpen_tubeSet D a).isOpenEmbedding_subtypeVal.comp (domainHomeomorph D a).isOpenEmbedding

theorem range_domainChart : Set.range (domainChart D a) = tubeSet D a := by
  ext τ
  constructor
  · rintro ⟨x, rfl⟩
    exact domainChart_mem D a x
  · intro hτ
    exact ⟨_, domainChart_tubeToDomain D a ⟨τ, hτ⟩⟩

/-! ### The manifold structure -/

open scoped ContDiff Manifold

instance instNonemptyRealDomain [Fact (0 < a)] : Nonempty (RealDomain D a) :=
  ⟨domainBasepoint D a Fact.out⟩

/-- The single chart of `𝒟`, as an open partial homeomorphism with source `𝒟`. -/
noncomputable def domainChartHomeomorph [Fact (0 < a)] :
    OpenPartialHomeomorph (RealDomain D a) (TubeSpace D) :=
  (isOpenEmbedding_domainChart D a).toOpenPartialHomeomorph _

theorem domainChartHomeomorph_source [Fact (0 < a)] :
    (domainChartHomeomorph D a).source = Set.univ := by
  simp [domainChartHomeomorph]

/-- `𝒟` is charted on `W_ℂ` by the tube-domain chart. -/
noncomputable instance instChartedSpaceRealDomain [Fact (0 < a)] :
    ChartedSpace (TubeSpace D) (RealDomain D a) :=
  (domainChartHomeomorph D a).singletonChartedSpace (domainChartHomeomorph_source D a)

/-- `𝒟` is a complex-analytic manifold. -/
instance instIsManifoldRealDomain [Fact (0 < a)] :
    IsManifold 𝓘(ℂ, TubeSpace D) ω (RealDomain D a) :=
  (domainChartHomeomorph D a).isManifold_singleton (domainChartHomeomorph_source D a)

theorem chartAt_realDomain [Fact (0 < a)] (x : RealDomain D a) :
    chartAt (TubeSpace D) x = domainChartHomeomorph D a := rfl

/-- `𝒟^+` as an open subset; it inherits the complex-manifold structure. -/
def domainPlusOpens : TopologicalSpace.Opens (RealDomain D a) :=
  ⟨domainPlus D a, isOpen_domainPlus D a⟩

/-- `𝒟^-` as an open subset. -/
def domainMinusOpens : TopologicalSpace.Opens (RealDomain D a) :=
  ⟨domainMinus D a, isOpen_domainMinus D a⟩

example [Fact (0 < a)] : IsManifold 𝓘(ℂ, TubeSpace D) ω (domainPlusOpens D a) := inferInstance

example [Fact (0 < a)] : IsManifold 𝓘(ℂ, TubeSpace D) ω (domainMinusOpens D a) := inferInstance

/-! ### Orientation reversal is `τ ↦ τ̄` -/

theorem reT_star (τ : TubeSpace D) : reT D (star τ) = reT D τ := by
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;> simp [reT]

theorem imT_star (τ : TubeSpace D) : imT D (star τ) = -imT D τ := by
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) ?_ <;> simp [imT]

theorem star_mem_tubeSet {τ : TubeSpace D} (hτ : τ ∈ tubeSet D a) : star τ ∈ tubeSet D a := by
  show 0 < lorentzForm D a (imT D (star τ))
  rw [imT_star, QuadraticMap.map_neg]
  exact hτ

theorem tubeU_star (τ : TubeSpace D) : tubeU D a (star τ) = tubeU D a τ := by
  simp only [tubeU, reT_star, imT_star, QuadraticMap.map_neg]

theorem tubeV_star (τ : TubeSpace D) : tubeV D a (star τ) = -tubeV D a τ := by
  simp only [tubeV, reT_star, imT_star, QuadraticMap.polar_neg_right]
  ext <;> simp [mkPt]

/-- In the tube chart, orientation reversal `x ↦ x̄` is complex conjugation `τ ↦ τ̄`;
`star` on `W_ℂ` is the conjugate-linear map `starLinearEquiv ℂ`, so `x ↦ x̄` is antiholomorphic. -/
theorem domainChart_conj (x : RealDomain D a) :
    domainChart D a (conj _ x) = star (domainChart D a x) := by
  set τ : tubeSet D a := ⟨domainChart D a x, domainChart_mem D a x⟩
  have hx : x = tubeToDomain D a τ := (tubeToDomain_domainChart D a x).symm
  have hc : conj _ (tubeToDomain D a τ) =
      tubeToDomain D a ⟨star τ.1, star_mem_tubeSet D a τ.2⟩ := by
    show Quotient.mk'' (conjFrame _ (tubeFrame D a τ)) = Quotient.mk'' _
    congr 1
    exact Subtype.ext (Prod.ext (tubeU_star D a τ.1).symm (tubeV_star D a τ.1).symm)
  rw [hx, hc, domainChart_tubeToDomain, domainChart_tubeToDomain]

theorem domainChart_conj_eq_starLinearEquiv (x : RealDomain D a) :
    domainChart D a (conj _ x) = starLinearEquiv ℂ (domainChart D a x) :=
  domainChart_conj D a x

/-! ### The components in tube coordinates -/

theorem planeDet_tube (τ : TubeSpace D) :
    planeDet D (tubeU D a τ, tubeV D a τ) =
      -((reT D τ).2 * QuadraticMap.polar (lorentzForm D a) (reT D τ) (imT D τ) +
        (1 + lorentzForm D a (imT D τ) - lorentzForm D a (reT D τ)) * (imT D τ).2) := by
  simp only [planeDet, tubeU, tubeV, mkPt]
  ring

/-- `𝒟^+` is the component `(Im τ)_e < 0` of the tube. -/
theorem mem_domainPlus_iff_chart (x : RealDomain D a) :
    x ∈ domainPlus D a ↔ (imT D (domainChart D a x)).2 < 0 := by
  set τ : tubeSet D a := ⟨domainChart D a x, domainChart_mem D a x⟩
  have hx : x = tubeToDomain D a τ := (tubeToDomain_domainChart D a x).symm
  conv_lhs => rw [hx]
  show 0 < planeDet D (tubeU D a τ.1, tubeV D a τ.1) ↔ (imT D τ.1).2 < 0
  rw [planeDet_tube]
  have hτ : 0 < lorentzForm D a (imT D τ.1) := τ.2
  set σ := reT D τ.1
  set η := imT D τ.1
  set h := η.2
  set s := σ.2
  -- `h F = -q_W(hσ - sη) + s² q_W(η) + h² (1 + q_W(η))`, and `hσ - sη` has `e`-component 0
  have hcomb := quadForm_combo (lorentzForm D a) h (-s) σ η
  have hzero : (h • σ + (-s) • η).2 = 0 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  have hle : lorentzForm D a (h • σ + (-s) • η) ≤ 0 := by
    rw [lorentzForm_apply, hzero]
    have := realVectorNorm_nonneg D (h • σ + (-s) • η).1
    nlinarith
  have hh : h ≠ 0 := by
    intro h0
    have hτ' := hτ
    rw [lorentzForm_apply] at hτ'
    have := realVectorNorm_nonneg D η.1
    have : η.2 = 0 := h0
    rw [this] at hτ'
    nlinarith
  set F := s * QuadraticMap.polar (lorentzForm D a) σ η +
    (1 + lorentzForm D a η - lorentzForm D a σ) * h with hFdef
  have hF : h * F = -lorentzForm D a (h • σ + (-s) • η) + s ^ 2 * lorentzForm D a η +
      h ^ 2 * (1 + lorentzForm D a η) := by
    rw [hcomb, hFdef]; ring
  have hhF : 0 < h * F := by
    rw [hF]
    have := sq_pos_of_ne_zero hh
    nlinarith [sq_nonneg s]
  constructor
  · intro hpos
    by_contra hcon
    push Not at hcon
    nlinarith
  · intro hneg
    by_contra hcon
    push Not at hcon
    nlinarith

/-- The tube coordinates of `𝒟^+`. -/
def tubePlus : Set (TubeSpace D) :=
  {τ | 0 < lorentzForm D a (imT D τ) ∧ (imT D τ).2 < 0}

theorem domainChart_image_domainPlus :
    domainChart D a '' domainPlus D a = tubePlus D a := by
  ext τ
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨domainChart_mem D a x, (mem_domainPlus_iff_chart D a x).mp hx⟩
  · rintro ⟨hτ, hneg⟩
    refine ⟨tubeToDomain D a ⟨τ, hτ⟩, ?_, domainChart_tubeToDomain D a ⟨τ, hτ⟩⟩
    rw [mem_domainPlus_iff_chart, domainChart_tubeToDomain]
    exact hneg

/-! ### Holomorphy of the isometry action

Every real isometry `g` of `M̃_ℝ` acts on `𝒟` (`RealDomain.lean`). In the tube chart,
`g · τ = (g_ℂ Φ(τ))_W / (g_ℂ Φ(τ))_y`, where `Φ(τ) = (1, -q_W(τ), τ) ∈ M̃_ℂ` is polynomial
and `g_ℂ` is the `ℂ`-linear extension of `g`; this is analytic on the tube. -/

/-- Coordinates of `M̃_ℂ`. -/
abbrev MtildeC := ((ℂ × ℂ) × (ℂ × (Fin D.rank → ℂ))) × ℂ

/-- Real part of a point of `M̃_ℂ`. -/
def reM (Z : MtildeC D) : RealMtilde D :=
  (((Z.1.1.1.re, Z.1.1.2.re), (Z.1.2.1.re, fun i => (Z.1.2.2 i).re)), Z.2.re)

/-- Imaginary part of a point of `M̃_ℂ`. -/
def imM (Z : MtildeC D) : RealMtilde D :=
  (((Z.1.1.1.im, Z.1.1.2.im), (Z.1.2.1.im, fun i => (Z.1.2.2 i).im)), Z.2.im)

/-- `u + iv ∈ M̃_ℂ`. -/
noncomputable def ofReImM (u v : RealMtilde D) : MtildeC D :=
  ((((u.1.1.1 : ℂ) + v.1.1.1 * Complex.I, (u.1.1.2 : ℂ) + v.1.1.2 * Complex.I),
    ((u.1.2.1 : ℂ) + v.1.2.1 * Complex.I,
      fun i => (u.1.2.2 i : ℂ) + v.1.2.2 i * Complex.I)),
    (u.2 : ℂ) + v.2 * Complex.I)

theorem reM_add (Z Z' : MtildeC D) : reM D (Z + Z') = reM D Z + reM D Z' := by
  ext <;> simp [reM]

theorem imM_add (Z Z' : MtildeC D) : imM D (Z + Z') = imM D Z + imM D Z' := by
  ext <;> simp [imM]

theorem reM_smul (c : ℂ) (Z : MtildeC D) :
    reM D (c • Z) = c.re • reM D Z + (-c.im) • imM D Z := by
  ext <;> simp [reM, imM, Complex.mul_re] <;> ring

theorem imM_smul (c : ℂ) (Z : MtildeC D) :
    imM D (c • Z) = c.im • reM D Z + c.re • imM D Z := by
  ext <;> simp [reM, imM, Complex.mul_im] <;> ring

theorem ofReImM_add (u v u' v' : RealMtilde D) :
    ofReImM D u v + ofReImM D u' v' = ofReImM D (u + u') (v + v') := by
  ext <;> simp [ofReImM] <;> ring

theorem smul_ofReImM (c : ℂ) (u v : RealMtilde D) :
    c • ofReImM D u v = ofReImM D (c.re • u + (-c.im) • v) (c.im • u + c.re • v) := by
  ext <;> apply Complex.ext <;> simp [ofReImM, Complex.mul_re, Complex.mul_im] <;> ring

/-- The `ℂ`-linear extension `g_ℂ(u + iv) = g u + i g v` of a real linear map. -/
noncomputable def complexify (g : RealMtilde D →ₗ[ℝ] RealMtilde D) :
    MtildeC D →ₗ[ℂ] MtildeC D where
  toFun Z := ofReImM D (g (reM D Z)) (g (imM D Z))
  map_add' Z Z' := by
    simp only [reM_add, imM_add, map_add, ofReImM_add]
  map_smul' c Z := by
    simp only [reM_smul, imM_smul, map_add, map_smul, RingHom.id_apply, smul_ofReImM]

/-- The complex quadratic form `q_W` on `W_ℂ`. -/
noncomputable def lorentzFormC (τ : TubeSpace D) : ℂ :=
  ((a : ℝ) : ℂ) * τ.2 ^ 2 - (τ.1.1 ^ 2 + ∑ i, ((D.coefficient i : ℝ) : ℂ) * τ.1.2 i ^ 2)

theorem lorentzFormC_re (τ : TubeSpace D) :
    (lorentzFormC D a τ).re = lorentzForm D a (reT D τ) - lorentzForm D a (imT D τ) := by
  have hsum : (∑ i, ((D.coefficient i : ℝ) : ℂ) * τ.1.2 i ^ 2).re =
      ∑ i, (D.coefficient i : ℝ) * (τ.1.2 i).re ^ 2 -
        ∑ i, (D.coefficient i : ℝ) * (τ.1.2 i).im ^ 2 := by
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_two, Complex.mul_re]
    ring
  rw [lorentzForm_apply, lorentzForm_apply, realVectorNorm_apply, realVectorNorm_apply,
    realSmallForm_apply, realSmallForm_apply]
  simp only [lorentzFormC, Complex.sub_re, Complex.add_re, hsum]
  simp [reT, imT, pow_two, Complex.mul_re]
  ring

theorem lorentzFormC_im (τ : TubeSpace D) :
    (lorentzFormC D a τ).im = QuadraticMap.polar (lorentzForm D a) (reT D τ) (imT D τ) := by
  have hsum : (∑ i, ((D.coefficient i : ℝ) : ℂ) * τ.1.2 i ^ 2).im =
      ∑ i, (D.coefficient i : ℝ) * ((τ.1.2 i).re + (τ.1.2 i).im) ^ 2 -
        ∑ i, (D.coefficient i : ℝ) * (τ.1.2 i).re ^ 2 -
          ∑ i, (D.coefficient i : ℝ) * (τ.1.2 i).im ^ 2 := by
    rw [Complex.im_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_two, Complex.mul_im]
    ring
  unfold QuadraticMap.polar
  rw [lorentzForm_apply, lorentzForm_apply, lorentzForm_apply, realVectorNorm_apply,
    realVectorNorm_apply, realVectorNorm_apply, realSmallForm_apply, realSmallForm_apply,
    realSmallForm_apply]
  simp only [lorentzFormC, Complex.sub_im, Complex.add_im, hsum]
  simp [reT, imT, pow_two, Complex.mul_im]
  ring

/-- `Φ(τ) = (1, -q_W(τ), τ)`, the isotropic lift of `τ`. -/
noncomputable def isoLift (τ : TubeSpace D) : MtildeC D :=
  (((1, -lorentzFormC D a τ), τ.1), τ.2)

theorem reM_isoLift (τ : TubeSpace D) : reM D (isoLift D a τ) = tubeU D a τ := by
  have h := lorentzFormC_re D a τ
  ext <;> simp [reM, isoLift, tubeU, mkPt, reT, h]

theorem imM_isoLift (τ : TubeSpace D) : imM D (isoLift D a τ) = tubeV D a τ := by
  have h := lorentzFormC_im D a τ
  ext <;> simp [imM, isoLift, tubeV, mkPt, imT, h]

theorem contDiff_isoLift : ContDiff ℂ ω (isoLift D a) := by
  unfold isoLift lorentzFormC
  fun_prop

/-- The action of `g` in tube coordinates: `τ ↦ (g_ℂ Φ τ)_W / (g_ℂ Φ τ)_y`. -/
noncomputable def tubeAction (g : RealMtilde D →ₗ[ℝ] RealMtilde D) (τ : TubeSpace D) :
    TubeSpace D :=
  ((complexify D g (isoLift D a τ)).1.1.1)⁻¹ •
    ((complexify D g (isoLift D a τ)).1.2, (complexify D g (isoLift D a τ)).2)

theorem complexify_isoLift (g : RealMtilde D →ₗ[ℝ] RealMtilde D) (τ : TubeSpace D) :
    complexify D g (isoLift D a τ) = ofReImM D (g (tubeU D a τ)) (g (tubeV D a τ)) := by
  show ofReImM D (g (reM D (isoLift D a τ))) (g (imM D (isoLift D a τ))) = _
  rw [reM_isoLift, imM_isoLift]

theorem tubeAction_eq_isoCoord (g : RealMtilde D →ₗ[ℝ] RealMtilde D) (τ : TubeSpace D) :
    tubeAction D a g τ = isoCoord D (g (tubeU D a τ), g (tubeV D a τ)) := by
  rw [tubeAction, complexify_isoLift]
  rfl

theorem polar_isometry {g : isometryGroup (realFormMtilde D a)} (x y : RealMtilde D) :
    QuadraticMap.polar (realFormMtilde D a) ((g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) x)
      ((g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) y) =
      QuadraticMap.polar (realFormMtilde D a) x y := by
  unfold QuadraticMap.polar
  rw [← map_add, (mem_isometryGroup _).mp g.2, (mem_isometryGroup _).mp g.2,
    (mem_isometryGroup _).mp g.2]

/-- The chart of an isotropic positive frame is its normalised isotropic vector. -/
theorem domainChart_mk_iso (p : PositiveFrame (realFormMtilde D a))
    (hQ : realFormMtilde D a p.1.1 = realFormMtilde D a p.1.2)
    (hP : QuadraticMap.polar (realFormMtilde D a) p.1.1 p.1.2 = 0) :
    domainChart D a (Quotient.mk'' p) = isoCoord D p.1 := by
  obtain ⟨-, hrel⟩ := isoCoord_spec D a p.1 p.2 hQ hP
  obtain ⟨hmem', hrel'⟩ := chartFrame_spec D a p
  exact eq_of_frameRel_tube D a hmem' (hrel'.trans hrel.symm)

theorem tubeFrame_iso (τ : TubeSpace D) :
    realFormMtilde D a (tubeU D a τ) = realFormMtilde D a (tubeV D a τ) ∧
      QuadraticMap.polar (realFormMtilde D a) (tubeU D a τ) (tubeV D a τ) = 0 := by
  have hu := realFormMtilde_tube_combo D a τ 1 0
  have hv := realFormMtilde_tube_combo D a τ 0 1
  have huv := realFormMtilde_tube_combo D a τ 1 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at hu hv huv
  refine ⟨by rw [hu, hv]; ring, ?_⟩
  unfold QuadraticMap.polar
  rw [huv, hu, hv]
  ring

/-- In tube coordinates the isometry `g` acts by `tubeAction g`. -/
theorem domainChart_smul (g : isometryGroup (realFormMtilde D a)) (x : RealDomain D a) :
    domainChart D a (g • x) =
      tubeAction D a ((g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) : RealMtilde D →ₗ[ℝ] RealMtilde D)
        (domainChart D a x) := by
  set τ : tubeSet D a := ⟨domainChart D a x, domainChart_mem D a x⟩
  have hx : x = tubeToDomain D a τ := (tubeToDomain_domainChart D a x).symm
  have hτ : domainChart D a x = τ.1 := rfl
  rw [hτ, hx, tubeAction_eq_isoCoord]
  obtain ⟨hQ, hP⟩ := tubeFrame_iso D a τ.1
  show domainChart D a (Quotient.mk'' (mapFrame _ g (tubeFrame D a τ))) = _
  rw [domainChart_mk_iso]
  · rfl
  · show realFormMtilde D a ((g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) (tubeU D a τ.1)) =
      realFormMtilde D a ((g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) (tubeV D a τ.1))
    rw [(mem_isometryGroup _).mp g.2, (mem_isometryGroup _).mp g.2, hQ]
  · show QuadraticMap.polar (realFormMtilde D a)
      ((g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) (tubeU D a τ.1))
      ((g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) (tubeV D a τ.1)) = 0
    rw [polar_isometry, hP]

/-- The action of an isometry is analytic on the tube. -/
theorem contDiffOn_tubeAction (g : isometryGroup (realFormMtilde D a)) :
    ContDiffOn ℂ ω
      (tubeAction D a ((g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) : RealMtilde D →ₗ[ℝ] RealMtilde D))
      (tubeSet D a) := by
  set gl : RealMtilde D →ₗ[ℝ] RealMtilde D :=
    ((g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) : RealMtilde D →ₗ[ℝ] RealMtilde D)
  have hL : ContDiff ℂ ω fun τ : TubeSpace D => complexify D gl (isoLift D a τ) :=
    (LinearMap.toContinuousLinearMap (complexify D gl)).contDiff.comp (contDiff_isoLift D a)
  intro τ hτ
  have hne : (complexify D gl (isoLift D a τ)).1.1.1 ≠ 0 := by
    rw [complexify_isoLift]
    exact yPair_ne_zero D a _ (mapFrame _ g (tubeFrame D a ⟨τ, hτ⟩)).2
  have hy : ContDiffAt ℂ ω (fun τ : TubeSpace D => (complexify D gl (isoLift D a τ)).1.1.1) τ :=
    (contDiff_fst.comp (contDiff_fst.comp (contDiff_fst.comp hL))).contDiffAt
  have hw : ContDiffAt ℂ ω (fun τ : TubeSpace D =>
      ((complexify D gl (isoLift D a τ)).1.2, (complexify D gl (isoLift D a τ)).2)) τ :=
    ((contDiff_snd.comp (contDiff_fst.comp hL)).prodMk (contDiff_snd.comp hL)).contDiffAt
  exact ((hy.inv hne).smul hw).contDiffWithinAt

/-- Every real isometry of `M̃_ℝ` acts holomorphically (analytically) on `𝒟`. -/
theorem contMDiff_smul_domain [Fact (0 < a)] (g : isometryGroup (realFormMtilde D a)) :
    ContMDiff 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω (fun x : RealDomain D a => g • x) := by
  apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_domainChart D a)
  have hchart : ContMDiff 𝓘(ℂ, TubeSpace D) 𝓘(ℂ, TubeSpace D) ω (domainChart D a) :=
    contMDiff_isOpenEmbedding (isOpenEmbedding_domainChart D a)
  have hR := (contDiffOn_tubeAction D a g).contMDiffOn.comp_contMDiff hchart
    (fun x => domainChart_mem D a x)
  have heq : (domainChart D a ∘ fun x : RealDomain D a => g • x) =
      tubeAction D a ((g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) : RealMtilde D →ₗ[ℝ] RealMtilde D) ∘
        domainChart D a := by
    funext x
    exact domainChart_smul D a g x
  rw [heq]
  exact hR

end Concrete

end RealLocus

#print axioms RealLocus.Concrete.domainHomeomorph
#print axioms RealLocus.Concrete.isOpenEmbedding_domainChart
#print axioms RealLocus.Concrete.instIsManifoldRealDomain
#print axioms RealLocus.Concrete.domainChart_conj
#print axioms RealLocus.Concrete.mem_domainPlus_iff_chart
#print axioms RealLocus.Concrete.domainChart_image_domainPlus
#print axioms RealLocus.Concrete.contMDiff_smul_domain
