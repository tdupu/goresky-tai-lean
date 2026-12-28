import MainTheorem

/-!
# Proper discontinuity of the arithmetic groups `G(ℚ) ∩ g K g⁻¹` on `𝒟`

`latex/real-locus/gt-short.tex`, §1.1 and Lemma 3.3: for a compact `K ≤ G(𝔸_f)`, every
`Δ_g = G(ℚ) ∩ g K g⁻¹` acts properly discontinuously on the domain `𝒟` of oriented positive
planes in `M̃_a ⊗ ℝ`. This discharges the hypothesis `MainTheorem.ProperlyDiscontinuousLevel`
(`properlyDiscontinuousLevel`), with no box.

## Proof

1. **Majorants.** For a positive frame `p = (u, w)` the *majorant* of `v` is
   `Q(v_P) - Q(v_{P^⊥})`, `v_P` the orthogonal projection of `v` to the plane `P = ⟨u, w⟩`. It is
   written with the polar form only (`majorant`), is unchanged by `GL₂` changes of frame
   (`majorant_frameRel`), so descends to `𝒟` (`majD`), is jointly continuous on `𝒟 × M̃_ℝ`
   (`continuous_majD`), invariant under isometries (`majD_smul`), quadratic in `v`
   (`majD_smul_vec`) and positive definite (`majD_pos`). Positivity is the signature `(2, n)`:
   a vector orthogonal to a positive plane has `Q < 0` unless it is `0`
   (`neg_of_polar_eq_zero`).
2. **Bounded isometries.** Comparing the majorant with the norm on the unit sphere over the
   compact sets `C` and `L` gives `B` with `‖A v‖² ≤ B ‖v‖²` for every isometry `A` mapping a
   point of `C` into `L` (`exists_bound`).
3. **Bounded denominators.** The matrix entries of `Ad(γ)` in a `ℚ`-basis of `M̃` are values
   `y_γ(h)` of fixed elements `h` of the Hopf algebra of `G` (`exists_hopf_conj`). For `γ` in the
   compact set `g K g⁻¹`, these values lie in a compact subset of `𝔸_f`, hence in `d⁻¹ R` for
   one `d` (`exists_den`); with `R ∩ ℚ = ℤ` they lie in `d⁻¹ ℤ`.
4. **Finiteness.** Bounded entries in `d⁻¹ ℤ` leave finitely many possible `Ad(γ)`; two
   elements with the same `Ad` differ by a central scalar `r ∈ ℚ^×` with `r, r⁻¹` of bounded
   denominator (Tau Ceti `exists_eq_algebraMap_of_mem_even_of_commute`), finitely many.

Only compactness of `K` is used (not openness), and of `R` only that the elements of `ℚ`
integral at every height-one prime of `R` are integers (`hR`), true for `R = ℤ`
(`properlyDiscontinuousLevel_int`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open TauCeti.AdelicPoints IsDedekindDomain CliffordAlgebra QuadraticMap
open scoped TensorProduct

set_option linter.unusedSectionVars false

noncomputable section

namespace RealLocus.ProperDiscontinuity

open RealLocus.Concrete RealLocus.ShimuraComplex RealLocus.GSpinScheme RealLocus.MainTheorem
open OrientedPositivePlanes

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-! ### Majorants of a positive frame -/

section Majorant

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-- The Gram determinant (of the polar form) of a frame. -/
def gramDet (p : V × V) : ℝ := polar Q p.1 p.1 * polar Q p.2 p.2 - polar Q p.1 p.2 ^ 2

/-- **The majorant** `Q(v_P) - Q(v_{P^⊥})` of `v` for the plane `P` spanned by the frame `p`,
in terms of the polar form. -/
def majorant (p : V × V) (v : V) : ℝ :=
  (polar Q p.2 p.2 * polar Q v p.1 ^ 2 - 2 * polar Q p.1 p.2 * polar Q v p.1 * polar Q v p.2 +
      polar Q p.1 p.1 * polar Q v p.2 ^ 2) / gramDet Q p - polar Q v v / 2

theorem eq_polar_self_div_two (v : V) : Q v = polar Q v v / 2 := by
  rw [polar_self, two_nsmul]; ring

/-- `2 Q(s u + t w)` in terms of the polar form. -/
theorem two_mul_combo (s t : ℝ) (u w : V) :
    2 * Q (s • u + t • w) =
      s ^ 2 * polar Q u u + 2 * s * t * polar Q u w + t ^ 2 * polar Q w w := by
  rw [eq_polar_self_div_two Q]
  simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, smul_eq_mul,
    polar_comm Q w u]
  ring

variable {Q}

theorem gramDet_pos {p : V × V} (hp : IsPositiveFrame Q p) : 0 < gramDet Q p := by
  have h11 : 0 < polar Q p.1 p.1 := by
    have h := hp 1 0 (Or.inl one_ne_zero)
    have h2 := two_mul_combo Q 1 0 p.1 p.2
    nlinarith
  have h := hp (polar Q p.1 p.2) (-polar Q p.1 p.1) (Or.inr (neg_ne_zero.mpr h11.ne'))
  have h2 := two_mul_combo Q (polar Q p.1 p.2) (-polar Q p.1 p.1) p.1 p.2
  have key : 0 < polar Q p.1 p.1 * gramDet Q p := by
    unfold gramDet; nlinarith
  exact pos_of_mul_pos_right key h11.le

/-- Under `q = (αu + βw, γu + δw)` the Gram determinant is multiplied by `(αδ - βγ)²`. -/
theorem gramDet_frameRel {p q : V × V} {α β γ δ : ℝ} (h1 : q.1 = α • p.1 + β • p.2)
    (h2 : q.2 = γ • p.1 + δ • p.2) :
    gramDet Q q = (α * δ - β * γ) ^ 2 * gramDet Q p := by
  unfold gramDet
  rw [h1, h2]
  simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, smul_eq_mul,
    polar_comm Q p.2 p.1]
  ring

/-- **The majorant does not depend on the frame**, only on the plane. -/
theorem majorant_frameRel {p q : V × V} (hp : IsPositiveFrame Q p) (h : FrameRel p q) (v : V) :
    majorant Q q v = majorant Q p v := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  have hg := (gramDet_pos hp).ne'
  have hq : gramDet Q q = (α * δ - β * γ) ^ 2 * gramDet Q p := gramDet_frameRel h1 h2
  have hd : (α * δ - β * γ) ≠ 0 := hdet.ne'
  unfold majorant
  rw [hq]
  generalize gramDet Q p = G at hg ⊢
  generalize hD : α * δ - β * γ = d at hd ⊢
  rw [h1, h2]
  simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, smul_eq_mul,
    polar_comm Q p.2 p.1]
  field_simp
  rw [← hD]
  ring

/-- Isometries preserve the polar form. -/
theorem polar_isometry (A : isometryGroup Q) (x y : V) :
    polar Q ((A : V ≃ₗ[ℝ] V) x) ((A : V ≃ₗ[ℝ] V) y) = polar Q x y := by
  simp only [polar, ← map_add, (mem_isometryGroup Q).mp A.2]

theorem majorant_isometry (A : isometryGroup Q) (p : V × V) (v : V) :
    majorant Q ((A : V ≃ₗ[ℝ] V) p.1, (A : V ≃ₗ[ℝ] V) p.2) ((A : V ≃ₗ[ℝ] V) v) =
      majorant Q p v := by
  simp only [majorant, gramDet, polar_isometry]

theorem majorant_smul (p : V × V) (c : ℝ) (v : V) :
    majorant Q p (c • v) = c ^ 2 * majorant Q p v := by
  simp only [majorant, polar_smul_left, polar_smul_right, smul_eq_mul]
  ring

/-- The orthogonal projection coefficients and the decomposition `majorant = Q(v_P) - Q(v - v_P)`,
with `v - v_P` orthogonal to the plane. -/
theorem majorant_eq (p : V × V) (hp : IsPositiveFrame Q p) (v : V) :
    let s := (polar Q p.2 p.2 * polar Q v p.1 - polar Q p.1 p.2 * polar Q v p.2) / gramDet Q p
    let t := (polar Q p.1 p.1 * polar Q v p.2 - polar Q p.1 p.2 * polar Q v p.1) / gramDet Q p
    majorant Q p v = Q (s • p.1 + t • p.2) - Q (v - (s • p.1 + t • p.2)) ∧
      polar Q (v - (s • p.1 + t • p.2)) p.1 = 0 ∧ polar Q (v - (s • p.1 + t • p.2)) p.2 = 0 := by
  intro s t
  have hg := (gramDet_pos hp).ne'
  have hGe : gramDet Q p = polar Q p.1 p.1 * polar Q p.2 p.2 - polar Q p.1 p.2 ^ 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_polar_self_div_two Q, eq_polar_self_div_two Q (v - _)]
    simp only [majorant, s, t, polar_add_left, polar_add_right, polar_smul_left,
      polar_smul_right, polar_sub_left, polar_sub_right, smul_eq_mul, polar_comm Q p.2 p.1,
      polar_comm Q p.1 v, polar_comm Q p.2 v]
    generalize gramDet Q p = G at hg hGe ⊢
    field_simp
    rw [hGe]
    ring
  · simp only [s, t, polar_add_left, polar_sub_left, polar_smul_left, smul_eq_mul,
      polar_comm Q p.2 p.1]
    generalize gramDet Q p = G at hg hGe ⊢
    field_simp
    rw [hGe]
    ring
  · simp only [s, t, polar_add_left, polar_sub_left, polar_smul_left, smul_eq_mul,
      polar_comm Q p.2 p.1]
    generalize gramDet Q p = G at hg hGe ⊢
    field_simp
    rw [hGe]
    ring

end Majorant

/-! ### The signature input: vectors orthogonal to a positive plane -/

section Signature

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

/-- A vector with `t = 0`, `y + z = 0` and `Q̃ = 0` is `0` (negative definiteness on that
subspace). -/
theorem eq_zero_of_proj_eq_zero {n : RealMtilde D} (ht : n.2 = 0) (hyz : n.1.1.1 + n.1.1.2 = 0)
    (hQ : realFormMtilde D a n = 0) : n = 0 := by
  obtain ⟨⟨⟨y, z⟩, ⟨x0, x⟩⟩, t⟩ := n
  change t = 0 at ht
  change y + z = 0 at hyz
  subst ht
  have hz : z = -y := by linarith
  subst hz
  rw [realFormMtilde_apply, realFormM_apply, realVectorNorm_apply, realSmallForm_apply] at hQ
  simp only at hQ
  have hterm : ∀ i, 0 ≤ (D.coefficient i : ℝ) * x i ^ 2 := fun i =>
    mul_nonneg (Rat.cast_pos.mpr (D.positive i)).le (sq_nonneg _)
  have hsum : 0 ≤ ∑ i, (D.coefficient i : ℝ) * x i ^ 2 := Finset.sum_nonneg fun i _ => hterm i
  have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg x0]
  have hx0 : x0 = 0 := by nlinarith [sq_nonneg y, sq_nonneg x0]
  have hs : ∑ i, (D.coefficient i : ℝ) * x i ^ 2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg x0]
  have hx : x = 0 := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).mp hs i (Finset.mem_univ i)
    have hc : (D.coefficient i : ℝ) ≠ 0 := (Rat.cast_pos.mpr (D.positive i)).ne'
    simpa [hc] using this
  subst hy hx0 hx
  rfl

/-- **Signature `(2, n)`.** A vector orthogonal to a positive plane has `Q̃ < 0` unless it is
`0`. -/
theorem neg_of_polar_eq_zero (p : PositiveFrame (realFormMtilde D a)) {r : RealMtilde D}
    (h1 : polar (realFormMtilde D a) r p.1.1 = 0) (h2 : polar (realFormMtilde D a) r p.1.2 = 0)
    (hr : r ≠ 0) : realFormMtilde D a r < 0 := by
  have hp := p.2
  have hdet := planeDet_ne_zero D a p
  simp only [planeDet] at hdet
  set u := p.1.1
  set w := p.1.2
  set Eu := u.2
  set Ew := w.2
  set Tu := u.1.1.1 + u.1.1.2
  set Tw := w.1.1.1 + w.1.1.2
  set Δ := Eu * Tw - Tu * Ew
  set s := (r.2 * Tw - (r.1.1.1 + r.1.1.2) * Ew) / Δ
  set t := (Eu * (r.1.1.1 + r.1.1.2) - Tu * r.2) / Δ
  set n := r - (s • u + t • w)
  have hEn : n.2 = 0 := by
    simp only [n, s, t, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  have hTn : n.1.1.1 + n.1.1.2 = 0 := by
    simp only [n, s, t, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.snd_sub, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  have hn0 : (realFormMtilde D a) n ≤ 0 := realFormMtilde_nonpos_of_proj_eq_zero D a hEn hTn
  have hpol : polar (realFormMtilde D a) r (s • u + t • w) = 0 := by
    rw [polar_add_right, polar_smul_right, polar_smul_right, h1, h2]; simp
  have hQn : (realFormMtilde D a) n =
      (realFormMtilde D a) r + (realFormMtilde D a) (s • u + t • w) := by
    simp only [n]
    rw [eq_polar_self_div_two (realFormMtilde D a) (r - _),
      eq_polar_self_div_two (realFormMtilde D a) r,
      eq_polar_self_div_two (realFormMtilde D a) (s • u + t • w), polar_sub_left,
      polar_sub_right, polar_sub_right, polar_comm (realFormMtilde D a) (s • u + t • w) r, hpol]
    ring
  by_contra hneg
  push Not at hneg
  have hp0 : (realFormMtilde D a) (s • u + t • w) ≤ 0 := by linarith
  have hst : s = 0 ∧ t = 0 := by
    by_contra hc
    exact absurd (hp s t (not_and_or.mp hc)) (not_lt.mpr hp0)
  have hnr : n = r := by simp [n, hst.1, hst.2]
  have hQn0 : (realFormMtilde D a) n = 0 := by
    rw [hst.1, hst.2] at hQn
    simp only [zero_smul, add_zero, QuadraticMap.map_zero] at hQn
    linarith
  exact hr (hnr ▸ eq_zero_of_proj_eq_zero D a hEn hTn hQn0)

theorem nonpos_of_polar_eq_zero (p : PositiveFrame (realFormMtilde D a)) {r : RealMtilde D}
    (h1 : polar (realFormMtilde D a) r p.1.1 = 0) (h2 : polar (realFormMtilde D a) r p.1.2 = 0) :
    realFormMtilde D a r ≤ 0 := by
  by_cases hr : r = 0
  · simp [hr]
  · exact (neg_of_polar_eq_zero D a p h1 h2 hr).le

/-- **The majorant is positive definite.** -/
theorem majorant_pos (p : PositiveFrame (realFormMtilde D a)) {v : RealMtilde D} (hv : v ≠ 0) :
    0 < majorant (realFormMtilde D a) p.1 v := by
  obtain ⟨hmaj, h1, h2⟩ := majorant_eq p.1 p.2 v
  rw [hmaj]
  set s := (polar (realFormMtilde D a) p.1.2 p.1.2 * polar (realFormMtilde D a) v p.1.1 -
    polar (realFormMtilde D a) p.1.1 p.1.2 * polar (realFormMtilde D a) v p.1.2) /
      gramDet (realFormMtilde D a) p.1
  set t := (polar (realFormMtilde D a) p.1.1 p.1.1 * polar (realFormMtilde D a) v p.1.2 -
    polar (realFormMtilde D a) p.1.1 p.1.2 * polar (realFormMtilde D a) v p.1.1) /
      gramDet (realFormMtilde D a) p.1
  by_cases hst : s = 0 ∧ t = 0
  · have hr : v - (s • p.1.1 + t • p.1.2) ≠ 0 := by simpa [hst.1, hst.2] using hv
    have := neg_of_polar_eq_zero D a p h1 h2 hr
    have h0 : realFormMtilde D a (s • p.1.1 + t • p.1.2) = 0 := by
      rw [hst.1, hst.2]; simp
    linarith
  · have hpos := p.2 s t (not_and_or.mp hst)
    have := nonpos_of_polar_eq_zero D a p h1 h2
    linarith

end Signature

/-! ### The majorant on `𝒟` -/

section MajorantD

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

/-- The majorant of `v ∈ M̃_ℝ` at the plane `x ∈ 𝒟`. -/
def majD (x : RealDomain D a) (v : RealMtilde D) : ℝ :=
  Quotient.liftOn' x (fun p => majorant (realFormMtilde D a) p.1 v) (fun p _ h =>
    (majorant_frameRel p.2 h v).symm)

theorem majD_mk (p : PositiveFrame (realFormMtilde D a)) (v : RealMtilde D) :
    majD D a (Quotient.mk'' p) v = majorant (realFormMtilde D a) p.1 v := rfl

theorem majD_pos (x : RealDomain D a) {v : RealMtilde D} (hv : v ≠ 0) : 0 < majD D a x v := by
  induction x using Quotient.inductionOn with
  | h p => exact majorant_pos D a p hv

theorem majD_smul_vec (x : RealDomain D a) (c : ℝ) (v : RealMtilde D) :
    majD D a x (c • v) = c ^ 2 * majD D a x v := by
  induction x using Quotient.inductionOn with
  | h p => exact majorant_smul p.1 c v

theorem majD_smul (A : isometryGroup (realFormMtilde D a)) (x : RealDomain D a)
    (v : RealMtilde D) :
    majD D a (A • x) ((A : RealMtilde D ≃ₗ[ℝ] RealMtilde D) v) = majD D a x v := by
  induction x using Quotient.inductionOn with
  | h p => exact majorant_isometry A p.1 v

theorem continuous_realFormMtilde : Continuous (realFormMtilde D a : RealMtilde D → ℝ) := by
  have h : (realFormMtilde D a : RealMtilde D → ℝ) = fun v =>
      v.1.1.1 * v.1.1.2 - (v.1.2.1 ^ 2 + ∑ i, (D.coefficient i : ℝ) * v.1.2.2 i ^ 2) +
        (a : ℝ) * v.2 ^ 2 := by
    funext v
    rw [realFormMtilde_apply, realFormM_apply, realVectorNorm_apply, realSmallForm_apply]
  rw [h]
  fun_prop

theorem continuous_polar {X : Type*} [TopologicalSpace X] {f g : X → RealMtilde D}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => polar (realFormMtilde D a) (f x) (g x) := by
  have hQ := continuous_realFormMtilde D a
  exact ((hQ.comp (hf.add hg)).sub (hQ.comp hf)).sub (hQ.comp hg)

theorem continuous_majorant :
    Continuous fun pv : PositiveFrame (realFormMtilde D a) × RealMtilde D =>
      majorant (realFormMtilde D a) pv.1.1 pv.2 := by
  have hu : Continuous fun pv : PositiveFrame (realFormMtilde D a) × RealMtilde D => pv.1.1.1 :=
    continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)
  have hw : Continuous fun pv : PositiveFrame (realFormMtilde D a) × RealMtilde D => pv.1.1.2 :=
    continuous_snd.comp (continuous_subtypeVal.comp continuous_fst)
  have hv : Continuous fun pv : PositiveFrame (realFormMtilde D a) × RealMtilde D => pv.2 :=
    continuous_snd
  have P : ∀ {f g : PositiveFrame (realFormMtilde D a) × RealMtilde D → RealMtilde D},
      Continuous f → Continuous g →
        Continuous fun x => polar (realFormMtilde D a) (f x) (g x) :=
    fun hf hg => continuous_polar D a hf hg
  unfold majorant gramDet
  refine Continuous.sub (Continuous.div ?_ ?_ fun pv => (gramDet_pos pv.1.2).ne') ?_
  · exact ((((P hw hw).mul ((P hv hu).pow 2)).sub
      (((continuous_const.mul (P hu hw)).mul (P hv hu)).mul (P hv hw))).add
      ((P hu hu).mul ((P hv hw).pow 2)))
  · exact ((P hu hu).mul (P hw hw)).sub ((P hu hw).pow 2)
  · exact (P hv hv).div_const 2

/-- **The majorant is jointly continuous on `𝒟 × M̃_ℝ`.** -/
theorem continuous_majD :
    Continuous fun xv : RealDomain D a × RealMtilde D => majD D a xv.1 xv.2 :=
  (isQuotientMap_quotient_mk' (s := frameSetoid (realFormMtilde D a))).continuous_lift_prod_left
    (g := fun xv : RealDomain D a × RealMtilde D => majD D a xv.1 xv.2) (continuous_majorant D a)

theorem norm_inv_smul_eq_one {v : RealMtilde D} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem majD_le (x : RealDomain D a) {M : ℝ}
    (hM : ∀ w ∈ Metric.sphere (0 : RealMtilde D) 1, majD D a x w ≤ M) (v : RealMtilde D) :
    majD D a x v ≤ M * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    have := majD_smul_vec D a x 0 0
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      at this
    simp [this]
  · have h1 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : RealMtilde D) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_inv_smul_eq_one D hv
    have hv' : v = ‖v‖ • (‖v‖⁻¹ • v) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    rw [hv', majD_smul_vec, ← hv']
    nlinarith [hM _ h1, sq_nonneg ‖v‖]

theorem le_majD (x : RealDomain D a) {m : ℝ}
    (hm : ∀ w ∈ Metric.sphere (0 : RealMtilde D) 1, m ≤ majD D a x w) (v : RealMtilde D) :
    m * ‖v‖ ^ 2 ≤ majD D a x v := by
  by_cases hv : v = 0
  · subst hv
    have := majD_smul_vec D a x 0 0
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      at this
    simp [this]
  · have h1 : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : RealMtilde D) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_inv_smul_eq_one D hv
    have hv' : v = ‖v‖ • (‖v‖⁻¹ • v) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    rw [hv', majD_smul_vec, ← hv']
    nlinarith [hm _ h1, sq_nonneg ‖v‖]

/-- **Isometries moving a compact set into a compact set are bounded.** -/
theorem exists_bound (C L : Set (RealDomain D a)) (hC : IsCompact C) (hL : IsCompact L) :
    ∃ B : ℝ, ∀ A : isometryGroup (realFormMtilde D a), ∀ x ∈ C, A • x ∈ L →
      ∀ v, ‖(A : RealMtilde D ≃ₗ[ℝ] RealMtilde D) v‖ ^ 2 ≤ B * ‖v‖ ^ 2 := by
  set S := Metric.sphere (0 : RealMtilde D) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hf := continuous_majD D a
  obtain ⟨M, hM⟩ := ((hC.prod hS).image hf).isBounded.bddAbove
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ L, ∀ w ∈ S, m ≤ majD D a y w := by
    by_cases hne : (L ×ˢ S).Nonempty
    · obtain ⟨⟨y₀, w₀⟩, h₀, hmin⟩ := (hL.prod hS).exists_isMinOn hne hf.continuousOn
      have hw₀ : w₀ ≠ 0 := by
        intro h
        have := h₀.2
        rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
        exact zero_ne_one this
      exact ⟨_, majD_pos D a y₀ hw₀, fun y hy w hw =>
        isMinOn_iff.mp hmin (y, w) (Set.mk_mem_prod hy hw)⟩
    · exact ⟨1, one_pos, fun y hy w hw => absurd ⟨(y, w), Set.mk_mem_prod hy hw⟩ hne⟩
  refine ⟨M / m, fun A x hx hAx v => ?_⟩
  have hup := majD_le D a x (M := M) (fun w hw => hM ⟨(x, w), Set.mk_mem_prod hx hw, rfl⟩) v
  have hlow := le_majD D a (A • x) (m := m) (fun w hw => hm _ hAx w hw)
    ((A : RealMtilde D ≃ₗ[ℝ] RealMtilde D) v)
  rw [majD_smul] at hlow
  rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
  linarith

end MajorantD

/-! ### Coordinates on `M̃` -/

section Coordinates

variable (D : Datum)

/-- The coordinates `y, z, x₀, t` (indexed by `Bool × Bool`) and `x_j` of `M̃`. -/
def ratCoord : (Bool × Bool) ⊕ Fin D.rank → Mtilde D →ₗ[ℚ] ℚ
  | .inl (false, false) => (LinearMap.fst ℚ ℚ ℚ) ∘ₗ (LinearMap.fst ℚ (ℚ × ℚ) (VectorCoords D)) ∘ₗ
      (LinearMap.fst ℚ (M D) ℚ)
  | .inl (false, true) => (LinearMap.snd ℚ ℚ ℚ) ∘ₗ (LinearMap.fst ℚ (ℚ × ℚ) (VectorCoords D)) ∘ₗ
      (LinearMap.fst ℚ (M D) ℚ)
  | .inl (true, false) => (LinearMap.fst ℚ ℚ (Fin D.rank → ℚ)) ∘ₗ
      (LinearMap.snd ℚ (ℚ × ℚ) (VectorCoords D)) ∘ₗ (LinearMap.fst ℚ (M D) ℚ)
  | .inl (true, true) => LinearMap.snd ℚ (M D) ℚ
  | .inr j => (LinearMap.proj j) ∘ₗ (LinearMap.snd ℚ ℚ (Fin D.rank → ℚ)) ∘ₗ
      (LinearMap.snd ℚ (ℚ × ℚ) (VectorCoords D)) ∘ₗ (LinearMap.fst ℚ (M D) ℚ)

theorem ratCoord_yy (v : Mtilde D) : ratCoord D (.inl (false, false)) v = v.1.1.1 := rfl
theorem ratCoord_yz (v : Mtilde D) : ratCoord D (.inl (false, true)) v = v.1.1.2 := rfl
theorem ratCoord_x0 (v : Mtilde D) : ratCoord D (.inl (true, false)) v = v.1.2.1 := rfl
theorem ratCoord_t (v : Mtilde D) : ratCoord D (.inl (true, true)) v = v.2 := rfl
theorem ratCoord_x (j : Fin D.rank) (v : Mtilde D) : ratCoord D (.inr j) v = v.1.2.2 j := rfl

theorem ratCoord_injective {v w : Mtilde D} (h : ∀ i, ratCoord D i v = ratCoord D i w) :
    v = w := by
  have h1 := h (.inl (false, false))
  have h2 := h (.inl (false, true))
  have h3 := h (.inl (true, false))
  have h4 := h (.inl (true, true))
  have h5 := fun j => h (.inr j)
  simp only [ratCoord_yy, ratCoord_yz, ratCoord_x0, ratCoord_t, ratCoord_x] at h1 h2 h3 h4 h5
  exact Prod.ext (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 (funext h5))) h4

theorem abs_ratCoord_le (i : (Bool × Bool) ⊕ Fin D.rank) (w : Mtilde D) :
    |(ratCoord D i w : ℝ)| ≤ ‖MtildeToReal D w‖ := by
  set W := MtildeToReal D w
  rcases i with ⟨_ | _, _ | _⟩ | j
  · rw [ratCoord_yy]
    have h : ‖W.1.1.1‖ ≤ ‖W‖ := (norm_fst_le _).trans ((norm_fst_le _).trans (norm_fst_le W))
    exact (Real.norm_eq_abs _).symm.le.trans h
  · rw [ratCoord_yz]
    have h : ‖W.1.1.2‖ ≤ ‖W‖ := (norm_snd_le _).trans ((norm_fst_le _).trans (norm_fst_le W))
    exact (Real.norm_eq_abs _).symm.le.trans h
  · rw [ratCoord_x0]
    have h : ‖W.1.2.1‖ ≤ ‖W‖ := (norm_fst_le _).trans ((norm_snd_le _).trans (norm_fst_le W))
    exact (Real.norm_eq_abs _).symm.le.trans h
  · rw [ratCoord_t]
    have h : ‖W.2‖ ≤ ‖W‖ := norm_snd_le W
    exact (Real.norm_eq_abs _).symm.le.trans h
  · rw [ratCoord_x]
    have h : ‖W.1.2.2 j‖ ≤ ‖W‖ := (norm_le_pi_norm W.1.2.2 j).trans
      ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_fst_le W)))
    exact (Real.norm_eq_abs _).symm.le.trans h

end Coordinates

/-! ### Real and rational adjoint actions -/

section Adjoint

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

/-- `Ad(γ ⊗ 1)` on `M̃ ⊗ ℝ` extends `Ad(γ)` on `M̃`. -/
theorem ratIso_apply_MtildeToReal (γ : G D a) (w : Mtilde D) :
    ((ratIso D a (ha0 a).ne' γ : isometryGroup (realFormMtilde D a)) :
        RealMtilde D ≃ₗ[ℝ] RealMtilde D) (MtildeToReal D w) =
      MtildeToReal D (vectorAdjointLinear (formMtilde D a) γ w) := by
  rw [ratIso, MonoidHom.comp_apply, adIso_apply]
  have h : ι (realFormMtilde D a)
      (vectorAdjointLinear (realFormMtilde D a) (toReal D a (ha0 a).ne' γ) (MtildeToReal D w)) =
      ι (realFormMtilde D a) (MtildeToReal D (vectorAdjointLinear (formMtilde D a) γ w)) := by
    rw [ι_vectorAdjointLinear, ← cliffToReal_ι D a w,
      ← cliffToReal_ι D a (vectorAdjointLinear (formMtilde D a) γ w), ι_vectorAdjointLinear]
    simp only [cliffordAdjoint, map_mul]
    rfl
  simpa using congrArg (ιInv (realFormMtilde D a)) h

end Adjoint

/-! ### Coordinates of rational points and elements of the Hopf algebra -/

section Hopf

variable (D : Datum) (a : ℚ)

/-- The coordinate functions of `G` (copied from `LevelN.gen`): `(false, j)` is the `j`-th
coordinate of `g`, `(true, j)` that of `g⁻¹`, in `GSpinScheme.basis`. -/
def genPD (v : Var (formMtilde D a)) : gspinHopf D a :=
  (hopfAlgEquiv (formMtilde D a)).symm
    (Ideal.Quotient.mk (ideal (formMtilde D a)) (MvPolynomial.X v))

theorem coe_pointsMulEquiv_rat (x : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :
    (((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℚ) x : pointsGroup (formMtilde D a) ℚ) :
        (ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) : ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) =
      eltOf (formMtilde D a) (fun v => x.ofConv (genPD D a v)) false := by
  have h := (pointsFunctor (formMtilde D a)).commHopfAlgCatOfCorepresentableByPointsMulEquiv_apply
    (corepresentableBy (formMtilde D a)) (CommAlgCat.of ℚ ℚ) x
  simp only [pointsMulEquiv]
  erw [h]
  rfl

theorem coe_pointsMulEquiv_rat_inv (x : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :
    ((((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℚ) x :
        pointsGroup (formMtilde D a) ℚ) : (ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ)⁻¹ :
        (ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) : ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) =
      eltOf (formMtilde D a) (fun v => x.ofConv (genPD D a v)) true := by
  have h := (pointsFunctor (formMtilde D a)).commHopfAlgCatOfCorepresentableByPointsMulEquiv_apply
    (corepresentableBy (formMtilde D a)) (CommAlgCat.of ℚ ℚ) x
  simp only [pointsMulEquiv]
  erw [h]
  rfl

theorem lid_eltOf (c : Var (formMtilde D a) → ℚ) (s : Bool) :
    Algebra.TensorProduct.lid ℚ (CliffordAlgebra (formMtilde D a)) (eltOf (formMtilde D a) c s) =
      ∑ j, c (s, j) • GSpinScheme.basis (formMtilde D a) j := by
  rw [eltOf, coords, Module.Basis.equivFun_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Algebra.TensorProduct.lid_tmul]

/-- `γ` in the basis of `C(M̃)`, through the coordinate functions. -/
theorem coe_eq_sum (γ : G D a) :
    ((γ : (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) =
      ∑ j, ((gspinHopfRationalPointsMulEquiv D a).symm γ).ofConv (genPD D a (false, j)) •
        GSpinScheme.basis (formMtilde D a) j := by
  have h := lid_eltOf D a
    (fun v => ((gspinHopfRationalPointsMulEquiv D a).symm γ).ofConv (genPD D a v)) false
  rw [← coe_pointsMulEquiv_rat] at h
  refine Eq.trans ?_ h
  conv_lhs => rw [← MulEquiv.apply_symm_apply (gspinHopfRationalPointsMulEquiv D a) γ]
  rfl

theorem coe_inv_eq_sum (γ : G D a) :
    (((γ : (CliffordAlgebra (formMtilde D a))ˣ)⁻¹ : (CliffordAlgebra (formMtilde D a))ˣ) :
        CliffordAlgebra (formMtilde D a)) =
      ∑ j, ((gspinHopfRationalPointsMulEquiv D a).symm γ).ofConv (genPD D a (true, j)) •
        GSpinScheme.basis (formMtilde D a) j := by
  have h := lid_eltOf D a
    (fun v => ((gspinHopfRationalPointsMulEquiv D a).symm γ).ofConv (genPD D a v)) true
  rw [← coe_pointsMulEquiv_rat_inv] at h
  refine Eq.trans ?_ h
  conv_lhs => rw [← MulEquiv.apply_symm_apply (gspinHopfRationalPointsMulEquiv D a) γ]
  rfl

/-- **Matrix coefficients are regular functions**: `γ ↦ Ψ(γ c γ⁻¹)` is a value of an element of
the Hopf algebra, for any linear `Ψ`. -/
theorem exists_hopf_conj (Ψ : CliffordAlgebra (formMtilde D a) →ₗ[ℚ] ℚ)
    (c : CliffordAlgebra (formMtilde D a)) :
    ∃ h : gspinHopf D a, ∀ γ : G D a, ((gspinHopfRationalPointsMulEquiv D a).symm γ).ofConv h =
      Ψ (((γ : (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) * c *
        (((γ : (CliffordAlgebra (formMtilde D a))ˣ)⁻¹ : (CliffordAlgebra (formMtilde D a))ˣ) :
          CliffordAlgebra (formMtilde D a))) := by
  refine ⟨∑ l, ∑ j, Ψ (GSpinScheme.basis (formMtilde D a) j * c *
      GSpinScheme.basis (formMtilde D a) l) • (genPD D a (false, j) * genPD D a (true, l)),
    fun γ => ?_⟩
  rw [coe_eq_sum, coe_inv_eq_sum]
  simp only [map_sum, map_smul, map_mul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem exists_hopf_left (Ψ : CliffordAlgebra (formMtilde D a) →ₗ[ℚ] ℚ) :
    ∃ h : gspinHopf D a, ∀ γ : G D a, ((gspinHopfRationalPointsMulEquiv D a).symm γ).ofConv h =
      Ψ ((γ : (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) := by
  refine ⟨∑ j, Ψ (GSpinScheme.basis (formMtilde D a) j) • genPD D a (false, j), fun γ => ?_⟩
  rw [coe_eq_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem exists_hopf_inv (Ψ : CliffordAlgebra (formMtilde D a) →ₗ[ℚ] ℚ) :
    ∃ h : gspinHopf D a, ∀ γ : G D a, ((gspinHopfRationalPointsMulEquiv D a).symm γ).ofConv h =
      Ψ (((γ : (CliffordAlgebra (formMtilde D a))ˣ)⁻¹ : (CliffordAlgebra (formMtilde D a))ˣ) :
        CliffordAlgebra (formMtilde D a)) := by
  refine ⟨∑ j, Ψ (GSpinScheme.basis (formMtilde D a) j) • genPD D a (true, j), fun γ => ?_⟩
  rw [coe_inv_eq_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Hopf

/-! ### Bounded denominators -/

section Denominators

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]

/-- **A compact set of finite adeles has a common denominator.** -/
theorem exists_den_of_isCompact {S : Set (FiniteAdeleRing R ℚ)} (hS : IsCompact S) :
    ∃ b ∈ nonZeroDivisors R, ∀ s ∈ S,
      s * algebraMap R (FiniteAdeleRing R ℚ) b ∈ FiniteAdeleRing.integralAdeles R ℚ := by
  classical
  let U : nonZeroDivisors R → Set (FiniteAdeleRing R ℚ) := fun b =>
    (fun s => s * algebraMap R (FiniteAdeleRing R ℚ) b) ⁻¹'
      (FiniteAdeleRing.integralAdeles R ℚ : Set (FiniteAdeleRing R ℚ))
  have hU : ∀ b, IsOpen (U b) := fun b =>
    (FiniteAdeleRing.isOpen_integralAdeles R ℚ).preimage (continuous_mul_const _)
  have hcov : S ⊆ ⋃ b, U b := fun s _ => by
    obtain ⟨b, hb, hsb⟩ := FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles s
    exact Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hsb⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hU hcov
  refine ⟨∏ i ∈ t, (i : R), prod_mem fun i _ => i.2, fun s hs => ?_⟩
  obtain ⟨i, hi, hsi⟩ := Set.mem_iUnion₂.mp (ht hs)
  rw [← Finset.mul_prod_erase t _ hi, map_mul, ← mul_assoc]
  exact mul_mem hsi ((FiniteAdeleRing.integralAdeles R ℚ).algebraMap_mem _)

variable (D : Datum) (a : ℚ) (R)

/-- **Bounded denominators on a compact set.** For `h` in the Hopf algebra and compact
`K' ⊆ G(𝔸_f)`, the values `y_γ(h)`, `γ ∈ G(ℚ) ∩ K'`, have a common denominator `d ∈ ℤ`. -/
theorem exists_den (hR : ∀ r : R, ∃ n : ℤ, algebraMap R ℚ r = n) {K' : Set (GAf D a R)}
    (hK' : IsCompact K') (h : gspinHopf D a) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ γ : G D a, diagQ D a R γ ∈ K' →
      ∃ n : ℤ, ((gspinHopfRationalPointsMulEquiv D a).symm γ).ofConv h * d = n := by
  obtain ⟨b, hb, hbS⟩ := exists_den_of_isCompact
    (hK'.image (TauCeti.PointTopology.continuous_eval_ofConv h))
  obtain ⟨d, hd⟩ := hR b
  refine ⟨d, ?_, fun γ hγ => ?_⟩
  · rintro rfl
    have : algebraMap R ℚ b = algebraMap R ℚ 0 := by simp [hd]
    exact nonZeroDivisors.ne_zero hb (IsFractionRing.injective R ℚ this)
  · have hmem := hbS _ ⟨_, hγ, rfl⟩
    rw [diagQ_apply] at hmem
    change finiteDiagonal R ℚ (gspinHopf D a) _ h * _ ∈ _ at hmem
    rw [finiteDiagonal_apply_apply, IsScalarTower.algebraMap_apply R ℚ (FiniteAdeleRing R ℚ),
      ← map_mul, FiniteAdeleRing.algebraMap_mem_integralAdeles_iff] at hmem
    obtain ⟨r, hr⟩ := hmem
    obtain ⟨n, hn⟩ := hR r
    exact ⟨n, by rw [← hd, ← hn, hr]⟩

end Denominators

/-! ### Finiteness of bounded rationals with bounded denominator -/

theorem finite_bdd_den (d : ℤ) (hd : d ≠ 0) (B : ℝ) :
    {q : ℚ | (∃ n : ℤ, q * d = n) ∧ |(q : ℝ)| ≤ B}.Finite := by
  set N : ℤ := ⌈B * |(d : ℝ)|⌉
  refine ((Finset.Icc (-N) N).finite_toSet.image fun n : ℤ => (n : ℚ) / d).subset ?_
  rintro q ⟨⟨n, hn⟩, hq⟩
  have hd' : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  refine ⟨n, ?_, by show (n : ℚ) / d = q; rw [← hn]; field_simp⟩
  have hnR : (n : ℝ) = (q : ℝ) * d := by exact_mod_cast hn.symm
  have habs : |(n : ℝ)| ≤ B * |(d : ℝ)| := by
    rw [hnR, abs_mul]
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have hN : (|n| : ℝ) ≤ N := by
    have := Int.le_ceil (B * |(d : ℝ)|)
    linarith
  have hN' : |n| ≤ N := by exact_mod_cast hN
  simp only [Finset.coe_Icc, Set.mem_Icc]
  exact abs_le.mp hN'

/-! ### The main theorem -/

section Main

variable (D : Datum) (a : ℚ) [Fact (0 < a)]
variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (K : Subgroup (GAf D a R))

/-- The `(k, i)` entry `ratCoord i (Ad(γ) b_k)` of `Ad(γ)` in the basis `b = finBasis` of `M̃`. -/
def adEntry (γ : G D a) (ki : Fin (Module.finrank ℚ (Mtilde D)) × ((Bool × Bool) ⊕ Fin D.rank)) :
    ℚ :=
  ratCoord D ki.2 (vectorAdjointLinear (formMtilde D a) γ (Module.finBasis ℚ (Mtilde D) ki.1))

/-- Elements with equal `Ad` differ by a central scalar. -/
theorem exists_scalar_of_adEntry_eq {γ γ₀ : G D a} (h : adEntry D a γ = adEntry D a γ₀) :
    ∃ r : ℚ, (((γ₀⁻¹ * γ : G D a) : (CliffordAlgebra (formMtilde D a))ˣ) :
      CliffordAlgebra (formMtilde D a)) = algebraMap ℚ (CliffordAlgebra (formMtilde D a)) r := by
  set Q := formMtilde D a
  have hb : vectorAdjointLinear Q γ = vectorAdjointLinear Q γ₀ := by
    refine (Module.finBasis ℚ (Mtilde D)).ext fun k => ratCoord_injective D fun i => ?_
    exact congrFun h (k, i)
  set δ := γ₀⁻¹ * γ
  have hcomm : ∀ v : Mtilde D, Commute (((δ : G D a) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
      (ι Q v) := by
    intro v
    have e1 := ι_vectorAdjointLinear Q γ v
    have e2 := ι_vectorAdjointLinear Q γ₀ v
    rw [hb, e2] at e1
    -- `γ₀ ι v γ₀⁻¹ = γ ι v γ⁻¹`
    simp only [cliffordAdjoint] at e1
    show Commute (((γ₀⁻¹ : G D a) : (CliffordAlgebra Q)ˣ) * (γ : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) (ι Q v)
    have u1 := (γ₀ : (CliffordAlgebra Q)ˣ).inv_mul
    have u2 := (γ : (CliffordAlgebra Q)ˣ).inv_mul
    simp only [Commute, SemiconjBy, Subgroup.coe_inv]
    calc (((γ₀ : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((γ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v
        = (((γ₀ : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          (((γ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v *
            (((γ : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) *
          ((γ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
          simp only [mul_assoc, u2, mul_one]
      _ = (((γ₀ : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          (((γ₀ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v *
            (((γ₀ : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) *
          ((γ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by rw [e1]
      _ = ι Q v * ((((γ₀ : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
          ((γ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by
          simp only [← mul_assoc, u1, one_mul]
  exact CliffordAlgebra.exists_eq_algebraMap_of_mem_even_of_commute Q
    (formMtilde_nondegenerate D (ha0 a).ne') _ (δ : G D a).2.1 hcomm

/-- **Proper discontinuity of the arithmetic groups**, for a compact level `K` and a Dedekind
domain `R` with `R ∩ ℚ = ℤ` (e.g. `R = ℤ`). -/
theorem properlyDiscontinuousLevel (hR : ∀ r : R, ∃ n : ℤ, algebraMap R ℚ r = n)
    (hK : IsCompact (K : Set (GAf D a R))) : ProperlyDiscontinuousLevel D a R K := by
  classical
  intro g C L hC hL
  set Q := formMtilde D a
  set Γ := levelGroup D a R K g
  set ratE := gspinHopfRationalPointsMulEquiv D a
  -- the compact set `g K g⁻¹`
  set K' : Set (GAf D a R) := (fun k => g * k * g⁻¹) '' (K : Set (GAf D a R))
  have hK' : IsCompact K' :=
    hK.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hΓK' : ∀ γ ∈ Γ, diagQ D a R γ ∈ K' := fun γ hγ =>
    ⟨_, (mem_levelGroup_iff D a R K g γ).mp hγ, by group⟩
  -- Hopf elements for the entries of `Ad`, and their denominators
  set b := Module.finBasis ℚ (Mtilde D)
  have hent : ∀ ki : Fin (Module.finrank ℚ (Mtilde D)) × ((Bool × Bool) ⊕ Fin D.rank),
      ∃ h : gspinHopf D a, ∀ γ : G D a, (ratE.symm γ).ofConv h = adEntry D a γ ki := by
    intro ki
    obtain ⟨h, hh⟩ := exists_hopf_conj D a ((ratCoord D ki.2).comp (ιInv Q)) (ι Q (b ki.1))
    exact ⟨h, fun γ => (hh γ).trans rfl⟩
  choose hE hhE using hent
  have hdenE : ∀ ki, ∃ d : ℤ, d ≠ 0 ∧ ∀ γ : G D a, diagQ D a R γ ∈ K' →
      ∃ n : ℤ, adEntry D a γ ki * d = n := by
    intro ki
    obtain ⟨d, hd, hdd⟩ := exists_den R D a hR hK' (hE ki)
    exact ⟨d, hd, fun γ hγ => by rw [← hhE ki γ]; exact hdd γ hγ⟩
  choose dE hdE0 hdE using hdenE
  -- the geometric bound
  obtain ⟨B, hB⟩ := exists_bound D a C L hC hL
  set T := {γ : G D a | γ ∈ Γ ∧ ((γ • ·) '' C ∩ L).Nonempty}
  have hTbound : ∀ γ ∈ T, ∀ ki, |(adEntry D a γ ki : ℝ)| ≤
      B * ‖MtildeToReal D (b ki.1)‖ ^ 2 + 1 := by
    rintro γ ⟨-, _, ⟨x, hx, rfl⟩, hxL⟩ ki
    have h1 := hB (ratIso D a (ha0 a).ne' γ) x hx hxL (MtildeToReal D (b ki.1))
    rw [ratIso_apply_MtildeToReal] at h1
    have h2 := abs_ratCoord_le D ki.2 (vectorAdjointLinear Q γ (b ki.1))
    have h3 : (adEntry D a γ ki : ℝ) ^ 2 ≤
        ‖MtildeToReal D (vectorAdjointLinear Q γ (b ki.1))‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : |(adEntry D a γ ki : ℝ)| ≤ (adEntry D a γ ki : ℝ) ^ 2 + 1 := by
      nlinarith [abs_nonneg (adEntry D a γ ki : ℝ), sq_abs (adEntry D a γ ki : ℝ)]
    linarith
  -- finitely many values of `Ad`
  have hΦ : (adEntry D a '' T).Finite := by
    refine (Set.Finite.pi (t := fun ki => {q : ℚ | (∃ n : ℤ, q * dE ki = n) ∧
      |(q : ℝ)| ≤ B * ‖MtildeToReal D (b ki.1)‖ ^ 2 + 1}) fun ki =>
        finite_bdd_den (dE ki) (hdE0 ki) _).subset ?_
    rintro _ ⟨γ, hγ, rfl⟩ ki -
    exact ⟨hdE ki γ (hΓK' γ hγ.1), hTbound γ hγ ki⟩
  -- the central scalars in `Γ`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CliffordAlgebra Q →ₗ[ℚ] ℚ, ψ 1 = 1 := by
    have h1 : (1 : CliffordAlgebra Q) ≠ 0 := by
      intro h
      have := congrArg (ιInv Q) (congrArg (· * ι Q (e D)) h)
      simp only [one_mul, zero_mul, ιInv_ι, map_zero] at this
      exact absurd (congrArg Prod.snd this) (by simp [e])
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (CliffordAlgebra Q), φ 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h1 ((Module.forall_dual_apply_eq_zero_iff ℚ 1).mp hc)
    exact ⟨(φ 1)⁻¹ • φ, by simp [hφ]⟩
  obtain ⟨h₀, hh₀⟩ := exists_hopf_left D a ψ
  obtain ⟨h₁, hh₁⟩ := exists_hopf_inv D a ψ
  obtain ⟨d₀, hd₀, hdd₀⟩ := exists_den R D a hR hK' h₀
  obtain ⟨d₁, hd₁, hdd₁⟩ := exists_den R D a hR hK' h₁
  set Z := {r : ℚ | (∃ n : ℤ, r * d₀ = n) ∧ |(r : ℝ)| ≤ |(d₁ : ℝ)|}
  have hZ : Z.Finite := finite_bdd_den d₀ hd₀ _
  set Zs := {δ : G D a | δ ∈ Γ ∧ ∃ r ∈ Z, ((δ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
    algebraMap ℚ (CliffordAlgebra Q) r}
  have hZs : Zs.Finite := by
    refine Set.Finite.of_finite_image (f := fun δ : G D a =>
      ((δ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ((hZ.image
        (algebraMap ℚ (CliffordAlgebra Q))).subset ?_) ?_
    · rintro _ ⟨δ, ⟨-, r, hr, hδ⟩, rfl⟩
      exact ⟨r, hr, hδ.symm⟩
    · intro δ _ δ' _ h
      exact Subtype.ext (Units.ext h)
  -- the fibres of `Ad` on `T` are finite
  have hfib : ∀ φ ∈ adEntry D a '' T, {γ | γ ∈ T ∧ adEntry D a γ = φ}.Finite := by
    rintro _ ⟨γ₀, hγ₀, rfl⟩
    refine ((hZs.preimage (f := fun γ => γ₀⁻¹ * γ)
      (mul_right_injective γ₀⁻¹).injOn)).subset ?_
    rintro γ ⟨hγ, hγe⟩
    obtain ⟨r, hr⟩ := exists_scalar_of_adEntry_eq D a hγe
    set δ := γ₀⁻¹ * γ
    have hδΓ : δ ∈ Γ := Γ.mul_mem (Γ.inv_mem hγ₀.1) hγ.1
    refine ⟨hδΓ, r, ⟨?_, ?_⟩, hr⟩
    · obtain ⟨n, hn⟩ := hdd₀ δ (hΓK' δ hδΓ)
      refine ⟨n, ?_⟩
      rw [hh₀, hr, Algebra.algebraMap_eq_smul_one, map_smul, hψ, smul_eq_mul, mul_one] at hn
      exact hn
    · -- `r⁻¹ d₁ ∈ ℤ` with `r ≠ 0` forces `|r| ≤ |d₁|`
      obtain ⟨n, hn⟩ := hdd₁ δ (hΓK' δ hδΓ)
      have hr0 : r ≠ 0 := by
        rintro rfl
        have := ((δ : (CliffordAlgebra Q)ˣ)).ne_zero
        rw [hr, map_zero] at this
        exact this rfl
      have hinv : ((((δ : (CliffordAlgebra Q)ˣ))⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
          algebraMap ℚ (CliffordAlgebra Q) r⁻¹ := by
        rw [Units.inv_eq_of_mul_eq_one_right]
        rw [hr, ← map_mul, mul_inv_cancel₀ hr0, map_one]
      rw [hh₁, hinv, Algebra.algebraMap_eq_smul_one, map_smul, hψ, smul_eq_mul, mul_one] at hn
      have hn0 : n ≠ 0 := by
        rintro rfl
        simp [hr0, hd₁] at hn
      have hnR : (r : ℝ)⁻¹ * d₁ = n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
      have hrpos : 0 < |(r : ℝ)| := abs_pos.mpr (by exact_mod_cast hr0)
      have : |(n : ℝ)| = |(d₁ : ℝ)| / |(r : ℝ)| := by
        rw [← hnR, abs_mul, abs_inv]; field_simp
      rw [this, le_div_iff₀ hrpos, one_mul] at hn1
      exact hn1
  refine (hΦ.biUnion hfib).subset ?_
  intro γ hγ
  exact Set.mem_biUnion ⟨γ, hγ, rfl⟩ ⟨hγ, rfl⟩

/-- **Proper discontinuity over `R = ℤ`** for every compact level `K`. -/
theorem properlyDiscontinuousLevel_int (K : Subgroup (GAf D a ℤ))
    (hK : IsCompact (K : Set (GAf D a ℤ))) : ProperlyDiscontinuousLevel D a ℤ K :=
  properlyDiscontinuousLevel D a ℤ K (fun r => ⟨r, by simp⟩) hK

open NumberField in
/-- **Proper discontinuity over `R = 𝓞 ℚ`** for every compact level `K`. -/
theorem properlyDiscontinuousLevel_ringOfIntegers (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hK : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) : ProperlyDiscontinuousLevel D a (𝓞 ℚ) K :=
  properlyDiscontinuousLevel D a (𝓞 ℚ) K ringOfIntegers_hR hK

end Main

end RealLocus.ProperDiscontinuity

end

#print axioms RealLocus.ProperDiscontinuity.properlyDiscontinuousLevel
#print axioms RealLocus.ProperDiscontinuity.properlyDiscontinuousLevel_int
#print axioms RealLocus.ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers
