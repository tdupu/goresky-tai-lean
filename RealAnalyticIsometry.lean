import MainTheorem
import ProperDiscontinuity
import HyperboloidTopology

/-!
# `Γ_{j,γ} \ 𝒟_j^{(γ)}` is a quotient of `ℋ_M` by a torsion-free discrete group of isometries

`latex/real-locus/gt-short.tex`, Theorem 1.1(4) (`thm:main`, `item:m-hyperbolic`): for
`K ⊆ K_{𝒪'}(N)`, `N ≥ 3`, every piece `Γ_{j,γ} \ 𝒟_j^{(γ)}` "is the quotient of a copy of
`ℍ^{n+1}` by a torsion-free discrete group of isometries", and Lemma 3.3 (`lem:neat`).

MainTheorem.lean proves `𝒟_j^{(γ)} = {x ∈ 𝒟⁺ : e' ∈ x}` for a rational `e'` with `Q̃(e') > 0`
(`twistedFixed_eq_containsVector`) and that it is homeomorphic to `ℋ_M`, but says nothing on how
`Γ_{j,γ}` acts on the copy of `ℋ_M`. This file supplies that.

## Construction

Pick an isometry `ρ₁` of `M̃_ℝ` with `ρ₁ e' = c e`, `c ≠ 0`, preserving `𝒟⁺`
(`exists_isometry_plus`: Main's `exists_isometry_smul_eq`, composed with `r_e` if it exchanges
`𝒟^±`). Then `x ↦ ρ₁ x` maps `𝒟_j^{(γ)}` onto `ℋ_e = {x ∈ 𝒟⁺ : e ∈ x}`, and each
`δ ∈ Γ_{j,γ}` becomes the isometry `d_δ = ρ₁ Ad(δ) ρ₁⁻¹` mapping `ℋ_e` into itself.

* `mem_eStab_of_mapsTo`: an isometry `d` mapping `ℋ_e` into itself has `d e = ±e`: `d⁻¹ e` lies in
  the planes `x_{w₁}`, `x_{w₂}` (`w₁ = (1, 1, 0)`, `w₂ = (2, 1/2, 0)`), which meet in `ℝe`.
* `signedRestr`, `eStabHom`: for `d e = ε e` (`ε = ±1`), `m ↦ ε · (d m)` is an isometry of
  `(M_ℝ, Q)` (`d` preserves `e^⊥ = M_ℝ`), multiplicative in `d`.
* `smul_planeOfHyperboloid`: if moreover `d` maps `ℋ_e` into itself, `ε d` maps the sheet into
  itself and `d x_w = x_{ε d w}`.

## Main declarations

* `twistedCentralizer_torsionFree_free_properlyDiscontinuous'` (a reproof of FinalTheorem's
  lemma) and `twistedCentralizer_torsionFree_free_properlyDiscontinuous_of_isCompact`
  (compact `K` over `𝓞 ℚ`, no `hP`): `Γ_{g,γ}` torsion free, free and properly discontinuous on
  `𝒟_g^{(γ)}`.
* `exists_equivariant_sheet`: under the hypotheses of part (4), a homeomorphism
  `H : 𝒟_g^{(γ)} ≃ₜ ℋ_M` and a group homomorphism `ρ : Γ_{g,γ} →* O(M_ℝ, Q)⁺`
  (`sheetOrthogonalGroup`: linear isometries of `Q` preserving the sheet) with
  `H(δ x) = ρ(δ) H(x)`.
* `twistedPiece_hyperbolic_quotient`: moreover (`K` neat, `hP`) `ρ` is injective, its image acts
  on `ℋ_M` freely and properly discontinuously by isometries of `Q`, `Γ_{g,γ}` is torsion free,
  the image is a discrete subgroup of `O(M_ℝ, Q)⁺` (for the operator-norm topology), and
  `Γ_{g,γ} \ 𝒟_g^{(γ)} ≃ₜ ρ(Γ_{g,γ}) \ ℋ_M`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open TauCeti.AdelicPoints IsDedekindDomain NumberField

set_option linter.unusedSectionVars false

noncomputable section

namespace RealLocus.RealAnalyticIsometry

open RealLocus.ShimuraComplex RealLocus.Concrete RealLocus.GSpinScheme RealLocus.Rohlfs
open RealLocus.MainTheorem RealLocus.LevelN OrientedPositivePlanes

/-! ### Lemma 3.3 for `Γ_{g,γ}` (reproved here; FinalTheorem.lean has the same statement) -/

section LemmaNeat

variable {D : Datum} {a : ℚ} [Fact (0 < a)] {R : Type} [CommRing R] [IsDedekindDomain R]
  [Algebra R ℚ] [IsFractionRing R ℚ] {K : Subgroup (GAf D a R)}

/-- **Lemma 3.3 for `Γ_{g,γ}`.** For a neat level whose arithmetic groups act properly
discontinuously, `Γ_{g,γ}` is torsion free and acts freely and properly discontinuously on
`𝒟_g^{(γ)}`. -/
theorem twistedCentralizer_torsionFree_free_properlyDiscontinuous'
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K)
    (hneat : IsNeatLevel ℂ K) (hP : ProperlyDiscontinuousLevel D a R K)
    {g : GAf D a R} (T : TwistDatum D a R K g) (γ : gammaG D a R K g) :
    (∀ δ : (T.rohlfs hKe).twistedCentralizer γ, IsOfFinOrder δ → δ = 1) ∧
    (∀ (δ : (T.rohlfs hKe).twistedCentralizer γ) (x : (T.rohlfs hKe).twistedFixed γ),
      δ • x = x → δ = 1) ∧
    ProperlyDiscontinuousSMul ((T.rohlfs hKe).twistedCentralizer γ)
      ((T.rohlfs hKe).twistedFixed γ) := by
  refine ⟨fun δ hδ => ?_, fun δ x h => ?_, ⟨fun {C L} hC hL => ?_⟩⟩
  · have h1 : ((δ : gammaG D a R K g) : G D a) = 1 :=
      levelGroup_eq_one_of_isOfFinOrder D a R K hneat g
        ((mem_gammaG_iff D a R K g _).mp (δ : gammaG D a R K g).2).2
        ((gammaG D a R K g).subtype.isOfFinOrder
          (((T.rohlfs hKe).twistedCentralizer γ).subtype.isOfFinOrder hδ))
    exact Subtype.ext (Subtype.ext h1)
  · exact Subtype.ext (gammaG_free D a R K hneat hP g _ x.1 (congrArg Subtype.val h))
  · have := properlyDiscontinuousSMul_gammaG D a R K hP g
    have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := gammaG D a R K g) (hC.image continuous_subtypeVal)
      (hL.image continuous_subtypeVal)
    refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
    rintro δ ⟨_, ⟨x, hx, rfl⟩, hxL⟩
    exact ⟨_, ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩, ⟨_, hxL, rfl⟩⟩

/-- **Lemma 3.3 for `Γ_{g,γ}`, compact levels** (`R = 𝓞 ℚ`): proper discontinuity is
ProperDiscontinuity.lean's theorem, so only neatness is assumed. -/
theorem twistedCentralizer_torsionFree_free_properlyDiscontinuous_of_isCompact
    {K : Subgroup (GAf D a (𝓞 ℚ))} (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K) (hneat : IsNeatLevel ℂ K)
    {g : GAf D a (𝓞 ℚ)} (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g) :
    (∀ δ : (T.rohlfs hKe).twistedCentralizer γ, IsOfFinOrder δ → δ = 1) ∧
    (∀ (δ : (T.rohlfs hKe).twistedCentralizer γ) (x : (T.rohlfs hKe).twistedFixed γ),
      δ • x = x → δ = 1) ∧
    ProperlyDiscontinuousSMul ((T.rohlfs hKe).twistedCentralizer γ)
      ((T.rohlfs hKe).twistedFixed γ) :=
  twistedCentralizer_torsionFree_free_properlyDiscontinuous' hKe hneat
    (ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers D a K hKc) T γ

end LemmaNeat

/-! ### Isometries fixing `e` up to sign, restricted to `M_ℝ = e^⊥` -/

section Signed

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

/-- `Q̃`-polarity against `e`: `B(v, e) = 2 a v_e`. -/
theorem polar_realE (v : RealMtilde D) :
    QuadraticMap.polar (realFormMtilde D a) v (realE D) = 2 * (a : ℝ) * v.2 := by
  simp only [QuadraticMap.polar, realFormMtilde_apply, realE, Prod.fst_add, Prod.snd_add,
    add_zero, map_zero]
  ring

/-- Isometries `d` of `M̃_ℝ` with `d e = ± e`. -/
def eStab : Subgroup (RealMtilde D ≃ₗ[ℝ] RealMtilde D) where
  carrier := {d | d ∈ isometryGroup (realFormMtilde D a) ∧
    (d (realE D) = realE D ∨ d (realE D) = -realE D)}
  one_mem' := ⟨(isometryGroup _).one_mem, Or.inl rfl⟩
  mul_mem' {d d'} hd hd' := ⟨(isometryGroup _).mul_mem hd.1 hd'.1, by
    show d (d' (realE D)) = _ ∨ d (d' (realE D)) = _
    rcases hd'.2 with h' | h' <;> rcases hd.2 with h | h <;> simp [h, h', map_neg]⟩
  inv_mem' {d} hd := ⟨(isometryGroup _).inv_mem hd.1, by
    show d.symm (realE D) = _ ∨ d.symm (realE D) = _
    rcases hd.2 with h | h
    · left; rw [LinearEquiv.symm_apply_eq, h]
    · right; rw [LinearEquiv.symm_apply_eq, map_neg, h, neg_neg]⟩

variable {D a}

/-- The sign `ε` with `d e = ε e`. -/
def eSign (d : RealMtilde D ≃ₗ[ℝ] RealMtilde D) : ℝ := (d (realE D)).2

theorem apply_realE {d : RealMtilde D ≃ₗ[ℝ] RealMtilde D} (hd : d ∈ eStab D a) :
    d (realE D) = eSign d • realE D := by
  rcases hd.2 with h | h <;> rw [eSign, h] <;> simp [realE]

theorem eSign_mul_self {d : RealMtilde D ≃ₗ[ℝ] RealMtilde D} (hd : d ∈ eStab D a) :
    eSign d * eSign d = 1 := by
  rcases hd.2 with h | h <;> rw [eSign, h] <;> simp [realE]

theorem snd_apply_inl {d : RealMtilde D ≃ₗ[ℝ] RealMtilde D} (hd : d ∈ eStab D a)
    (m : RealM D) : (d (m, 0)).2 = 0 := by
  have h1 := polar_isometry D a (g := ⟨d, hd.1⟩) (m, 0) (realE D)
  change QuadraticMap.polar (realFormMtilde D a) (d (m, 0)) (d (realE D)) = _ at h1
  rw [apply_realE hd, QuadraticMap.polar_smul_right, polar_realE, polar_realE] at h1
  have h0 : ((m, (0 : ℝ)) : RealMtilde D).2 = 0 := rfl
  rw [h0, mul_zero, smul_eq_mul] at h1
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast (ha0 a).ne'
  have hs : eSign d ≠ 0 := left_ne_zero_of_mul_eq_one (eSign_mul_self hd)
  have h2 : (eSign d * (2 * (a : ℝ))) * (d (m, 0)).2 = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · exfalso
    exact mul_ne_zero hs (mul_ne_zero two_ne_zero ha) h
  · exact h

/-- `m ↦ ε · (d m)` on `M_ℝ`, `ε = eSign d`. -/
def signedRestr (d : RealMtilde D ≃ₗ[ℝ] RealMtilde D) : RealM D →ₗ[ℝ] RealM D :=
  eSign d • ((LinearMap.fst ℝ (RealM D) ℝ).comp
    ((d : RealMtilde D →ₗ[ℝ] RealMtilde D).comp (LinearMap.inl ℝ (RealM D) ℝ)))

theorem signedRestr_apply (d : RealMtilde D ≃ₗ[ℝ] RealMtilde D) (m : RealM D) :
    signedRestr d m = eSign d • (d (m, 0)).1 := rfl

theorem apply_inl {d : RealMtilde D ≃ₗ[ℝ] RealMtilde D} (hd : d ∈ eStab D a) (m : RealM D) :
    d (m, 0) = (eSign d • signedRestr d m, 0) := by
  rw [signedRestr_apply, smul_smul, eSign_mul_self hd, one_smul]
  exact Prod.ext rfl (snd_apply_inl hd m)

theorem signedRestr_mul {d d' : RealMtilde D ≃ₗ[ℝ] RealMtilde D} (hd : d ∈ eStab D a)
    (hd' : d' ∈ eStab D a) (m : RealM D) :
    signedRestr (d * d') m = signedRestr d (signedRestr d' m) := by
  have he : eSign (d * d') = eSign d' * eSign d := by
    show (d (d' (realE D))).2 = _
    rw [apply_realE hd', map_smul, apply_realE hd]
    show eSign d' * (eSign d * (realE D).2) = _
    simp [realE]
  rw [signedRestr_apply, he]
  show (eSign d' * eSign d) • (d (d' (m, 0))).1 = signedRestr d (signedRestr d' m)
  rw [apply_inl hd' m]
  have hsm : ((eSign d' • signedRestr d' m, (0 : ℝ)) : RealMtilde D) =
      eSign d' • ((signedRestr d' m, (0 : ℝ)) : RealMtilde D) := by
    ext <;> simp
  rw [hsm, map_smul, Prod.smul_fst, smul_smul, signedRestr_apply d (signedRestr d' m)]
  rw [show eSign d' * eSign d * eSign d' = eSign d by
    linear_combination (eSign d) * eSign_mul_self hd']

theorem signedRestr_one (m : RealM D) :
    signedRestr (1 : RealMtilde D ≃ₗ[ℝ] RealMtilde D) m = m := by
  show (realE D).2 • ((m, (0 : ℝ)) : RealMtilde D).1 = m
  simp [realE]

theorem realFormM_signedRestr {d : RealMtilde D ≃ₗ[ℝ] RealMtilde D} (hd : d ∈ eStab D a)
    (m : RealM D) : realFormM D (signedRestr d m) = realFormM D m := by
  have h := (mem_isometryGroup _).mp hd.1 (m, 0)
  rw [apply_inl hd m, realFormMtilde_apply, realFormMtilde_apply] at h
  simp only [QuadraticMap.map_smul, smul_eq_mul] at h
  linear_combination h - realFormM D (signedRestr d m) * eSign_mul_self hd

variable (D a) in
/-- `d ↦ ε d|_{M_ℝ}` as a group homomorphism `eStab → GL(M_ℝ)`. -/
def eStabHom : eStab D a →* (RealM D ≃ₗ[ℝ] RealM D) where
  toFun d := LinearEquiv.ofLinear (signedRestr (d : RealMtilde D ≃ₗ[ℝ] RealMtilde D))
    (signedRestr ((d⁻¹ : eStab D a) : RealMtilde D ≃ₗ[ℝ] RealMtilde D))
    (LinearMap.ext fun m => by
      show signedRestr (d : RealMtilde D ≃ₗ[ℝ] RealMtilde D)
        (signedRestr ((d⁻¹ : eStab D a) : RealMtilde D ≃ₗ[ℝ] RealMtilde D) m) = m
      rw [← signedRestr_mul d.2 (d⁻¹).2, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one,
        signedRestr_one])
    (LinearMap.ext fun m => by
      show signedRestr ((d⁻¹ : eStab D a) : RealMtilde D ≃ₗ[ℝ] RealMtilde D)
        (signedRestr (d : RealMtilde D ≃ₗ[ℝ] RealMtilde D) m) = m
      rw [← signedRestr_mul (d⁻¹).2 d.2, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one,
        signedRestr_one])
  map_one' := LinearEquiv.ext fun m => signedRestr_one m
  map_mul' d d' := LinearEquiv.ext fun m => signedRestr_mul d.2 d'.2 m

theorem eStabHom_apply (d : eStab D a) (m : RealM D) :
    eStabHom D a d m = signedRestr (d : RealMtilde D ≃ₗ[ℝ] RealMtilde D) m := rfl

end Signed

/-! ### Isometries preserving `ℋ_e` -/

section HypE

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

/-- `ℋ_e = {x ∈ 𝒟⁺ : e ∈ x}`. -/
def hypE : Set (RealDomain D a) :=
  {x | x ∈ domainPlus D a ∧ ContainsVector _ x (realE D)}

variable {D a}

theorem planeOfHyperboloid_mem_hypE (w : UpperHyperboloid D) :
    planeOfHyperboloid D a (ha0 a) w ∈ hypE D a :=
  ⟨planeOfHyperboloid_mem_domainPlus D a (ha0 a) w, ⟨1, 0, by simp [hyperboloidFrame]⟩⟩

/-- The sheet point `(y, z, x) = (2, 1/2, 0)`. -/
def sheetPointTwo (D : Datum) : UpperHyperboloid D :=
  ⟨((2, 1 / 2), 0), by norm_num [realFormM_apply, realVectorNorm_apply], by norm_num⟩

/-- **An isometry mapping `ℋ_e` into itself fixes `e` up to sign.** -/
theorem mem_eStab_of_mapsTo (g : isometryGroup (realFormMtilde D a))
    (hg : ∀ x ∈ hypE D a, g • x ∈ hypE D a) :
    (g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) ∈ eStab D a := by
  refine ⟨g.2, ?_⟩
  set v := (g : RealMtilde D ≃ₗ[ℝ] RealMtilde D).symm (realE D) with hvdef
  have he : realE D = (g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) v := by
    rw [hvdef, LinearEquiv.apply_symm_apply]
  have hc : ∀ w : UpperHyperboloid D,
      ContainsVector _ (planeOfHyperboloid D a (ha0 a) w) v := fun w => by
    have h := (hg _ (planeOfHyperboloid_mem_hypE w)).2
    rw [he, containsVector_smul_iff] at h
    exact h
  obtain ⟨s₁, t₁, hv1⟩ := hc (hyperboloidBasepoint D)
  obtain ⟨s₂, t₂, hv2⟩ := hc (sheetPointTwo D)
  have hy1 := congrArg (fun u : RealMtilde D => u.1.1.1) hv1
  have hy2 := congrArg (fun u : RealMtilde D => u.1.1.1) hv2
  have hz1 := congrArg (fun u : RealMtilde D => u.1.1.2) hv1
  have hz2 := congrArg (fun u : RealMtilde D => u.1.1.2) hv2
  simp [realE, hyperboloidVector, hyperboloidFrame, hyperboloidBasepoint, sheetPointTwo]
    at hy1 hy2 hz1 hz2
  have ht1 : t₁ = 0 := by linarith
  have hvs : v = s₁ • realE D := by
    rw [hv1]
    simp [hyperboloidFrame, ht1]
  have hQv : realFormMtilde D a v = realFormMtilde D a (realE D) :=
    (mem_isometryGroup _).mp ((isometryGroup _).inv_mem g.2) (realE D)
  rw [hvs, QuadraticMap.map_smul, smul_eq_mul, realFormMtilde_e] at hQv
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast (ha0 a).ne'
  have hs : s₁ * s₁ = 1 := mul_right_cancel₀ ha (by rw [one_mul]; exact hQv)
  have hgv : (g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) (s₁ • realE D) = realE D := by
    rw [← hvs, ← he]
  rcases mul_self_eq_one_iff.mp hs with h | h
  · left
    rw [h, one_smul] at hgv
    exact hgv
  · right
    rw [h, neg_one_smul, map_neg] at hgv
    exact neg_eq_iff_eq_neg.mp hgv

/-- Two frames `(d e, d w)` and `(e, ε d w)` give the same oriented plane. -/
theorem frameRel_signed {d : RealMtilde D ≃ₗ[ℝ] RealMtilde D} (hd : d ∈ eStab D a)
    (m : RealM D) :
    FrameRel (d (realE D), d (hyperboloidVector D m))
      (realE D, hyperboloidVector D (signedRestr d m)) := by
  have hεε := eSign_mul_self hd
  refine ⟨eSign d, 0, 0, eSign d, by rw [hεε]; norm_num, ?_, ?_⟩
  · show realE D = eSign d • d (realE D) + (0 : ℝ) • d (hyperboloidVector D m)
    rw [apply_realE hd, smul_smul, hεε, one_smul, zero_smul, add_zero]
  · show hyperboloidVector D (signedRestr d m) =
      (0 : ℝ) • d (realE D) + eSign d • d (hyperboloidVector D m)
    simp only [hyperboloidVector]
    rw [apply_inl hd m, zero_smul, zero_add, Prod.smul_mk, smul_smul, hεε, one_smul, smul_zero]

/-- **`d x_w = x_{ε d w}`**, and `ε d` maps the sheet into itself, for an isometry `d` mapping
`ℋ_e` into itself. -/
theorem smul_planeOfHyperboloid (g : isometryGroup (realFormMtilde D a))
    (hg : ∀ x ∈ hypE D a, g • x ∈ hypE D a) (w : UpperHyperboloid D) :
    ∃ ht : 0 < (signedRestr (g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) w.1).1.1 +
        (signedRestr (g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) w.1).1.2,
      g • planeOfHyperboloid D a (ha0 a) w = planeOfHyperboloid D a (ha0 a)
        ⟨signedRestr (g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) w.1,
          by rw [realFormM_signedRestr (mem_eStab_of_mapsTo g hg), w.2.1], ht⟩ := by
  have hd := mem_eStab_of_mapsTo g hg
  set u := signedRestr (g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) w.1 with hudef
  have hu : realFormM D u = 1 := by rw [hudef, realFormM_signedRestr hd, w.2.1]
  have hfr := frameRel_signed hd w.1
  rw [← hudef] at hfr
  have hplus := (hg _ (planeOfHyperboloid_mem_hypE (a := a) w)).1
  rcases lt_or_gt_of_ne (timeCoord_ne_zero_of_form_eq_one D u hu) with hneg | hpos
  · exfalso
    have hu' : realFormM D (-u) = 1 := by rw [QuadraticMap.map_neg, hu]
    have ht' : 0 < (-u).1.1 + (-u).1.2 := by
      simp only [Prod.fst_neg, Prod.snd_neg]; linarith
    set u' : UpperHyperboloid D := ⟨-u, hu', ht'⟩
    have hconj : g • planeOfHyperboloid D a (ha0 a) w =
        conj _ (planeOfHyperboloid D a (ha0 a) u') := by
      show Quotient.mk'' (mapFrame _ g (hyperboloidFrame D a (ha0 a) w)) =
        Quotient.mk'' (conjFrame _ (hyperboloidFrame D a (ha0 a) u'))
      apply Quotient.sound'
      show FrameRel ((g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) (realE D),
        (g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) (hyperboloidVector D w.1))
        (realE D, -hyperboloidVector D (-u))
      have : -hyperboloidVector D (-u) = hyperboloidVector D u := by
        simp [hyperboloidVector]
      rw [this]
      exact hfr
    rw [hconj, conj_mem_domainPlus_iff] at hplus
    exact Set.disjoint_left.mp (disjoint_domainPlus_domainMinus D a)
      (planeOfHyperboloid_mem_domainPlus D a (ha0 a) u') hplus
  · refine ⟨hpos, ?_⟩
    show Quotient.mk'' (mapFrame _ g (hyperboloidFrame D a (ha0 a) w)) =
      Quotient.mk'' (hyperboloidFrame D a (ha0 a) ⟨u, hu, hpos⟩)
    exact Quotient.sound' hfr

/-- An isometry mapping `𝒟⁺` into itself maps exactly `𝒟⁺` to `𝒟⁺`. -/
theorem smul_mem_domainPlus_iff_of_mapsTo (g : isometryGroup (realFormMtilde D a))
    (h : ∀ x ∈ domainPlus D a, g • x ∈ domainPlus D a) (x : RealDomain D a) :
    g • x ∈ domainPlus D a ↔ x ∈ domainPlus D a := by
  refine ⟨fun hx => ?_, h x⟩
  by_contra hn
  have hm : x ∈ domainMinus D a := by
    have : x ∈ (domainPlus D a)ᶜ := hn
    rwa [compl_domainPlus] at this
  have h1 := h _ ((conj_mem_domainPlus_iff D a x).mpr hm)
  rw [← conj_smul, conj_mem_domainPlus_iff] at h1
  exact Set.disjoint_left.mp (disjoint_domainPlus_domainMinus D a) hx h1

/-- An isometry carrying `E` to a multiple of `e` and preserving `𝒟⁺`. -/
theorem exists_isometry_plus (E : RealMtilde D) (hE : 0 < realFormMtilde D a E) :
    ∃ ρ : isometryGroup (realFormMtilde D a), ∃ c : ℝ, c ≠ 0 ∧
      (ρ : RealMtilde D ≃ₗ[ℝ] RealMtilde D) E = c • realE D ∧
      ∀ x, ρ • x ∈ domainPlus D a ↔ x ∈ domainPlus D a := by
  have he : 0 < realFormMtilde D a (realE D) := by
    rw [realFormMtilde_e]; exact_mod_cast ha0 a
  obtain ⟨ρ₀, c, hc, hρ⟩ := exists_isometry_smul_eq hE he
  rcases mapsTo_domainPlus_or_domainMinus D a (ha0 a) ρ₀ with hp | hm
  · exact ⟨ρ₀, c, hc, hρ, smul_mem_domainPlus_iff_of_mapsTo ρ₀ hp⟩
  · refine ⟨reflectionE D a * ρ₀, -c, neg_ne_zero.mpr hc, ?_,
      smul_mem_domainPlus_iff_of_mapsTo _ fun x hx => ?_⟩
    · show realReflectE D ((ρ₀ : RealMtilde D ≃ₗ[ℝ] RealMtilde D) E) = _
      rw [hρ, map_smul, realReflectE_realE, smul_neg, neg_smul]
    · rw [mul_smul, reflectionE_smul_mem_domainPlus_iff]
      exact hm x hx

end HypE

/-! ### `Γ_{g,γ}` acting on `ℋ_M` through isometries of `Q` -/

section Twisted

variable {D : Datum} {a : ℚ} [Fact (0 < a)] {R : Type} [CommRing R] [IsDedekindDomain R]
  [Algebra R ℚ] [IsFractionRing R ℚ] {K : Subgroup (GAf D a R)}

theorem coe_smul_twistedFixed (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K)
    {g : GAf D a R} (T : TwistDatum D a R K g) {γ : gammaG D a R K g}
    (δ : (T.rohlfs hKe).twistedCentralizer γ) (x : (T.rohlfs hKe).twistedFixed γ) :
    (((δ • x : (T.rohlfs hKe).twistedFixed γ) : DPlus D a) : RealDomain D a) =
      ratIso D a (ha0 a).ne' ((δ : gammaG D a R K g) : G D a) • ((x : DPlus D a) : RealDomain D a) :=
  rfl

/-- **Theorem 1.1(4), the group acts by isometries.** Under the hypotheses of part (4), there are
a homeomorphism `H : 𝒟_g^{(γ)} ≃ₜ ℋ_M` and a group homomorphism `ρ : Γ_{g,γ} → O(M_ℝ, Q)⁺`
(linear isometries of `(M_ℝ, Q)` preserving the sheet) with `H(δ x) = ρ(δ) H(x)`. -/
theorem exists_equivariant_sheet [IsIntegralClosure R ℤ ℚ]
    {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB] [DecidableEq ιB]
    (hb : OrderBasis D a O ιB) {N : ℕ} (hN : 3 ≤ N) (hKN : K ≤ KN D a R O N)
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K) {g : GAf D a R}
    (T : TwistDatum D a R K g) (γ : gammaG D a R K g) (hγ : (T.rohlfs hKe).IsCocycle γ)
    (hne : ((T.rohlfs hKe).twistedFixed γ).Nonempty) :
    ∃ (H : (T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D)
      (ρ : (T.rohlfs hKe).twistedCentralizer γ →* sheetOrthogonalGroup D),
      ∀ δ x, H (δ • x) = ρ δ • H x := by
  obtain ⟨e', hpos, hiff⟩ := twistedFixed_eq_containsVector hb hN hKN hKe T γ hγ hne
  set E := MtildeToReal D e'
  have hE : 0 < realFormMtilde D a E := by
    rw [realFormMtilde_rat]; exact_mod_cast hpos
  obtain ⟨ρ₁, c, hc, hρE, hρplus⟩ := exists_isometry_plus E hE
  -- `ρ₁` carries `{x ∈ 𝒟⁺ : E ∈ x}` onto `ℋ_e`
  have hS : ∀ x : RealDomain D a,
      (x ∈ domainPlus D a ∧ ContainsVector _ x E) ↔ ρ₁ • x ∈ hypE D a := fun x => by
    show _ ↔ ρ₁ • x ∈ domainPlus D a ∧ ContainsVector _ (ρ₁ • x) (realE D)
    rw [hρplus, ← containsVector_smul_vec_iff (ρ₁ • x) hc (realE D), ← hρE,
      containsVector_smul_iff]
  -- `δ ↦ ρ₁ Ad(δ) ρ₁⁻¹`
  let dHom : (T.rohlfs hKe).twistedCentralizer γ →* isometryGroup (realFormMtilde D a) :=
    (MulAut.conj ρ₁).toMonoidHom.comp ((ratIso D a (ha0 a).ne').comp
      ((gammaG D a R K g).subtype.comp ((T.rohlfs hKe).twistedCentralizer γ).subtype))
  have hdHom : ∀ δ (x : RealDomain D a), dHom δ • (ρ₁ • x) =
      ρ₁ • (ratIso D a (ha0 a).ne' ((δ : gammaG D a R K g) : G D a) • x) := fun δ x => by
    show (ρ₁ * ratIso D a (ha0 a).ne' ((δ : gammaG D a R K g) : G D a) * ρ₁⁻¹) • (ρ₁ • x) = _
    rw [mul_smul, mul_smul, inv_smul_smul]
  have hmaps : ∀ δ, ∀ y ∈ hypE D a, dHom δ • y ∈ hypE D a := by
    intro δ y hy
    have hx := (hS (ρ₁⁻¹ • y)).mpr (by rw [smul_inv_smul]; exact hy)
    let xT : (T.rohlfs hKe).twistedFixed γ := ⟨⟨ρ₁⁻¹ • y, hx.1⟩, (hiff _).mpr hx.2⟩
    have h1 := (δ • xT).2
    rw [hiff] at h1
    rw [← smul_inv_smul ρ₁ y, hdHom]
    exact (hS _).mp ⟨(δ • xT).1.2, h1⟩
  let eHom : (T.rohlfs hKe).twistedCentralizer γ →* eStab D a :=
    ((isometryGroup (realFormMtilde D a)).subtype.comp dHom).codRestrict (eStab D a)
      (fun δ => mem_eStab_of_mapsTo (dHom δ) (hmaps δ))
  let ρ : (T.rohlfs hKe).twistedCentralizer γ →* sheetOrthogonalGroup D :=
    ((eStabHom D a).comp eHom).codRestrict (sheetOrthogonalGroup D) (fun δ =>
      ⟨fun m => realFormM_signedRestr (eHom δ).2 m, fun w hw ht =>
        (smul_planeOfHyperboloid (dHom δ) (hmaps δ) ⟨w, hw, ht⟩).1⟩)
  let F : (T.rohlfs hKe).twistedFixed γ ≃ₜ
      {x : RealDomain D a // x ∈ domainPlus D a ∧ ContainsVector _ x (realE D)} :=
    { toFun := fun x => ⟨ρ₁ • ((x : DPlus D a) : RealDomain D a),
        (hS _).mp ⟨(x : DPlus D a).2, (hiff x.1).mp x.2⟩⟩
      invFun := fun y => ⟨⟨ρ₁⁻¹ • y.1, ((hS _).mpr (by rw [smul_inv_smul]; exact y.2)).1⟩,
        (hiff _).mpr ((hS _).mpr (by rw [smul_inv_smul]; exact y.2)).2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (inv_smul_smul ρ₁ _))
      right_inv := fun y => Subtype.ext (smul_inv_smul ρ₁ _)
      continuous_toFun := ((continuous_smul_const _ ρ₁).comp
        (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
      continuous_invFun := (((continuous_smul_const _ ρ₁⁻¹).comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  refine ⟨F.trans (hypLocusHomeomorph (D := D) (a := a)).symm, ρ, fun δ x => ?_⟩
  set w := (hypLocusHomeomorph (D := D) (a := a)).symm (F x) with hwdef
  have hw : planeOfHyperboloid D a (ha0 a) w = ρ₁ • ((x : DPlus D a) : RealDomain D a) :=
    congrArg Subtype.val ((hypLocusHomeomorph (D := D) (a := a)).apply_symm_apply (F x))
  show (hypLocusHomeomorph (D := D) (a := a)).symm (F (δ • x)) = ρ δ • w
  rw [Homeomorph.symm_apply_eq]
  apply Subtype.ext
  show ρ₁ • (((δ • x : (T.rohlfs hKe).twistedFixed γ) : DPlus D a) : RealDomain D a) =
    planeOfHyperboloid D a (ha0 a) (ρ δ • w)
  rw [coe_smul_twistedFixed, ← hdHom, ← hw]
  obtain ⟨_, hC⟩ := smul_planeOfHyperboloid (dHom δ) (hmaps δ) w
  exact hC

/-- **Theorem 1.1(4), "quotient of `ℍ^{n+1}` by a torsion-free discrete group of isometries".**
Under the hypotheses of part (4), for a neat `K` whose arithmetic groups act properly
discontinuously, there are `H : 𝒟_g^{(γ)} ≃ₜ ℋ_M` and an *injective* homomorphism
`ρ : Γ_{g,γ} → O(M_ℝ, Q)⁺` with `H(δ x) = ρ(δ) H(x)` such that:
`Γ_{g,γ}` is torsion free; every `ρ(δ)` is a linear isometry of `(M_ℝ, Q)` preserving the sheet;
`ρ(Γ_{g,γ})` acts freely and properly discontinuously on `ℋ_M`, and is a discrete subgroup of
`O(M_ℝ, Q)⁺` (operator-norm topology); and `Γ_{g,γ} \ 𝒟_g^{(γ)} ≃ₜ ρ(Γ_{g,γ}) \ ℋ_M`. -/
theorem twistedPiece_hyperbolic_quotient [IsIntegralClosure R ℤ ℚ]
    {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB] [DecidableEq ιB]
    (hb : OrderBasis D a O ιB) {N : ℕ} (hN : 3 ≤ N) (hKN : K ≤ KN D a R O N)
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K)
    (hneat : IsNeatLevel ℂ K) (hP : ProperlyDiscontinuousLevel D a R K) {g : GAf D a R}
    (T : TwistDatum D a R K g) (γ : gammaG D a R K g) (hγ : (T.rohlfs hKe).IsCocycle γ)
    (hne : ((T.rohlfs hKe).twistedFixed γ).Nonempty) :
    ∃ (H : (T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D)
      (ρ : (T.rohlfs hKe).twistedCentralizer γ →* sheetOrthogonalGroup D),
      (∀ δ x, H (δ • x) = ρ δ • H x) ∧
      Function.Injective ρ ∧
      (∀ δ : (T.rohlfs hKe).twistedCentralizer γ, IsOfFinOrder δ → δ = 1) ∧
      (∀ δ, (ρ δ : RealM D ≃ₗ[ℝ] RealM D) ∈ realOrthogonalGroup D) ∧
      (∀ δ (w : UpperHyperboloid D), ρ δ • w = w → δ = 1) ∧
      ProperlyDiscontinuousSMul ρ.range (UpperHyperboloid D) ∧
      DiscreteTopology ρ.range ∧
      Nonempty (MulAction.orbitRel.Quotient ((T.rohlfs hKe).twistedCentralizer γ)
          ((T.rohlfs hKe).twistedFixed γ) ≃ₜ
        MulAction.orbitRel.Quotient ρ.range (UpperHyperboloid D)) := by
  obtain ⟨H, ρ, heq⟩ := exists_equivariant_sheet hb hN hKN hKe T γ hγ hne
  obtain ⟨htf, hfree, hpd⟩ :=
    twistedCentralizer_torsionFree_free_properlyDiscontinuous' hKe hneat hP T γ
  obtain ⟨x0, hx0⟩ := hne
  -- freeness on `ℋ_M`
  have hfreeH : ∀ δ (w : UpperHyperboloid D), ρ δ • w = w → δ = 1 := by
    intro δ w h
    apply hfree δ (H.symm w)
    apply H.injective
    rw [heq, H.apply_symm_apply, h]
  have hinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro δ h
    exact hfreeH δ (H ⟨x0, hx0⟩) (by rw [h, one_smul])
  -- proper discontinuity of `ρ(Γ)` on `ℋ_M`
  have hpdH : ProperlyDiscontinuousSMul ρ.range (UpperHyperboloid D) := by
    refine ⟨fun {C L} hC hL => ?_⟩
    have hfin := hpd.finite_disjoint_inter_image (hC.image H.symm.continuous)
      (hL.image H.symm.continuous)
    have hfin' := hfin.image (fun δ => (⟨ρ δ, δ, rfl⟩ : ρ.range))
    refine hfin'.subset ?_
    rintro ⟨_, δ, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, hwL⟩
    refine ⟨δ, ⟨δ • H.symm w, ⟨H.symm w, ⟨w, hw, rfl⟩, rfl⟩, ⟨ρ δ • w, hwL, ?_⟩⟩, rfl⟩
    apply H.injective
    rw [heq, H.apply_symm_apply, H.apply_symm_apply]
    all_goals rfl
  refine ⟨H, ρ, heq, hinj, htf, fun δ => (ρ δ).2.1, hfreeH, hpdH, ?_, ?_⟩
  · -- discreteness: `ρ(Γ)` is discrete in `O(M_ℝ, Q)⁺`
    have hT2 : T2Space (sheetOrthogonalGroup D) := by
      refine T2Space.of_injective_continuous (f := sheetGroupToCLM D) ?_ continuous_induced_dom
      intro g₁ g₂ h
      apply Subtype.ext
      apply LinearEquiv.ext
      intro m
      exact congrArg (fun f : RealM D →L[ℝ] RealM D => f m) h
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨s, δ₀, rfl⟩
    rw [isOpen_induced_iff]
    -- an open set of the group meeting the orbit map of a point in a compact neighbourhood
    set w₀ := H ⟨x0, hx0⟩
    obtain ⟨L, hLc, hLn⟩ := exists_compact_mem_nhds (ρ δ₀ • w₀)
    set U : Set (sheetOrthogonalGroup D) := (fun s => s • w₀) ⁻¹' interior L
    have hU : IsOpen U := isOpen_interior.preimage (continuous_id.smul continuous_const)
    have hfin := hpdH.finite_disjoint_inter_image (isCompact_singleton (x := w₀)) hLc
    set F : Set ρ.range := {s | ((s • ·) '' {w₀} ∩ L).Nonempty} \ {⟨ρ δ₀, δ₀, rfl⟩}
    have hFc : IsClosed ((Subtype.val : ρ.range → sheetOrthogonalGroup D) '' F) :=
      ((hfin.subset Set.diff_subset).image _).isClosed
    refine ⟨((Subtype.val '' F)ᶜ ∩ U), hFc.isOpen_compl.inter hU, ?_⟩
    ext ⟨s, hs⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hF, hsU⟩
      by_contra hne'
      apply hF
      refine ⟨⟨s, hs⟩, ⟨⟨_, ⟨w₀, rfl, rfl⟩, interior_subset hsU⟩, hne'⟩, rfl⟩
    · intro h
      obtain rfl : s = ρ δ₀ := congrArg Subtype.val h
      refine ⟨?_, mem_interior_iff_mem_nhds.mpr hLn⟩
      rintro ⟨t, ⟨-, ht⟩, htv⟩
      exact ht (Subtype.ext htv)
  · -- `Γ_{g,γ} \ 𝒟_g^{(γ)} ≃ₜ ρ(Γ_{g,γ}) \ ℋ_M`
    have hto : ∀ x y : (T.rohlfs hKe).twistedFixed γ,
        MulAction.orbitRel ((T.rohlfs hKe).twistedCentralizer γ) _ x y →
        MulAction.orbitRel ρ.range (UpperHyperboloid D) (H x) (H y) := by
      rintro _ x ⟨δ, rfl⟩
      exact ⟨⟨ρ δ, δ, rfl⟩, (heq δ x).symm⟩
    have hinv : ∀ w w' : UpperHyperboloid D,
        MulAction.orbitRel ρ.range (UpperHyperboloid D) w w' →
        MulAction.orbitRel ((T.rohlfs hKe).twistedCentralizer γ) _ (H.symm w) (H.symm w') := by
      rintro _ w ⟨⟨_, δ, rfl⟩, rfl⟩
      refine ⟨δ, H.injective ?_⟩
      rw [heq, H.apply_symm_apply, H.apply_symm_apply]
      all_goals rfl
    refine ⟨⟨⟨Quotient.map' H hto, Quotient.map' H.symm hinv, ?_, ?_⟩,
      Continuous.quotient_map' H.continuous hto,
      Continuous.quotient_map' H.symm.continuous hinv⟩⟩
    · intro q
      induction q using Quotient.inductionOn' with
      | h x => exact congrArg Quotient.mk'' (H.symm_apply_apply x)
    · intro q
      induction q using Quotient.inductionOn' with
      | h w => exact congrArg Quotient.mk'' (H.apply_symm_apply w)

/-- The same for compact levels over `𝓞 ℚ`, with proper discontinuity from
ProperDiscontinuity.lean (no `hP`). -/
theorem twistedPiece_hyperbolic_quotient_of_isCompact
    {K : Subgroup (GAf D a (𝓞 ℚ))} (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB] [DecidableEq ιB]
    (hb : OrderBasis D a O ιB) {N : ℕ} (hN : 3 ≤ N) (hKN : K ≤ KN D a (𝓞 ℚ) O N)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K)
    (hneat : IsNeatLevel ℂ K) {g : GAf D a (𝓞 ℚ)}
    (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g) (hγ : (T.rohlfs hKe).IsCocycle γ)
    (hne : ((T.rohlfs hKe).twistedFixed γ).Nonempty) :
    ∃ (H : (T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D)
      (ρ : (T.rohlfs hKe).twistedCentralizer γ →* sheetOrthogonalGroup D),
      (∀ δ x, H (δ • x) = ρ δ • H x) ∧
      Function.Injective ρ ∧
      (∀ δ : (T.rohlfs hKe).twistedCentralizer γ, IsOfFinOrder δ → δ = 1) ∧
      (∀ δ, (ρ δ : RealM D ≃ₗ[ℝ] RealM D) ∈ realOrthogonalGroup D) ∧
      (∀ δ (w : UpperHyperboloid D), ρ δ • w = w → δ = 1) ∧
      ProperlyDiscontinuousSMul ρ.range (UpperHyperboloid D) ∧
      DiscreteTopology ρ.range ∧
      Nonempty (MulAction.orbitRel.Quotient ((T.rohlfs hKe).twistedCentralizer γ)
          ((T.rohlfs hKe).twistedFixed γ) ≃ₜ
        MulAction.orbitRel.Quotient ρ.range (UpperHyperboloid D)) :=
  twistedPiece_hyperbolic_quotient hb hN hKN hKe hneat
    (ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers D a K hKc) T γ hγ hne

end Twisted

end RealLocus.RealAnalyticIsometry

end

#print axioms RealLocus.RealAnalyticIsometry.twistedCentralizer_torsionFree_free_properlyDiscontinuous'
#print axioms RealLocus.RealAnalyticIsometry.twistedCentralizer_torsionFree_free_properlyDiscontinuous_of_isCompact
#print axioms RealLocus.RealAnalyticIsometry.mem_eStab_of_mapsTo
#print axioms RealLocus.RealAnalyticIsometry.smul_planeOfHyperboloid
#print axioms RealLocus.RealAnalyticIsometry.exists_equivariant_sheet
#print axioms RealLocus.RealAnalyticIsometry.twistedPiece_hyperbolic_quotient
#print axioms RealLocus.RealAnalyticIsometry.twistedPiece_hyperbolic_quotient_of_isCompact
