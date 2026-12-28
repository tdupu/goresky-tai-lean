import OrderBasisExists
import RealAnalyticIsometry

/-!
# Theorem 1.1(4): every twisted fixed set `𝒟_g^{(γ)}` is nonempty

**Claim.** `gt-short` Theorem 1.1(4) (`item:m-hyperbolic`) says that *each* `𝒟_j^{(γ)}` is
`{x ∈ 𝒟⁺ : e' ∈ x}`, a copy of `ℍ^{n+1}`. The Lean statements `FinalTheorem.gt_short_thm_main`,
`FinalTheorem.gt_short_thm_main_general`, `GeneralForm.Part4Conclusion` (hence
`GeneralForm.mainStatement_holds`, `OrderBasisExists.part4_isOrder{,_even}`) and
`RealAnalyticIsometry.twistedPiece_hyperbolic_quotient` assume that `𝒟_g^{(γ)}` is nonempty
(problem 1 of `REVIEW-2026-12-23.md`). This file proves the nonemptiness and restates these
theorems without that hypothesis.

* `twistedFixed_nonempty`: for every normalised twist datum `T` and every cocycle `γ`,
  `𝒟_g^{(γ)} ≠ ∅`. It needs none of the hypotheses of (4) (no level `K_O(N)`, no neatness): it
  is the analogue of Cartan's fixed-point theorem for the involution `x ↦ γ⁻¹ σ_g(x)` of `𝒟⁺`.
* `*_of_noHne`: the theorems above with the nonemptiness hypothesis removed. The boxes are
  those of the originals (B1, B2 for the theorems of parts (2)–(4); none for
  `twistedPiece_hyperbolic_quotient_of_noHne`). `twistedFixed_nonempty` uses no box.
* `thm_main_KN_of_noHne`: the same for the older instance theorem `MainTheorem.thm_main_KN`
  (`K = K_{C(L)}(N)`, with its proper-discontinuity hypothesis `hP`; box B2).

## Proof of nonemptiness

Write `S = Ad(h) r_e`, `h = γ⁻¹ q⁻¹`, acting on `M̃_ℝ` (`MainTheorem.twistS`). Then
`x ∈ 𝒟_g^{(γ)} ⟺ S x̄ = x`, `S` is an isometric involution (the cocycle condition), and
`x ↦ S x̄` maps `𝒟⁺` to `𝒟⁺` (it is `x ↦ γ⁻¹ σ_g(x)`). Let `V^± = ker(S ∓ 1)`.

1. *No plane is fixed by `S`.* If `S y = y` then also `S ȳ = ȳ`; one of `y, ȳ` lies in `𝒟⁺`,
   and `x ↦ S x̄` sends it to the other one, which lies in `𝒟⁻`.
2. *`V⁻` contains a positive vector.* Otherwise `Q ≤ 0` on `V⁻`. For a positive frame `(p₁, p₂)`
   put `aᵢ = pᵢ + S pᵢ ∈ V⁺`. From `4 Q(v) = Q(v + S v) + Q(v - S v)` and `v - S v ∈ V⁻` we get
   `Q(s a₁ + t a₂) ≥ 4 Q(s p₁ + t p₂) > 0`, so `(a₁, a₂)` spans a positive plane fixed by `S`,
   contradicting 1.
3. *`V⁺` contains a positive vector*, by the same argument with `bᵢ = pᵢ - S pᵢ` (`S` acts on the
   plane spanned by `(b₁, b₂)` by `-1`, which preserves its orientation).
4. For positive `u ∈ V⁻`, `w ∈ V⁺` (orthogonal, since `S` is an isometry), the plane `x`
   spanned by `(u, w)` satisfies `S x̄ = x` (`S` maps `(u, -w)` to `(-u, -w)`), and so does `x̄`.
   One of them lies in `𝒟⁺`.

No Riemannian geometry is used; this is the explicit route suggested in the review.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel; they
have not been reviewed by a human.
-/

open TauCeti.AdelicPoints IsDedekindDomain NumberField

set_option linter.unusedSectionVars false

noncomputable section

namespace RealLocus.NonemptyPieces

open RealLocus.ShimuraComplex RealLocus.Concrete RealLocus.GSpinScheme RealLocus.Rohlfs
open RealLocus.LevelN RealLocus.MainTheorem OrientedPositivePlanes RealLocus.GeneralForm
open RealLocus.LevelOrder RealLocus.OrderBasisExists RealLocus.RealAnalyticIsometry

/-! ### Generic real lemma: an involution of `𝒟` preserving `𝒟⁺` -/

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}

/-- `4 Q(v) = Q(v + f v) + Q(v - f v)` for an isometry `f`. -/
theorem four_mul_eq_add_sub (f : V ≃ₗ[ℝ] V) (hf : ∀ v, Q (f v) = Q v) (v : V) :
    4 * Q v = Q (v + f v) + Q (v - f v) := by
  have h1 : Q (v + f v) = Q v + Q (f v) + QuadraticMap.polar Q v (f v) := by
    simp only [QuadraticMap.polar]; ring
  have h2 : Q (v - f v) = Q v + Q (f v) - QuadraticMap.polar Q v (f v) := by
    have h := QuadraticMap.polar_neg_right (Q := Q) v (f v)
    simp only [QuadraticMap.polar, QuadraticMap.map_neg, ← sub_eq_add_neg] at h
    unfold QuadraticMap.polar
    linarith
  rw [h1, h2, hf]
  ring

/-- If `Q ≤ 0` on `ker(f + 1)`, then `(p₁ + f p₁, p₂ + f p₂)` is a positive frame. -/
theorem isPositiveFrame_add {f : V ≃ₗ[ℝ] V} (hf : ∀ v, Q (f v) = Q v)
    (hf2 : ∀ v, f (f v) = v) {p : V × V} (hp : IsPositiveFrame Q p)
    (hneg : ∀ b, f b = -b → Q b ≤ 0) :
    IsPositiveFrame Q (p.1 + f p.1, p.2 + f p.2) := by
  intro s t hst
  have hv : s • (p.1 + f p.1) + t • (p.2 + f p.2) =
      (s • p.1 + t • p.2) + f (s • p.1 + t • p.2) := by
    rw [map_add, map_smul, map_smul]; module
  have hb : f ((s • p.1 + t • p.2) - f (s • p.1 + t • p.2)) =
      -((s • p.1 + t • p.2) - f (s • p.1 + t • p.2)) := by
    rw [map_sub, hf2]; abel
  have h4 := four_mul_eq_add_sub f hf (s • p.1 + t • p.2)
  have hpos := hp s t hst
  have hn := hneg _ hb
  show 0 < Q (s • (p.1 + f p.1) + t • (p.2 + f p.2))
  rw [hv]
  linarith

/-- If `Q ≤ 0` on `ker(f - 1)`, then `(p₁ - f p₁, p₂ - f p₂)` is a positive frame. -/
theorem isPositiveFrame_sub {f : V ≃ₗ[ℝ] V} (hf : ∀ v, Q (f v) = Q v)
    (hf2 : ∀ v, f (f v) = v) {p : V × V} (hp : IsPositiveFrame Q p)
    (hneg : ∀ b, f b = b → Q b ≤ 0) :
    IsPositiveFrame Q (p.1 - f p.1, p.2 - f p.2) := by
  intro s t hst
  have hv : s • (p.1 - f p.1) + t • (p.2 - f p.2) =
      (s • p.1 + t • p.2) - f (s • p.1 + t • p.2) := by
    rw [map_add, map_smul, map_smul]; module
  have hb : f ((s • p.1 + t • p.2) + f (s • p.1 + t • p.2)) =
      (s • p.1 + t • p.2) + f (s • p.1 + t • p.2) := by
    rw [map_add, hf2, add_comm]
  have h4 := four_mul_eq_add_sub f hf (s • p.1 + t • p.2)
  have hpos := hp s t hst
  have hn := hneg _ hb
  show 0 < Q (s • (p.1 - f p.1) + t • (p.2 - f p.2))
  rw [hv]
  linarith

/-- **Fixed points of `x ↦ S x̄`.** Let `S` be an isometric involution and `P` a set of oriented
positive planes containing exactly one of `x, x̄` for every `x` (e.g. `𝒟⁺`). If `x ↦ S x̄` maps
`P` to `P`, then it has a fixed point in `P` (as soon as there is a positive plane at all). -/
theorem exists_smul_conj_eq_self (S : isometryGroup Q)
    (hS2 : ∀ y, (S : V ≃ₗ[ℝ] V) ((S : V ≃ₗ[ℝ] V) y) = y)
    (P : Set (OrientedPositivePlanes Q)) (hP : ∀ x, x ∉ P ↔ conj Q x ∈ P)
    (hSP : ∀ x ∈ P, S • conj Q x ∈ P) (x0 : OrientedPositivePlanes Q) :
    ∃ x ∈ P, S • conj Q x = x := by
  set f : V ≃ₗ[ℝ] V := (S : V ≃ₗ[ℝ] V) with hfdef
  have hf : ∀ v, Q (f v) = Q v := S.2
  -- step 1: no plane is fixed by `S`
  have hbad : ∀ y : OrientedPositivePlanes Q, S • y = y → False := by
    intro y hy
    have hy' : S • conj Q y = conj Q y := by rw [← conj_smul, hy]
    by_cases hyP : y ∈ P
    · have h1 := hSP y hyP
      rw [hy'] at h1
      exact ((hP (conj Q y)).mpr (by rw [conj_conj]; exact hyP)) h1
    · have h1 := hSP _ ((hP y).mp hyP)
      rw [conj_conj, hy] at h1
      exact hyP h1
  induction x0 using Quotient.inductionOn with
  | h p =>
  obtain ⟨⟨p1, p2⟩, hp⟩ := p
  -- step 2: a positive vector `u` with `S u = -u`
  have hu : ∃ u, f u = -u ∧ 0 < Q u := by
    by_contra hno
    push Not at hno
    have hq := isPositiveFrame_add (p := (p1, p2)) hf hS2 hp hno
    apply hbad (Quotient.mk'' ⟨_, hq⟩)
    change Quotient.mk'' (mapFrame Q S ⟨_, hq⟩) = Quotient.mk'' ⟨_, hq⟩
    congr 1
    apply Subtype.ext
    show (f (p1 + f p1), f (p2 + f p2)) = (p1 + f p1, p2 + f p2)
    rw [map_add, map_add, hS2, hS2, add_comm (f p1), add_comm (f p2)]
  -- step 3: a positive vector `w` with `S w = w`
  have hw : ∃ w, f w = w ∧ 0 < Q w := by
    by_contra hno
    push Not at hno
    have hq := isPositiveFrame_sub (p := (p1, p2)) hf hS2 hp hno
    apply hbad (Quotient.mk'' ⟨_, hq⟩)
    change Quotient.mk'' (mapFrame Q S ⟨_, hq⟩) = Quotient.mk'' ⟨_, hq⟩
    refine Quotient.sound' ⟨-1, 0, 0, -1, by norm_num, ?_, ?_⟩
    · show p1 - f p1 = (-1 : ℝ) • f (p1 - f p1) + (0 : ℝ) • f (p2 - f p2)
      rw [map_sub, map_sub, hS2, hS2]; module
    · show p2 - f p2 = (0 : ℝ) • f (p1 - f p1) + (-1 : ℝ) • f (p2 - f p2)
      rw [map_sub, map_sub, hS2, hS2]; module
  -- step 4: the plane spanned by `(u, w)`
  obtain ⟨u, hu1, hu2⟩ := hu
  obtain ⟨w, hw1, hw2⟩ := hw
  have hpol : QuadraticMap.polar Q u w = 0 := by
    have h1 : QuadraticMap.polar Q (f u) (f w) = QuadraticMap.polar Q u w := by
      unfold QuadraticMap.polar
      rw [← map_add, hf, hf, hf]
    rw [hu1, hw1, QuadraticMap.polar_neg_left] at h1
    linarith
  have hq : IsPositiveFrame Q (u, w) := by
    intro s t hst
    have hexp : Q (s • u + t • w) = s * s * Q u + t * t * Q w := by
      have h0 : Q (s • u + t • w) =
          Q (s • u) + Q (t • w) + QuadraticMap.polar Q (s • u) (t • w) := by
        simp only [QuadraticMap.polar]; ring
      rw [h0, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hpol,
        QuadraticMap.map_smul, QuadraticMap.map_smul]
      simp only [smul_eq_mul]
      ring
    show 0 < Q (s • u + t • w)
    rw [hexp]
    rcases hst with h | h
    · have h1 : 0 < s * s * Q u := mul_pos (mul_self_pos.mpr h) hu2
      have h2 : 0 ≤ t * t * Q w := mul_nonneg (mul_self_nonneg t) hw2.le
      linarith
    · have h1 : 0 < t * t * Q w := mul_pos (mul_self_pos.mpr h) hw2
      have h2 : 0 ≤ s * s * Q u := mul_nonneg (mul_self_nonneg s) hu2.le
      linarith
  set x : OrientedPositivePlanes Q := Quotient.mk'' ⟨(u, w), hq⟩ with hxdef
  have hfix : S • conj Q x = x := by
    change Quotient.mk'' (mapFrame Q S (conjFrame Q ⟨(u, w), hq⟩)) = Quotient.mk'' ⟨(u, w), hq⟩
    refine Quotient.sound' ⟨-1, 0, 0, -1, by norm_num, ?_, ?_⟩
    · show u = (-1 : ℝ) • f u + (0 : ℝ) • f (-w)
      rw [map_neg, hu1, hw1]; module
    · show w = (0 : ℝ) • f u + (-1 : ℝ) • f (-w)
      rw [map_neg, hu1, hw1]; module
  by_cases hxP : x ∈ P
  · exact ⟨x, hxP, hfix⟩
  · refine ⟨conj Q x, (hP x).mp hxP, ?_⟩
    have h1 := congrArg (conj Q) hfix
    rw [conj_smul, conj_conj] at h1
    rw [conj_conj]
    exact h1

end Generic

/-! ### Nonemptiness of `𝒟_g^{(γ)}` -/

section Nonempty

variable {D : Datum} {a : ℚ} [Fact (0 < a)] {R : Type} [CommRing R] [IsDedekindDomain R]
  [Algebra R ℚ] [IsFractionRing R ℚ] {K : Subgroup (GAf D a R)}

local instance instInvertibleTwoRatNP : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

/-- **Every twisted fixed set is nonempty.** For every normalised twist datum `T` of the
component of `g` and every cocycle `γ ∈ Z¹(θ_g, Γ_g)`, `𝒟_g^{(γ)} = {x ∈ 𝒟⁺ : σ_g(x) = γ x}` is
nonempty. No hypothesis on the level beyond `e K e⁻¹ ⊆ K` (needed to define `θ_g`). -/
theorem twistedFixed_nonempty (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K)
    {g : GAf D a R} (T : TwistDatum D a R K g) (γ : gammaG D a R K g)
    (hγ : (T.rohlfs hKe).IsCocycle γ) : ((T.rohlfs hKe).twistedFixed γ).Nonempty := by
  set h : G D a := (γ : G D a)⁻¹ * T.q⁻¹ with hdef
  -- the cocycle condition makes `S = Ad(h) r_e` an involution
  have hc : (γ : G D a) * (T.q⁻¹ * conjEG D (ha0 a).ne' γ * T.q) = 1 := by
    have := congrArg Subtype.val hγ
    simpa [RohlfsData.IsCocycle, TwistDatum.rohlfs, TwistDatum.coe_theta] using this
  have e1 : conjEG D (ha0 a).ne' γ = T.q * (γ : G D a)⁻¹ * T.q⁻¹ := by
    calc conjEG D (ha0 a).ne' γ = T.q * (T.q⁻¹ * conjEG D (ha0 a).ne' γ * T.q) * T.q⁻¹ := by
          group
      _ = _ := by rw [eq_inv_of_mul_eq_one_right hc]
  have hh : h * conjEG D (ha0 a).ne' h = 1 := by
    rw [hdef, map_mul, map_inv, map_inv, e1, T.conjEG_q]
    group
  set S := twistS h with hSdef
  have hS2 := twistS_twistS h hh
  -- membership in `𝒟_g^{(γ)}` is `S x̄ = x`
  have hmem : ∀ x : DPlus D a, x ∈ (T.rohlfs hKe).twistedFixed γ ↔
      S • conj (realFormMtilde D a) (x : RealDomain D a) = x := by
    intro x
    change T.tau x = γ • x ↔ _
    rw [Subtype.ext_iff, TwistDatum.coe_tau, coe_smul_gammaG, ← inv_smul_eq_iff, ← mul_smul,
      smul_def, sigmaD, smul_smul]
    exact Iff.rfl
  -- `x ↦ S x̄ = h σ_𝒟(x)` preserves `𝒟⁺`
  have hSP : ∀ x ∈ domainPlus D a, S • conj (realFormMtilde D a) x ∈ domainPlus D a := by
    intro x hx
    have he : S • conj (realFormMtilde D a) x = h • sigmaD D a x := by
      show (ratIso D a (ha0 a).ne' h * reflectionE D a) • conj (realFormMtilde D a) x =
        ratIso D a (ha0 a).ne' h • (reflectionE D a • conj (realFormMtilde D a) x)
      exact mul_smul _ _ _
    rw [he, smul_mem_domainPlus_iff D a h ((sigmaD_mem_domainPlus_iff D a x).mpr hx)]
    exact mul_mem (inv_mem ((mem_gammaG_iff D a R K g _).mp γ.2).1) (inv_mem T.q_mem)
  have hPc : ∀ x : RealDomain D a, x ∉ domainPlus D a ↔
      conj (realFormMtilde D a) x ∈ domainPlus D a := by
    intro x
    rw [conj_mem_domainPlus_iff, ← compl_domainPlus]
    rfl
  obtain ⟨x, hx, hfix⟩ := exists_smul_conj_eq_self S hS2 (domainPlus D a) hPc hSP
    (planeOfHyperboloid D a (ha0 a) (hyperboloidBasepoint D))
  exact ⟨⟨x, hx⟩, (hmem ⟨x, hx⟩).mpr hfix⟩

/-- **Theorem 1.1(4), shape of the pieces, without the nonemptiness hypothesis**
(`MainTheorem.twistedFixed_hyperbolic`): each `𝒟_g^{(γ)}` is `{x ∈ 𝒟⁺ : e' ∈ x}` for a rational
`e'` with `Q̃(e') > 0`, and is homeomorphic to `ℋ_M`. -/
theorem twistedFixed_hyperbolic_of_noHne [IsIntegralClosure R ℤ ℚ]
    {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB] [DecidableEq ιB]
    (hb : OrderBasis D a O ιB) {N : ℕ} (hN : 3 ≤ N) (hKN : K ≤ KN D a R O N)
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K) {g : GAf D a R}
    (T : TwistDatum D a R K g) (γ : gammaG D a R K g) (hγ : (T.rohlfs hKe).IsCocycle γ) :
    ∃ e' : Mtilde D, 0 < formMtilde D a e' ∧
      (∀ x : DPlus D a, x ∈ (T.rohlfs hKe).twistedFixed γ ↔
        ContainsVector (realFormMtilde D a) (x : RealDomain D a) (MtildeToReal D e')) ∧
      Nonempty ((T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D) :=
  twistedFixed_hyperbolic hb hN hKN hKe T γ hγ (twistedFixed_nonempty hKe T γ hγ)

/-- `MainTheorem.isConnected_twistedFixed` without the nonemptiness hypothesis. -/
theorem isConnected_twistedFixed_of_noHne [IsIntegralClosure R ℤ ℚ]
    {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB] [DecidableEq ιB]
    (hb : OrderBasis D a O ιB) {N : ℕ} (hN : 3 ≤ N) (hKN : K ≤ KN D a R O N)
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K) {g : GAf D a R}
    (T : TwistDatum D a R K g) (γ : gammaG D a R K g) (hγ : (T.rohlfs hKe).IsCocycle γ) :
    IsConnected ((T.rohlfs hKe).twistedFixed γ) :=
  isConnected_twistedFixed hb hN hKN hKe T γ hγ (twistedFixed_nonempty hKe T γ hγ)

/-- **Theorem 1.1(4), "quotient of `ℍ^{n+1}` by a torsion-free discrete group of isometries"**,
`RealAnalyticIsometry.twistedPiece_hyperbolic_quotient` without the nonemptiness hypothesis. -/
theorem twistedPiece_hyperbolic_quotient_of_noHne [IsIntegralClosure R ℤ ℚ]
    {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB] [DecidableEq ιB]
    (hb : OrderBasis D a O ιB) {N : ℕ} (hN : 3 ≤ N) (hKN : K ≤ KN D a R O N)
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K)
    (hneat : IsNeatLevel ℂ K) (hP : ProperlyDiscontinuousLevel D a R K) {g : GAf D a R}
    (T : TwistDatum D a R K g) (γ : gammaG D a R K g) (hγ : (T.rohlfs hKe).IsCocycle γ) :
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
  twistedPiece_hyperbolic_quotient hb hN hKN hKe hneat hP T γ hγ
    (twistedFixed_nonempty hKe T γ hγ)

end Nonempty

/-! ### `GeneralForm`: `Part4Conclusion` and `MainStatement` without the hypothesis -/

section General

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

/-- `GeneralForm.Part4Conclusion` with the nonemptiness hypothesis of the first conjunct
removed: *every* `𝒟_g^{(γ)}` is `{x ∈ 𝒟⁺ : e' ∈ x}` and `≅ ℋ_M`. -/
abbrev Part4ConclusionNoHne (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K)
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) : Prop :=
  (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
      (_hγ : (T.rohlfs hKe).IsCocycle γ),
    ∃ e' : Mtilde D, 0 < formMtilde D a e' ∧
      (∀ x : DPlus D a, x ∈ (T.rohlfs hKe).twistedFixed γ ↔
        ContainsVector (realFormMtilde D a) (x : RealDomain D a) (MtildeToReal D e')) ∧
      Nonempty ((T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D)) ∧
  (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
      (hγ : (T.rohlfs hKe).IsCocycle γ) (z : fixSh D a (𝓞 ℚ) K hKe),
    (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈ fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) →
      ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) :
        Set (fixSh D a (𝓞 ℚ) K hKe)) = connectedComponent z) ∧
  (∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
      TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
    ∃ (h : MeetsFix D a (𝓞 ℚ) K hKe (DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1))
      (cl : ((T _ h).rohlfs hKe).H1),
      fixPiece D a (𝓞 ℚ) K hKe (T _ h) cl =
        Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc))

variable {D a} in
theorem part4Conclusion_noHne {K : Subgroup (GAf D a (𝓞 ℚ))}
    {hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K}
    {hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))} (h : Part4Conclusion D a K hKe hKc) :
    Part4ConclusionNoHne D a K hKe hKc :=
  ⟨fun g T γ hγ => h.1 g T γ hγ (twistedFixed_nonempty hKe T γ hγ), h.2⟩

/-- `GeneralForm.MainStatement` with `Part4ConclusionNoHne` in place of `Part4Conclusion`. -/
abbrev MainStatementNoHne : Prop :=
  ∀ (K : Subgroup (GAf D a (𝓞 ℚ))) (_hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ))))
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) (_hneat : IsPinkNeat K ∨ IsNeatLevel ℂ K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K),
    -- `Sh_K(ℂ)^σ`
    let Fix : Set (Sh D a (𝓞 ℚ) (ha0 a) K) := fixSh D a (𝓞 ℚ) K hKe
    -- `Φ : Γ \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, `Γ = Spin_M(ℚ) ∩ K`
    let Φ := spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc
    -- Theorem 1.1(2)
    ((Set.range Φ).Nonempty ∧ Topology.IsEmbedding Φ ∧ Set.range Φ ⊆ Fix ∧
      ∀ z : Fix, (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈ Set.range Φ →
        ((↑) ⁻¹' Set.range Φ : Set Fix) = connectedComponent z) ∧
    -- Theorem 1.1(3)
    (Nonempty (∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
        TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)) ∧
      ∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
          TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
        Fix = ⋃ (j : CompIndex D a (𝓞 ℚ) (ha0 a) K) (h : MeetsFix D a (𝓞 ℚ) K hKe j),
                ⋃ cl : ((T j h).rohlfs hKe).H1, fixPiece D a (𝓞 ℚ) K hKe (T j h) cl ∧
        Pairwise (fun s s' : (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j},
            ((T j.1 j.2).rohlfs hKe).H1) =>
          Disjoint (fixPiece D a (𝓞 ℚ) K hKe (T s.1.1 s.1.2) s.2)
            (fixPiece D a (𝓞 ℚ) K hKe (T s'.1.1 s'.1.2) s'.2)) ∧
        Finite {j // MeetsFix D a (𝓞 ℚ) K hKe j} ∧
        (∀ j h, Finite ((T j h).rohlfs hKe).H1) ∧
        Finite (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j}, ((T j.1 j.2).rohlfs hKe).H1) ∧
        (∀ j h (cl : ((T j h).rohlfs hKe).H1),
          IsClopen ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (T j h) cl : Set Fix)) ∧
        (∀ j h (γ : gammaG D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j))
            (hγ : ((T j h).rohlfs hKe).IsCocycle γ),
          Topology.IsEmbedding (fun p => chart D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)
            (((T j h).rohlfs hKe).pieceMap γ p)) ∧
          Set.range (fun p => chart D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)
            (((T j h).rohlfs hKe).pieceMap γ p)) =
            fixPiece D a (𝓞 ℚ) K hKe (T j h) (Quotient.mk _ ⟨γ, hγ⟩))) ∧
    -- Lemma 3.3 for `Γ_{g,γ}` (torsion free, free, properly discontinuous)
    (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g),
      (∀ δ : (T.rohlfs hKe).twistedCentralizer γ, IsOfFinOrder δ → δ = 1) ∧
      (∀ (δ : (T.rohlfs hKe).twistedCentralizer γ) (x : (T.rohlfs hKe).twistedFixed γ),
        δ • x = x → δ = 1) ∧
      ProperlyDiscontinuousSMul ((T.rohlfs hKe).twistedCentralizer γ)
        ((T.rohlfs hKe).twistedFixed γ)) ∧
    -- Theorem 1.1(4), for `K ⊆ K_O(N)`, `O` an order of `C(M̃)`, `N ≥ 3`
    (∀ {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB]
        [DecidableEq ιB], OrderBasis D a O ιB → ∀ {N : ℕ}, 3 ≤ N →
        K ≤ KN D a (𝓞 ℚ) O N → Part4ConclusionNoHne D a K hKe hKc) ∧
    -- Theorem 1.1(4), for `K ⊆ K_{𝒪'}(N)`, `𝒪'` an `e`-stable order of `C⁺(M̃)`, `N ≥ 3`
    (∀ {O : Subring (CliffordAlgebra (formMtilde D a))} {ι : Type} [Fintype ι],
        EvenOrderBasis (formMtilde D a) O ι → (∀ o ∈ O, adEC D (ha0 a).ne' o ∈ O) →
        ∀ {N : ℕ}, 3 ≤ N → K ≤ KN D a (𝓞 ℚ) O N → Part4ConclusionNoHne D a K hKe hKc)

/-- **Theorem 1.1 (2)–(4) of `gt-short` for every `Datum` and every rational `a > 0`**, part (4)
for *every* class (`GeneralForm.mainStatement_holds` without the nonemptiness hypothesis).
Black boxes: B1, B2. -/
theorem mainStatement_holds_of_noHne : MainStatementNoHne D a := by
  intro K hKo hKc hneat hKe Fix Φ
  obtain ⟨h2, h3, h33, h4, h4e⟩ := mainStatement_holds D a K hKo hKc hneat hKe
  refine ⟨h2, h3, h33, ?_, ?_⟩
  · intro O ιB _ _ hb N hN hKN
    exact part4Conclusion_noHne (h4 hb hN hKN)
  · intro O ι _ hb hOe N hN hKN
    exact part4Conclusion_noHne (h4e hb hOe hN hKN)

/-- `OrderBasisExists.part4_isOrder_even` without the nonemptiness hypothesis: Theorem 1.1(4)
for `K ≤ K_{𝒪'}(N)`, `𝒪'` an `e`-stable order of `C⁺(M̃)`, `N ≥ 3`. Black boxes: B1, B2. -/
theorem part4_isOrder_even_of_noHne (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ))))
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) (hneat : IsPinkNeat K ∨ IsNeatLevel ℂ K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K)
    {O : Subring (CliffordAlgebra.even (formMtilde D a))} (hO : IsOrder O)
    (hOe : ∀ o ∈ toCliff _ O, adEC D (ha0 a).ne' o ∈ toCliff _ O) {N : ℕ} (hN : 3 ≤ N)
    (hKN : K ≤ KN D a (𝓞 ℚ) (toCliff _ O) N) : Part4ConclusionNoHne D a K hKe hKc :=
  part4Conclusion_noHne (part4_isOrder_even D a K hKo hKc hneat hKe hO hOe hN hKN)

/-- `OrderBasisExists.part4_isOrder` without the nonemptiness hypothesis: Theorem 1.1(4) for
`K ≤ K_𝒪(N)`, `𝒪` an order of `C(M̃)`, `N ≥ 3`. Black boxes: B1, B2. -/
theorem part4_isOrder_of_noHne (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ))))
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) (hneat : IsPinkNeat K ∨ IsNeatLevel ℂ K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K)
    {O : Subring (CliffordAlgebra (formMtilde D a))} (hO : IsOrder O) {N : ℕ} (hN : 3 ≤ N)
    (hKN : K ≤ KN D a (𝓞 ℚ) O N) : Part4ConclusionNoHne D a K hKe hKc :=
  part4Conclusion_noHne (part4_isOrder D a K hKo hKc hneat hKe hO hN hKN)

end General

/-! ### `FinalTheorem`: the main theorems without the hypothesis -/

section Final

variable (D : Datum) (c : Fin D.rank → ℤ) (hc : ∀ i, (c i : ℚ) = D.coefficient i) (a' : ℤ)
  (a : ℚ) [Fact (0 < a)] (ha' : (a' : ℚ) = a)

include c hc a' ha' in
/-- **Theorem 1.1 (2)–(4) of `gt-short` for a general level**: `FinalTheorem.gt_short_thm_main_general`
with the nonemptiness hypothesis of part (4) removed (every `𝒟_g^{(γ)}` is `{x ∈ 𝒟⁺ : e' ∈ x}`
and `≅ ℋ_M`). Black boxes: B1, B2. -/
theorem gt_short_thm_main_general_of_noHne (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    (hneat : IsPinkNeat K ∨ IsNeatLevel ℂ K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K) :
    -- `Sh_K(ℂ)^σ`
    let Fix : Set (Sh D a (𝓞 ℚ) (ha0 a) K) := fixSh D a (𝓞 ℚ) K hKe
    -- `Φ : Γ \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, `Γ = Spin_M(ℚ) ∩ K`
    let Φ := spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc
    -- the identity component `j₁ = G(ℚ)₊ · 1 · K`
    let j₁ : CompIndex D a (𝓞 ℚ) (ha0 a) K := DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1
    -- Theorem 1.1(2)
    ((Set.range Φ).Nonempty ∧ Topology.IsEmbedding Φ ∧ Set.range Φ ⊆ Fix ∧
      ∀ z : Fix, (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈ Set.range Φ →
        ((↑) ⁻¹' Set.range Φ : Set Fix) = connectedComponent z) ∧
    -- Theorem 1.1(3)
    (Nonempty (∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
        TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)) ∧
      ∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
          TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
        Fix = ⋃ (j : CompIndex D a (𝓞 ℚ) (ha0 a) K) (h : MeetsFix D a (𝓞 ℚ) K hKe j),
                ⋃ cl : ((T j h).rohlfs hKe).H1, fixPiece D a (𝓞 ℚ) K hKe (T j h) cl ∧
        Pairwise (fun s s' : (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j},
            ((T j.1 j.2).rohlfs hKe).H1) =>
          Disjoint (fixPiece D a (𝓞 ℚ) K hKe (T s.1.1 s.1.2) s.2)
            (fixPiece D a (𝓞 ℚ) K hKe (T s'.1.1 s'.1.2) s'.2)) ∧
        Finite {j // MeetsFix D a (𝓞 ℚ) K hKe j} ∧
        (∀ j h, Finite ((T j h).rohlfs hKe).H1) ∧
        Finite (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j}, ((T j.1 j.2).rohlfs hKe).H1) ∧
        (∀ j h (cl : ((T j h).rohlfs hKe).H1),
          IsClopen ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (T j h) cl : Set Fix)) ∧
        (∀ j h (γ : gammaG D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j))
            (hγ : ((T j h).rohlfs hKe).IsCocycle γ),
          Topology.IsEmbedding (fun p => chart D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)
            (((T j h).rohlfs hKe).pieceMap γ p)) ∧
          Set.range (fun p => chart D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)
            (((T j h).rohlfs hKe).pieceMap γ p)) =
            fixPiece D a (𝓞 ℚ) K hKe (T j h) (Quotient.mk _ ⟨γ, hγ⟩))) ∧
    -- Lemma 3.3 for `Γ_{g,γ}` (torsion free, free, properly discontinuous)
    (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g),
      (∀ δ : (T.rohlfs hKe).twistedCentralizer γ, IsOfFinOrder δ → δ = 1) ∧
      (∀ (δ : (T.rohlfs hKe).twistedCentralizer γ) (x : (T.rohlfs hKe).twistedFixed γ),
        δ • x = x → δ = 1) ∧
      ProperlyDiscontinuousSMul ((T.rohlfs hKe).twistedCentralizer γ)
        ((T.rohlfs hKe).twistedFixed γ)) ∧
    -- Theorem 1.1(4), for `K ⊆ K_O(N)`, `N ≥ 3`
    (∀ {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB]
        [DecidableEq ιB], OrderBasis D a O ιB → ∀ {N : ℕ}, 3 ≤ N →
        K ≤ KN D a (𝓞 ℚ) O N →
      (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
          (_hγ : (T.rohlfs hKe).IsCocycle γ),
        ∃ e' : Mtilde D, 0 < formMtilde D a e' ∧
          (∀ x : DPlus D a, x ∈ (T.rohlfs hKe).twistedFixed γ ↔
            ContainsVector (realFormMtilde D a) (x : RealDomain D a) (MtildeToReal D e')) ∧
          Nonempty ((T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D)) ∧
      (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
          (hγ : (T.rohlfs hKe).IsCocycle γ) (z : Fix),
        (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈ fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) →
          ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) : Set Fix) =
            connectedComponent z) ∧
      (∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
          TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
        ∃ (h : MeetsFix D a (𝓞 ℚ) K hKe j₁) (cl : ((T j₁ h).rohlfs hKe).H1),
          fixPiece D a (𝓞 ℚ) K hKe (T j₁ h) cl = Set.range Φ)) := by
  intro Fix Φ j₁
  obtain ⟨h2, h3, h33, h4⟩ :=
    FinalTheorem.gt_short_thm_main_general D c hc a' a ha' K hKo hKc hneat hKe
  refine ⟨h2, h3, h33, ?_⟩
  intro O ιB _ _ hb N hN hKN
  obtain ⟨h41, h42, h43⟩ := h4 hb hN hKN
  exact ⟨fun g T γ hγ => h41 g T γ hγ (twistedFixed_nonempty hKe T γ hγ), h42, h43⟩

/-- **Theorem 1.1 (2)–(4) and Proposition 1.2 of `gt-short`** for `K = K_{𝒪'}(N)`, `N ≥ 3`:
`FinalTheorem.gt_short_thm_main` with the nonemptiness hypothesis of part (4) removed.
Black boxes: B1, B2. -/
theorem gt_short_thm_main_of_noHne {N : ℕ} (hN : 3 ≤ N) :
    -- `𝒪' = C(L) ∩ C⁺(M̃)` and `K = K_{𝒪'}(N)`
    let O' := cliffLatEven D c hc a' a ha'
    let K := KN D a (𝓞 ℚ) O' N
    let hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K :=
      (prop_KN_neat_pink D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.2.2.2.2.1
    let hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))) :=
      (prop_KN_neat_pink D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.2.2.2.1
    -- `Sh_K(ℂ)^σ`
    let Fix : Set (Sh D a (𝓞 ℚ) (ha0 a) K) := fixSh D a (𝓞 ℚ) K hKe
    -- `Φ : Γ \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, `Γ = Spin_M(ℚ) ∩ K`
    let Φ := spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc
    -- the identity component `j₁ = G(ℚ)₊ · 1 · K`
    let j₁ : CompIndex D a (𝓞 ℚ) (ha0 a) K := DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1
    -- Proposition 1.2
    ((∀ o ∈ O', o ∈ CliffordAlgebra.even (formMtilde D a)) ∧
      (∀ o ∈ O', adEC D (ha0 a).ne' o ∈ O') ∧
      K = KN D a (𝓞 ℚ) (cliffLat D c hc a' a ha') N ∧
      IsOpen (K : Set (GAf D a (𝓞 ℚ))) ∧ IsCompact (K : Set (GAf D a (𝓞 ℚ))) ∧
      (∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K) ∧
      IsPinkNeat K ∧ IsNeatLevel ℂ K) ∧
    -- Theorem 1.1(2)
    ((Set.range Φ).Nonempty ∧ Topology.IsEmbedding Φ ∧ Set.range Φ ⊆ Fix ∧
      ∀ z : Fix, (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈ Set.range Φ →
        ((↑) ⁻¹' Set.range Φ : Set Fix) = connectedComponent z) ∧
    -- Theorem 1.1(3)
    (Nonempty (∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
        TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)) ∧
      ∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
          TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
        Fix = ⋃ (j : CompIndex D a (𝓞 ℚ) (ha0 a) K) (h : MeetsFix D a (𝓞 ℚ) K hKe j),
                ⋃ cl : ((T j h).rohlfs hKe).H1, fixPiece D a (𝓞 ℚ) K hKe (T j h) cl ∧
        Pairwise (fun s s' : (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j},
            ((T j.1 j.2).rohlfs hKe).H1) =>
          Disjoint (fixPiece D a (𝓞 ℚ) K hKe (T s.1.1 s.1.2) s.2)
            (fixPiece D a (𝓞 ℚ) K hKe (T s'.1.1 s'.1.2) s'.2)) ∧
        Finite {j // MeetsFix D a (𝓞 ℚ) K hKe j} ∧
        (∀ j h, Finite ((T j h).rohlfs hKe).H1) ∧
        Finite (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j}, ((T j.1 j.2).rohlfs hKe).H1) ∧
        (∀ j h (cl : ((T j h).rohlfs hKe).H1),
          IsClopen ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (T j h) cl : Set Fix)) ∧
        (∀ j h (γ : gammaG D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j))
            (hγ : ((T j h).rohlfs hKe).IsCocycle γ),
          Topology.IsEmbedding (fun p => chart D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)
            (((T j h).rohlfs hKe).pieceMap γ p)) ∧
          Set.range (fun p => chart D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)
            (((T j h).rohlfs hKe).pieceMap γ p)) =
            fixPiece D a (𝓞 ℚ) K hKe (T j h) (Quotient.mk _ ⟨γ, hγ⟩))) ∧
    -- Lemma 3.3 for `Γ_{g,γ}` (torsion free, free, properly discontinuous)
    (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g),
      (∀ δ : (T.rohlfs hKe).twistedCentralizer γ, IsOfFinOrder δ → δ = 1) ∧
      (∀ (δ : (T.rohlfs hKe).twistedCentralizer γ) (x : (T.rohlfs hKe).twistedFixed γ),
        δ • x = x → δ = 1) ∧
      ProperlyDiscontinuousSMul ((T.rohlfs hKe).twistedCentralizer γ)
        ((T.rohlfs hKe).twistedFixed γ)) ∧
    -- Theorem 1.1(4)
    ((∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
          (_hγ : (T.rohlfs hKe).IsCocycle γ),
        ∃ e' : Mtilde D, 0 < formMtilde D a e' ∧
          (∀ x : DPlus D a, x ∈ (T.rohlfs hKe).twistedFixed γ ↔
            ContainsVector (realFormMtilde D a) (x : RealDomain D a) (MtildeToReal D e')) ∧
          Nonempty ((T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D)) ∧
      (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
          (hγ : (T.rohlfs hKe).IsCocycle γ) (z : Fix),
        (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈ fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) →
          ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) : Set Fix) =
            connectedComponent z) ∧
      (∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
          TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
        ∃ (h : MeetsFix D a (𝓞 ℚ) K hKe j₁) (cl : ((T j₁ h).rohlfs hKe).H1),
          fixPiece D a (𝓞 ℚ) K hKe (T j₁ h) cl = Set.range Φ)) := by
  intro O' K hKe hKc Fix Φ j₁
  obtain ⟨hprop, h2, h3, h33, h41, h42, h43⟩ :=
    FinalTheorem.gt_short_thm_main D c hc a' a ha' hN
  exact ⟨hprop, h2, h3, h33,
    fun g T γ hγ => h41 g T γ hγ (twistedFixed_nonempty hKe T γ hγ), h42, h43⟩

include c hc a' ha' in
/-- **Theorem 1.1 (2)–(4) for `K = K_{C(L)}(N)`, `N ≥ 3`**: `MainTheorem.thm_main_KN` with the
nonemptiness hypothesis of part (4a) removed (every `𝒟_j^{(γ)}` is `{x ∈ 𝒟⁺ : e' ∈ x}` and
`≅ ℋ_M`). Same hypotheses as `thm_main_KN` (including `hP`). Black box: B2. -/
theorem thm_main_KN_of_noHne {N : ℕ} (hN : 3 ≤ N)
    (hP : ProperlyDiscontinuousLevel D a (𝓞 ℚ) (KN D a (𝓞 ℚ) (cliffLat D c hc a' a ha') N)) :
    let K := KN D a (𝓞 ℚ) (cliffLat D c hc a' a ha') N
    let hKe := KN_adE_mem D c hc a' a ha' hN
    -- Proposition 1.2
    (IsOpen (K : Set (GAf D a (𝓞 ℚ))) ∧ IsCompact (K : Set (GAf D a (𝓞 ℚ))) ∧
      IsNeatLevel ℂ K) ∧
    -- (2)
    (Topology.IsEmbedding (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR
        (prop_KN_neat D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.1) ∧
      Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR
        (prop_KN_neat D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.1) ⊆ fixSh D a (𝓞 ℚ) K hKe ∧
      ∀ z : fixSh D a (𝓞 ℚ) K hKe, (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈
          Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR
            (prop_KN_neat D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.1) →
        ((↑) ⁻¹' Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR
            (prop_KN_neat D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.1) :
              Set (fixSh D a (𝓞 ℚ) K hKe)) = connectedComponent z) ∧
    -- (3)
    (∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
        TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
      fixSh D a (𝓞 ℚ) K hKe =
          ⋃ (j : CompIndex D a (𝓞 ℚ) (ha0 a) K) (h : MeetsFix D a (𝓞 ℚ) K hKe j),
            ⋃ c : ((T j h).rohlfs hKe).H1, fixPiece D a (𝓞 ℚ) K hKe (T j h) c ∧
        Pairwise fun s s' : (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j},
            ((T j.1 j.2).rohlfs hKe).H1) =>
          Disjoint (fixPiece D a (𝓞 ℚ) K hKe (T s.1.1 s.1.2) s.2)
            (fixPiece D a (𝓞 ℚ) K hKe (T s'.1.1 s'.1.2) s'.2)) ∧
    Finite {j // MeetsFix D a (𝓞 ℚ) K hKe j} ∧
    (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (cl : (T.rohlfs hKe).H1),
      IsClopen ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe T cl : Set (fixSh D a (𝓞 ℚ) K hKe))) ∧
    -- (4), for every class
    (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
        (_hγ : (T.rohlfs hKe).IsCocycle γ),
      ∃ e' : Mtilde D, 0 < formMtilde D a e' ∧
        (∀ x : DPlus D a, x ∈ (T.rohlfs hKe).twistedFixed γ ↔
          ContainsVector (realFormMtilde D a) (x : RealDomain D a) (MtildeToReal D e')) ∧
        Nonempty ((T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D)) ∧
    (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
        (hγ : (T.rohlfs hKe).IsCocycle γ) (z : fixSh D a (𝓞 ℚ) K hKe),
      (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈ fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) →
        ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) :
          Set (fixSh D a (𝓞 ℚ) K hKe)) = connectedComponent z) := by
  intro K hKe
  obtain ⟨hprop, h2, h3, hfin, hcl, h4a, h4b⟩ := thm_main_KN D c hc a' a ha' hN hP
  exact ⟨hprop, h2, h3, hfin, hcl,
    fun g T γ hγ => h4a g T γ hγ (twistedFixed_nonempty hKe T γ hγ), h4b⟩

end Final

end RealLocus.NonemptyPieces

end

#print axioms RealLocus.NonemptyPieces.exists_smul_conj_eq_self
#print axioms RealLocus.NonemptyPieces.twistedFixed_nonempty
#print axioms RealLocus.NonemptyPieces.twistedFixed_hyperbolic_of_noHne
#print axioms RealLocus.NonemptyPieces.isConnected_twistedFixed_of_noHne
#print axioms RealLocus.NonemptyPieces.twistedPiece_hyperbolic_quotient_of_noHne
#print axioms RealLocus.NonemptyPieces.part4Conclusion_noHne
#print axioms RealLocus.NonemptyPieces.mainStatement_holds_of_noHne
#print axioms RealLocus.NonemptyPieces.part4_isOrder_even_of_noHne
#print axioms RealLocus.NonemptyPieces.part4_isOrder_of_noHne
#print axioms RealLocus.NonemptyPieces.gt_short_thm_main_general_of_noHne
#print axioms RealLocus.NonemptyPieces.gt_short_thm_main_of_noHne
