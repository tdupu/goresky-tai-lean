import DomainComponents
import GSpinAction
import Grading
import RealSignature
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.Lipschitz
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Generators
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Star

/-!
# `G(ℝ)₊` and the components `𝒟^±` (Lemma 3.1(4))

`latex/real-locus/gt-short.tex`, Lemma `lem:grading`, item `g-plus`:
`G(ℝ)₊ = {g ∈ G(ℝ) : Ns(g) > 0}`, and elements with `Ns < 0` exchange `𝒟^±`.
Here `G(ℝ)` is `RealLocus.GSpin (realFormMtilde D a)` (the workspace definition, over `ℝ`),
acting on the real domain `𝒟` through its adjoint action `adIso`.

## Route (as in the manuscript)

1. A reflection in a vector with `Q̃(u) < 0` preserves `𝒟^±`
   (`reflIso_smul_mem_domainPlus_of_neg`). The orthogonal projection
   `π w = w - (polar(u, w) / 2Q̃(u)) u` to `u^⊥` satisfies `Q̃(π w) ≥ Q̃(w)` because
   `Q̃(u) < 0`, so it maps a positive frame to a positive frame lying in `u^⊥`; that oriented
   plane is fixed by `r_u`, and an isometry fixing a point of `𝒟` preserves `𝒟^+`.
   A reflection in a positive vector exchanges `𝒟^±` (`DomainComponents`).
2. Every `g ∈ GSpin` is a product `ι u₁ ⋯ ι u_k` of anisotropic vectors
   (`exists_list_of_mem_GSpin`). This is imported from Tau Ceti, not boxed: our `GSpin` is Tau
   Ceti's `specialCliffordGroup` (`GSpin_eq_specialCliffordGroup`, via
   `mem_specialCliffordGroup_iff_conj`), which for a nondegenerate form equals `gSpinGroup`
   (`specialCliffordGroup_eq_gSpinGroup`), the even part of the Lipschitz group, whose elements
   are products of vectors (`mem_lipschitzGroup_iff_exists_list`). Scalars are absorbed in the
   vectors, so no separate `λ` appears. Since `g` is even, `k` is even (`even_length_of_mem_GSpin`).
3. `g ι(m) g⁻¹ = ι(r_{u₁} ⋯ r_{u_k} m)` (`involute_prod_mul_ι`, the twisted form, and
   `involute g = g`), so `Ad g = r_{u₁} ⋯ r_{u_k}` (`adIso_eq_prod_reflIso`), and
   `Ns(g) = g g^* = ∏ Q̃(uᵢ)` (`prod_mul_reverse_prod`). Counting factors with `Q̃(uᵢ) > 0`
   (`prod_reflIso_smul_mem_domainPlus_iff`) and using `k` even gives the result.

`Ns(g)` is a real scalar: `Ns_eq_algebraMap_realNs`, where `realNs` is Tau Ceti's `gSpinNorm`
transported along `GSpin = gSpinGroup` (Clifford conjugation equals reversion on even elements).

## Main declarations

* `adIso`: `GSpin Q →* isometryGroup Q`, the adjoint action on `M̃_ℝ`.
* `realNs`, `Ns_eq_algebraMap_realNs`: the real spinor norm and the Knus scalar fact.
* `reflIso_smul_mem_domainPlus_iff`: `r_u` preserves `𝒟^+` iff `Q̃(u) < 0`.
* `adIso_smul_mem_domainPlus_iff`: `g x ∈ 𝒟^+ ↔ (x ∈ 𝒟^+ ↔ Ns(g) > 0)`.
* `GPlus`, `mem_GPlus_iff`, `GPlus_eq_comap_plusStabilizer`: `G(ℝ)₊ := {Ns > 0}` is the
  stabiliser of `𝒟^+`.
* `adIso_smul_mem_domainPlus_iff_of_neg`: `Ns(g) < 0` exchanges `𝒟^±`.
-/

namespace RealLocus

open CliffordAlgebra OrientedPositivePlanes QuadraticMap

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-! ### Reflections as isometries -/

/-- The reflection in `u` as an element of `isometryGroup Q` (the identity if `Q u = 0`). -/
noncomputable def reflIso (u : V) : isometryGroup Q :=
  if h : Q u = 0 then 1 else
    letI : Invertible (Q u) := invertibleOfNonzero h
    reflectionIso Q u

theorem reflIso_apply {u : V} (hu : Q u ≠ 0) (w : V) :
    (reflIso Q u : V ≃ₗ[ℝ] V) w = w - ((Q u)⁻¹ * polar Q u w) • u := by
  let _ : Invertible (Q u) := invertibleOfNonzero hu
  rw [reflIso, dite_cond_eq_false (eq_false hu)]
  show TauCeti.QuadraticMap.reflection Q u w = _
  rw [TauCeti.QuadraticMap.reflection_apply, invOf_eq_inv]

theorem coe_isometry_mul_apply (g h : isometryGroup Q) (w : V) :
    ((g * h : isometryGroup Q) : V ≃ₗ[ℝ] V) w =
      (g : V ≃ₗ[ℝ] V) ((h : V ≃ₗ[ℝ] V) w) := rfl

/-! ### The adjoint action as isometries -/

theorem orthogonalGroup_le_isometryGroup :
    TauCeti.QuadraticMap.orthogonalGroup Q ≤ isometryGroup Q := fun _ hf =>
  (mem_isometryGroup Q).mpr (TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp hf)

/-- `Ad : GSpin(Q) → O(Q)`, landing in the isometry group acting on oriented planes. -/
noncomputable def adIso : GSpin Q →* isometryGroup Q :=
  (Subgroup.inclusion (orthogonalGroup_le_isometryGroup Q)).comp (gspinToOrthogonal Q)

theorem adIso_apply (g : GSpin Q) (v : V) :
    ((adIso Q g : isometryGroup Q) : V ≃ₗ[ℝ] V) v = vectorAdjointLinear Q g v := rfl

/-! ### Clifford identities for products of vectors -/

/-- `-(u w) = r_u(w) u` in the Clifford algebra, for `Q u ≠ 0`. -/
theorem neg_ι_mul_ι {u : V} (hu : Q u ≠ 0) (w : V) :
    -(ι Q u * ι Q w) = ι Q ((reflIso Q u : V ≃ₗ[ℝ] V) w) * ι Q u := by
  have h := ι_mul_ι_add_swap (Q := Q) u w
  rw [reflIso_apply Q hu, map_sub, map_smul, sub_mul, smul_mul_assoc, ι_sq_scalar,
    Algebra.smul_def, ← (algebraMap ℝ (CliffordAlgebra Q)).map_mul, eq_sub_of_add_eq h]
  have hc : (Q u)⁻¹ * polar Q u w * Q u = polar Q u w := by field_simp
  rw [hc]
  abel

/-- Twisted conjugation by a product of anisotropic vectors is the product of reflections:
`α(u₁⋯u_k) ι(m) = ι(r_{u₁}⋯r_{u_k} m) u₁⋯u_k`. -/
theorem involute_prod_mul_ι (l : List V) (hl : ∀ u ∈ l, Q u ≠ 0) (m : V) :
    involute (l.map (ι Q)).prod * ι Q m =
      ι Q ((((l.map (reflIso Q)).prod : isometryGroup Q) : V ≃ₗ[ℝ] V) m) *
        (l.map (ι Q)).prod := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have hu : Q u ≠ 0 := hl u List.mem_cons_self
    have ih' := ih (fun v hv => hl v (List.mem_cons_of_mem u hv))
    simp only [List.map_cons, List.prod_cons, map_mul, involute_ι]
    rw [coe_isometry_mul_apply, mul_assoc, ih', ← mul_assoc, neg_mul,
      neg_ι_mul_ι Q hu, mul_assoc]

/-- `(u₁⋯u_k)(u₁⋯u_k)^* = ∏ Q(uᵢ)`, with `^*` the reversion. -/
theorem prod_mul_reverse_prod (l : List V) :
    (l.map (ι Q)).prod * reverse (l.map (ι Q)).prod =
      algebraMap ℝ (CliffordAlgebra Q) (l.map Q).prod := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.prod_cons, reverse.map_mul, reverse_ι]
    calc ι Q u * (l.map (ι Q)).prod * (reverse (l.map (ι Q)).prod * ι Q u)
        = ι Q u * ((l.map (ι Q)).prod * reverse (l.map (ι Q)).prod) * ι Q u := by
          simp only [mul_assoc]
      _ = algebraMap ℝ _ (l.map Q).prod * (ι Q u * ι Q u) := by
          rw [ih, ← Algebra.commutes, mul_assoc]
      _ = algebraMap ℝ _ (Q u * (l.map Q).prod) := by
          rw [ι_sq_scalar, ← map_mul, mul_comm]

theorem prod_map_neg (l : List V) :
    (l.map fun u => -Q u).prod = (-1) ^ l.length * (l.map Q).prod := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
    ring

theorem prod_ne_zero_of_forall (l : List V) (hl : ∀ u ∈ l, Q u ≠ 0) :
    (l.map Q).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (hl u List.mem_cons_self)
      (ih fun v hv => hl v (List.mem_cons_of_mem u hv))

/-! ### `GSpin` is generated by vectors (imported from Tau Ceti) -/

/-- The workspace `GSpin` is Tau Ceti's `specialCliffordGroup` (over any commutative ring). -/
theorem GSpin_eq_specialCliffordGroup : GSpin Q = specialCliffordGroup Q := by
  ext g
  rw [mem_specialCliffordGroup_iff_conj]
  constructor
  · rintro ⟨he, -, hf, hb⟩
    refine ⟨he, fun m => hf _ ⟨m, rfl⟩, fun m => ?_⟩
    have := hb _ ⟨m, rfl⟩
    simpa [cliffordAdjoint] using this
  · rintro ⟨he, hf, hb⟩
    have hinv : ((g⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q :=
      (mem_evenUnits_iff Q).mp (inv_mem ((mem_evenUnits_iff Q).mpr he))
    refine ⟨he, hinv, ?_, ?_⟩
    · rintro _ ⟨m, rfl⟩
      exact hf m
    · rintro _ ⟨m, rfl⟩
      simpa [cliffordAdjoint] using hb m

variable [FiniteDimensional ℝ V]

/-- For a nondegenerate form taking a nonzero value, `GSpin` is Tau Ceti's `gSpinGroup`. -/
theorem GSpin_eq_gSpinGroup (hQ : Q.Nondegenerate) (hv : ∃ v, IsUnit (Q v)) :
    GSpin Q = gSpinGroup Q := by
  rw [GSpin_eq_specialCliffordGroup, specialCliffordGroup_eq_gSpinGroup hQ hv]

/-- **Every element of `GSpin` is a product of anisotropic vectors** (Tau Ceti:
`specialCliffordGroup_eq_gSpinGroup`, `mem_lipschitzGroup_iff_exists_list`). -/
theorem exists_list_of_mem_GSpin (hQ : Q.Nondegenerate) (hv : ∃ v, IsUnit (Q v))
    (g : GSpin Q) :
    ∃ l : List V, (∀ u ∈ l, Q u ≠ 0) ∧
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  have hg : (g : (CliffordAlgebra Q)ˣ) ∈ gSpinGroup Q := GSpin_eq_gSpinGroup Q hQ hv ▸ g.2
  obtain ⟨l, hl, hx⟩ := mem_lipschitzGroup_iff_exists_list.mp (mem_gSpinGroup_iff.mp hg).1
  exact ⟨l, fun u hu => isUnit_iff_ne_zero.mp (hl u hu), hx⟩

omit [FiniteDimensional ℝ V] in
theorem involute_GSpin (g : GSpin Q) :
    involute ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  apply involute_eq_of_mem_even
  rw [← even_toSubmodule]
  exact g.2.1

omit [FiniteDimensional ℝ V] in
theorem coe_GSpin_ne_zero (g : GSpin Q) :
    ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ≠ 0 := by
  intro h0
  have h1 : (1 : CliffordAlgebra Q) = 0 := by
    rw [← Units.mul_inv (g : (CliffordAlgebra Q)ˣ), h0, zero_mul]
  have : algebraMap ℝ (CliffordAlgebra Q) 1 = algebraMap ℝ (CliffordAlgebra Q) 0 := by
    rw [map_one, map_zero, h1]
  exact one_ne_zero (algebraMap_injective Q this)

omit [FiniteDimensional ℝ V] in
/-- A product of vectors equal to an element of `GSpin` has even length. -/
theorem even_length_of_mem_GSpin (g : GSpin Q) (l : List V)
    (hx : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (ι Q)).prod) :
    Even l.length := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have h := involute_GSpin Q g
  rw [hx, involute_prod_map_ι, hodd.neg_one_pow, neg_one_smul] at h
  have h2 : (2 : ℝ) • (l.map (ι Q)).prod = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact coe_GSpin_ne_zero Q g (hx.trans ((smul_eq_zero.mp h2).resolve_left two_ne_zero))

omit [FiniteDimensional ℝ V] in
/-- `Ad(u₁⋯u_k) = r_{u₁}⋯r_{u_k}` for `g = u₁⋯u_k ∈ GSpin`. -/
theorem adIso_eq_prod_reflIso (g : GSpin Q) (l : List V) (hl : ∀ u ∈ l, Q u ≠ 0)
    (hx : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (ι Q)).prod) :
    adIso Q g = (l.map (reflIso Q)).prod := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro m
  rw [adIso_apply]
  apply ι_injective Q
  rw [ι_vectorAdjointLinear]
  have h := involute_prod_mul_ι Q l hl m
  rw [← hx, involute_GSpin] at h
  change ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q m *
    (((g⁻¹ : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = _
  rw [h, mul_assoc]
  change _ * ((g : (CliffordAlgebra Q)ˣ) * (g : (CliffordAlgebra Q)ˣ)⁻¹ :
    (CliffordAlgebra Q)ˣ).val = _
  rw [mul_inv_cancel, Units.val_one, mul_one]

/-! ### The real spinor norm -/

variable {Q}

/-- The spinor norm `Ns : GSpin(Q) → ℝˣ`: Tau Ceti's `gSpinNorm` along `GSpin = gSpinGroup`. -/
noncomputable def realNs (hQ : Q.Nondegenerate) (hv : ∃ v, IsUnit (Q v)) : GSpin Q →* ℝˣ :=
  (gSpinNorm Q).comp (MulEquiv.subgroupCongr (GSpin_eq_gSpinGroup Q hQ hv)).toMonoidHom

/-- **`Ns(g) = g g^*` is a real scalar** on `GSpin` (Knus, Ch. IV). -/
theorem Ns_eq_algebraMap_realNs (hQ : Q.Nondegenerate) (hv : ∃ v, IsUnit (Q v))
    (g : GSpin Q) :
    Grading.Ns Q ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      algebraMap ℝ (CliffordAlgebra Q) (realNs hQ hv g : ℝ) := by
  have h := self_mul_star_eq_algebraMap_gSpinNorm Q
    (MulEquiv.subgroupCongr (GSpin_eq_gSpinGroup Q hQ hv) g)
  rw [star_def] at h
  change ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
    reverse (involute ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) = _ at h
  rw [involute_GSpin] at h
  exact h

/-- `Ns(u₁⋯u_k) = ∏ Q(uᵢ)`. -/
theorem realNs_eq_prod (hQ : Q.Nondegenerate) (hv : ∃ v, IsUnit (Q v)) (g : GSpin Q)
    (l : List V) (hx : ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (l.map (ι Q)).prod) :
    (realNs hQ hv g : ℝ) = (l.map Q).prod := by
  apply algebraMap_injective Q
  rw [← Ns_eq_algebraMap_realNs, Grading.Ns, hx, prod_mul_reverse_prod]

end Generic

namespace Concrete

open QuadraticMap

variable (D : Datum) (a : ℚ)

/-! ### Reflections and the components -/

/-- The projection `π w = w - (polar(u, w) / 2Q̃(u)) u` to `u^⊥`. -/
noncomputable def perpProj (u w : RealMtilde D) : RealMtilde D :=
  w - (polar (realFormMtilde D a) u w / (2 * realFormMtilde D a u)) • u

theorem perpProj_combo (u : RealMtilde D) (s r : ℝ) (w₁ w₂ : RealMtilde D) :
    perpProj D a u (s • w₁ + r • w₂) = s • perpProj D a u w₁ + r • perpProj D a u w₂ := by
  simp only [perpProj, polar_add_right, polar_smul_right, smul_eq_mul]
  module

theorem polar_perpProj {u : RealMtilde D} (hu : realFormMtilde D a u ≠ 0) (w : RealMtilde D) :
    polar (realFormMtilde D a) u (perpProj D a u w) = 0 := by
  rw [perpProj, polar_sub_right, polar_smul_right, polar_self, two_nsmul, smul_eq_mul]
  field_simp
  ring

theorem quad_sub_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (w u : V) (c : ℝ) : Q (w - c • u) = Q w - c * polar Q u w + c ^ 2 * Q u := by
  have h3 : polar Q w ((-c) • u) = Q (w + (-c) • u) - Q w - Q ((-c) • u) := rfl
  rw [polar_smul_right, polar_comm, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul] at h3
  rw [sub_eq_add_neg, ← neg_smul]
  linear_combination -h3

/-- For `Q̃(u) < 0` the projection does not decrease `Q̃`. -/
theorem le_realFormMtilde_perpProj {u : RealMtilde D} (hu : realFormMtilde D a u < 0)
    (w : RealMtilde D) :
    realFormMtilde D a w ≤ realFormMtilde D a (perpProj D a u w) := by
  rw [perpProj, quad_sub_smul]
  generalize polar (realFormMtilde D a) u w = P
  generalize realFormMtilde D a u = q at hu ⊢
  have hq : q ≠ 0 := hu.ne
  have key : -(P / (2 * q)) * P + (P / (2 * q)) ^ 2 * q = P ^ 2 / (4 * -q) := by
    field_simp
    ring
  have hnn : 0 ≤ P ^ 2 / (4 * -q) := div_nonneg (sq_nonneg _) (by linarith)
  nlinarith [key, hnn]

/-- A positive frame projected to `u^⊥`, for `Q̃(u) < 0`. -/
noncomputable def perpFrame {u : RealMtilde D} (hu : realFormMtilde D a u < 0)
    (p : PositiveFrame (realFormMtilde D a)) : PositiveFrame (realFormMtilde D a) :=
  ⟨(perpProj D a u p.1.1, perpProj D a u p.1.2), fun s r hsr => by
    show 0 < realFormMtilde D a (s • perpProj D a u p.1.1 + r • perpProj D a u p.1.2)
    rw [← perpProj_combo]
    exact lt_of_lt_of_le (p.2 s r hsr) (le_realFormMtilde_perpProj D a hu _)⟩

theorem reflIso_perpProj {u : RealMtilde D} (hu : realFormMtilde D a u ≠ 0)
    (w : RealMtilde D) :
    (reflIso (realFormMtilde D a) u : RealMtilde D ≃ₗ[ℝ] RealMtilde D) (perpProj D a u w) =
      perpProj D a u w := by
  rw [reflIso_apply _ hu, polar_perpProj D a hu, mul_zero, zero_smul, sub_zero]

/-- An isometry fixing a point of `𝒟` preserves `𝒟^+`. -/
theorem mem_plusStabilizer_of_smul_eq (ha : 0 < a) (g : isometryGroup (realFormMtilde D a))
    (y : RealDomain D a) (hy : g • y = y) : g ∈ plusStabilizer D a := by
  have key : ∀ z : RealDomain D a, g • z = z → z ∈ domainPlus D a → g ∈ plusStabilizer D a := by
    intro z hz hzp
    rcases mapsTo_domainPlus_or_domainMinus D a ha g with h | h
    · exact (mem_plusStabilizer_iff D a g).mpr h
    · exfalso
      have h1 := h z hzp
      rw [hz] at h1
      exact Set.disjoint_left.mp (disjoint_domainPlus_domainMinus D a) hzp h1
  by_cases hyp : y ∈ domainPlus D a
  · exact key y hy hyp
  · refine key (conj _ y) (by rw [← conj_smul, hy]) ((conj_mem_domainPlus_iff D a y).mpr ?_)
    rw [← compl_domainPlus]
    exact hyp

/-- **A reflection in a vector with `Q̃(u) < 0` preserves `𝒟^±`.** -/
theorem reflIso_mem_plusStabilizer_of_neg (ha : 0 < a) {u : RealMtilde D}
    (hu : realFormMtilde D a u < 0) :
    reflIso (realFormMtilde D a) u ∈ plusStabilizer D a := by
  refine mem_plusStabilizer_of_smul_eq D a ha _
    (Quotient.mk'' (perpFrame D a hu (basepointFrame D a ha))) ?_
  rw [smul_mk]
  congr 1
  exact Subtype.ext (Prod.ext (reflIso_perpProj D a hu.ne _) (reflIso_perpProj D a hu.ne _))

theorem reflIso_eq_positiveReflection {u : RealMtilde D} (hu : 0 < realFormMtilde D a u) :
    reflIso (realFormMtilde D a) u = positiveReflection D a u hu := by
  rw [reflIso, dite_cond_eq_false (eq_false hu.ne')]
  rfl

/-- `r_u` preserves `𝒟^+` exactly when `Q̃(u) < 0` (for `Q̃(u) ≠ 0`). -/
theorem reflIso_smul_mem_domainPlus_iff (ha : 0 < a) {u : RealMtilde D}
    (hu : realFormMtilde D a u ≠ 0) (x : RealDomain D a) :
    reflIso (realFormMtilde D a) u • x ∈ domainPlus D a ↔
      (x ∈ domainPlus D a ↔ realFormMtilde D a u < 0) := by
  rcases lt_or_gt_of_ne hu with h | h
  · simp only [h, iff_true]
    exact reflIso_mem_plusStabilizer_of_neg D a ha h x
  · rw [reflIso_eq_positiveReflection D a h, positiveReflection_smul_mem_domainPlus_iff D a ha,
      ← compl_domainPlus]
    simp only [Set.mem_compl_iff, not_lt.mpr h.le, iff_false]

/-- A product of reflections preserves `𝒟^+` iff `∏ (-Q̃(uᵢ)) > 0`, i.e. iff an even number
of the `uᵢ` are positive. -/
theorem prod_reflIso_smul_mem_domainPlus_iff (ha : 0 < a) (l : List (RealMtilde D))
    (hl : ∀ u ∈ l, realFormMtilde D a u ≠ 0) (x : RealDomain D a) :
    (l.map (reflIso (realFormMtilde D a))).prod • x ∈ domainPlus D a ↔
      (x ∈ domainPlus D a ↔ 0 < (l.map fun u => -realFormMtilde D a u).prod) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have hu : realFormMtilde D a u ≠ 0 := hl u List.mem_cons_self
    have hl' : ∀ v ∈ l, realFormMtilde D a v ≠ 0 := fun v hv => hl v (List.mem_cons_of_mem u hv)
    simp only [List.map_cons, List.prod_cons, mul_smul]
    rw [reflIso_smul_mem_domainPlus_iff D a ha hu, ih hl']
    set P := (l.map fun u => -realFormMtilde D a u).prod
    have hP : P ≠ 0 := by
      simp only [P, prod_map_neg]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (prod_ne_zero_of_forall _ l hl')
    rw [mul_pos_iff, neg_pos, neg_lt_zero]
    generalize (x ∈ domainPlus D a) = A
    rcases lt_or_gt_of_ne hu with hq | hq <;> rcases lt_or_gt_of_ne hP with hp | hp <;>
      simp only [hq, hp, not_lt.mpr hq.le, not_lt.mpr hp.le, true_and, and_true, false_and,
        and_false, or_false, false_or, iff_true, iff_false, true_iff, false_iff] <;> tauto

/-! ### Lemma 3.1(4) -/

theorem realFormMtilde_nondegenerate (ha : a ≠ 0) : (realFormMtilde D a).Nondegenerate := by
  have hyz : (linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) :
      QuadraticForm ℝ (ℝ × ℝ)).Nondegenerate := by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxQ, h⟩ := QuadraticMap.mem_radical_iff'.mp hx
    have hy := h (0, 1)
    have hz := h (1, 0)
    change x.1 * x.2 = 0 at hxQ
    simp only [QuadraticMap.linMulLin_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.fst_add, Prod.snd_add, add_zero,
      zero_mul] at hy hz
    have h1 : x.1 = 0 := by nlinarith
    have h2 : x.2 = 0 := by nlinarith
    exact Prod.ext h1 h2
  have hsq : (QuadraticMap.sq : QuadraticForm ℝ ℝ).Nondegenerate := by
    simpa only [one_smul] using
      (QuadraticMap.nondegenerate_smul_sq (one_ne_zero : (1 : ℝ) ≠ 0))
  have hsmall : (realSmallForm D).Nondegenerate :=
    QuadraticMap.nondegenerate_weightedSumSquares_iff.mpr fun i =>
      isRegular_iff_ne_zero.mpr (ne_of_gt (Rat.cast_pos.mpr (D.positive i)))
  have hvn : (realVectorNorm D).Nondegenerate := hsq.prod hsmall
  have hM : (realFormM D).Nondegenerate :=
    hyz.prod ((QuadraticMap.nondegenerate_neg _).mpr hvn)
  exact hM.prod (QuadraticMap.nondegenerate_smul_sq (Rat.cast_ne_zero.mpr ha))

theorem exists_isUnit_realFormMtilde (ha : a ≠ 0) :
    ∃ v, IsUnit (realFormMtilde D a v) :=
  ⟨realE D, by rw [realFormMtilde_e]; exact isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr ha)⟩

/-- The real group `G(ℝ) = GSpin(M̃_a ⊗ ℝ)`. -/
abbrev RealG := GSpin (realFormMtilde D a)

variable {D a}

/-- The real spinor norm on `G(ℝ)` (for `a ≠ 0`). -/
noncomputable def Ns (ha : a ≠ 0) : RealG D a →* ℝˣ :=
  realNs (realFormMtilde_nondegenerate D a ha) (exists_isUnit_realFormMtilde D a ha)

/-- `Ns(g) = g g^*` is the real scalar `Ns ha g`. -/
theorem Ns_spec (ha : a ≠ 0) (g : RealG D a) :
    Grading.Ns (realFormMtilde D a) ((g : (CliffordAlgebra (realFormMtilde D a))ˣ) :
      CliffordAlgebra (realFormMtilde D a)) =
      algebraMap ℝ _ (Ns ha g : ℝ) :=
  Ns_eq_algebraMap_realNs _ _ g

/-- **Lemma 3.1(4), main form**: `g x ∈ 𝒟^+ ↔ (x ∈ 𝒟^+ ↔ Ns(g) > 0)`. -/
theorem adIso_smul_mem_domainPlus_iff (ha : 0 < a) (g : RealG D a) (x : RealDomain D a) :
    adIso _ g • x ∈ domainPlus D a ↔ (x ∈ domainPlus D a ↔ 0 < (Ns ha.ne' g : ℝ)) := by
  obtain ⟨l, hl, hx⟩ := exists_list_of_mem_GSpin _ (realFormMtilde_nondegenerate D a ha.ne')
    (exists_isUnit_realFormMtilde D a ha.ne') g
  rw [adIso_eq_prod_reflIso _ g l hl hx, prod_reflIso_smul_mem_domainPlus_iff D a ha l hl,
    Ns, realNs_eq_prod _ _ g l hx, prod_map_neg,
    (even_length_of_mem_GSpin _ g l hx).neg_one_pow, one_mul]

/-- `G(ℝ)₊ := {g ∈ G(ℝ) : Ns(g) > 0}`. -/
def GPlus (ha : a ≠ 0) : Subgroup (RealG D a) where
  carrier := {g | 0 < (Ns ha g : ℝ)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    show 0 < ((Ns ha (g * h) : ℝˣ) : ℝ)
    rw [map_mul, Units.val_mul]
    exact mul_pos hg hh
  inv_mem' {g} hg := by
    show 0 < ((Ns ha g⁻¹ : ℝˣ) : ℝ)
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hg

theorem mem_GPlus_iff' (ha : a ≠ 0) (g : RealG D a) : g ∈ GPlus ha ↔ 0 < (Ns ha g : ℝ) :=
  Iff.rfl

/-- **Lemma 3.1(4)**: `g ∈ G(ℝ)₊` iff `g` preserves `𝒟^+`. -/
theorem mem_GPlus_iff (ha : 0 < a) (g : RealG D a) :
    g ∈ GPlus ha.ne' ↔ ∀ x, adIso _ g • x ∈ domainPlus D a ↔ x ∈ domainPlus D a := by
  rw [mem_GPlus_iff']
  constructor
  · intro h x
    rw [adIso_smul_mem_domainPlus_iff ha]
    simp [h]
  · intro h
    have h1 := (h (domainBasepoint D a ha)).mpr (domainBasepoint_mem D a ha)
    rw [adIso_smul_mem_domainPlus_iff ha] at h1
    exact h1.mp (domainBasepoint_mem D a ha)

/-- **`G(ℝ)₊` is the stabiliser of `𝒟^+`** under the adjoint action. -/
theorem GPlus_eq_comap_plusStabilizer (ha : 0 < a) :
    GPlus ha.ne' = (plusStabilizer D a).comap (adIso (realFormMtilde D a)) := by
  ext g
  rw [mem_GPlus_iff ha, Subgroup.mem_comap]
  rfl

/-- **Lemma 3.1(4)**: elements with `Ns(g) < 0` exchange `𝒟^±`. -/
theorem adIso_smul_mem_domainPlus_iff_of_neg (ha : 0 < a) (g : RealG D a)
    (hg : (Ns ha.ne' g : ℝ) < 0) (x : RealDomain D a) :
    adIso _ g • x ∈ domainPlus D a ↔ x ∈ domainMinus D a := by
  rw [adIso_smul_mem_domainPlus_iff ha, ← compl_domainPlus]
  simp only [Set.mem_compl_iff, not_lt.mpr hg.le, iff_false]

theorem adIso_smul_mem_domainMinus_iff_of_neg (ha : 0 < a) (g : RealG D a)
    (hg : (Ns ha.ne' g : ℝ) < 0) (x : RealDomain D a) :
    adIso _ g • x ∈ domainMinus D a ↔ x ∈ domainPlus D a := by
  rw [← compl_domainPlus, Set.mem_compl_iff, adIso_smul_mem_domainPlus_iff_of_neg ha g hg,
    ← compl_domainPlus, Set.mem_compl_iff, not_not]

end Concrete

end RealLocus

#print axioms RealLocus.exists_list_of_mem_GSpin
#print axioms RealLocus.adIso_eq_prod_reflIso
#print axioms RealLocus.Ns_eq_algebraMap_realNs
#print axioms RealLocus.Concrete.reflIso_mem_plusStabilizer_of_neg
#print axioms RealLocus.Concrete.reflIso_smul_mem_domainPlus_iff
#print axioms RealLocus.Concrete.adIso_smul_mem_domainPlus_iff
#print axioms RealLocus.Concrete.mem_GPlus_iff
#print axioms RealLocus.Concrete.GPlus_eq_comap_plusStabilizer
#print axioms RealLocus.Concrete.adIso_smul_mem_domainPlus_iff_of_neg
