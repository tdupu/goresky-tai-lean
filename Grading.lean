import GSpinAction
import Reflection
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# The grading by the distinguished vector `e`

This file formalizes `latex/real-locus/gt-short.tex`, Lemma `lem:grading`,
items (1)–(3). Item (4) (signs of `Ns` and the components `𝒟^±`) is not
treated here.

Conventions follow `GSpinGroup.lean`: `C̄(V)` is Mathlib's `CliffordAlgebra Q`,
in which `ι v * ι v = Q v`, and `GSpin` is the subgroup of Clifford units
that are even (with even inverse) and conjugate the vectors onto themselves.

We work over a field `K` with `2` invertible, with `M` an arbitrary quadratic
space `(V, Q)` and `M̃ = M ⊥ K e` with `Q̃(m, t) = Q(m) + a t²`, `a ≠ 0`.
The map `C̄(M) → C̄(M̃)` is the one induced by the isometric inclusion
`m ↦ (m, 0)`; it is injective (Tau Ceti `CliffordAlgebra.map_inl_injective`).
The concrete corollaries at the end specialize to `formMtilde D a` from
`QuadraticSpace.lean` and use `reflectE` from `Reflection.lean`.

## Main results

* (1) `evenOdd_zero_eq_sup`, `disjoint_evenM_oddMe`, `adE_of_mem_evenM`,
  `adE_of_mem_oddMe`.
* (2) `adE_adE`, `conjE_mem_GSpin`, `conjEHom`, `conjEHom_conjEHom`,
  `Ns_adE`, `Ns_adE_of_scalar`, `adE_ι` and the concrete `adE_ι_eq_neg_reflectE`.
* (3) `conjE_eq_self_iff_mem_evenM`, `fixed_eq_evenM`, `fixed_eq_map_GSpin`,
  `unitsMapJ_injective`.
-/

namespace RealLocus.Grading

open CliffordAlgebra QuadraticMap

variable {K : Type*} [Field K]
  {V : Type*} [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) (a : K)

/-- `Q̃(m, t) = Q(m) + a t²` on `M̃ = M × K`. -/
abbrev Qt : QuadraticForm K (V × K) := Q.prod (a • (sq : QuadraticForm K K))

/-- The algebra map `C̄(M) → C̄(M̃)` induced by `m ↦ (m, 0)`. -/
noncomputable abbrev j : CliffordAlgebra Q →ₐ[K] CliffordAlgebra (Qt Q a) :=
  map (QuadraticMap.Isometry.inl Q (a • (sq : QuadraticForm K K)))

/-- The distinguished vector `e = (0, 1)` inside `C̄(M̃)`. -/
noncomputable def eC : CliffordAlgebra (Qt Q a) := ι (Qt Q a) (0, 1)

theorem j_ι (m : V) : j Q a (ι Q m) = ι (Qt Q a) (m, 0) := by
  simp [j, map_apply_ι]

theorem j_injective [Invertible (2 : K)] : Function.Injective (j Q a) :=
  map_inl_injective Q (a • (sq : QuadraticForm K K))

theorem eC_mul_eC : eC Q a * eC Q a = algebraMap K _ a := by
  rw [eC, ι_sq_scalar]
  simp [QuadraticMap.prod_apply]

theorem eC_mem_odd : eC Q a ∈ evenOdd (Qt Q a) 1 := ι_mem_evenOdd_one _ _

theorem ι_pair (m : V) (t : K) :
    ι (Qt Q a) (m, t) = j Q a (ι Q m) + t • eC Q a := by
  rw [j_ι, eC, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem eC_mul_ι_inl (m : V) :
    eC Q a * ι (Qt Q a) (m, 0) = -(ι (Qt Q a) (m, 0) * eC Q a) :=
  ι_mul_ι_comm_of_isOrtho (QuadraticMap.IsOrtho.inr_inl m 1)

/-- `e x = x̂ e` for `x ∈ C̄(M)`, where `x̂` is the grade involution. -/
theorem eC_mul_j (x : CliffordAlgebra Q) :
    eC Q a * j Q a x = j Q a (involute x) * eC Q a := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι m => rw [involute_ι, map_neg, j_ι, eC_mul_ι_inl, neg_mul]
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, map_add, mul_add, hx, hy, add_mul]

theorem eC_mul_j_of_even {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) :
    eC Q a * j Q a x = j Q a x * eC Q a := by
  rw [eC_mul_j, involute_eq_of_mem_even hx]

theorem eC_mul_j_of_odd {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 1) :
    eC Q a * j Q a x = -(j Q a x * eC Q a) := by
  rw [eC_mul_j, involute_eq_of_mem_odd hx, map_neg, neg_mul]

theorem j_mem_evenOdd_zero {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) :
    j Q a x ∈ evenOdd (Qt Q a) 0 :=
  map_mem_even _ hx

theorem j_mem_evenOdd_one {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 1) :
    j Q a x ∈ evenOdd (Qt Q a) 1 := by
  induction x, hx using CliffordAlgebra.odd_induction with
  | ι v => rw [map_apply_ι]; exact ι_mem_evenOdd_one _ _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    rw [map_mul, map_mul, map_apply_ι, map_apply_ι]
    simpa only [zero_add] using
      SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero (Qt Q a) _ _) hx

/-! ### The unit `e` and `Ad(e)` -/

variable {a}

/-- `e` as a unit, with inverse `e / a`. -/
noncomputable def eU (ha : a ≠ 0) : (CliffordAlgebra (Qt Q a))ˣ where
  val := eC Q a
  inv := a⁻¹ • eC Q a
  val_inv := by
    rw [mul_smul_comm, eC_mul_eC, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ ha, one_smul]
  inv_val := by
    rw [smul_mul_assoc, eC_mul_eC, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel₀ ha, one_smul]

theorem coe_eU (ha : a ≠ 0) : ((eU Q ha : (CliffordAlgebra (Qt Q a))ˣ) :
    CliffordAlgebra (Qt Q a)) = eC Q a := rfl

theorem coe_eU_inv (ha : a ≠ 0) : (((eU Q ha)⁻¹ : (CliffordAlgebra (Qt Q a))ˣ) :
    CliffordAlgebra (Qt Q a)) = a⁻¹ • eC Q a := rfl

/-- `Ad(e) x = e x e⁻¹`. -/
noncomputable def adE (ha : a ≠ 0) (x : CliffordAlgebra (Qt Q a)) :
    CliffordAlgebra (Qt Q a) :=
  cliffordAdjoint (Qt Q a) (eU Q ha) x

theorem adE_mul (ha : a ≠ 0) (x y : CliffordAlgebra (Qt Q a)) :
    adE Q ha (x * y) = adE Q ha x * adE Q ha y :=
  cliffordAdjoint_mul_arg _ _ _ _

theorem adE_add (ha : a ≠ 0) (x y : CliffordAlgebra (Qt Q a)) :
    adE Q ha (x + y) = adE Q ha x + adE Q ha y := by
  simp [adE, cliffordAdjoint, mul_add, add_mul]

theorem adE_neg (ha : a ≠ 0) (x : CliffordAlgebra (Qt Q a)) :
    adE Q ha (-x) = -adE Q ha x := by
  simp [adE, cliffordAdjoint]

theorem adE_smul (ha : a ≠ 0) (r : K) (x : CliffordAlgebra (Qt Q a)) :
    adE Q ha (r • x) = r • adE Q ha x := by
  simp [adE, cliffordAdjoint]

theorem adE_j (ha : a ≠ 0) (x : CliffordAlgebra Q) :
    adE Q ha (j Q a x) = j Q a (involute x) := by
  rw [adE, cliffordAdjoint, coe_eU, eC_mul_j, mul_assoc, ← coe_eU Q ha, Units.mul_inv,
    mul_one]

theorem adE_eC (ha : a ≠ 0) : adE Q ha (eC Q a) = eC Q a := by
  rw [adE, cliffordAdjoint, ← coe_eU Q ha, Units.mul_inv_cancel_right]

/-- On `M̃`, `Ad(e)(m, t) = (-m, t)`. -/
theorem adE_ι (ha : a ≠ 0) (m : V) (t : K) :
    adE Q ha (ι (Qt Q a) (m, t)) = ι (Qt Q a) (-m, t) := by
  rw [ι_pair, ι_pair, adE_add, adE_smul, adE_j, adE_eC, involute_ι]
  simp

/-- `Ad(e)` is an involution. -/
theorem adE_adE (ha : a ≠ 0) (x : CliffordAlgebra (Qt Q a)) :
    adE Q ha (adE Q ha x) = x := by
  unfold adE
  rw [← cliffordAdjoint_mul]
  have hc : ((eU Q ha * eU Q ha : (CliffordAlgebra (Qt Q a))ˣ) :
      CliffordAlgebra (Qt Q a)) = algebraMap K _ a := by
    rw [Units.val_mul, coe_eU, eC_mul_eC]
  have hcomm : ((eU Q ha * eU Q ha : (CliffordAlgebra (Qt Q a))ˣ) :
      CliffordAlgebra (Qt Q a)) * x = x * ((eU Q ha * eU Q ha : (CliffordAlgebra (Qt Q a))ˣ) :
      CliffordAlgebra (Qt Q a)) := by
    rw [hc, Algebra.commutes]
  rw [cliffordAdjoint, hcomm, Units.mul_inv_cancel_right]

/-! ### Item (1): `C̄⁺(M̃) = C̄⁺(M) ⊕ C̄⁻(M) e` -/

variable (a)

/-- The image of `C̄^n(M)` in `C̄(M̃)`, for a parity `n`. -/
noncomputable def P (n : ZMod 2) : Submodule K (CliffordAlgebra (Qt Q a)) :=
  (evenOdd Q n).map (j Q a).toLinearMap

/-- `C̄⁺(M)` inside `C̄(M̃)`. -/
noncomputable abbrev evenM : Submodule K (CliffordAlgebra (Qt Q a)) := P Q a 0

/-- `C̄^n(M) e` inside `C̄(M̃)`. -/
noncomputable def Pe (n : ZMod 2) : Submodule K (CliffordAlgebra (Qt Q a)) :=
  (P Q a n).map (LinearMap.mulRight K (eC Q a))

/-- `C̄⁻(M) e` inside `C̄(M̃)`. -/
noncomputable abbrev oddMe : Submodule K (CliffordAlgebra (Qt Q a)) := Pe Q a 1

theorem j_mem_P {n : ZMod 2} {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q n) :
    j Q a x ∈ P Q a n :=
  Submodule.mem_map_of_mem hx

theorem j_mul_eC_mem_Pe {n : ZMod 2} {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q n) :
    j Q a x * eC Q a ∈ Pe Q a n :=
  Submodule.mem_map_of_mem (j_mem_P Q a hx)

/-- `T n = C̄^n(M) ⊕ C̄^{n+1}(M) e`. -/
noncomputable def T (n : ZMod 2) : Submodule K (CliffordAlgebra (Qt Q a)) :=
  P Q a n ⊔ Pe Q a (n + 1)

theorem two_eq_zero_zmod : (1 + 1 : ZMod 2) = 0 := rfl

theorem add_one_add_one (n : ZMod 2) : n + 1 + 1 = n := by
  rw [add_assoc, two_eq_zero_zmod, add_zero]

theorem involute_mem {n : ZMod 2} {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q n) :
    involute x ∈ evenOdd Q n :=
  (involute_mem_evenOdd_iff Q).2 hx

/-- Left multiplication by a vector of `M̃` maps `T n` into `T (n + 1)`. -/
theorem ι_mul_mem_T (v : V × K) {n : ZMod 2} {x : CliffordAlgebra (Qt Q a)}
    (hx : x ∈ T Q a n) : ι (Qt Q a) v * x ∈ T Q a (n + 1) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y', hy', rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨z₀, hz₀, rfl⟩ := Submodule.mem_map.1 hz
  obtain ⟨z', hz', rfl⟩ := Submodule.mem_map.1 hz₀
  obtain ⟨m, t⟩ := v
  simp only [AlgHom.toLinearMap_apply, LinearMap.mulRight_apply]
  rw [ι_pair, add_mul, mul_add, mul_add]
  have h1 : j Q a (ι Q m) * j Q a y' ∈ P Q a (n + 1) := by
    rw [← map_mul]
    apply j_mem_P
    rw [add_comm]
    exact SetLike.mul_mem_graded (ι_mem_evenOdd_one Q m) hy'
  have h2 : t • eC Q a * j Q a y' ∈ Pe Q a (n + 1 + 1) := by
    rw [smul_mul_assoc, eC_mul_j, add_one_add_one]
    exact Submodule.smul_mem _ _ (j_mul_eC_mem_Pe Q a (involute_mem Q hy'))
  have h3 : j Q a (ι Q m) * (j Q a z' * eC Q a) ∈ Pe Q a (n + 1 + 1) := by
    rw [← mul_assoc, ← map_mul]
    apply j_mul_eC_mem_Pe
    have := SetLike.mul_mem_graded (ι_mem_evenOdd_one Q m) hz'
    rwa [add_comm (1 : ZMod 2)] at this
  have h4 : t • eC Q a * (j Q a z' * eC Q a) ∈ P Q a (n + 1) := by
    rw [smul_mul_assoc, ← mul_assoc, eC_mul_j, mul_assoc, eC_mul_eC, ← Algebra.commutes,
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (j_mem_P Q a (involute_mem Q hz')))
  have hP : P Q a (n + 1) ≤ T Q a (n + 1) := le_sup_left
  have hPe : Pe Q a (n + 1 + 1) ≤ T Q a (n + 1) := le_sup_right
  exact Submodule.add_mem _ (Submodule.add_mem _ (hP h1) (hPe h3))
    (Submodule.add_mem _ (hPe h2) (hP h4))

theorem P_le_evenOdd (n : ZMod 2) : P Q a n ≤ evenOdd (Qt Q a) n := by
  rintro _ ⟨x, hx, rfl⟩
  have hn : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  obtain rfl | rfl := hn n
  · exact j_mem_evenOdd_zero Q a hx
  · exact j_mem_evenOdd_one Q a hx

theorem Pe_le_evenOdd (n : ZMod 2) : Pe Q a n ≤ evenOdd (Qt Q a) (n + 1) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact SetLike.mul_mem_graded (P_le_evenOdd Q a n ⟨x, hx, rfl⟩) (eC_mem_odd Q a)

/-- `lem:grading`(1), sum: `C̄⁺(M̃) = C̄⁺(M) + C̄⁻(M) e`. -/
theorem evenOdd_zero_eq_sup :
    evenOdd (Qt Q a) 0 = evenM Q a ⊔ oddMe Q a := by
  apply le_antisymm
  · intro x hx
    change x ∈ T Q a 0
    induction x, hx using CliffordAlgebra.even_induction with
    | algebraMap r =>
      apply Submodule.mem_sup_left
      rw [← (j Q a).commutes r]
      exact j_mem_P Q a (SetLike.algebraMap_mem_graded _ r)
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | ι_mul_ι_mul m₁ m₂ x _ hx =>
      rw [mul_assoc]
      have := ι_mul_mem_T Q a m₁ (ι_mul_mem_T Q a m₂ hx)
      rwa [add_one_add_one] at this
  · apply sup_le (P_le_evenOdd Q a 0)
    simpa [two_eq_zero_zmod] using Pe_le_evenOdd Q a 1

variable {a}

/-- `lem:grading`(1): `Ad(e) = +1` on `C̄⁺(M)`. -/
theorem adE_of_mem_evenM (ha : a ≠ 0) {x : CliffordAlgebra (Qt Q a)}
    (hx : x ∈ evenM Q a) : adE Q ha x = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  simp only [AlgHom.toLinearMap_apply]
  rw [adE_j, involute_eq_of_mem_even hy]

/-- `lem:grading`(1): `Ad(e) = -1` on `C̄⁻(M) e`. -/
theorem adE_of_mem_oddMe (ha : a ≠ 0) {x : CliffordAlgebra (Qt Q a)}
    (hx : x ∈ oddMe Q a) : adE Q ha x = -x := by
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
  simp only [AlgHom.toLinearMap_apply, LinearMap.mulRight_apply]
  rw [adE_mul, adE_j, adE_eC, involute_eq_of_mem_odd hy, map_neg, neg_mul]

theorem eq_zero_of_eq_neg' {W : Type*} [AddCommGroup W] [Module K W]
    (h2 : (2 : K) ≠ 0) {x : W} (hx : x = -x) : x = 0 := by
  have h : (2 : K) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hx]
    exact add_neg_cancel x
  rcases smul_eq_zero.1 h with h' | h'
  · exact absurd h' h2
  · exact h'

theorem two_ne_zero_K [Invertible (2 : K)] : (2 : K) ≠ 0 := Invertible.ne_zero (2 : K)

/-- `lem:grading`(1), directness: `C̄⁺(M) ∩ C̄⁻(M) e = 0`. -/
theorem disjoint_evenM_oddMe [Invertible (2 : K)] (ha : a ≠ 0) : Disjoint (evenM Q a) (oddMe Q a) := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 := adE_of_mem_evenM Q ha hx
  rw [adE_of_mem_oddMe Q ha hx'] at h1
  exact eq_zero_of_eq_neg' (two_ne_zero_K (K := K)) h1.symm

/-! ### Item (2): `Ad(e)` on `GSpin(M̃)` -/

theorem adE_mem_evenOdd_zero (ha : a ≠ 0) {x : CliffordAlgebra (Qt Q a)}
    (hx : x ∈ evenOdd (Qt Q a) 0) : adE Q ha x ∈ evenOdd (Qt Q a) 0 := by
  rw [evenOdd_zero_eq_sup] at hx ⊢
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [adE_add, adE_of_mem_evenM Q ha hy, adE_of_mem_oddMe Q ha hz]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hy)
    (Submodule.mem_sup_right (Submodule.neg_mem _ hz))

theorem adE_mem_range_ι (ha : a ≠ 0) {x : CliffordAlgebra (Qt Q a)}
    (hx : x ∈ LinearMap.range (ι (Qt Q a))) : adE Q ha x ∈ LinearMap.range (ι (Qt Q a)) := by
  obtain ⟨⟨m, t⟩, rfl⟩ := hx
  rw [adE_ι]
  exact ⟨_, rfl⟩

theorem cliffordAdjoint_eU_inv (ha : a ≠ 0) (x : CliffordAlgebra (Qt Q a)) :
    cliffordAdjoint (Qt Q a) (eU Q ha)⁻¹ x = adE Q ha x := by
  conv_lhs => rw [← adE_adE Q ha x]
  unfold adE
  rw [← cliffordAdjoint_mul, inv_mul_cancel]
  simp [cliffordAdjoint]

/-- The conjugate `e g e⁻¹` as a unit. -/
noncomputable def conjE (ha : a ≠ 0) (g : (CliffordAlgebra (Qt Q a))ˣ) :
    (CliffordAlgebra (Qt Q a))ˣ := eU Q ha * g * (eU Q ha)⁻¹

theorem coe_conjE (ha : a ≠ 0) (g : (CliffordAlgebra (Qt Q a))ˣ) :
    ((conjE Q ha g : (CliffordAlgebra (Qt Q a))ˣ) : CliffordAlgebra (Qt Q a)) =
      adE Q ha g := rfl

theorem conjE_inv (ha : a ≠ 0) (g : (CliffordAlgebra (Qt Q a))ˣ) :
    (conjE Q ha g)⁻¹ = conjE Q ha g⁻¹ := by
  simp [conjE, mul_assoc]

theorem preservesVectors_conjE (ha : a ≠ 0) {g : (CliffordAlgebra (Qt Q a))ˣ}
    (hg : PreservesVectors (Qt Q a) g) : PreservesVectors (Qt Q a) (conjE Q ha g) := by
  intro x hx
  rw [conjE, cliffordAdjoint_mul, cliffordAdjoint_mul, cliffordAdjoint_eU_inv]
  exact adE_mem_range_ι Q ha (hg _ (adE_mem_range_ι Q ha hx))

/-- `lem:grading`(2): `Ad(e)` preserves `GSpin(M̃)`. -/
theorem conjE_mem_GSpin (ha : a ≠ 0) {g : (CliffordAlgebra (Qt Q a))ˣ}
    (hg : g ∈ GSpin (Qt Q a)) : conjE Q ha g ∈ GSpin (Qt Q a) := by
  obtain ⟨he, hie, hf, hb⟩ := hg
  refine ⟨?_, ?_, preservesVectors_conjE Q ha hf, ?_⟩
  · exact adE_mem_evenOdd_zero Q ha he
  · rw [conjE_inv]
    exact adE_mem_evenOdd_zero Q ha hie
  · rw [conjE_inv]
    exact preservesVectors_conjE Q ha hb

theorem conjE_conjE (ha : a ≠ 0) (g : (CliffordAlgebra (Qt Q a))ˣ) :
    conjE Q ha (conjE Q ha g) = g :=
  Units.ext (by rw [coe_conjE, coe_conjE, adE_adE])

/-- `lem:grading`(2): `Ad(e)` as an endomorphism of `GSpin(M̃)`. -/
noncomputable def conjEHom (ha : a ≠ 0) : GSpin (Qt Q a) →* GSpin (Qt Q a) where
  toFun g := ⟨conjE Q ha g, conjE_mem_GSpin Q ha g.2⟩
  map_one' := by ext; simp [conjE]
  map_mul' g h := by ext; simp [conjE, mul_assoc]

/-- `lem:grading`(2): `Ad(e)` is an involution of `GSpin(M̃)`. -/
theorem conjEHom_conjEHom (ha : a ≠ 0) (g : GSpin (Qt Q a)) :
    conjEHom Q ha (conjEHom Q ha g) = g :=
  Subtype.ext (conjE_conjE Q ha g)

/-- The spinor norm `Ns(x) = x x^*`, with `^*` the reversal (identity on vectors). -/
def Ns {W : Type*} [AddCommGroup W] [Module K W] (Q' : QuadraticForm K W)
    (x : CliffordAlgebra Q') : CliffordAlgebra Q' := x * reverse x

theorem reverse_eC : reverse (eC Q a) = eC Q a := reverse_ι _

/-- `Ns(e x e⁻¹) = e Ns(x) e⁻¹`. -/
theorem Ns_adE (ha : a ≠ 0) (x : CliffordAlgebra (Qt Q a)) :
    Ns (Qt Q a) (adE Q ha x) = adE Q ha (Ns (Qt Q a) x) := by
  have he' : (a⁻¹ • eC Q a) * (a⁻¹ • eC Q a) = algebraMap K _ a⁻¹ := by
    rw [smul_mul_smul_comm, eC_mul_eC, Algebra.smul_def, ← map_mul]
    congr 1
    field_simp
  simp only [Ns, adE, cliffordAdjoint, coe_eU, coe_eU_inv, reverse.map_mul, map_smul,
    reverse_eC]
  simp only [mul_assoc]
  congr 1
  congr 1
  rw [← mul_assoc (a⁻¹ • eC Q a) (a⁻¹ • eC Q a), he', ← mul_assoc (algebraMap K _ a⁻¹),
    Algebra.commutes, mul_assoc, ← Algebra.smul_def]

/-- `lem:grading`(2): `Ns ∘ Ad(e) = Ns` whenever `Ns(g)` is a scalar (which is the
case on `GSpin`, imported from Knus Ch. IV in the manuscript). -/
theorem Ns_adE_of_scalar (ha : a ≠ 0) (x : CliffordAlgebra (Qt Q a)) (c : K)
    (hc : Ns (Qt Q a) x = algebraMap K _ c) :
    Ns (Qt Q a) (adE Q ha x) = algebraMap K _ c := by
  rw [Ns_adE, hc]
  exact cliffordAdjoint_algebraMap _ _ _

/-! ### Item (3): the fixed subgroup -/

/-- For `g ∈ GSpin(M̃)`, `e g e⁻¹ = g` iff `g ∈ C̄⁺(M)`. -/
theorem conjE_eq_self_iff_mem_evenM [Invertible (2 : K)] (ha : a ≠ 0) {g : (CliffordAlgebra (Qt Q a))ˣ}
    (hg : g ∈ GSpin (Qt Q a)) :
    conjE Q ha g = g ↔ (g : CliffordAlgebra (Qt Q a)) ∈ evenM Q a := by
  constructor
  · intro h
    have h' : adE Q ha (g : CliffordAlgebra (Qt Q a)) = g := by
      rw [← coe_conjE, h]
    have hev : (g : CliffordAlgebra (Qt Q a)) ∈ evenOdd (Qt Q a) 0 := hg.1
    rw [evenOdd_zero_eq_sup] at hev
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hev
    rw [← hyz, adE_add, adE_of_mem_evenM Q ha hy, adE_of_mem_oddMe Q ha hz] at h'
    have hz0 : z = 0 := eq_zero_of_eq_neg' (two_ne_zero_K (K := K)) (add_left_cancel h').symm
    rw [← hyz, hz0, add_zero]
    exact hy
  · intro h
    exact Units.ext (by rw [coe_conjE, adE_of_mem_evenM Q ha h])

/-- `lem:grading`(3), first equality: `{g ∈ G : e g e⁻¹ = g} = G ∩ C̄⁺(M)`. -/
theorem fixed_eq_evenM [Invertible (2 : K)] (ha : a ≠ 0) :
    {g : (CliffordAlgebra (Qt Q a))ˣ | g ∈ GSpin (Qt Q a) ∧ conjE Q ha g = g} =
      {g | g ∈ GSpin (Qt Q a) ∧ (g : CliffordAlgebra (Qt Q a)) ∈ evenM Q a} := by
  ext g
  exact ⟨fun ⟨hg, h⟩ => ⟨hg, (conjE_eq_self_iff_mem_evenM Q ha hg).1 h⟩,
    fun ⟨hg, h⟩ => ⟨hg, (conjE_eq_self_iff_mem_evenM Q ha hg).2 h⟩⟩

/-- The group map `C̄(M)ˣ → C̄(M̃)ˣ`. -/
noncomputable abbrev unitsMapJ (a : K) :
    (CliffordAlgebra Q)ˣ →* (CliffordAlgebra (Qt Q a))ˣ :=
  Units.map (j Q a).toMonoidHom

theorem unitsMapJ_injective [Invertible (2 : K)] (a : K) : Function.Injective (unitsMapJ Q a) := by
  intro u v h
  exact Units.ext (j_injective Q a (congrArg Units.val h))

/-- An element of `C̄(M̃)` that is a vector and anticommutes with `e` lies in `M`. -/
theorem mem_range_j_ι_of_anticomm [Invertible (2 : K)] (ha : a ≠ 0) (w : V × K)
    (hw : adE Q ha (ι (Qt Q a) w) = -ι (Qt Q a) w) :
    ι (Qt Q a) w = j Q a (ι Q w.1) := by
  obtain ⟨m, t⟩ := w
  rw [adE_ι, ← map_neg] at hw
  have h := congrArg Prod.snd (ι_injective (Qt Q a) hw)
  simp only [Prod.snd_neg] at h
  have ht : t = 0 := eq_zero_of_eq_neg' (W := K) (two_ne_zero_K (K := K)) h
  rw [ht, j_ι]

/-- Pulling back `PreservesVectors` along `j`, for elements fixed by `Ad(e)`. -/
theorem preservesVectors_of_map [Invertible (2 : K)] (ha : a ≠ 0) (u : (CliffordAlgebra Q)ˣ)
    (hg : PreservesVectors (Qt Q a) (unitsMapJ Q a u))
    (hfix : adE Q ha (j Q a u) = j Q a u)
    (hfix' : adE Q ha (j Q a ↑u⁻¹) = j Q a ↑u⁻¹) : PreservesVectors Q u := by
  rintro _ ⟨m, rfl⟩
  obtain ⟨w, hw⟩ := hg (ι (Qt Q a) (m, 0)) ⟨_, rfl⟩
  have hcalc : cliffordAdjoint (Qt Q a) (unitsMapJ Q a u) (ι (Qt Q a) (m, 0)) =
      j Q a (cliffordAdjoint Q u (ι Q m)) := by
    simp [cliffordAdjoint]
  have hanti : adE Q ha (ι (Qt Q a) w) = -ι (Qt Q a) w := by
    rw [hw, hcalc, cliffordAdjoint, map_mul, map_mul, adE_mul, adE_mul, hfix, hfix', adE_j,
      involute_ι, map_neg, mul_neg, neg_mul]
  rw [mem_range_j_ι_of_anticomm Q ha w hanti, hcalc] at hw
  exact ⟨w.1, j_injective Q a hw⟩

/-- `lem:grading`(3), second equality: `G ∩ C̄⁺(M) = GSpin(M)`, the latter embedded
via the injective `unitsMapJ`. -/
theorem fixed_eq_map_GSpin [Invertible (2 : K)] (ha : a ≠ 0) :
    {g : (CliffordAlgebra (Qt Q a))ˣ | g ∈ GSpin (Qt Q a) ∧ conjE Q ha g = g} =
      ((GSpin Q).map (unitsMapJ Q a) : Set (CliffordAlgebra (Qt Q a))ˣ) := by
  ext g
  constructor
  · rintro ⟨hg, hfix⟩
    have hfix' : conjE Q ha g⁻¹ = g⁻¹ := by rw [← conjE_inv, hfix]
    have hgi : g⁻¹ ∈ GSpin (Qt Q a) := inv_mem hg
    obtain ⟨h₀, h₀e, hh₀⟩ := (conjE_eq_self_iff_mem_evenM Q ha hg).1 hfix
    obtain ⟨h₁, h₁e, hh₁⟩ := (conjE_eq_self_iff_mem_evenM Q ha hgi).1 hfix'
    simp only [AlgHom.toLinearMap_apply] at hh₀ hh₁
    have hm1 : h₀ * h₁ = 1 := j_injective Q a (by rw [map_mul, hh₀, hh₁, map_one]; simp)
    have hm2 : h₁ * h₀ = 1 := j_injective Q a (by rw [map_mul, hh₀, hh₁, map_one]; simp)
    let u : (CliffordAlgebra Q)ˣ := ⟨h₀, h₁, hm1, hm2⟩
    have hu : unitsMapJ Q a u = g := Units.ext hh₀
    have hu' : (unitsMapJ Q a u)⁻¹ = g⁻¹ := by rw [hu]
    refine ⟨u, ⟨h₀e, h₁e, ?_, ?_⟩, hu⟩
    · apply preservesVectors_of_map Q ha u (hu ▸ hg.2.2.1)
      · change adE Q ha (j Q a h₀) = j Q a h₀
        rw [hh₀, ← coe_conjE, hfix]
      · change adE Q ha (j Q a h₁) = j Q a h₁
        rw [hh₁, ← coe_conjE, hfix']
    · have hv : unitsMapJ Q a u⁻¹ = g⁻¹ := by rw [map_inv, hu]
      apply preservesVectors_of_map Q ha u⁻¹ (hv ▸ hg.2.2.2)
      · change adE Q ha (j Q a h₁) = j Q a h₁
        rw [hh₁, ← coe_conjE, hfix']
      · change adE Q ha (j Q a h₀) = j Q a h₀
        rw [hh₀, ← coe_conjE, hfix]
  · rintro ⟨u, ⟨hue, huie, huf, hub⟩, rfl⟩
    have hconj : ∀ v : (CliffordAlgebra Q)ˣ, (v : CliffordAlgebra Q) ∈ evenOdd Q 0 →
        conjE Q ha (unitsMapJ Q a v) = unitsMapJ Q a v := fun v hv =>
      Units.ext (by
        rw [coe_conjE]
        exact adE_of_mem_evenM Q ha (j_mem_P Q a hv))
    have hpres : ∀ v : (CliffordAlgebra Q)ˣ, (v : CliffordAlgebra Q) ∈ evenOdd Q 0 →
        PreservesVectors Q v → PreservesVectors (Qt Q a) (unitsMapJ Q a v) := by
      intro v hv hvf
      rintro _ ⟨⟨m, t⟩, rfl⟩
      obtain ⟨m', hm'⟩ := hvf (ι Q m) ⟨m, rfl⟩
      refine ⟨(m', t), ?_⟩
      have hcomm : ((unitsMapJ Q a v : (CliffordAlgebra (Qt Q a))ˣ) :
          CliffordAlgebra (Qt Q a)) * eC Q a = eC Q a * j Q a v :=
        (eC_mul_j_of_even Q a hv).symm
      have hconjE : ((unitsMapJ Q a v : (CliffordAlgebra (Qt Q a))ˣ) :
          CliffordAlgebra (Qt Q a)) * eC Q a *
            (((unitsMapJ Q a v)⁻¹ : (CliffordAlgebra (Qt Q a))ˣ) : CliffordAlgebra (Qt Q a)) =
            eC Q a := by
        rw [hcomm, mul_assoc]
        change eC Q a * (((unitsMapJ Q a v : (CliffordAlgebra (Qt Q a))ˣ) :
          CliffordAlgebra (Qt Q a)) *
            (((unitsMapJ Q a v)⁻¹ : (CliffordAlgebra (Qt Q a))ˣ) : CliffordAlgebra (Qt Q a))) = _
        rw [Units.mul_inv, mul_one]
      have hconjM : ((unitsMapJ Q a v : (CliffordAlgebra (Qt Q a))ˣ) :
          CliffordAlgebra (Qt Q a)) * j Q a (ι Q m) *
            (((unitsMapJ Q a v)⁻¹ : (CliffordAlgebra (Qt Q a))ˣ) : CliffordAlgebra (Qt Q a)) =
            j Q a ((v : CliffordAlgebra Q) * ι Q m * ((v⁻¹ : (CliffordAlgebra Q)ˣ) :
              CliffordAlgebra Q)) := by
        rw [map_mul, map_mul]
        rfl
      rw [ι_pair, ι_pair, hm']
      simp only [cliffordAdjoint]
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hconjE, hconjM]
    refine ⟨⟨map_mem_even _ hue, ?_, hpres u hue huf, ?_⟩, hconj u hue⟩
    · rw [← map_inv]; exact map_mem_even _ huie
    · rw [← map_inv]; exact hpres u⁻¹ huie hub

end RealLocus.Grading

/-! ### Concrete corollaries for `M̃_a` of `QuadraticSpace.lean` -/

namespace RealLocus.Concrete

open CliffordAlgebra Grading

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

theorem formMtilde_eq_Qt (D : Datum) (a : ℚ) : formMtilde D a = Qt (formM D) a := rfl

/-- `lem:grading`(2): on `M̃`, `Ad(e) = -r_e`. -/
theorem adE_ι_eq_neg_reflectE (D : Datum) {a : ℚ} (ha : a ≠ 0) (v : Mtilde D) :
    adE (formM D) ha (ι (Qt (formM D) a) v) = ι (Qt (formM D) a) (-(reflectE D v)) := by
  obtain ⟨m, t⟩ := v
  rw [adE_ι, reflectE_apply]
  simp

/-- `lem:grading`(3) for the manuscript's `G = GSpin(M̃_a)`. -/
theorem G_fixed_eq_map_GSpin (D : Datum) {a : ℚ} (ha : a ≠ 0) :
    {g : (CliffordAlgebra (Qt (formM D) a))ˣ | g ∈ G D a ∧ conjE (formM D) ha g = g} =
      ((GSpin (formM D)).map (unitsMapJ (formM D) a) :
        Set (CliffordAlgebra (Qt (formM D) a))ˣ) :=
  fixed_eq_map_GSpin (formM D) ha

end RealLocus.Concrete
