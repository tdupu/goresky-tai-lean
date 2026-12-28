import LevelNPink

/-!
# Proposition 1.2 for an arbitrary `e`-stable order of `C⁺(M̃)` (divergence D3)

gt-short.tex §1.1 ("Levels") takes an order `𝒪' ⊂ C⁺(M̃)` with `e 𝒪' e⁻¹ = 𝒪'` and puts
`K_{𝒪'}(N) = {g ∈ G(𝔸_f) : g, g⁻¹ ∈ 𝒪̂', g - 1 ∈ N 𝒪̂'}`. Proposition 1.2 (`prop:KN-neat`) says
that for `N ≥ 3` this is a neat compact open subgroup with `e K e⁻¹ = K`.

`LevelN.lean` proves openness, compactness and neatness for subrings `O` of the *full* Clifford
algebra `C(M̃)` with a `ℤ`-basis (`OrderBasis`), and `LevelNPink.lean` proves Proposition 1.2 for
the one even order `C(L) ∩ C⁺(M̃)`. This file proves it for every `e`-stable order of `C⁺(M̃)`.

## Construction

Let `𝒪' ⊆ C⁺(M̃)` be an order of `C⁺(M̃)`: a subring with a `ℤ`-basis that is a `ℚ`-basis of
`C⁺(M̃)` (`EvenOrderBasis`). Put `ε = den(a) e`, so `ε² = num(a) den(a) ∈ ℤ` (`epsC_mul_self`) and
`ε x = Ad(e)(x) ε` (`epsC_mul`). If `𝒪'` is `e`-stable then `𝒪'' = 𝒪' + 𝒪' ε` is a subring of
`C(M̃)` (`orderE`; this is the manuscript's `𝒪' + 𝒪' e` when `a ∈ ℤ`), and `(bᵢ, bᵢ ε)` is a
`ℤ`-basis of `𝒪''` and a `ℚ`-basis of `C(M̃) = C⁺ ⊕ C⁺ ε` (`orderBasisE`). Points of `G` are
even and the even projection maps `𝒪̂''` onto `𝒪̂'`, so `K_{𝒪'}(N) = K_{𝒪''}(N)` (`KN_orderE`),
and the results of `LevelN.lean` for `𝒪''` give Proposition 1.2 for `𝒪'`.

## Results

| gt-short | Lean |
|---|---|
| order `𝒪' ⊂ C⁺(M̃)` | `EvenOrderBasis (formMtilde D a) O ι` (`O ⊆ C⁺`, `ℤ`-basis that is a `ℚ`-basis of `C⁺`) |
| `e 𝒪' e⁻¹ = 𝒪'` | `∀ o ∈ O, Ad(e) o ∈ O`; equivalent to `O.map Ad(e) = O` (`map_adEC_eq_iff`) |
| proof of Thm 1.1(4): `𝒪' + 𝒪' e` | `orderE`, `orderBasisE` |
| `K_{𝒪'}(N) = K_{𝒪' + 𝒪'ε}(N)` | `KN_orderE` |
| Prop. 1.2 for every `e`-stable order of `C⁺(M̃)` | `prop_KN_neat_evenOrder` |
| for `𝒪' = C(L) ∩ C⁺(M̃)`, `K_{𝒪'}(N) = K_{C(L)}(N)` | `LevelN.KN_cliffLatEven` (existing) |
| non-vacuity: `C(L) ∩ C⁺(M̃)` has a `ℤ`-basis of `C⁺(M̃)` | `cliffLatEvenBasis` |

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CliffordAlgebra IsDedekindDomain TauCeti.AdelicPoints TensorProduct
open RealLocus.Concrete RealLocus.ShimuraComplex RealLocus.LevelN

noncomputable section

namespace RealLocus.LevelOrder

variable {D : Datum} {a : ℚ}

/-! ### The vector `ε = den(a) e` -/

variable (D a) in
/-- `e ∈ C(M̃)`, typed with `formMtilde D a`. -/
def eCM : CliffordAlgebra (formMtilde D a) := Grading.eC (formM D) a

variable (D a) in
/-- `ε = den(a) · e ∈ C(M̃)`. -/
def epsC : CliffordAlgebra (formMtilde D a) := ((a.den : ℚ)) • eCM D a

/-- The integer `ε² = num(a) den(a)`. -/
abbrev epsSq (a : ℚ) : ℤ := a.num * a.den

theorem epsSq_cast (a : ℚ) : ((epsSq a : ℤ) : ℚ) = (a.den : ℚ) ^ 2 * a := by
  rw [epsSq, Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num]
  ring

theorem epsSq_ne_zero (ha : a ≠ 0) : ((epsSq a : ℤ) : ℚ) ≠ 0 := by
  rw [epsSq_cast]
  have : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  positivity

theorem eCM_mul_eCM : eCM D a * eCM D a = algebraMap ℚ (CliffordAlgebra (formMtilde D a)) a :=
  Grading.eC_mul_eC (formM D) a

theorem eCM_mem_odd : eCM D a ∈ evenOdd (formMtilde D a) 1 :=
  Grading.eC_mem_odd (formM D) a

/-- `e x = Ad(e)(x) e`. -/
theorem eCM_mul (ha : a ≠ 0) (x : CliffordAlgebra (formMtilde D a)) :
    eCM D a * x = adEC D ha x * eCM D a := by
  have h : ∀ y : CliffordAlgebra (Grading.Qt (formM D) a),
      Grading.eC (formM D) a * y = Grading.adE (formM D) ha y * Grading.eC (formM D) a := by
    intro y
    show _ = (Grading.eU (formM D) ha : CliffordAlgebra (Grading.Qt (formM D) a)) * y *
      ((Grading.eU (formM D) ha)⁻¹ : (CliffordAlgebra (Grading.Qt (formM D) a))ˣ) *
        Grading.eC (formM D) a
    rw [← Grading.coe_eU (formM D) ha, Units.inv_mul_cancel_right]
  exact h x

/-- `ε² = num(a) den(a)`. -/
theorem epsC_mul_self :
    epsC D a * epsC D a =
      algebraMap ℚ (CliffordAlgebra (formMtilde D a)) ((epsSq a : ℤ) : ℚ) := by
  rw [epsC, smul_mul_smul_comm, eCM_mul_eCM, Algebra.smul_def, ← map_mul, epsSq_cast]
  congr 1
  ring

theorem epsC_mul_self_int :
    epsC D a * epsC D a = ((epsSq a : ℤ) : CliffordAlgebra (formMtilde D a)) := by
  rw [epsC_mul_self, map_intCast]

/-- `ε x = Ad(e)(x) ε`. -/
theorem epsC_mul (ha : a ≠ 0) (x : CliffordAlgebra (formMtilde D a)) :
    epsC D a * x = adEC D ha x * epsC D a := by
  rw [epsC, smul_mul_assoc, eCM_mul ha, mul_smul_comm]

theorem epsC_mem_odd : epsC D a ∈ evenOdd (formMtilde D a) 1 :=
  Submodule.smul_mem _ _ eCM_mem_odd

theorem mul_epsC_mem_odd {x : CliffordAlgebra (formMtilde D a)}
    (hx : x ∈ evenOdd (formMtilde D a) 0) : x * epsC D a ∈ evenOdd (formMtilde D a) 1 := by
  have := evenOdd_mul_le (formMtilde D a) 0 1 (Submodule.mul_mem_mul hx epsC_mem_odd)
  rwa [zero_add] at this

theorem mul_epsC_mem_even {y : CliffordAlgebra (formMtilde D a)}
    (hy : y ∈ evenOdd (formMtilde D a) 1) : y * epsC D a ∈ evenOdd (formMtilde D a) 0 := by
  have := evenOdd_mul_le (formMtilde D a) 1 1 (Submodule.mul_mem_mul hy epsC_mem_odd)
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rwa [h11] at this

theorem mul_epsC_mul_epsC (ha : a ≠ 0) (x : CliffordAlgebra (formMtilde D a)) :
    ((epsSq a : ℤ) : ℚ)⁻¹ • (x * epsC D a * epsC D a) = x := by
  rw [mul_assoc, epsC_mul_self, ← Algebra.commutes, ← Algebra.smul_def, smul_smul,
    inv_mul_cancel₀ (epsSq_ne_zero ha), one_smul]

variable (D) in
/-- Right multiplication by `ε`, `C⁺(M̃) ≃ C⁻(M̃)`. -/
def mulEps (ha : a ≠ 0) : evenOdd (formMtilde D a) 0 ≃ₗ[ℚ] evenOdd (formMtilde D a) 1 where
  toFun x := ⟨x * epsC D a, mul_epsC_mem_odd x.2⟩
  map_add' x y := Subtype.ext (add_mul _ _ _)
  map_smul' r x := Subtype.ext (smul_mul_assoc _ _ _)
  invFun y := ⟨((epsSq a : ℤ) : ℚ)⁻¹ • (y * epsC D a),
    Submodule.smul_mem _ _ (mul_epsC_mem_even y.2)⟩
  left_inv x := Subtype.ext (by
    show ((epsSq a : ℤ) : ℚ)⁻¹ • ((x : CliffordAlgebra (formMtilde D a)) * epsC D a *
      epsC D a) = x
    exact mul_epsC_mul_epsC ha _)
  right_inv y := Subtype.ext (by
    change ((epsSq a : ℤ) : ℚ)⁻¹ • ((y : CliffordAlgebra (formMtilde D a)) * epsC D a) *
      epsC D a = y
    rw [smul_mul_assoc, mul_epsC_mul_epsC ha])

theorem coe_mulEps (ha : a ≠ 0) (x : evenOdd (formMtilde D a) 0) :
    (mulEps D ha x : CliffordAlgebra (formMtilde D a)) = x * epsC D a := rfl

/-! ### Orders of `C⁺(M̃)` -/

/-- An **order of `C⁺(V)` with a `ℤ`-basis**, for a rational quadratic space `(V, Q)` (used with
`V = M̃`): `O ⊆ C⁺(V)`, and a `ℚ`-basis of `C⁺(V)` contained in `O` in which every element of `O`
has integer coordinates (so `O = ⊕ ℤ bᵢ` is a lattice of full rank in `C⁺(V)`). -/
structure EvenOrderBasis {W : Type} [AddCommGroup W] [Module ℚ W] (Q : QuadraticForm ℚ W)
    (O : Subring (CliffordAlgebra Q)) (ι : Type) [Fintype ι] where
  /-- The basis of `C⁺(V)`. -/
  basis : Module.Basis ι ℚ (evenOdd Q 0)
  le_even : ∀ o ∈ O, o ∈ evenOdd Q 0
  basis_mem : ∀ i, (basis i : CliffordAlgebra Q) ∈ O
  repr_int : ∀ o (ho : o ∈ O) i, ∃ n : ℤ, basis.repr ⟨o, le_even o ho⟩ i = n

/-- `Ad(e)` is an involution of `C(M̃)`. -/
theorem adEC_adEC (ha : a ≠ 0) (x : CliffordAlgebra (formMtilde D a)) :
    adEC D ha (adEC D ha x) = x :=
  Grading.adE_adE (formM D) ha x

/-- `e`-stability `∀ o ∈ O, e o e⁻¹ ∈ O` is the manuscript's `e 𝒪' e⁻¹ = 𝒪'`. -/
theorem map_adEC_eq_iff (ha : a ≠ 0) (O : Subring (CliffordAlgebra (formMtilde D a))) :
    O.map (adEC D ha).toRingHom = O ↔ ∀ o ∈ O, adEC D ha o ∈ O := by
  constructor
  · intro h o ho
    rw [← h]
    exact ⟨o, ho, rfl⟩
  · intro h
    ext x
    constructor
    · rintro ⟨o, ho, rfl⟩
      exact h o ho
    · intro hx
      exact ⟨adEC D ha x, h x hx, adEC_adEC ha x⟩

variable (D) in
/-- **`𝒪' + 𝒪' ε`**, a subring of `C(M̃)` for `e`-stable `𝒪'`: `(o₁ + o₂ ε)(o₃ + o₄ ε) =
(o₁ o₃ + ε² o₂ Ad(e)(o₄)) + (o₁ o₄ + o₂ Ad(e)(o₃)) ε`. -/
def orderE (ha : a ≠ 0) (O : Subring (CliffordAlgebra (formMtilde D a)))
    (hOe : ∀ o ∈ O, adEC D ha o ∈ O) : Subring (CliffordAlgebra (formMtilde D a)) where
  carrier := {x | ∃ o₁ ∈ O, ∃ o₂ ∈ O, x = o₁ + o₂ * epsC D a}
  mul_mem' := by
    rintro _ _ ⟨o1, h1, o2, h2, rfl⟩ ⟨o3, h3, o4, h4, rfl⟩
    refine ⟨o1 * o3 + o2 * adEC D ha o4 * ((epsSq a : ℤ) : CliffordAlgebra (formMtilde D a)),
      add_mem (mul_mem h1 h3) (mul_mem (mul_mem h2 (hOe o4 h4)) (intCast_mem _ _)),
      o1 * o4 + o2 * adEC D ha o3, add_mem (mul_mem h1 h4) (mul_mem h2 (hOe o3 h3)), ?_⟩
    have e1 := epsC_mul ha o3
    have e2 := epsC_mul ha o4
    calc (o1 + o2 * epsC D a) * (o3 + o4 * epsC D a)
        = o1 * o3 + o1 * o4 * epsC D a + o2 * (epsC D a * o3) +
            o2 * (epsC D a * o4) * epsC D a := by noncomm_ring
      _ = o1 * o3 + o1 * o4 * epsC D a + o2 * (adEC D ha o3 * epsC D a) +
            o2 * (adEC D ha o4 * epsC D a) * epsC D a := by rw [e1, e2]
      _ = o1 * o3 + o2 * adEC D ha o4 * (epsC D a * epsC D a) +
            (o1 * o4 + o2 * adEC D ha o3) * epsC D a := by noncomm_ring
      _ = _ := by rw [epsC_mul_self_int]
  one_mem' := ⟨1, O.one_mem, 0, O.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨o1, h1, o2, h2, rfl⟩ ⟨o3, h3, o4, h4, rfl⟩
    exact ⟨o1 + o3, add_mem h1 h3, o2 + o4, add_mem h2 h4, by rw [add_mul]; abel⟩
  zero_mem' := ⟨0, O.zero_mem, 0, O.zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨o1, h1, o2, h2, rfl⟩
    exact ⟨-o1, neg_mem h1, -o2, neg_mem h2, by rw [neg_mul]; abel⟩

theorem le_orderE (ha : a ≠ 0) {O : Subring (CliffordAlgebra (formMtilde D a))}
    (hOe : ∀ o ∈ O, adEC D ha o ∈ O) : O ≤ orderE D ha O hOe :=
  fun o ho => ⟨o, ho, 0, O.zero_mem, by simp⟩

/-! ### The basis `(bᵢ, bᵢ ε)` of `C(M̃)` -/

section Basis

variable {O : Subring (CliffordAlgebra (formMtilde D a))} {ι : Type} [Fintype ι]

/-- `(bᵢ, bᵢ ε)`, a `ℚ`-basis of `C(M̃) = C⁺ ⊕ C⁺ ε`. -/
def orderEBasis (ha : a ≠ 0) (hb : EvenOrderBasis (formMtilde D a) O ι) :
    Module.Basis (ι ⊕ ι) ℚ (CliffordAlgebra (formMtilde D a)) :=
  (hb.basis.prod (hb.basis.map (mulEps D ha))).map
    (Submodule.prodEquivOfIsCompl _ _ (evenOdd_isCompl (formMtilde D a)))

theorem orderEBasis_inl (ha : a ≠ 0) (hb : EvenOrderBasis (formMtilde D a) O ι) (i : ι) :
    orderEBasis ha hb (Sum.inl i) = hb.basis i := by
  simp [orderEBasis]

theorem orderEBasis_inr (ha : a ≠ 0) (hb : EvenOrderBasis (formMtilde D a) O ι) (i : ι) :
    orderEBasis ha hb (Sum.inr i) = hb.basis i * epsC D a := by
  simp [orderEBasis, coe_mulEps]

theorem orderEBasis_repr (ha : a ≠ 0) (hb : EvenOrderBasis (formMtilde D a) O ι)
    {o₁ o₂ : CliffordAlgebra (formMtilde D a)} (h₁ : o₁ ∈ evenOdd (formMtilde D a) 0)
    (h₂ : o₂ ∈ evenOdd (formMtilde D a) 0) (k : ι ⊕ ι) :
    (orderEBasis ha hb).repr (o₁ + o₂ * epsC D a) k =
      Sum.elim (hb.basis.repr ⟨o₁, h₁⟩) (hb.basis.repr ⟨o₂, h₂⟩) k := by
  have hz : o₁ + o₂ * epsC D a =
      Submodule.prodEquivOfIsCompl _ _ (evenOdd_isCompl (formMtilde D a))
        (⟨o₁, h₁⟩, mulEps D ha ⟨o₂, h₂⟩) := rfl
  rw [hz, orderEBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rcases k with i | i
  · rfl
  · simp [Module.Basis.prod_repr_inr, Module.Basis.map_repr]

/-- **`𝒪' + 𝒪' ε` has the `ℤ`-basis `(bᵢ, bᵢ ε)`**, a `ℚ`-basis of `C(M̃)`. -/
def orderBasisE (ha : a ≠ 0) (hOe : ∀ o ∈ O, adEC D ha o ∈ O) (hb : EvenOrderBasis (formMtilde D a) O ι) :
    OrderBasis D a (orderE D ha O hOe) (ι ⊕ ι) where
  basis := orderEBasis ha hb
  basis_mem k := by
    rcases k with i | i
    · rw [orderEBasis_inl]
      exact ⟨hb.basis i, hb.basis_mem i, 0, O.zero_mem, by simp⟩
    · rw [orderEBasis_inr]
      exact ⟨0, O.zero_mem, hb.basis i, hb.basis_mem i, by simp⟩
  repr_int o ho k := by
    obtain ⟨o1, h1, o2, h2, rfl⟩ := ho
    rw [orderEBasis_repr ha hb (hb.le_even o1 h1) (hb.le_even o2 h2) k]
    rcases k with i | i
    · exact hb.repr_int o1 h1 i
    · exact hb.repr_int o2 h2 i

end Basis

/-! ### The even projection and `K_{𝒪'}(N) = K_{𝒪' + 𝒪'ε}(N)` -/

variable (D a) in
/-- The projection of `C(M̃) = C⁺ ⊕ C⁻` onto `C⁺`. -/
def evenPart : CliffordAlgebra (formMtilde D a) →ₗ[ℚ] CliffordAlgebra (formMtilde D a) :=
  (evenOdd (formMtilde D a) 0).subtype ∘ₗ LinearMap.fst ℚ _ _ ∘ₗ
    (Submodule.prodEquivOfIsCompl _ _ (evenOdd_isCompl (formMtilde D a))).symm.toLinearMap

theorem evenPart_of_mem_even {x : CliffordAlgebra (formMtilde D a)}
    (hx : x ∈ evenOdd (formMtilde D a) 0) : evenPart D a x = x := by
  change (((Submodule.prodEquivOfIsCompl _ _ (evenOdd_isCompl (formMtilde D a))).symm
    ((⟨x, hx⟩ : evenOdd (formMtilde D a) 0) : CliffordAlgebra (formMtilde D a))).1 :
      CliffordAlgebra (formMtilde D a)) = x
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left]

theorem evenPart_of_mem_odd {x : CliffordAlgebra (formMtilde D a)}
    (hx : x ∈ evenOdd (formMtilde D a) 1) : evenPart D a x = 0 := by
  change (((Submodule.prodEquivOfIsCompl _ _ (evenOdd_isCompl (formMtilde D a))).symm
    ((⟨x, hx⟩ : evenOdd (formMtilde D a) 1) : CliffordAlgebra (formMtilde D a))).1 :
      CliffordAlgebra (formMtilde D a)) = 0
  rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
  rfl

section Level

variable {O : Subring (CliffordAlgebra (formMtilde D a))} {ι : Type} [Fintype ι]

theorem evenPart_mem (ha : a ≠ 0) (hOe : ∀ o ∈ O, adEC D ha o ∈ O)
    (hb : EvenOrderBasis (formMtilde D a) O ι) {o : CliffordAlgebra (formMtilde D a)}
    (ho : o ∈ orderE D ha O hOe) : evenPart D a o ∈ O := by
  obtain ⟨o1, h1, o2, h2, rfl⟩ := ho
  rw [map_add, evenPart_of_mem_even (hb.le_even o1 h1),
    evenPart_of_mem_odd (mul_epsC_mem_odd (hb.le_even o2 h2)), add_zero]
  exact h1

/-- `id ⊗ evenPart` fixes `A ⊗ C⁺(M̃)`. -/
theorem lTensor_evenPart_of_mem_tensorEven {A : Type} [CommRing A] [Algebra ℚ A]
    {z : A ⊗[ℚ] CliffordAlgebra (formMtilde D a)}
    (hz : z ∈ RealLocus.GSpinScheme.tensorEven (formMtilde D a) A) :
    (evenPart D a).lTensor A z = z := by
  obtain ⟨w, rfl⟩ := hz
  have h : evenPart D a ∘ₗ
      (Subalgebra.toSubmodule (CliffordAlgebra.even (formMtilde D a))).subtype =
      (Subalgebra.toSubmodule (CliffordAlgebra.even (formMtilde D a))).subtype :=
    LinearMap.ext fun x => evenPart_of_mem_even
      ((CliffordAlgebra.even_toSubmodule (formMtilde D a)) ▸ x.2)
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h]

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]

/-- `id ⊗ evenPart` maps `(𝒪' + 𝒪' ε)^` into `𝒪̂'`. -/
theorem lTensor_evenPart_mem_hatO (ha : a ≠ 0) (hOe : ∀ o ∈ O, adEC D ha o ∈ O)
    (hb : EvenOrderBasis (formMtilde D a) O ι) {z : AfC D a R}
    (hz : z ∈ hatO D a R (orderE D ha O hOe)) :
    (evenPart D a).lTensor (FiniteAdeleRing R ℚ) z ∈ hatO D a R O := by
  refine hatO_induction (P := fun z => (evenPart D a).lTensor (FiniteAdeleRing R ℚ) z ∈
      hatO D a R O) ?_ ?_ ?_ hz
  · rw [map_zero]
    exact zero_mem _
  · intro x hx o ho
    rw [LinearMap.lTensor_tmul]
    exact tmul_mem_hatO hx (evenPart_mem ha hOe hb ho)
  · intro z w hz hw
    rw [map_add]
    exact add_mem hz hw

variable (R) in
/-- **`K_{𝒪'}(N) = K_{𝒪' + 𝒪' ε}(N)`** for an `e`-stable order `𝒪'` of `C⁺(M̃)`: points of `G`
are even, and the even projection fixes even elements and maps `(𝒪' + 𝒪'ε)^` into `𝒪̂'`. -/
theorem KN_orderE (ha : a ≠ 0) (hOe : ∀ o ∈ O, adEC D ha o ∈ O) (hb : EvenOrderBasis (formMtilde D a) O ι)
    (N : ℕ) : KN D a R O N = KN D a R (orderE D ha O hOe) N := by
  refine le_antisymm (KN_mono (le_orderE ha hOe) N) ?_
  rintro g ⟨h1, h2, y, hy, hgy⟩
  have hp := (RealLocus.GSpinScheme.pointsMulEquiv (formMtilde D a)
    (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ)) g).2
  have hev : ((toUnits D a R g : (AfC D a R)ˣ) : AfC D a R) ∈
      RealLocus.GSpinScheme.tensorEven (formMtilde D a) (FiniteAdeleRing R ℚ) := hp.1
  have hev' : (((toUnits D a R g)⁻¹ : (AfC D a R)ˣ) : AfC D a R) ∈
      RealLocus.GSpinScheme.tensorEven (formMtilde D a) (FiniteAdeleRing R ℚ) := hp.2.1
  have hev1 : ((toUnits D a R g : (AfC D a R)ˣ) : AfC D a R) - 1 ∈
      RealLocus.GSpinScheme.tensorEven (formMtilde D a) (FiniteAdeleRing R ℚ) :=
    sub_mem hev RealLocus.GSpinScheme.one_mem_tensorEven
  refine ⟨?_, ?_, (evenPart D a).lTensor (FiniteAdeleRing R ℚ) y,
    lTensor_evenPart_mem_hatO ha hOe hb hy, ?_⟩
  · rw [← lTensor_evenPart_of_mem_tensorEven hev]
    exact lTensor_evenPart_mem_hatO ha hOe hb h1
  · rw [← lTensor_evenPart_of_mem_tensorEven hev']
    exact lTensor_evenPart_mem_hatO ha hOe hb h2
  · rw [← lTensor_evenPart_of_mem_tensorEven hev1, hgy, ← nsmul_eq_mul, map_nsmul,
      nsmul_eq_mul]

/-- A level inside `K_{𝒪'}(N)` lies inside `K_{𝒪''}(N)` for the full order `𝒪'' = 𝒪' + 𝒪' ε`
with its `ℤ`-basis; this is how Theorem 1.1(4), proved for orders of `C(M̃)` with a `ℤ`-basis,
applies to the manuscript's orders of `C⁺(M̃)`. -/
theorem le_KN_orderE (ha : a ≠ 0) (hOe : ∀ o ∈ O, adEC D ha o ∈ O) (hb : EvenOrderBasis (formMtilde D a) O ι)
    {N : ℕ} {K : Subgroup (GAf D a R)} (hK : K ≤ KN D a R O N) :
    K ≤ KN D a R (orderE D ha O hOe) N :=
  (KN_orderE R ha hOe hb N) ▸ hK

/-- **Proposition 1.2** (gt-short.tex, `prop:KN-neat`) for an **arbitrary `e`-stable order
`𝒪'` of `C⁺(M̃)`** with a `ℤ`-basis, `N ≥ 3`, over `R = ℤ` or `𝓞 ℚ` (any `R` with fraction field
`ℚ` that is the integral closure of `ℤ`): `𝒪' ⊆ C⁺(M̃)`; `K_{𝒪'}(N) = K_{𝒪' + 𝒪'ε}(N)`;
`K_{𝒪'}(N)` is open, compact, `e K e⁻¹ = K`, neat in Pink's sense (§0.6), hence also
`IsNeatLevel ℂ`. -/
theorem prop_KN_neat_evenOrder [IsIntegralClosure R ℤ ℚ] [DecidableEq ι] (ha : a ≠ 0)
    (hb : EvenOrderBasis (formMtilde D a) O ι) (hOe : ∀ o ∈ O, adEC D ha o ∈ O) {N : ℕ} (hN : 3 ≤ N) :
    (∀ o ∈ O, o ∈ CliffordAlgebra.even (formMtilde D a)) ∧
    KN D a R O N = KN D a R (orderE D ha O hOe) N ∧
    IsOpen (KN D a R O N : Set (GAf D a R)) ∧ IsCompact (KN D a R O N : Set (GAf D a R)) ∧
    (∀ k ∈ KN D a R O N, adEAdelic D a R ha k ∈ KN D a R O N) ∧
    (KN D a R O N).map (adEAdelic D a R ha) = KN D a R O N ∧
    IsPinkNeat (KN D a R O N) ∧ IsNeatLevel ℂ (KN D a R O N) := by
  have hN0 : N ≠ 0 := by omega
  have : ∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers ℚ) :=
    compactSpace_adicCompletionIntegers_rat
  have hEq := KN_orderE R ha hOe hb N
  have hb' := orderBasisE ha hOe hb
  refine ⟨fun o ho => ?_, hEq, ?_, ?_, fun k hk => adEAdelic_mem_KN ha hOe hk,
    map_adEAdelic_KN ha hOe N, ?_, ?_⟩
  · have h := hb.le_even o ho
    rw [← CliffordAlgebra.even_toSubmodule] at h
    exact h
  · rw [hEq]; exact isOpen_KN hb' hN0
  · rw [hEq]; exact isCompact_KN hb' hN0
  · rw [hEq]; exact isPinkNeat_KN hb' hN
  · rw [hEq]; exact isNeatLevel_KN_complex hb' hN

end Level

/-! ### Non-vacuity: `C(L) ∩ C⁺(M̃)` is an order of `C⁺(M̃)` with a `ℤ`-basis -/

section Witness

open RealLocus.GSpinIntegral

variable (D : Datum) (c : Fin D.rank → ℤ) (hc : ∀ i, (c i : ℚ) = D.coefficient i) (a' : ℤ)
  (a : ℚ) (ha' : (a' : ℚ) = a)

/-- The even monomials of the coordinate basis. -/
abbrev EvenIdx (n : ℕ) := {s : Finset (Fin (Fintype.card (LatIdx n))) // deg s % 2 = 0}

/-- The monomial basis of `C(M̃)` in the coordinate basis. -/
abbrev monB : Module.Basis (Finset (Fin (Fintype.card (LatIdx D.rank)))) ℚ
    (CliffordAlgebra (formMtilde D a)) :=
  monomialBasis (formMtilde D a) (latBasisFin ℚ D.rank)

theorem eq_sum_evenMonomials {x : CliffordAlgebra (formMtilde D a)}
    (hx : x ∈ evenOdd (formMtilde D a) 0) :
    x = ∑ s : EvenIdx D.rank, (monB D a).equivFun x s • monB D a s := by
  have hx' : x ∈ Subalgebra.toSubmodule (even (formMtilde D a)) := by
    rw [even_toSubmodule]; exact hx
  conv_lhs => rw [← evenProjM_of_mem (formMtilde D a) (latBasisFin ℚ D.rank) hx']
  rw [evenProjM, Module.Basis.constr_apply_fintype]
  simp_rw [smul_ite, smul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun s => by simp) _

/-- The even monomials as elements of `C⁺(M̃)`. -/
def evenVec (s : EvenIdx D.rank) : evenOdd (formMtilde D a) 0 :=
  ⟨monB D a s, by
    have := monomial_mem_evenOdd (formMtilde D a) (latBasisFin ℚ D.rank) s.1
    rw [monomialBasis_apply]
    rwa [natCast_zmod_two_of_mod_eq_zero s.2] at this⟩

theorem linearIndependent_evenVec : LinearIndependent ℚ (evenVec D a) := by
  apply LinearIndependent.of_comp (evenOdd (formMtilde D a) 0).subtype
  exact (monB D a).linearIndependent.comp _ Subtype.val_injective

theorem span_evenVec : ⊤ ≤ Submodule.span ℚ (Set.range (evenVec D a)) := by
  rintro ⟨x, hx⟩ -
  have h : (⟨x, hx⟩ : evenOdd (formMtilde D a) 0) =
      ∑ s : EvenIdx D.rank, (monB D a).equivFun x s.1 • evenVec D a s := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact eq_sum_evenMonomials D a hx
  rw [h]
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- The basis of `C⁺(M̃)` of even monomials. -/
def evenBasis : Module.Basis (EvenIdx D.rank) ℚ (evenOdd (formMtilde D a) 0) :=
  Module.Basis.mk (linearIndependent_evenVec D a) (span_evenVec D a)

/-- **`C(L) ∩ C⁺(M̃)` is an order of `C⁺(M̃)` with a `ℤ`-basis** (the even monomials), so the
hypotheses of `prop_KN_neat_evenOrder` are satisfiable (it is `e`-stable by
`LevelN.adEC_mem_cliffLatEven`). -/
def cliffLatEvenBasis :
    EvenOrderBasis (formMtilde D a) (cliffLatEven D c hc a' a ha') (EvenIdx D.rank) where
  basis := evenBasis D a
  le_even o ho := by
    have h := mem_even_of_mem_cliffLatEven D c hc a' a ha' ho
    rw [← even_toSubmodule]
    exact h
  basis_mem s := by
    rw [evenBasis, Module.Basis.mk_apply]
    refine ⟨(cliffLatOrderBasis D c hc a' a ha').basis_mem s.1, ?_⟩
    have h : ((evenVec D a s : evenOdd (formMtilde D a) 0) : CliffordAlgebra (formMtilde D a)) ∈
        Subalgebra.toSubmodule (even (formMtilde D a)) := by
      rw [even_toSubmodule]
      exact (evenVec D a s).2
    exact h
  repr_int o ho s := by
    obtain ⟨n, hn⟩ := (cliffLatOrderBasis D c hc a' a ha').repr_int o ho.1 s.1
    refine ⟨n, ?_⟩
    have hev : o ∈ evenOdd (formMtilde D a) 0 := by
      have h := mem_even_of_mem_cliffLatEven D c hc a' a ha' ho
      rw [← even_toSubmodule]
      exact h
    have h : (⟨o, hev⟩ : evenOdd (formMtilde D a) 0) =
        (evenBasis D a).equivFun.symm (fun t => (monB D a).equivFun o t) := by
      rw [Module.Basis.equivFun_symm_apply]
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, evenBasis, Module.Basis.mk_apply]
      exact eq_sum_evenMonomials D a hev
    show (evenBasis D a).repr ⟨o, hev⟩ s = _
    rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply,
      Module.Basis.equivFun_apply]
    exact hn

end Witness

end RealLocus.LevelOrder

end

#print axioms RealLocus.LevelOrder.KN_orderE
#print axioms RealLocus.LevelOrder.prop_KN_neat_evenOrder
#print axioms RealLocus.LevelOrder.cliffLatEvenBasis
