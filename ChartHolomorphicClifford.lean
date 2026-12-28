import GSpinScheme

/-!
# Eichler elements of `GSpin` (gap (H), Clifford layer)

Over a commutative `K`-algebra `A`, write `V = A ⊗ ι(M) ⊆ A ⊗[K] C(Q)`.

* `anticomm_mem_range`: for `v, w ∈ V`, `v w + w v` is a scalar of `A`; `sq_mem_range`: so is `v²`.
* `eichlerUnit Z B`: for `Z, B ∈ V` with `Z² = 0` and `Z B + B Z = 0`, the unit `1 - Z B` (with
  inverse `1 + Z B`), and `eichlerUnit_mem`: it is an `A`-point of `GSpin(Q)`.

These are the group elements `u(τ)` (an Eichler translation) and `n(τ)` used to move one Hodge
structure of the chart family to another.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open TensorProduct CliffordAlgebra

noncomputable section

namespace RealLocus.GSpinScheme

universe u

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} {A : Type u} [CommRing A] [Algebra K A]

local notation "T" => A ⊗[K] CliffordAlgebra Q

/-- The scalars `A ⊆ A ⊗ C(Q)`. -/
abbrev scalars : Subalgebra A T := (Algebra.ofId A T).range

theorem mem_scalars_iff (z : T) : z ∈ scalars (Q := Q) ↔ ∃ s : A, algebraMap A T s = z := by
  rfl

/-- `v w + w v` is a scalar for `v, w ∈ A ⊗ ι(M)`. -/
theorem anticomm_mem_scalars {v w : T} (hv : v ∈ tensorVectors Q A) (hw : w ∈ tensorVectors Q A) :
    v * w + w * v ∈ scalars (Q := Q) := by
  obtain ⟨t, rfl⟩ := hv
  obtain ⟨t', rfl⟩ := hw
  induction t with
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, add_mul, mul_add, add_add_add_comm]; exact add_mem h₁ h₂
  | tmul a e =>
    induction t' with
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, add_mul, mul_add, add_add_add_comm]; exact add_mem h₁ h₂
    | tmul a' e' =>
      obtain ⟨_, m, rfl⟩ := e
      obtain ⟨_, m', rfl⟩ := e'
      refine ⟨a * a' * algebraMap K A (QuadraticMap.polar Q m m'), ?_⟩
      simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
      rw [mul_comm a' a, ← TensorProduct.tmul_add, ι_mul_ι_add_swap]
      change algebraMap A T _ = _
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one (A := CliffordAlgebra Q), TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def]
      congr 1; ring

/-- `v²` is a scalar for `v ∈ A ⊗ ι(M)`. -/
theorem sq_mem_scalars {v : T} (hv : v ∈ tensorVectors Q A) : v * v ∈ scalars (Q := Q) := by
  obtain ⟨t, rfl⟩ := hv
  induction t with
  | add t₁ t₂ h₁ h₂ =>
    have h := anticomm_mem_scalars (Q := Q) ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    have e : ∀ x y : T, (x + y) * (x + y) = x * x + y * y + (x * y + y * x) := by
      intro x y; noncomm_ring
    rw [map_add, e]
    exact add_mem (add_mem h₁ h₂) h
  | tmul a e =>
    obtain ⟨_, m, rfl⟩ := e
    refine ⟨a * a * algebraMap K A (Q m), ?_⟩
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply,
      Algebra.TensorProduct.tmul_mul_tmul]
    rw [ι_sq_scalar]
    change algebraMap A T _ = _
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one (A := CliffordAlgebra Q), TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def]
    congr 1; ring

theorem scalar_mul_mem_tensorVectors {s v : T} (hs : s ∈ scalars (Q := Q))
    (hv : v ∈ tensorVectors Q A) : s * v ∈ tensorVectors Q A := by
  obtain ⟨c, rfl⟩ := hs
  exact algebraMap_mul_mem_tensorVectors c hv

theorem scalar_commute {s : T} (hs : s ∈ scalars (Q := Q)) (z : T) : s * z = z * s := by
  obtain ⟨c, rfl⟩ := hs
  exact Algebra.commutes c z

/-- Products of two vectors are even. -/
theorem mul_mem_tensorEven_of_vectors {v w : T} (hv : v ∈ tensorVectors Q A)
    (hw : w ∈ tensorVectors Q A) : v * w ∈ tensorEven Q A := by
  obtain ⟨t, rfl⟩ := hv
  obtain ⟨t', rfl⟩ := hw
  induction t with
  | add t₁ t₂ h₁ h₂ => rw [map_add, add_mul]; exact add_mem h₁ h₂
  | tmul a e =>
    induction t' with
    | add t₁ t₂ h₁ h₂ => rw [map_add, mul_add]; exact add_mem h₁ h₂
    | tmul a' e' =>
      obtain ⟨_, m, rfl⟩ := e
      obtain ⟨_, m', rfl⟩ := e'
      refine ⟨(a * a') ⊗ₜ ⟨ι Q m * ι Q m', ι_mul_ι_mem_evenOdd_zero Q m m'⟩, ?_⟩
      simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply,
        Algebra.TensorProduct.tmul_mul_tmul]

/-- **Conjugation by `1 - Z B` preserves vectors.** -/
theorem eichler_conj_mem {Z B v : T} (hZ : Z ∈ tensorVectors Q A) (hB : B ∈ tensorVectors Q A)
    (hv : v ∈ tensorVectors Q A) (hZZ : Z * Z = 0) (hZB : Z * B + B * Z = 0) :
    (1 - Z * B) * v * (1 + Z * B) ∈ tensorVectors Q A := by
  have hζ := anticomm_mem_scalars hZ hv
  have hβ := anticomm_mem_scalars hB hv
  have hq := sq_mem_scalars hB
  have e : (1 - Z * B) * v * (1 + Z * B) =
      v + (v * Z * B - Z * B * v) - Z * B * v * Z * B := by noncomm_ring
  have e1 : v * Z * B - Z * B * v = (Z * v + v * Z) * B - Z * (B * v + v * B) := by noncomm_ring
  have e2 : Z * B * v * Z * B = Z * B * (Z * v + v * Z) * B - Z * B * Z * v * B := by
    noncomm_ring
  have e3 : Z * B * Z = Z * (Z * B + B * Z) - Z * Z * B := by noncomm_ring
  rw [e3, hZB, hZZ, mul_zero, zero_mul, sub_zero, zero_mul, zero_mul, sub_zero] at e2
  rw [e, e1, e2]
  refine sub_mem (add_mem hv (sub_mem (scalar_mul_mem_tensorVectors hζ hB) ?_)) ?_
  · rw [← scalar_commute hβ]; exact scalar_mul_mem_tensorVectors hβ hZ
  · obtain ⟨c, hc⟩ := (mem_scalars_iff _).mp hζ
    obtain ⟨d, hd⟩ := (mem_scalars_iff _).mp hq
    rw [← hc]
    have : Z * B * algebraMap A T c * B = algebraMap A T (c * d) * Z := by
      rw [mul_assoc Z B, ← Algebra.commutes c B, ← mul_assoc, ← Algebra.commutes c Z, mul_assoc,
        mul_assoc, ← hd, ← Algebra.commutes d Z, ← mul_assoc, ← map_mul]
    rw [this]
    exact algebraMap_mul_mem_tensorVectors _ hZ

theorem eichler_sq {Z B : T} (hZZ : Z * Z = 0) (hZB : Z * B + B * Z = 0) :
    Z * B * (Z * B) = 0 := by
  have e : Z * B * (Z * B) = Z * (Z * B + B * Z) * B - Z * Z * (B * B) := by noncomm_ring
  rw [e, hZB, hZZ]; simp

/-- **The Eichler unit `1 - Z B`**, with inverse `1 + Z B`. -/
def eichlerUnit (Z B : T) (hZZ : Z * Z = 0) (hZB : Z * B + B * Z = 0) : Tˣ where
  val := 1 - Z * B
  inv := 1 + Z * B
  val_inv := by
    have e : (1 - Z * B) * (1 + Z * B) = 1 - Z * B * (Z * B) := by noncomm_ring
    rw [e, eichler_sq hZZ hZB, sub_zero]
  inv_val := by
    have e : (1 + Z * B) * (1 - Z * B) = 1 - Z * B * (Z * B) := by noncomm_ring
    rw [e, eichler_sq hZZ hZB, sub_zero]

theorem coe_eichlerUnit (Z B : T) (hZZ : Z * Z = 0) (hZB : Z * B + B * Z = 0) :
    ((eichlerUnit Z B hZZ hZB : Tˣ) : T) = 1 - Z * B := rfl

theorem coe_eichlerUnit_inv (Z B : T) (hZZ : Z * Z = 0) (hZB : Z * B + B * Z = 0) :
    (((eichlerUnit Z B hZZ hZB)⁻¹ : Tˣ) : T) = 1 + Z * B := rfl

/-- **Eichler units are points of `GSpin(Q)`.** -/
theorem eichlerUnit_mem {Z B : T} (hZ : Z ∈ tensorVectors Q A) (hB : B ∈ tensorVectors Q A)
    (hZZ : Z * Z = 0) (hZB : Z * B + B * Z = 0) :
    eichlerUnit Z B hZZ hZB ∈ pointsGroup Q A := by
  have hZB' : Z * -B + -B * Z = 0 := by rw [mul_neg, neg_mul, ← neg_add, hZB, neg_zero]
  have hev := mul_mem_tensorEven_of_vectors hZ hB
  rw [mem_pointsGroup_iff, coe_eichlerUnit, coe_eichlerUnit_inv]
  refine ⟨sub_mem one_mem_tensorEven hev, add_mem one_mem_tensorEven hev,
    fun m => eichler_conj_mem hZ hB (one_tmul_ι_mem_tensorVectors m) hZZ hZB, fun m => ?_⟩
  have h := eichler_conj_mem hZ (neg_mem hB) (one_tmul_ι_mem_tensorVectors m) hZZ hZB'
  rwa [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h

/-- The Eichler point `1 - Z B` of `GSpin(Q)(A)`. -/
def eichlerPoint {Z B : T} (hZ : Z ∈ tensorVectors Q A) (hB : B ∈ tensorVectors Q A)
    (hZZ : Z * Z = 0) (hZB : Z * B + B * Z = 0) : pointsGroup Q A :=
  ⟨eichlerUnit Z B hZZ hZB, eichlerUnit_mem hZ hB hZZ hZB⟩

end RealLocus.GSpinScheme
