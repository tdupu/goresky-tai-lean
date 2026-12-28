import GSpinGroup
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

/-!
# Adjoint action of the Clifford general spin group

The action is built from conjugation in the actual Clifford algebra. The
`GSpin` membership proof ensures that conjugation takes vectors to vectors.
-/

namespace RealLocus

open CliffordAlgebra

variable {R : Type*} [CommRing R] [Invertible (2 : R)]
  {V : Type*} [AddCommGroup V] [Module R V]
  (Q : QuadraticForm R V)

/-- Conjugation by a Clifford unit is linear over the coefficient ring. -/
def cliffordAdjointLinear (g : (CliffordAlgebra Q)ˣ) :
    CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q where
  toFun := cliffordAdjoint Q g
  map_add' x y := by simp [cliffordAdjoint, mul_add, add_mul]
  map_smul' r x := by simp [cliffordAdjoint]

/-- Conjugation by a general spin element as a linear map on the original
quadratic space. `ιInv` is a left inverse to the Clifford embedding. -/
def vectorAdjointLinear (g : GSpin Q) : V →ₗ[R] V :=
  (ιInv Q).comp ((cliffordAdjointLinear Q g.1).comp (ι Q))

theorem ι_vectorAdjointLinear (g : GSpin Q) (v : V) :
    ι Q (vectorAdjointLinear Q g v) = cliffordAdjoint Q g.1 (ι Q v) := by
  have hg : PreservesVectors Q (g : (CliffordAlgebra Q)ˣ) := g.property.2.2.1
  exact ι_ιInv_of_mem Q (hg (ι Q v) ⟨v, rfl⟩)

omit [Invertible (2 : R)] in
theorem cliffordAdjoint_mul_arg (g : (CliffordAlgebra Q)ˣ)
    (x y : CliffordAlgebra Q) :
    cliffordAdjoint Q g (x * y) =
      cliffordAdjoint Q g x * cliffordAdjoint Q g y := by
  simp [cliffordAdjoint, mul_assoc]

omit [Invertible (2 : R)] in
theorem cliffordAdjoint_algebraMap (g : (CliffordAlgebra Q)ˣ) (r : R) :
    cliffordAdjoint Q g (algebraMap R (CliffordAlgebra Q) r) =
      algebraMap R (CliffordAlgebra Q) r := by
  simp [cliffordAdjoint, mul_assoc, (Algebra.commutes r (g : CliffordAlgebra Q)).symm]

theorem vectorAdjointLinear_inv_left (g : GSpin Q) (v : V) :
    vectorAdjointLinear Q g⁻¹ (vectorAdjointLinear Q g v) = v := by
  apply ι_injective Q
  rw [ι_vectorAdjointLinear, ι_vectorAdjointLinear]
  change cliffordAdjoint Q (g.1⁻¹) (cliffordAdjoint Q g.1 (ι Q v)) = ι Q v
  rw [← cliffordAdjoint_mul]
  simp [cliffordAdjoint]

theorem vectorAdjointLinear_inv_right (g : GSpin Q) (v : V) :
    vectorAdjointLinear Q g (vectorAdjointLinear Q g⁻¹ v) = v := by
  apply ι_injective Q
  rw [ι_vectorAdjointLinear, ι_vectorAdjointLinear]
  change cliffordAdjoint Q g.1 (cliffordAdjoint Q (g.1⁻¹) (ι Q v)) = ι Q v
  rw [← cliffordAdjoint_mul]
  simp [cliffordAdjoint]

/-- The linear adjoint automorphism on the quadratic space. -/
noncomputable def vectorAdjointEquiv (g : GSpin Q) : V ≃ₗ[R] V where
  toFun := vectorAdjointLinear Q g
  invFun := vectorAdjointLinear Q g⁻¹
  left_inv := vectorAdjointLinear_inv_left Q g
  right_inv := vectorAdjointLinear_inv_right Q g
  map_add' := (vectorAdjointLinear Q g).map_add
  map_smul' := (vectorAdjointLinear Q g).map_smul

theorem vectorAdjointEquiv_map_form (g : GSpin Q) (v : V) :
    Q (vectorAdjointEquiv Q g v) = Q v := by
  apply algebraMap_injective Q
  calc
    algebraMap R (CliffordAlgebra Q) (Q (vectorAdjointEquiv Q g v)) =
        ι Q (vectorAdjointEquiv Q g v) * ι Q (vectorAdjointEquiv Q g v) := by
      rw [ι_sq_scalar]
    _ = cliffordAdjoint Q g.1 (ι Q v) * cliffordAdjoint Q g.1 (ι Q v) := by
      rw [show vectorAdjointEquiv Q g v = vectorAdjointLinear Q g v from rfl,
        ι_vectorAdjointLinear]
    _ = cliffordAdjoint Q g.1 (ι Q v * ι Q v) :=
      (cliffordAdjoint_mul_arg Q g.1 _ _).symm
    _ = cliffordAdjoint Q g.1 (algebraMap R (CliffordAlgebra Q) (Q v)) := by
      rw [ι_sq_scalar]
    _ = algebraMap R (CliffordAlgebra Q) (Q v) :=
      cliffordAdjoint_algebraMap Q g.1 _

/-- The Clifford adjoint action as a genuine homomorphism into the
orthogonal group of the quadratic form. -/
noncomputable def gspinToOrthogonal :
    GSpin Q →* TauCeti.QuadraticMap.orthogonalGroup Q where
  toFun g :=
    ⟨vectorAdjointEquiv Q g,
      TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr
        (vectorAdjointEquiv_map_form Q g)⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change vectorAdjointLinear Q (1 : GSpin Q) v = v
    apply ι_injective Q
    rw [ι_vectorAdjointLinear]
    simp [cliffordAdjoint]
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply ι_injective Q
    change ι Q (vectorAdjointLinear Q (g * h) v) =
      ι Q (vectorAdjointLinear Q g (vectorAdjointLinear Q h v))
    rw [ι_vectorAdjointLinear, ι_vectorAdjointLinear, ι_vectorAdjointLinear]
    exact cliffordAdjoint_mul Q g.1 h.1 _

#print axioms cliffordAdjointLinear
#print axioms vectorAdjointEquiv
#print axioms vectorAdjointEquiv_map_form
#print axioms gspinToOrthogonal

end RealLocus
