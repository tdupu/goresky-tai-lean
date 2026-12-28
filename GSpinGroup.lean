import QuadraticSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-!
# The Clifford general spin group

The definition uses units of the actual Clifford algebra of a quadratic form.
An element is even and conjugates the embedded vector space onto itself. The
inverse conditions express the equality rather than only one inclusion.
-/

namespace RealLocus

open CliffordAlgebra

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  (Q : QuadraticForm R V)

/-- Conjugation by a Clifford unit. -/
def cliffordAdjoint (g : (CliffordAlgebra Q)ˣ) (x : CliffordAlgebra Q) :
    CliffordAlgebra Q := (g : CliffordAlgebra Q) * x * (g⁻¹ : (CliffordAlgebra Q)ˣ)

theorem cliffordAdjoint_mul (g h : (CliffordAlgebra Q)ˣ) (x : CliffordAlgebra Q) :
    cliffordAdjoint Q (g * h) x =
      cliffordAdjoint Q g (cliffordAdjoint Q h x) := by
  simp [cliffordAdjoint, mul_inv_rev, mul_assoc]

/-- A Clifford unit maps the embedded quadratic space into itself. -/
def PreservesVectors (g : (CliffordAlgebra Q)ˣ) : Prop :=
  ∀ x ∈ LinearMap.range (ι Q),
    cliffordAdjoint Q g x ∈ LinearMap.range (ι Q)

/-- The Clifford general spin group, as units of the even Clifford algebra
whose adjoint action preserves the embedded vector space bijectively. -/
def GSpin : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {g | (g : CliffordAlgebra Q) ∈ even Q ∧
    ((g⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q ∧
    PreservesVectors Q g ∧ PreservesVectors Q g⁻¹}
  one_mem' := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro x hx
      simpa [cliffordAdjoint] using hx
    · intro x hx
      simpa [cliffordAdjoint] using hx
  mul_mem' := by
    intro g h hg hh
    rcases hg with ⟨hge, hgie, hgf, hgb⟩
    rcases hh with ⟨hhe, hhie, hhf, hhb⟩
    refine ⟨by simpa using (even Q).mul_mem hge hhe,
      by simpa [mul_inv_rev] using (even Q).mul_mem hhie hgie, ?_, ?_⟩
    · intro x hx
      rw [cliffordAdjoint_mul]
      exact hgf _ (hhf x hx)
    · intro x hx
      rw [mul_inv_rev, cliffordAdjoint_mul]
      exact hhb _ (hgb x hx)
  inv_mem' := by
    intro g hg
    rcases hg with ⟨hge, hgie, hgf, hgb⟩
    refine ⟨hgie, ?_, hgb, ?_⟩
    · simpa using hge
    · simpa using hgf

namespace Concrete

/-- The actual rational `GSpin(M̃_a)` group in the manuscript. -/
abbrev G (D : Datum) (a : ℚ) := RealLocus.GSpin (formMtilde D a)

end Concrete

#print axioms cliffordAdjoint_mul
#print axioms GSpin

end RealLocus
