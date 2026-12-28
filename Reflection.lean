import QuadraticSpace

/-!
# Reflection in the distinguished vector

The reflection across `e` fixes the copy of `M` and negates the final
coordinate. These are the rational linear facts used in the real involution.
-/

namespace RealLocus.Concrete

/-- Reflection in the distinguished nonisotropic line, in the coordinate
splitting `M̃ = M ⊕ ℚe`. -/
def reflectE (D : Datum) : Mtilde D ≃ₗ[ℚ] Mtilde D where
  toFun v := (v.1, -v.2)
  invFun v := (v.1, -v.2)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' r x := by ext <;> simp

theorem reflectE_apply (D : Datum) (v : Mtilde D) :
    reflectE D v = (v.1, -v.2) := rfl

theorem reflectE_involutive (D : Datum) (v : Mtilde D) :
    reflectE D (reflectE D v) = v := by
  simp [reflectE_apply]

theorem reflectE_form (D : Datum) (a : ℚ) (v : Mtilde D) :
    formMtilde D a (reflectE D v) = formMtilde D a v := by
  simp [reflectE_apply, formMtilde_apply]

theorem reflectE_e (D : Datum) : reflectE D (e D) = -e D := by
  simp [reflectE_apply, e]

theorem reflectE_inclusion (D : Datum) (m : M D) :
    reflectE D (m, 0) = (m, 0) := by
  simp [reflectE_apply]

theorem reflectE_fixed_iff (D : Datum) (v : Mtilde D) :
    reflectE D v = v ↔ v.2 = 0 := by
  constructor
  · intro h
    have ht := congrArg Prod.snd h
    change -v.2 = v.2 at ht
    linarith
  · intro h
    apply Prod.ext
    · rfl
    · simp [reflectE_apply, h]

#print axioms reflectE_form
#print axioms reflectE_fixed_iff

end RealLocus.Concrete
