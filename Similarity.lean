import GSpinAction
import RealDomain
import Mathlib.LinearAlgebra.CliffordAlgebra.Even

/-!
# Similitudes, even Clifford algebras and `GSpin` (Theorem 1.3(2) of `gt-short.tex`)

Let `Φ : (V, Q) → (V', Q')` be a similitude of factor `λ`, i.e. a linear
equivalence with `Q' ∘ Φ = λ Q` and `λ` a unit. The manuscript adjoins `√λ`
and restricts the induced isomorphism of Clifford algebras to the even part.
Here the even map is built directly over the base ring from
`CliffordAlgebra.even.lift`, with `Ψ(u v) = λ⁻¹ Φ(u) Φ(v)`. The key extra
identity `Ψ(w x u) = λ⁻¹ Φ(w) Ψ(x) Φ(u)` for even `x` (proved by induction on
`x`) replaces the passage through `√λ` when transporting the normaliser
condition.

Main results.
* `Similitude.evenEquiv`: `C⁺(V, Q) ≃ₐ C⁺(V', Q')`, with `evenEquiv_ι`.
* `Similitude.gspinEquiv`: `GSpin Q ≃* GSpin Q'` (needs one vector `v₀` with
  `Q v₀` a unit), with `gspinEquiv_adjoint` (`Ad(Ψ g) ∘ Φ = Φ ∘ Ad g`) and
  `vectorAdjointLinear_gspinEquiv`.
* `Similitude.planeHomeomorph` (over `ℝ`, `λ > 0`): the induced homeomorphism of
  oriented positive planes, commuting with orientation reversal and
  intertwining isometries.
* `Concrete.gSimilarityEquiv` (`G_a ≃* G_{a'}` for `a' = λ c² a`) and
  `Concrete.domainSimilarityHomeomorph` (`𝒟_a ≃ₜ 𝒟_{a'}` carrying `σ_{a,𝒟}` to
  `σ_{a',𝒟}`). The domain map is induced by `Φ_ℝ = (φ ⊕ c⁻¹) ⊗ ℝ`
  (`realBaseChangeSimilitude`), the real base change of the same rational `Φ`
  that defines `gSimilarityEquiv`, and `domainSimilarityHomeomorph_smul` shows it
  intertwines rational `g ∈ G_a` (acting through `(Ad g) ⊗ ℝ`) with
  `gSimilarityEquiv g`. A version for an arbitrary real similitude `φ_ℝ` of `M_ℝ`
  is kept as `domainSimilarityHomeomorphOfReal`. The complex structure on `𝒟` is not yet defined, so "biholomorphism"
  is weakened to "homeomorphism".
-/

namespace RealLocus

open CliffordAlgebra

section Algebraic

variable {R : Type*} [CommRing R]
  {V : Type*} [AddCommGroup V] [Module R V]
  {V' : Type*} [AddCommGroup V'] [Module R V']

/-- A similitude `Φ : (V, Q) → (V', Q')` with unit factor `λ`: `Q' (Φ v) = λ Q v`. -/
structure Similitude (Q : QuadraticForm R V) (Q' : QuadraticForm R V') where
  toLinearEquiv : V ≃ₗ[R] V'
  factor : Rˣ
  map_app : ∀ v, Q' (toLinearEquiv v) = factor * Q v

namespace Similitude

variable {Q : QuadraticForm R V} {Q' : QuadraticForm R V'}

/-- The inverse similitude, of factor `λ⁻¹`. -/
def symm (Φ : Similitude Q Q') : Similitude Q' Q where
  toLinearEquiv := Φ.toLinearEquiv.symm
  factor := Φ.factor⁻¹
  map_app v := by
    have h := Φ.map_app (Φ.toLinearEquiv.symm v)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h, ← mul_assoc, Units.inv_mul, one_mul]

/-- The bilinear map `(u, v) ↦ λ⁻¹ Φ(u) Φ(v)` into `C⁺(V', Q')`. -/
def evenHom (Φ : Similitude Q Q') : EvenHom Q (even Q') where
  bilin := ((Φ.factor⁻¹ : Rˣ) : R) •
    (even.ι Q').bilin.compl₁₂ Φ.toLinearEquiv.toLinearMap Φ.toLinearEquiv.toLinearMap
  contract m := by
    show ((Φ.factor⁻¹ : Rˣ) : R) •
      (even.ι Q').bilin (Φ.toLinearEquiv m) (Φ.toLinearEquiv m) = _
    rw [(even.ι Q').contract, Φ.map_app, map_mul, ← Algebra.smul_def, smul_smul,
      Units.inv_mul, one_smul]
  contract_mid m₁ m₂ m₃ := by
    simp only [LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
      smul_mul_assoc, mul_smul_comm, (even.ι Q').contract_mid, Φ.map_app, smul_smul]
    congr 1
    linear_combination (Q m₂ * ((Φ.factor⁻¹ : Rˣ) : R)) * Units.inv_mul Φ.factor

/-- `Ψ : C⁺(V, Q) → C⁺(V', Q')`. -/
def evenMap (Φ : Similitude Q Q') : even Q →ₐ[R] even Q' :=
  even.lift Q Φ.evenHom

theorem evenMap_ι (Φ : Similitude Q Q') (u v : V) :
    Φ.evenMap ((even.ι Q).bilin u v) =
      ((Φ.factor⁻¹ : Rˣ) : R) • (even.ι Q').bilin (Φ.toLinearEquiv u) (Φ.toLinearEquiv v) :=
  even.lift_ι _ _ _ _

/-- `Ψ(u v) = λ⁻¹ Φ(u) Φ(v)` in the ambient Clifford algebra. -/
theorem coe_evenMap_ι (Φ : Similitude Q Q') (u v : V) :
    (Φ.evenMap ⟨ι Q u * ι Q v, ι_mul_ι_mem_evenOdd_zero Q u v⟩ : CliffordAlgebra Q') =
      ((Φ.factor⁻¹ : Rˣ) : R) •
        (ι Q' (Φ.toLinearEquiv u) * ι Q' (Φ.toLinearEquiv v)) := by
  have := congrArg Subtype.val (Φ.evenMap_ι u v)
  exact this

theorem symm_evenMap_evenMap (Φ : Similitude Q Q') (x : even Q) :
    Φ.symm.evenMap (Φ.evenMap x) = x := by
  have : Φ.symm.evenMap.comp Φ.evenMap = AlgHom.id R (even Q) := by
    ext u v
    simp only [EvenHom.compr₂_bilin, LinearMap.compr₂_apply, AlgHom.toLinearMap_apply,
      AlgHom.comp_apply, AlgHom.id_apply, evenMap_ι, map_smul]
    simp only [symm, LinearEquiv.symm_apply_apply, inv_inv, smul_smul, Units.inv_mul,
      one_smul]
  exact congrArg (fun f => f x) this

theorem evenMap_symm_evenMap (Φ : Similitude Q Q') (x : even Q') :
    Φ.evenMap (Φ.symm.evenMap x) = x := by
  have : Φ.evenMap.comp Φ.symm.evenMap = AlgHom.id R (even Q') := by
    ext u v
    simp only [EvenHom.compr₂_bilin, LinearMap.compr₂_apply, AlgHom.toLinearMap_apply,
      AlgHom.comp_apply, AlgHom.id_apply, evenMap_ι, map_smul]
    simp only [symm, LinearEquiv.apply_symm_apply, smul_smul, Units.inv_mul, one_smul]
  exact congrArg (fun f => f x) this

/-- The isomorphism of even Clifford algebras `Ψ : C⁺(V, Q) ≃ₐ C⁺(V', Q')`. -/
def evenEquiv (Φ : Similitude Q Q') : even Q ≃ₐ[R] even Q' :=
  AlgEquiv.ofAlgHom Φ.evenMap Φ.symm.evenMap
    (AlgHom.ext fun x => Φ.evenMap_symm_evenMap x)
    (AlgHom.ext fun x => Φ.symm_evenMap_evenMap x)

theorem evenEquiv_ι (Φ : Similitude Q Q') (u v : V) :
    (Φ.evenEquiv ⟨ι Q u * ι Q v, ι_mul_ι_mem_evenOdd_zero Q u v⟩ : CliffordAlgebra Q') =
      ((Φ.factor⁻¹ : Rˣ) : R) •
        (ι Q' (Φ.toLinearEquiv u) * ι Q' (Φ.toLinearEquiv v)) :=
  Φ.coe_evenMap_ι u v

theorem sandwich_mem (w u : V) {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) :
    ι Q w * x * ι Q u ∈ evenOdd Q 0 := by
  have h := SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (ι_mem_evenOdd_one Q w) hx) (ι_mem_evenOdd_one Q u)
  have h2 : (1 + 0 + 1 : ZMod 2) = 0 := by decide
  rw [h2] at h
  exact h

/-- The sandwich identity `Ψ(w x u) = λ⁻¹ Φ(w) Ψ(x) Φ(u)` for even `x`. -/
theorem coe_evenMap_sandwich (Φ : Similitude Q Q') (x : CliffordAlgebra Q)
    (hx : x ∈ evenOdd Q 0) (w u : V) :
    (Φ.evenMap ⟨ι Q w * x * ι Q u, sandwich_mem w u hx⟩ : CliffordAlgebra Q') =
      ((Φ.factor⁻¹ : Rˣ) : R) •
        (ι Q' (Φ.toLinearEquiv w) * (Φ.evenMap ⟨x, hx⟩ : CliffordAlgebra Q') *
          ι Q' (Φ.toLinearEquiv u)) := by
  induction x, hx using even_induction generalizing w u with
  | algebraMap r =>
    have e1 : (⟨ι Q w * algebraMap R _ r * ι Q u, sandwich_mem w u
        (SetLike.algebraMap_mem_graded _ _)⟩ : even Q) =
        r • ⟨ι Q w * ι Q u, ι_mul_ι_mem_evenOdd_zero Q w u⟩ := by
      apply Subtype.ext
      change ι Q w * algebraMap R _ r * ι Q u = r • (ι Q w * ι Q u)
      rw [Algebra.smul_def, ← Algebra.commutes, mul_assoc]
    have e2 : (⟨algebraMap R _ r, SetLike.algebraMap_mem_graded _ _⟩ : even Q) =
        algebraMap R (even Q) r := rfl
    rw [e1, map_smul, e2, AlgHom.commutes]
    change r • (Φ.evenMap ⟨ι Q w * ι Q u, _⟩ : CliffordAlgebra Q') = _
    rw [coe_evenMap_ι]
    change _ = _ • (_ * algebraMap R (CliffordAlgebra Q') r * _)
    rw [← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
    exact smul_comm _ _ _
  | add x y hx hy ihx ihy =>
    have e1 : (⟨ι Q w * (x + y) * ι Q u, sandwich_mem w u (Submodule.add_mem _ hx hy)⟩ :
        even Q) = ⟨ι Q w * x * ι Q u, sandwich_mem w u hx⟩ +
          ⟨ι Q w * y * ι Q u, sandwich_mem w u hy⟩ := by
      apply Subtype.ext
      change ι Q w * (x + y) * ι Q u = ι Q w * x * ι Q u + ι Q w * y * ι Q u
      rw [mul_add, add_mul]
    have e2 : (⟨x + y, Submodule.add_mem _ hx hy⟩ : even Q) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e1, e2, map_add, map_add, Subalgebra.coe_add, Subalgebra.coe_add, ihx, ihy,
      mul_add, add_mul, smul_add]
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
    have e1 : (⟨ι Q w * (ι Q m₁ * ι Q m₂ * x) * ι Q u, sandwich_mem w u
        ((even Q).mul_mem (ι_mul_ι_mem_evenOdd_zero Q m₁ m₂) hx)⟩ : even Q) =
        ⟨ι Q w * ι Q m₁, ι_mul_ι_mem_evenOdd_zero Q w m₁⟩ *
          ⟨ι Q m₂ * x * ι Q u, sandwich_mem m₂ u hx⟩ := by
      apply Subtype.ext
      change ι Q w * (ι Q m₁ * ι Q m₂ * x) * ι Q u = ι Q w * ι Q m₁ * (ι Q m₂ * x * ι Q u)
      simp only [mul_assoc]
    have e2 : (⟨ι Q m₁ * ι Q m₂ * x,
          (even Q).mul_mem (ι_mul_ι_mem_evenOdd_zero Q m₁ m₂) hx⟩ : even Q) =
        ⟨ι Q m₁ * ι Q m₂, ι_mul_ι_mem_evenOdd_zero Q m₁ m₂⟩ * ⟨x, hx⟩ := rfl
    rw [e1, e2, map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, coe_evenMap_ι,
      coe_evenMap_ι, ih]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]

/-- If `w g = g v` with `g` even, then `Φ(w) Ψ(g) = Ψ(g) Φ(v)`, provided some
`Q v₀` is a unit. -/
theorem ι_mul_evenMap_eq (Φ : Similitude Q Q') {v₀ : V} (hv₀ : IsUnit (Q v₀))
    (g : CliffordAlgebra Q) (hg : g ∈ evenOdd Q 0) (v w : V)
    (h : ι Q w * g = g * ι Q v) :
    ι Q' (Φ.toLinearEquiv w) * (Φ.evenMap ⟨g, hg⟩ : CliffordAlgebra Q') =
      (Φ.evenMap ⟨g, hg⟩ : CliffordAlgebra Q') * ι Q' (Φ.toLinearEquiv v) := by
  set G : CliffordAlgebra Q' := ((Φ.evenMap ⟨g, hg⟩ : even Q') : CliffordAlgebra Q')
  set a := ι Q' (Φ.toLinearEquiv v₀)
  -- Apply `Ψ` to `w g v₀ = g (v v₀)`.
  have hsplit : (⟨ι Q w * g * ι Q v₀, sandwich_mem w v₀ hg⟩ : even Q) =
      ⟨g, hg⟩ * ⟨ι Q v * ι Q v₀, ι_mul_ι_mem_evenOdd_zero Q v v₀⟩ := by
    apply Subtype.ext
    change ι Q w * g * ι Q v₀ = g * (ι Q v * ι Q v₀)
    rw [h, mul_assoc]
  have hΨ := congrArg (fun x => (Φ.evenMap x : CliffordAlgebra Q')) hsplit
  simp only [map_mul, Subalgebra.coe_mul] at hΨ
  rw [Φ.coe_evenMap_sandwich g hg w v₀, coe_evenMap_ι, mul_smul_comm] at hΨ
  have hΨ' : ι Q' (Φ.toLinearEquiv w) * G * a = G * ι Q' (Φ.toLinearEquiv v) * a := by
    have := congrArg (fun x => ((Φ.factor : Rˣ) : R) • x) hΨ
    simp only [smul_smul, Units.mul_inv, one_smul] at this
    rw [this, mul_assoc]
  -- Cancel `a`, using `a * a = λ Q v₀`, a unit.
  have ha : a * a = algebraMap R _ ((Φ.factor : R) * Q v₀) := by
    rw [ι_sq_scalar, Φ.map_app]
  have hu : IsUnit (algebraMap R (CliffordAlgebra Q') ((Φ.factor : R) * Q v₀)) :=
    ((Φ.factor.isUnit).mul hv₀).map _
  have := congrArg (fun x => x * a) hΨ'
  simp only [mul_assoc, ha] at this
  simp only [← mul_assoc] at this
  exact hu.mul_left_inj.mp this

/-- The unit `Ψ(g)` attached to a Clifford unit `g` with `g, g⁻¹` even. -/
def unitMap (Φ : Similitude Q Q') (g : (CliffordAlgebra Q)ˣ)
    (h₁ : (g : CliffordAlgebra Q) ∈ even Q)
    (h₂ : ((g⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ even Q) :
    (CliffordAlgebra Q')ˣ where
  val := Φ.evenMap ⟨g, h₁⟩
  inv := Φ.evenMap ⟨_, h₂⟩
  val_inv := by
    rw [← Subalgebra.coe_mul, ← map_mul]
    have : (⟨g, h₁⟩ * ⟨_, h₂⟩ : even Q) = 1 := Subtype.ext (Units.mul_inv g)
    rw [this, map_one]; rfl
  inv_val := by
    rw [← Subalgebra.coe_mul, ← map_mul]
    have : (⟨_, h₂⟩ * ⟨g, h₁⟩ : even Q) = 1 := Subtype.ext (Units.inv_mul g)
    rw [this, map_one]; rfl

theorem unitMap_adjoint (Φ : Similitude Q Q') {v₀ : V} (hv₀ : IsUnit (Q v₀))
    (g : (CliffordAlgebra Q)ˣ) (h₁ h₂) (v w : V)
    (h : cliffordAdjoint Q g (ι Q v) = ι Q w) :
    cliffordAdjoint Q' (Φ.unitMap g h₁ h₂) (ι Q' (Φ.toLinearEquiv v)) =
      ι Q' (Φ.toLinearEquiv w) := by
  have hc : ι Q w * g = g * ι Q v := by
    rw [← h, cliffordAdjoint, mul_assoc, Units.inv_mul, mul_one]
  have key := Φ.ι_mul_evenMap_eq hv₀ g h₁ v w hc
  have hvi : (Φ.evenMap ⟨g, h₁⟩ : CliffordAlgebra Q') * Φ.evenMap ⟨_, h₂⟩ = 1 :=
    (Φ.unitMap g h₁ h₂).val_inv
  unfold cliffordAdjoint
  change (Φ.evenMap ⟨g, h₁⟩ : CliffordAlgebra Q') * _ *
    (Φ.evenMap ⟨_, h₂⟩ : CliffordAlgebra Q') = _
  rw [← key, mul_assoc, hvi, mul_one]

theorem unitMap_preservesVectors (Φ : Similitude Q Q') {v₀ : V} (hv₀ : IsUnit (Q v₀))
    (g : (CliffordAlgebra Q)ˣ) (h₁ h₂) (hg : PreservesVectors Q g) :
    PreservesVectors Q' (Φ.unitMap g h₁ h₂) := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨w, hw⟩ := hg (ι Q (Φ.toLinearEquiv.symm y)) ⟨_, rfl⟩
  have := Φ.unitMap_adjoint hv₀ g h₁ h₂ (Φ.toLinearEquiv.symm y) w hw.symm
  rw [LinearEquiv.apply_symm_apply] at this
  exact ⟨_, this.symm⟩

/-- `Ψ` as a group homomorphism `GSpin Q →* GSpin Q'`. -/
def gspinHom (Φ : Similitude Q Q') {v₀ : V} (hv₀ : IsUnit (Q v₀)) :
    GSpin Q →* GSpin Q' where
  toFun g := ⟨Φ.unitMap g.1 g.2.1 g.2.2.1,
    (Φ.evenMap ⟨_, g.2.1⟩).2, (Φ.evenMap ⟨_, g.2.2.1⟩).2,
    Φ.unitMap_preservesVectors hv₀ _ _ _ g.2.2.2.1,
    Φ.unitMap_preservesVectors (v₀ := v₀) hv₀ g.1⁻¹ g.2.2.1 (by simpa using g.2.1)
      g.2.2.2.2⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    change ((Φ.evenMap 1 : even Q') : CliffordAlgebra Q') = 1
    rw [map_one]; rfl
  map_mul' g h := by
    apply Subtype.ext; apply Units.ext
    change ((Φ.evenMap (⟨_, g.2.1⟩ * ⟨_, h.2.1⟩) : even Q') : CliffordAlgebra Q') = _
    rw [map_mul]; rfl

theorem coe_gspinHom (Φ : Similitude Q Q') {v₀ : V} (hv₀ : IsUnit (Q v₀)) (g : GSpin Q) :
    (((Φ.gspinHom hv₀ g : GSpin Q') : (CliffordAlgebra Q')ˣ) : CliffordAlgebra Q') =
      Φ.evenMap ⟨_, g.2.1⟩ := rfl

/-- The isomorphism `Ψ : GSpin Q ≃* GSpin Q'` (Theorem 1.3(2), group part). -/
def gspinEquiv (Φ : Similitude Q Q') {v₀ : V} (hv₀ : IsUnit (Q v₀)) :
    GSpin Q ≃* GSpin Q' where
  toFun := Φ.gspinHom hv₀
  invFun := Φ.symm.gspinHom (v₀ := Φ.toLinearEquiv v₀) (by
    rw [Φ.map_app]; exact Φ.factor.isUnit.mul hv₀)
  left_inv g := by
    apply Subtype.ext; apply Units.ext
    exact congrArg Subtype.val (Φ.symm_evenMap_evenMap ⟨_, g.2.1⟩)
  right_inv g := by
    apply Subtype.ext; apply Units.ext
    exact congrArg Subtype.val (Φ.evenMap_symm_evenMap ⟨_, g.2.1⟩)
  map_mul' := (Φ.gspinHom hv₀).map_mul

theorem coe_gspinEquiv (Φ : Similitude Q Q') {v₀ : V} (hv₀ : IsUnit (Q v₀)) (g : GSpin Q) :
    (((Φ.gspinEquiv hv₀ g : GSpin Q') : (CliffordAlgebra Q')ˣ) : CliffordAlgebra Q') =
      Φ.evenEquiv ⟨_, g.2.1⟩ := rfl

/-- Compatibility with the adjoint action: if `g v g⁻¹ = w` then
`Ψ(g) Φ(v) Ψ(g)⁻¹ = Φ(w)`. -/
theorem gspinEquiv_adjoint (Φ : Similitude Q Q') {v₀ : V} (hv₀ : IsUnit (Q v₀))
    (g : GSpin Q) (v w : V) (h : cliffordAdjoint Q g.1 (ι Q v) = ι Q w) :
    cliffordAdjoint Q' (Φ.gspinEquiv hv₀ g).1 (ι Q' (Φ.toLinearEquiv v)) =
      ι Q' (Φ.toLinearEquiv w) :=
  Φ.unitMap_adjoint hv₀ g.1 _ _ v w h

/-- `Ad(Ψ g) ∘ Φ = Φ ∘ Ad(g)` on vectors. -/
theorem vectorAdjointLinear_gspinEquiv [Invertible (2 : R)] (Φ : Similitude Q Q')
    {v₀ : V} (hv₀ : IsUnit (Q v₀)) (g : GSpin Q) (v : V) :
    vectorAdjointLinear Q' (Φ.gspinEquiv hv₀ g) (Φ.toLinearEquiv v) =
      Φ.toLinearEquiv (vectorAdjointLinear Q g v) := by
  apply ι_injective Q'
  rw [ι_vectorAdjointLinear]
  exact Φ.gspinEquiv_adjoint hv₀ g v _ (ι_vectorAdjointLinear Q g v).symm

end Similitude

end Algebraic

/-! ## Oriented positive planes under a real similitude of positive factor -/

section Planes

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}
  {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {Q' : QuadraticForm ℝ V'}

namespace Similitude

open OrientedPositivePlanes

variable (Φ : Similitude Q Q')

/-- Positive factor. -/
def IsPositive : Prop := 0 < ((Φ.factor : ℝˣ) : ℝ)

theorem IsPositive.symm {Φ : Similitude Q Q'} (h : Φ.IsPositive) : Φ.symm.IsPositive := by
  change 0 < ((Φ.factor⁻¹ : ℝˣ) : ℝ)
  rw [Units.val_inv_eq_inv_val]
  exact inv_pos.mpr h

/-- `(u, v) ↦ (Φ u, Φ v)` on positive frames. -/
def mapFrame {Φ : Similitude Q Q'} (hΦ : Φ.IsPositive) (p : PositiveFrame Q) :
    PositiveFrame Q' :=
  ⟨(Φ.toLinearEquiv p.1.1, Φ.toLinearEquiv p.1.2), fun s t hst => by
    show 0 < Q' (s • Φ.toLinearEquiv p.1.1 + t • Φ.toLinearEquiv p.1.2)
    rw [← map_smul, ← map_smul, ← map_add, Φ.map_app]
    exact mul_pos hΦ (p.2 s t hst)⟩

theorem mapFrame_rel {Φ : Similitude Q Q'} (hΦ : Φ.IsPositive) {p q : PositiveFrame Q}
    (h : frameSetoid Q p q) : frameSetoid Q' (mapFrame hΦ p) (mapFrame hΦ q) := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  refine ⟨α, β, γ, δ, hdet, ?_, ?_⟩
  · show Φ.toLinearEquiv q.1.1 = α • Φ.toLinearEquiv p.1.1 + β • Φ.toLinearEquiv p.1.2
    rw [h1, map_add, map_smul, map_smul]
  · show Φ.toLinearEquiv q.1.2 = γ • Φ.toLinearEquiv p.1.1 + δ • Φ.toLinearEquiv p.1.2
    rw [h2, map_add, map_smul, map_smul]

/-- The induced map on oriented positive planes. -/
def planeMap {Φ : Similitude Q Q'} (hΦ : Φ.IsPositive) :
    OrientedPositivePlanes Q → OrientedPositivePlanes Q' :=
  Quotient.map' (mapFrame hΦ) (by intro p q h; exact mapFrame_rel hΦ h)

theorem planeMap_mk {Φ : Similitude Q Q'} (hΦ : Φ.IsPositive) (p : PositiveFrame Q) :
    planeMap hΦ (Quotient.mk'' p) = Quotient.mk'' (mapFrame hΦ p) := rfl

theorem planeMap_symm_planeMap {Φ : Similitude Q Q'} (hΦ : Φ.IsPositive)
    (x : OrientedPositivePlanes Q) : planeMap hΦ.symm (planeMap hΦ x) = x := by
  induction x using Quotient.inductionOn with
  | h p =>
    show Quotient.mk'' (mapFrame hΦ.symm (mapFrame hΦ p)) = Quotient.mk'' p
    congr 1
    exact Subtype.ext (Prod.ext (Φ.toLinearEquiv.symm_apply_apply _)
      (Φ.toLinearEquiv.symm_apply_apply _))

theorem planeMap_planeMap_symm {Φ : Similitude Q Q'} (hΦ : Φ.IsPositive)
    (x : OrientedPositivePlanes Q') : planeMap hΦ (planeMap hΦ.symm x) = x := by
  induction x using Quotient.inductionOn with
  | h p =>
    show Quotient.mk'' (mapFrame hΦ (mapFrame hΦ.symm p)) = Quotient.mk'' p
    congr 1
    exact Subtype.ext (Prod.ext (Φ.toLinearEquiv.apply_symm_apply _)
      (Φ.toLinearEquiv.apply_symm_apply _))

/-- The map commutes with orientation reversal. -/
theorem planeMap_conj {Φ : Similitude Q Q'} (hΦ : Φ.IsPositive)
    (x : OrientedPositivePlanes Q) : planeMap hΦ (conj Q x) = conj Q' (planeMap hΦ x) := by
  induction x using Quotient.inductionOn with
  | h p =>
    show Quotient.mk'' (mapFrame hΦ (conjFrame Q p)) =
      Quotient.mk'' (conjFrame Q' (mapFrame hΦ p))
    congr 1
    exact Subtype.ext (Prod.ext rfl (map_neg _ _))

/-- If `Φ ∘ g = g' ∘ Φ` for isometries `g, g'`, the plane map intertwines them. -/
theorem planeMap_smul {Φ : Similitude Q Q'} (hΦ : Φ.IsPositive)
    (g : isometryGroup Q) (g' : isometryGroup Q')
    (hg : ∀ v, Φ.toLinearEquiv ((g : V ≃ₗ[ℝ] V) v) = (g' : V' ≃ₗ[ℝ] V') (Φ.toLinearEquiv v))
    (x : OrientedPositivePlanes Q) : planeMap hΦ (g • x) = g' • planeMap hΦ x := by
  induction x using Quotient.inductionOn with
  | h p =>
    show Quotient.mk'' (mapFrame hΦ (OrientedPositivePlanes.mapFrame Q g p)) =
      Quotient.mk'' (OrientedPositivePlanes.mapFrame Q' g' (mapFrame hΦ p))
    congr 1
    exact Subtype.ext (Prod.ext (hg _) (hg _))

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  [FiniteDimensional ℝ V]
  [TopologicalSpace V'] [IsTopologicalAddGroup V'] [ContinuousSMul ℝ V'] [T2Space V']
  [FiniteDimensional ℝ V']

theorem continuous_planeMap {Φ : Similitude Q Q'} (hΦ : Φ.IsPositive) :
    Continuous (planeMap hΦ) := by
  have hc : Continuous (Φ.toLinearEquiv : V → V') :=
    LinearMap.continuous_of_finiteDimensional (Φ.toLinearEquiv : V →ₗ[ℝ] V')
  have hf : Continuous (mapFrame hΦ) :=
    ((hc.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (hc.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
  exact hf.quotient_map' (by intro p q h; exact mapFrame_rel hΦ h)

/-- The homeomorphism of oriented positive planes induced by a similitude of
positive factor. -/
def planeHomeomorph {Φ : Similitude Q Q'} (hΦ : Φ.IsPositive) :
    OrientedPositivePlanes Q ≃ₜ OrientedPositivePlanes Q' where
  toFun := planeMap hΦ
  invFun := planeMap hΦ.symm
  left_inv := planeMap_symm_planeMap hΦ
  right_inv := planeMap_planeMap_symm hΦ
  continuous_toFun := continuous_planeMap hΦ
  continuous_invFun := continuous_planeMap hΦ.symm

end Similitude

end Planes

/-! ## The concrete statement: `G_a ≅ G_{a'}` and `𝒟_a ≅ 𝒟_{a'}` -/

namespace Concrete

variable (D : Datum)

/-- `Φ = φ ⊕ c⁻¹` on `M̃_a = M ⊕ ℚe`, from a similitude `φ` of `(M, Q)` of
factor `λ`; a similitude `M̃_a → M̃_{λ c² a}` of factor `λ`. -/
def mtildeSimilitude (a c lam : ℚ) (hc : c ≠ 0) (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) :
    Similitude (formMtilde D a) (formMtilde D (lam * c ^ 2 * a)) where
  toLinearEquiv := φ.prodCongr (LinearEquiv.smulOfNeZero ℚ ℚ c⁻¹ (inv_ne_zero hc))
  factor := Units.mk0 lam hlam
  map_app v := by
    simp only [LinearEquiv.prodCongr_apply, LinearEquiv.smulOfNeZero_apply, formMtilde_apply,
      hφ, Units.val_mk0, smul_eq_mul]
    field_simp

/-- A vector of `M̃_a` of length `1`, independent of `a`. -/
def unitVector : Mtilde D := (((1, 1), 0), 0)

theorem formMtilde_unitVector (a : ℚ) : formMtilde D a (unitVector D) = 1 := by
  simp [unitVector, formMtilde_apply, formM_apply, smallForm]

/-- Theorem 1.3(2), group part: `G_a ≅ G_{a'}` for `a' = λ c² a`, compatible
with `Φ` (see `Similitude.vectorAdjointLinear_gspinEquiv`). -/
def gSimilarityEquiv (a c lam : ℚ) (hc : c ≠ 0) (hlam : lam ≠ 0) (φ : M D ≃ₗ[ℚ] M D)
    (hφ : ∀ m, formM D (φ m) = lam * formM D m) :
    G D a ≃* G D (lam * c ^ 2 * a) :=
  (mtildeSimilitude D a c lam hc hlam φ hφ).gspinEquiv (v₀ := unitVector D)
    (by rw [formMtilde_unitVector]; exact isUnit_one)

theorem gSimilarityEquiv_adjoint (a c lam : ℚ) (hc : c ≠ 0) (hlam : lam ≠ 0)
    (φ : M D ≃ₗ[ℚ] M D) (hφ : ∀ m, formM D (φ m) = lam * formM D m) (g : G D a)
    (v : Mtilde D) :
    vectorAdjointLinear _ (gSimilarityEquiv D a c lam hc hlam φ hφ g)
        ((mtildeSimilitude D a c lam hc hlam φ hφ).toLinearEquiv v) =
      (mtildeSimilitude D a c lam hc hlam φ hφ).toLinearEquiv
        (vectorAdjointLinear _ g v) :=
  Similitude.vectorAdjointLinear_gspinEquiv _ _ g v

/-! ### Real base change of rational endomorphisms of `M̃` -/

/-- Index set of the standard coordinate basis of `M̃ = ((ℚ × ℚ) × (ℚ × ℚⁿ)) × ℚ`. -/
abbrev BasisIndex := ((Unit ⊕ Unit) ⊕ (Unit ⊕ Fin D.rank)) ⊕ Unit

/-- The standard basis of `M̃` over `ℚ`. -/
noncomputable def ratBasis : Module.Basis (BasisIndex D) ℚ (Mtilde D) :=
  (((Module.Basis.singleton Unit ℚ).prod (Module.Basis.singleton Unit ℚ)).prod
    ((Module.Basis.singleton Unit ℚ).prod (Pi.basisFun ℚ (Fin D.rank)))).prod
      (Module.Basis.singleton Unit ℚ)

/-- The standard basis of `M̃_ℝ` over `ℝ`. -/
noncomputable def realBasis : Module.Basis (BasisIndex D) ℝ (RealMtilde D) :=
  (((Module.Basis.singleton Unit ℝ).prod (Module.Basis.singleton Unit ℝ)).prod
    ((Module.Basis.singleton Unit ℝ).prod (Pi.basisFun ℝ (Fin D.rank)))).prod
      (Module.Basis.singleton Unit ℝ)

theorem MtildeToReal_ratBasis (k : BasisIndex D) :
    MtildeToReal D (ratBasis D k) = realBasis D k := by
  rcases k with ((u | u) | (u | i)) | u <;>
    ext <;>
    simp [ratBasis, realBasis, MtildeToReal, MToReal, vectorCoordsToReal,
      Pi.single_apply, apply_ite]

theorem MtildeToReal_add (v w : Mtilde D) :
    MtildeToReal D (v + w) = MtildeToReal D v + MtildeToReal D w := by
  ext <;> simp [MtildeToReal, MToReal, vectorCoordsToReal]

theorem MtildeToReal_smul (q : ℚ) (v : Mtilde D) :
    MtildeToReal D (q • v) = (q : ℝ) • MtildeToReal D v := by
  ext <;> simp [MtildeToReal, MToReal, vectorCoordsToReal]

/-- `M̃ → M̃_ℝ` as an additive map. -/
def MtildeToRealHom : Mtilde D →+ RealMtilde D where
  toFun := MtildeToReal D
  map_zero' := by ext <;> simp [MtildeToReal, MToReal, vectorCoordsToReal]
  map_add' := MtildeToReal_add D

theorem MtildeToReal_sum {ι : Type*} (s : Finset ι) (g : ι → Mtilde D) :
    MtildeToReal D (∑ i ∈ s, g i) = ∑ i ∈ s, MtildeToReal D (g i) :=
  map_sum (MtildeToRealHom D) g s

/-- The real base change `f_ℝ = f ⊗ ℝ` of a `ℚ`-linear endomorphism of `M̃`, in the
standard coordinates. -/
noncomputable def realExt (f : Mtilde D →ₗ[ℚ] Mtilde D) : RealMtilde D →ₗ[ℝ] RealMtilde D :=
  (realBasis D).constr ℝ fun k => MtildeToReal D (f (ratBasis D k))

theorem realExt_realBasis (f : Mtilde D →ₗ[ℚ] Mtilde D) (k : BasisIndex D) :
    realExt D f (realBasis D k) = MtildeToReal D (f (ratBasis D k)) := by
  simp [realExt]

/-- `f_ℝ` extends `f`. -/
theorem realExt_rat (f : Mtilde D →ₗ[ℚ] Mtilde D) (v : Mtilde D) :
    realExt D f (MtildeToReal D v) = MtildeToReal D (f v) := by
  rw [← (ratBasis D).sum_repr v, MtildeToReal_sum, map_sum, map_sum, MtildeToReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MtildeToReal_smul, map_smul, MtildeToReal_ratBasis, realExt_realBasis, map_smul,
    MtildeToReal_smul]

theorem realExt_comp (f h : Mtilde D →ₗ[ℚ] Mtilde D) :
    realExt D (f ∘ₗ h) = realExt D f ∘ₗ realExt D h := by
  refine (realBasis D).ext fun k => ?_
  simp only [LinearMap.comp_apply, realExt_realBasis, realExt_rat]

theorem realExt_id : realExt D LinearMap.id = LinearMap.id := by
  refine (realBasis D).ext fun k => ?_
  simp only [realExt_realBasis, LinearMap.id_apply, MtildeToReal_ratBasis]

/-- Base change preserves commuting squares. -/
theorem realExt_comm (f h h' : Mtilde D →ₗ[ℚ] Mtilde D) (H : ∀ v, f (h v) = h' (f v))
    (x : RealMtilde D) : realExt D f (realExt D h x) = realExt D h' (realExt D f x) := by
  have e : f ∘ₗ h = h' ∘ₗ f := LinearMap.ext H
  have := congrArg (fun F => F x) (congrArg (realExt D) e)
  simpa only [realExt_comp, LinearMap.comp_apply] using this

/-- The real base change of a `ℚ`-linear automorphism of `M̃`. -/
noncomputable def realExtEquiv (f : Mtilde D ≃ₗ[ℚ] Mtilde D) :
    RealMtilde D ≃ₗ[ℝ] RealMtilde D :=
  LinearEquiv.ofLinearMap (realExt D f) (realExt D f.symm)
    (by
      have e : (f : Mtilde D →ₗ[ℚ] Mtilde D) ∘ₗ (f.symm : Mtilde D →ₗ[ℚ] Mtilde D) =
          LinearMap.id := LinearMap.ext fun v => by simp
      rw [← realExt_comp, e, realExt_id])
    (by
      have e : (f.symm : Mtilde D →ₗ[ℚ] Mtilde D) ∘ₗ (f : Mtilde D →ₗ[ℚ] Mtilde D) =
          LinearMap.id := LinearMap.ext fun v => by simp
      rw [← realExt_comp, e, realExt_id])

@[simp] theorem realExtEquiv_apply (f : Mtilde D ≃ₗ[ℚ] Mtilde D) (x : RealMtilde D) :
    realExtEquiv D f x = realExt D f x := rfl

/-- A rational identity `Q_{a'}(f v) = λ Q_a(v)` persists after base change:
`Q_{a',ℝ}(f_ℝ x) = λ Q_{a,ℝ}(x)` (comparison of polar forms on the standard basis). -/
theorem realFormMtilde_realExt (a a' lam : ℚ) (f : Mtilde D →ₗ[ℚ] Mtilde D)
    (hf : ∀ v, formMtilde D a' (f v) = lam * formMtilde D a v) (x : RealMtilde D) :
    realFormMtilde D a' (realExt D f x) = lam * realFormMtilde D a x := by
  have key : ∀ v : Mtilde D, realFormMtilde D a' (realExt D f (MtildeToReal D v)) =
      (lam : ℝ) * realFormMtilde D a (MtildeToReal D v) := by
    intro v
    rw [realExt_rat, realFormMtilde_rat, realFormMtilde_rat, hf, Rat.cast_mul]
  have hQ : (realFormMtilde D a').comp (realExt D f) = (lam : ℝ) • realFormMtilde D a := by
    apply QuadraticMap.polarBilin_injective (IsUnit.mk0 (2 : ℝ) two_ne_zero)
    refine LinearMap.ext_basis (realBasis D) (realBasis D) fun i j => ?_
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    rw [← MtildeToReal_ratBasis D i, ← MtildeToReal_ratBasis D j, ← MtildeToReal_add]
    simp only [QuadraticMap.comp_apply, smul_apply, smul_eq_mul, key]
  have := congrArg (fun Q : QuadraticForm ℝ (RealMtilde D) => Q x) hQ
  simpa only [QuadraticMap.comp_apply, smul_apply, smul_eq_mul] using this

/-- `r_e` over `ℝ` is the base change of the rational `r_e`. -/
theorem realReflectE_eq_realExt (x : RealMtilde D) :
    realReflectE D x = realExt D (reflectE D : Mtilde D →ₗ[ℚ] Mtilde D) x := by
  have : (realReflectE D : RealMtilde D →ₗ[ℝ] RealMtilde D) =
      realExt D (reflectE D : Mtilde D →ₗ[ℚ] Mtilde D) := by
    refine (realBasis D).ext fun k => ?_
    rw [realExt_realBasis, ← MtildeToReal_ratBasis, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      realReflectE_rat]
  exact congrArg (fun F => F x) this

/-! ### Rational points of `G_a` acting on `𝒟_a` -/

/-- A rational `g ∈ G_a` acts on `M̃_{a,ℝ}` by the real base change of `Ad g`, an
isometry of `Q_{a,ℝ}`. -/
noncomputable def ratIsometry (a : ℚ) (g : G D a) : isometryGroup (realFormMtilde D a) :=
  ⟨realExtEquiv D (vectorAdjointEquiv _ g), (mem_isometryGroup _).mpr fun v => by
    have h := realFormMtilde_realExt D a a 1 (vectorAdjointEquiv _ g : Mtilde D →ₗ[ℚ] Mtilde D)
      (fun w => by simpa using vectorAdjointEquiv_map_form _ g w) v
    simpa using h⟩

theorem ratIsometry_rat (a : ℚ) (g : G D a) (v : Mtilde D) :
    ((ratIsometry D a g : isometryGroup _) : RealMtilde D ≃ₗ[ℝ] RealMtilde D)
        (MtildeToReal D v) = MtildeToReal D (vectorAdjointLinear _ g v) :=
  realExt_rat D _ v

/-! ### The real similitude `Φ_ℝ` as base change of the rational `Φ` -/

/-- `Φ_ℝ`: the real base change of the rational similitude `Φ = φ ⊕ c⁻¹` of
`mtildeSimilitude`, a similitude `M̃_{a,ℝ} → M̃_{a',ℝ}` of factor `λ`. -/
noncomputable def realBaseChangeSimilitude (a c lam : ℚ) (hc : c ≠ 0) (hlam : lam ≠ 0)
    (φ : M D ≃ₗ[ℚ] M D) (hφ : ∀ m, formM D (φ m) = lam * formM D m) :
    Similitude (realFormMtilde D a) (realFormMtilde D (lam * c ^ 2 * a)) where
  toLinearEquiv := realExtEquiv D (mtildeSimilitude D a c lam hc hlam φ hφ).toLinearEquiv
  factor := Units.mk0 (lam : ℝ) (Rat.cast_ne_zero.mpr hlam)
  map_app v := by
    rw [Units.val_mk0, realExtEquiv_apply]
    exact realFormMtilde_realExt D a _ lam _
      (fun w => by
        have h := (mtildeSimilitude D a c lam hc hlam φ hφ).map_app w
        rwa [show (((mtildeSimilitude D a c lam hc hlam φ hφ).factor : ℚˣ) : ℚ) = lam from
          rfl] at h) v

/-- `Φ_ℝ` extends the rational `Φ`. -/
theorem realBaseChangeSimilitude_rat (a c lam : ℚ) (hc : c ≠ 0) (hlam : lam ≠ 0)
    (φ : M D ≃ₗ[ℚ] M D) (hφ : ∀ m, formM D (φ m) = lam * formM D m) (v : Mtilde D) :
    (realBaseChangeSimilitude D a c lam hc hlam φ hφ).toLinearEquiv (MtildeToReal D v) =
      MtildeToReal D ((mtildeSimilitude D a c lam hc hlam φ hφ).toLinearEquiv v) :=
  realExt_rat D _ v

theorem realBaseChangeSimilitude_isPositive (a c lam : ℚ) (hc : c ≠ 0) (hlam : 0 < lam)
    (φ : M D ≃ₗ[ℚ] M D) (hφ : ∀ m, formM D (φ m) = lam * formM D m) :
    (realBaseChangeSimilitude D a c lam hc hlam.ne' φ hφ).IsPositive := by
  change (0 : ℝ) < lam
  exact_mod_cast hlam

/-- Theorem 1.3(2), domain part: the homeomorphism `𝒟_a ≃ₜ 𝒟_{a'}` induced by
`Φ_ℝ = (φ ⊕ c⁻¹) ⊗ ℝ`, the real base change of the rational similitude that also
defines `gSimilarityEquiv`. -/
noncomputable def domainSimilarityHomeomorph (a c lam : ℚ) (hc : c ≠ 0) (hlam : 0 < lam)
    (φ : M D ≃ₗ[ℚ] M D) (hφ : ∀ m, formM D (φ m) = lam * formM D m) :
    RealDomain D a ≃ₜ RealDomain D (lam * c ^ 2 * a) :=
  Similitude.planeHomeomorph (realBaseChangeSimilitude_isPositive D a c lam hc hlam φ hφ)

/-- The domain homeomorphism carries `σ_{a,𝒟}` to `σ_{a',𝒟}`. -/
theorem domainSimilarityHomeomorph_sigmaD (a c lam : ℚ) (hc : c ≠ 0) (hlam : 0 < lam)
    (φ : M D ≃ₗ[ℚ] M D) (hφ : ∀ m, formM D (φ m) = lam * formM D m)
    (x : RealDomain D a) :
    domainSimilarityHomeomorph D a c lam hc hlam φ hφ (sigmaD D a x) =
      sigmaD D (lam * c ^ 2 * a) (domainSimilarityHomeomorph D a c lam hc hlam φ hφ x) := by
  change Similitude.planeMap _ (reflectionE D a • OrientedPositivePlanes.conj _ x) =
    reflectionE D _ • OrientedPositivePlanes.conj _ (Similitude.planeMap _ x)
  rw [Similitude.planeMap_smul _ (reflectionE D a) (reflectionE D (lam * c ^ 2 * a)),
    Similitude.planeMap_conj]
  intro v
  change realExt D _ (realReflectE D v) = realReflectE D (realExt D _ v)
  rw [realReflectE_eq_realExt, realReflectE_eq_realExt]
  refine realExt_comm D _ _ _ (fun w => ?_) v
  refine Prod.ext rfl ?_
  simp [mtildeSimilitude, reflectE_apply]

/-- The domain homeomorphism commutes with orientation reversal. -/
theorem domainSimilarityHomeomorph_conj (a c lam : ℚ) (hc : c ≠ 0) (hlam : 0 < lam)
    (φ : M D ≃ₗ[ℚ] M D) (hφ : ∀ m, formM D (φ m) = lam * formM D m)
    (x : RealDomain D a) :
    domainSimilarityHomeomorph D a c lam hc hlam φ hφ (OrientedPositivePlanes.conj _ x) =
      OrientedPositivePlanes.conj _ (domainSimilarityHomeomorph D a c lam hc hlam φ hφ x) :=
  Similitude.planeMap_conj _ x

/-- Compatibility of the two halves of Theorem 1.3(2): for rational `g ∈ G_a`, the
domain map intertwines `g` with `gSimilarityEquiv g`. -/
theorem domainSimilarityHomeomorph_smul (a c lam : ℚ) (hc : c ≠ 0) (hlam : 0 < lam)
    (φ : M D ≃ₗ[ℚ] M D) (hφ : ∀ m, formM D (φ m) = lam * formM D m) (g : G D a)
    (x : RealDomain D a) :
    domainSimilarityHomeomorph D a c lam hc hlam φ hφ (ratIsometry D a g • x) =
      ratIsometry D (lam * c ^ 2 * a) (gSimilarityEquiv D a c lam hc hlam.ne' φ hφ g) •
        domainSimilarityHomeomorph D a c lam hc hlam φ hφ x := by
  change Similitude.planeMap _ _ = _ • Similitude.planeMap _ x
  refine Similitude.planeMap_smul _ _ _ (fun v => ?_) x
  exact realExt_comm D
    ((mtildeSimilitude D a c lam hc hlam.ne' φ hφ).toLinearEquiv : Mtilde D →ₗ[ℚ] Mtilde D)
    (vectorAdjointEquiv _ g : Mtilde D →ₗ[ℚ] Mtilde D)
    (vectorAdjointEquiv _ (gSimilarityEquiv D a c lam hc hlam.ne' φ hφ g) :
      Mtilde D →ₗ[ℚ] Mtilde D)
    (fun w => (gSimilarityEquiv_adjoint D a c lam hc hlam.ne' φ hφ g w).symm) v

/-! ### General version: an arbitrary real similitude `φ_ℝ` of `M_ℝ` -/

/-- The real similitude `φ_ℝ ⊕ c⁻¹` of `M̃_{a,ℝ} → M̃_{a',ℝ}`, from any real
similitude `φ_ℝ` of `M_ℝ` of rational factor `λ`. -/
noncomputable def realMtildeSimilitude (a c lam : ℚ) (hc : c ≠ 0) (hlam : lam ≠ 0)
    (φ : RealM D ≃ₗ[ℝ] RealM D) (hφ : ∀ m, realFormM D (φ m) = lam * realFormM D m) :
    Similitude (realFormMtilde D a) (realFormMtilde D (lam * c ^ 2 * a)) where
  toLinearEquiv := φ.prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ ((c : ℝ)⁻¹) (inv_ne_zero (Rat.cast_ne_zero.mpr hc)))
  factor := Units.mk0 (lam : ℝ) (Rat.cast_ne_zero.mpr hlam)
  map_app v := by
    have hc' : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
    simp only [LinearEquiv.prodCongr_apply, LinearEquiv.smulOfNeZero_apply,
      realFormMtilde_apply, hφ, Units.val_mk0, smul_eq_mul, Rat.cast_mul, Rat.cast_pow]
    field_simp

theorem realMtildeSimilitude_isPositive (a c lam : ℚ) (hc : c ≠ 0) (hlam : 0 < lam)
    (φ : RealM D ≃ₗ[ℝ] RealM D) (hφ : ∀ m, realFormM D (φ m) = lam * realFormM D m) :
    (realMtildeSimilitude D a c lam hc hlam.ne' φ hφ).IsPositive := by
  change (0 : ℝ) < lam
  exact_mod_cast hlam

/-- The domain homeomorphism induced by an arbitrary real similitude `φ_ℝ` of `M_ℝ`. -/
noncomputable def domainSimilarityHomeomorphOfReal (a c lam : ℚ) (hc : c ≠ 0)
    (hlam : 0 < lam) (φ : RealM D ≃ₗ[ℝ] RealM D)
    (hφ : ∀ m, realFormM D (φ m) = lam * realFormM D m) :
    RealDomain D a ≃ₜ RealDomain D (lam * c ^ 2 * a) :=
  Similitude.planeHomeomorph (realMtildeSimilitude_isPositive D a c lam hc hlam φ hφ)

theorem domainSimilarityHomeomorphOfReal_sigmaD (a c lam : ℚ) (hc : c ≠ 0) (hlam : 0 < lam)
    (φ : RealM D ≃ₗ[ℝ] RealM D) (hφ : ∀ m, realFormM D (φ m) = lam * realFormM D m)
    (x : RealDomain D a) :
    domainSimilarityHomeomorphOfReal D a c lam hc hlam φ hφ (sigmaD D a x) =
      sigmaD D (lam * c ^ 2 * a)
        (domainSimilarityHomeomorphOfReal D a c lam hc hlam φ hφ x) := by
  change Similitude.planeMap _ (reflectionE D a • OrientedPositivePlanes.conj _ x) =
    reflectionE D _ • OrientedPositivePlanes.conj _ (Similitude.planeMap _ x)
  rw [Similitude.planeMap_smul _ (reflectionE D a) (reflectionE D (lam * c ^ 2 * a)),
    Similitude.planeMap_conj]
  intro v
  refine Prod.ext rfl ?_
  change (c : ℝ)⁻¹ • -v.2 = -((c : ℝ)⁻¹ • v.2)
  rw [smul_neg]

end Concrete

end RealLocus

#print axioms RealLocus.Similitude.evenEquiv
#print axioms RealLocus.Similitude.coe_evenMap_sandwich
#print axioms RealLocus.Similitude.gspinEquiv
#print axioms RealLocus.Similitude.vectorAdjointLinear_gspinEquiv
#print axioms RealLocus.Similitude.planeHomeomorph
#print axioms RealLocus.Concrete.gSimilarityEquiv
#print axioms RealLocus.Concrete.gSimilarityEquiv_adjoint
#print axioms RealLocus.Concrete.realFormMtilde_realExt
#print axioms RealLocus.Concrete.realBaseChangeSimilitude
#print axioms RealLocus.Concrete.domainSimilarityHomeomorph
#print axioms RealLocus.Concrete.domainSimilarityHomeomorph_sigmaD
#print axioms RealLocus.Concrete.domainSimilarityHomeomorph_conj
#print axioms RealLocus.Concrete.domainSimilarityHomeomorph_smul
#print axioms RealLocus.Concrete.domainSimilarityHomeomorphOfReal_sigmaD
