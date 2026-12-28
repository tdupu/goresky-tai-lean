import ShimuraDatum
import BlackBox.Defs.ReflexField
import TauCeti.Geometry.Shimura.ShimuraData.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# The reflex field of a Shimura datum, and `E(G, X) = ℚ` for the GSpin datum

## General part (`TauCeti.Shimura`), in `BlackBox/Defs/ReflexField.lean`

The general definitions below were moved on 2026-12-21 to `BlackBox/Defs/ReflexField.lean` (names
unchanged), so that the canonical-model boxes can use them without importing the project. They
are summarized here for the GSpin computation.

Let `G` be an affine group over `ℚ` (a commutative Hopf `ℚ`-algebra) and `X` a `G(ℝ)`-conjugacy
class of homomorphisms `h : 𝕊 → G_ℝ` (Tau Ceti's `ShimuraData.ConjugacyClass`).

* `hodgeCocharacter h : 𝔾_{m,ℂ} → G_ℂ` is `μ_h(z) = h_ℂ(z, 1)` (upstream
  `DeligneTorus.cocharacter`), transported along `ℂ ⊗_ℝ (ℝ ⊗_ℚ 𝒪(G)) ≅ ℂ ⊗_ℚ 𝒪(G)`
  (`baseChangeTowerIso`) so that it is a cocharacter of the *rational* group `G` over `ℂ`.
* `hodgeCocharacterClass X = c(X)`: its `G(ℂ)`-conjugacy class, independent of `h ∈ X`.
* `reflexField X = E(G, X) ⊆ ℂ`: the fixed field of `{σ ∈ Aut(ℂ/ℚ) : σ c(X) = c(X)}`
  (upstream `CocharacterClass.fieldOfDefinition`).

This is Deligne's definition (*Variétés de Shimura*, 1979, 2.2.1) as stated in Milne,
*Introduction to Shimura varieties* (2017), §12: "the reflex field `E(G,X)` is the field of
definition of `c(X)`", the field of definition of `c(X)` being the fixed field of the subgroup of
`Aut(ℂ)` stabilising `c(X)`. **Pinpoint unverified in this session** (the numbering "Def. 12.2"
was not re-read in the PDF); upstream `CocharacterClass/Galois.lean` cites Milne §12 for the same
construction.

* `reflexField_eq_bot_of_forall_smul_eq`: if every `σ ∈ Aut(ℂ/ℚ)` fixes `c(X)`, then `E = ℚ`
  (via Tau Ceti's `IsAlgClosed.fixedField_top_eq_bot`, `Aut(ℂ/ℚ)` has fixed field `ℚ`).

## The GSpin datum (`RealLocus.Concrete`)

`reflexField_deligneClass : reflexField (deligneClass D a x) = ⊥` for `0 < a`, i.e.
`E(G, X) = ℚ` for `G = GSpin(M̃_a)` and `X ∋ h_x`.

Proof. Take the rational positive frame `f₁ = ((1,1),0,0)`, `f₂ = e` (`Q f₁ = 1`, `Q f₂ = a`) and
`x₀` its oriented plane; `X` is the class of `h_{x₀}` (`G(ℝ)` is transitive on `𝒟`). Over the
Laurent ring `L = ℂ[T^{±1}]`, `μ_{h_{x₀}}(T) = e₊ + T e₋` in `L ⊗_ℚ C(Q̃_a)` with
`e_± = (1 ∓ iJ)/2` and `iJ = β (f₁ f₂)`, `β = i/√a`, `f₁ f₂ ∈ C(Q̃_a)` rational. A field
automorphism `σ` acts on coefficients and `σ(β) = ±β` because `β² = -1/a ∈ ℚ`. So `σ μ` is `μ`
itself, or `T e₋ + e₊ = μ_{h_{x̄₀}}` (`J_{x̄₀} = -J_{x₀}`), and `x̄₀` lies in the same real class.
Hence `σ c(X) = c(X)` for every `σ`, and `E = ℚ`.

## Missing

* Upstream's finiteness results for `fieldOfDefinition` (`isOpen_stabilizer`, finite degree,
  `fixingSubgroup_fieldOfDefinition`) need an integral extension. They do not apply to `ℂ/ℚ`, so
  `[E : ℚ] < ∞` and the converse of `reflexField_eq_bot_of_forall_smul_eq` are not proved. The
  route is a `ℚ̄`-form of `c(X)`: compare classes over `ℚ̄` and over `ℂ` for reductive `G`.
* `reflexField_deligneClass` assumes `0 < a` (signature `(2, n+1)`, so that `x₀` exists).
* The `PureDatum` for GSpin is not assembled (see `ShimuraDatum.lean`). So `E = ℚ` is stated for
  the class `deligneClass`, not as `PureDatum.reflexField`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All statements and proofs are AI-generated and kernel-checked; not reviewed by a
human.
-/

namespace RealLocus.Concrete

open CategoryTheory TauCeti RealLocus.GSpinScheme TensorProduct CliffordAlgebra QuadraticMap
  OrientedPositivePlanes

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

variable (D : Datum) (a : ℚ)

noncomputable section

/-! ### A rational oriented positive plane `x₀` -/

/-- The rational vector `f₁ = ((1,1),0,0) ∈ M̃_a`, with `Q̃_a(f₁) = 1`. -/
def ratF₁ : Mtilde D := (((1, 1), 0), 0)

/-- `Q̃_a(s f₁ + t e) = s² + a t²`. -/
theorem realFormMtilde_ratFrame (s t : ℝ) :
    realFormMtilde D a (s • MtildeToReal D (ratF₁ D) + t • MtildeToReal D (e D)) =
      s ^ 2 + a * t ^ 2 := by
  have hv : s • MtildeToReal D (ratF₁ D) + t • MtildeToReal D (e D) =
      (((s, s), 0), t) := by
    simp only [MtildeToReal, MToReal, vectorCoordsToReal, ratF₁, e]
    ext <;> simp
  rw [hv, realFormMtilde_apply, realFormM_apply]
  simp only [map_zero]
  ring

theorem isPositiveFrame_ratFrame (ha : 0 < a) :
    IsPositiveFrame (realFormMtilde D a) (MtildeToReal D (ratF₁ D), MtildeToReal D (e D)) := by
  intro s t hst
  rw [realFormMtilde_ratFrame]
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 := mul_nonneg ha'.le (sq_nonneg t)
  rcases hst with hs | ht
  · have := lt_of_le_of_ne (sq_nonneg s) (Ne.symm (pow_ne_zero 2 hs))
    linarith
  · have := mul_pos ha' (lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 ht)))
    nlinarith [sq_nonneg s]

/-- **The base point `x₀ ∈ 𝒟`**: the oriented plane of the rational frame `(f₁, e)`. -/
def x₀ (ha : 0 < a) : RealDomain D a :=
  Quotient.mk'' ⟨(MtildeToReal D (ratF₁ D), MtildeToReal D (e D)), isPositiveFrame_ratFrame D a ha⟩

theorem gram_ratFrame :
    gram (realFormMtilde D a) (MtildeToReal D (ratF₁ D)) (MtildeToReal D (e D)) = a := by
  have h1 := realFormMtilde_ratFrame D a 1 0
  have h2 := realFormMtilde_ratFrame D a 0 1
  have h3 := realFormMtilde_ratFrame D a 1 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at h1 h2 h3
  simp only [gram, QuadraticMap.polar, h1, h2, h3]
  ring

/-- The rational bivector `f₁ e - e f₁ ∈ C(Q̃_a)`. -/
def ratBivector : CliffordAlgebra (formMtilde D a) :=
  ι (formMtilde D a) (ratF₁ D) * ι _ (e D) - ι _ (e D) * ι _ (ratF₁ D)

/-- The real scalar `r = 1/(2√a)`, so that `J_{x₀} = r (f₁ e - e f₁)`. -/
def ratScalar : ℝ := (Real.sqrt a)⁻¹ * (1 / 2)

/-- `J_{x₀} = r ⊗ (f₁ e - e f₁)` in `ℝ ⊗[ℚ] C(Q̃_a)`. -/
theorem cliffBridge_planeJ_x₀ (ha : 0 < a) :
    cliffBridge D a (planeJ _ (x₀ D a ha)) = ratScalar a ⊗ₜ[ℚ] ratBivector D a := by
  change cliffBridge D a ((Real.sqrt (gram _ (MtildeToReal D (ratF₁ D)) (MtildeToReal D (e D))))⁻¹ •
    wedge _ (MtildeToReal D (ratF₁ D)) (MtildeToReal D (e D))) = _
  rw [gram_ratFrame, wedge, map_smul, map_smul, map_sub, map_mul, map_mul,
    cliffBridge_ι_MtildeToReal, cliffBridge_ι_MtildeToReal, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← tmul_sub, smul_smul, smul_tmul', smul_eq_mul,
    mul_one, ratScalar, ratBivector]

/-- `β = i/(2√a)`. -/
def ratBeta : ℂ := Complex.I * algebraMap ℝ ℂ (ratScalar a)

/-- `β² = -1/(4a)` is rational, so every `σ ∈ Aut(ℂ/ℚ)` sends `β` to `±β`. -/
theorem galois_ratBeta (ha : 0 < a) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ (ratBeta a) = ratBeta a ∨ σ (ratBeta a) = -ratBeta a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha'.le
  have hr : ratScalar a * ratScalar a = ((1 / (4 * a) : ℚ) : ℝ) := by
    have e1 : ratScalar a * ratScalar a = (Real.sqrt a * Real.sqrt a)⁻¹ * (1 / 4) := by
      rw [ratScalar]; ring
    rw [e1, hs]; push_cast; ring
  have hβ : ratBeta a * ratBeta a = algebraMap ℚ ℂ (-(1 / (4 * a))) := by
    have e2 : ratBeta a * ratBeta a =
        (Complex.I * Complex.I) * algebraMap ℝ ℂ (ratScalar a * ratScalar a) := by
      rw [ratBeta, map_mul]; ring
    rw [e2, hr, Complex.I_mul_I, map_neg, neg_one_mul, map_ratCast, eq_ratCast (algebraMap ℚ ℂ)]
  have h : σ (ratBeta a) * σ (ratBeta a) = ratBeta a * ratBeta a := by
    rw [← map_mul, hβ, AlgEquiv.commutes]
  exact mul_self_eq_mul_self_iff.mp h

/-! ### Galois twists of `h_x` on points, over any complex algebra -/

section Twist

variable {E : Type} [CommRing E] [Algebra ℝ E] [Algebra ℚ E] [IsScalarTower ℚ ℝ E]
  [Algebra ℂ E] [IsScalarTower ℝ ℂ E]

/-- `i J_x ∈ E ⊗[ℚ] C(Q̃_a)`, so that `e_± = (1 ∓ i J_x)/2`. -/
abbrev iJ (x : RealDomain D a) : E ⊗[ℚ] CliffordAlgebra (formMtilde D a) :=
  algebraMap E _ iE * JR D a x

omit [IsScalarTower ℝ ℂ E] in
theorem ePlus_eq (x : RealDomain D a) :
    ePlus D a (E := E) x = algebraMap E _ hE * (1 - algebraMap E _ iE * JR D a x) := by
  simp [ePlus, evJ, pPlus]

omit [IsScalarTower ℝ ℂ E] in
theorem eMinus_eq (x : RealDomain D a) :
    eMinus D a (E := E) x = algebraMap E _ hE * (1 + algebraMap E _ iE * JR D a x) := by
  simp [eMinus, evJ, pMinus]

omit [Algebra ℂ E] [IsScalarTower ℝ ℂ E] in
theorem JR_conj (x : RealDomain D a) : JR D a (R := E) (conj _ x) = -JR D a x := by
  rw [JR, JR, planeJ_conj, map_neg]

omit [Algebra ℂ E] [IsScalarTower ℝ ℂ E] in
theorem hE_eq : (hE : E) = algebraMap ℚ E (1 / 2) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℝ E]
  norm_num

/-- `i J_{x₀} = β ⊗ (f₁ e - e f₁)`. -/
theorem iE_mul_JR_x₀ (ha : 0 < a) :
    algebraMap E (E ⊗[ℚ] CliffordAlgebra (formMtilde D a)) iE * JR D a (x₀ D a ha) =
      algebraMap ℂ E (ratBeta a) ⊗ₜ ratBivector D a := by
  rw [JR, gammaR, AlgHom.comp_apply, cliffBridge_planeJ_x₀, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.ofId_apply]
  congr 1
  rw [ratBeta, map_mul, ← IsScalarTower.algebraMap_apply ℝ ℂ E]

/-- **Twisting `h_x` by a ring automorphism on the coefficients.** If `φ` fixes the two split
coordinates of `t` and carries `i J_x` to `i J_{x'}`, it carries `h_x(t)` to `h_{x'}(t)`. -/
theorem tmap_psiR_of_twist (φ : E →ₐ[ℚ] E) (x x' : RealDomain D a) (t : CtE E)
    (h₁ : φ (complexTensorProductEquivProd E t).1 = (complexTensorProductEquivProd E t).1)
    (h₂ : φ (complexTensorProductEquivProd E t).2 = (complexTensorProductEquivProd E t).2)
    (hK : tmap (formMtilde D a) φ (algebraMap E _ iE * JR D a x) =
      algebraMap E _ iE * JR D a x') :
    tmap (formMtilde D a) φ (psiR D a x t) = psiR D a x' t := by
  have halg (s : E) :
      tmap (formMtilde D a) φ (algebraMap E (E ⊗[ℚ] CliffordAlgebra (formMtilde D a)) s) =
      algebraMap E _ (φ s) := by
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hhE : φ hE = hE := by rw [hE_eq, φ.commutes]
  rw [psiR_eq_split, psiR_eq_split, ePlus_eq, eMinus_eq, ePlus_eq, eMinus_eq]
  set K := algebraMap E (E ⊗[ℚ] CliffordAlgebra (formMtilde D a)) iE * JR D a x
  set K' := algebraMap E (E ⊗[ℚ] CliffordAlgebra (formMtilde D a)) iE * JR D a x'
  simp only [map_add, map_mul, map_sub, map_one, halg, h₁, h₂, hhE, hK]

end Twist

/-- `μ(z)` splits as `(z, 1)`. -/
theorem split_mu (A : Type) [CommRing A] [Algebra ℝ A] [Algebra ℂ A] [IsScalarTower ℝ ℂ A]
    (z : Aˣ) :
    complexTensorProductEquivProd A
      ((DeligneTorus.pointsMulEquiv A (DeligneTorus.mu A z) : (CtE A)ˣ) : CtE A) =
        ((z : A), 1) := by
  have h := DeligneTorus.complexSplitting_mu (R := A) z
  ext
  · rw [← DeligneTorus.coe_complexSplitting_fst, h]
  · rw [← DeligneTorus.coe_complexSplitting_snd, h]
    rfl

/-- The conjugation action of `G_ℝ(ℝ)` on homomorphisms `𝕊 → G_ℝ` (as in `ShimuraDatum.lean`). -/
noncomputable local instance {D : Datum} {a : ℚ} :
    MulAction (HopfAlgebra.points (R := ℝ) (H := ℝ ⊗[ℚ] (gspinHopf D a)) (CommAlgCat.of ℝ ℝ))
      (TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a) ⟶
        _root_.CommHopfAlgCat.of ℝ DeligneTorus.S) :=
  CommHopfAlgCat.instMulActionHom (H := TauCeti.CommHopfAlgCat.baseChange (K := ℝ) (gspinHopf D a))
    (L := _root_.CommHopfAlgCat.of ℝ DeligneTorus.S)

/-! ### `μ_{h_x}` on coordinates -/

/-- The universal point `μ_{h_x}(T) ∈ G(ℂ[T^{±1}])`, as a function on `𝒪(G)`: under
`G(A) ⊆ (A ⊗ C(Q̃_a))ˣ` it is `e₊ + T e₋`. -/
def hodgePointFun (x : RealDomain D a) : gspinHopf D a → LaurentPolynomial ℂ :=
  letI := ratAlgebra (LaurentPolynomial ℂ)
  haveI := ratAlgebra_isScalarTower (LaurentPolynomial ℂ)
  ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (LaurentPolynomial ℂ))).symm
    (deligneR D a x (DeligneTorus.pointsMulEquiv (LaurentPolynomial ℂ)
      (DeligneTorus.mu (LaurentPolynomial ℂ) (LaurentPolynomial.genericUnit ℂ))))).ofConv

/-- The Hodge cocharacter of `h_x` on a rational coordinate function is `hodgePointFun`. -/
theorem hodgeCocharacter_deligneHom_hom_one_tmul (x : RealDomain D a) (f : gspinHopf D a) :
    (Shimura.hodgeCocharacter (deligneHom D a x)).hom ((1 : ℂ) ⊗ₜ[ℚ] f) =
      hodgePointFun D a x f := by
  rw [Shimura.hodgeCocharacter_hom_one_tmul]
  have hid : laurentEval (R := ℂ) (LaurentPolynomial.genericUnit ℂ) = AlgHom.id ℂ _ :=
    (laurentEval_unique _ (AlgHom.id ℂ _) (by simp)).symm
  rw [← AlgHom.id_apply (R := ℂ) ((DeligneTorus.cocharacter (deligneHom D a x)).hom _), ← hid,
    DeligneTorus.laurentEval_cocharacter_one_tmul]
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply (deligneHom D a x)
    (CommAlgCat.of ℝ (LaurentPolynomial ℂ)), deligneHom_points]
  let := ratAlgebra (LaurentPolynomial ℂ)
  have := ratAlgebra_isScalarTower (LaurentPolynomial ℂ)
  simp [deligneComp, hodgePointFun]

/-- **Galois twist of `μ_{h_{x₀}}`.** For `σ ∈ Aut(ℂ/ℚ)` acting on coefficients, `σ μ_{h_{x₀}}`
is `μ_{h_{x₀}}` or `μ_{h_{x̄₀}}` (according as `σ β = ±β`). -/
theorem mapRingEquiv_hodgePointFun_x₀ (ha : 0 < a) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ x' : RealDomain D a, ∀ f : gspinHopf D a,
      AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv (hodgePointFun D a (x₀ D a ha) f) =
        hodgePointFun D a x' f := by
  let := ratAlgebra (LaurentPolynomial ℂ)
  have := ratAlgebra_isScalarTower (LaurentPolynomial ℂ)
  let φ : LaurentPolynomial ℂ →ₐ[ℚ] LaurentPolynomial ℂ :=
    (AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv :
      LaurentPolynomial ℂ →+* LaurentPolynomial ℂ).toRatAlgHom
  have : SMulCommClass ℚ (LaurentPolynomial ℂ) (LaurentPolynomial ℂ) :=
    ⟨fun q x y => by rw [smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]; ring⟩
  have hφ (p : LaurentPolynomial ℂ) : φ p = AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv p := rfl
  have hφC (z : ℂ) : φ (algebraMap ℂ _ z) = algebraMap ℂ _ (σ z) := by
    rw [hφ]
    show AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv (AddMonoidAlgebra.single 0 z) =
      AddMonoidAlgebra.single 0 (σ z)
    rw [AddMonoidAlgebra.mapRingEquiv_single]
    rfl
  have hφT : φ ((LaurentPolynomial.genericUnit ℂ : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) =
      ((LaurentPolynomial.genericUnit ℂ : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) := by
    rw [hφ, LaurentPolynomial.genericUnit_val]
    show AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv (AddMonoidAlgebra.single 1 1) =
      AddMonoidAlgebra.single 1 1
    rw [AddMonoidAlgebra.mapRingEquiv_single, map_one]
  have reduce : ∀ x' : RealDomain D a,
      tmap (formMtilde D a) φ (iJ D a (E := LaurentPolynomial ℂ) (x₀ D a ha)) =
        iJ D a x' →
      ∀ f : gspinHopf D a, AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv
        (hodgePointFun D a (x₀ D a ha) f) = hodgePointFun D a x' f := by
    intro x' hK f
    have hs := split_mu (LaurentPolynomial ℂ) (LaurentPolynomial.genericUnit ℂ)
    have hpt : AlgHom.mapValue φ ((pointsMulEquiv (formMtilde D a)
        (CommAlgCat.of ℚ (LaurentPolynomial ℂ))).symm (deligneR D a (x₀ D a ha)
          (DeligneTorus.pointsMulEquiv (LaurentPolynomial ℂ)
            (DeligneTorus.mu (LaurentPolynomial ℂ) (LaurentPolynomial.genericUnit ℂ))))) =
        (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (LaurentPolynomial ℂ))).symm
          (deligneR D a x' (DeligneTorus.pointsMulEquiv (LaurentPolynomial ℂ)
            (DeligneTorus.mu (LaurentPolynomial ℂ) (LaurentPolynomial.genericUnit ℂ)))) := by
      rw [MulEquiv.eq_symm_apply]
      have h := map_pointsMulEquiv (Q := formMtilde D a)
        (A := CommAlgCat.of ℚ (LaurentPolynomial ℂ)) (B := CommAlgCat.of ℚ (LaurentPolynomial ℂ))
        (CommAlgCat.ofHom φ) ((pointsMulEquiv (formMtilde D a)
          (CommAlgCat.of ℚ (LaurentPolynomial ℂ))).symm (deligneR D a (x₀ D a ha)
            (DeligneTorus.pointsMulEquiv (LaurentPolynomial ℂ)
              (DeligneTorus.mu (LaurentPolynomial ℂ) (LaurentPolynomial.genericUnit ℂ)))))
      rw [MulEquiv.apply_symm_apply, CommAlgCat.hom_ofHom] at h
      rw [← h]
      apply Subtype.ext
      apply Units.ext
      rw [coe_pointsMap, coe_deligneR, coe_deligneR]
      exact tmap_psiR_of_twist D a φ _ _ _ (by rw [hs]; exact hφT) (by rw [hs]; exact map_one φ) hK
    exact congrArg (fun p => p.ofConv f) hpt
  rcases galois_ratBeta a ha σ with hβ | hβ
  · refine ⟨x₀ D a ha, reduce _ ?_⟩
    rw [iJ, iE_mul_JR_x₀]
    simp only [Algebra.TensorProduct.map_tmul, hφC, hβ, AlgHom.id_apply]
  · refine ⟨conj _ (x₀ D a ha), reduce _ ?_⟩
    rw [iJ, iJ, JR_conj, mul_neg, iE_mul_JR_x₀]
    simp only [Algebra.TensorProduct.map_tmul, hφC, hβ, map_neg, neg_tmul, AlgHom.id_apply]

/-- **`σ μ_{h_{x₀}} = μ_{h_{x'}}`** for some `x' ∈ 𝒟`, at the level of Hopf morphisms. -/
theorem exists_scalarConjCocharacter_eq (ha : 0 < a) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ x' : RealDomain D a,
      CocharacterClass.scalarConjCocharacter σ
          (Shimura.hodgeCocharacter (deligneHom D a (x₀ D a ha))) =
        Shimura.hodgeCocharacter (deligneHom D a x') := by
  obtain ⟨x', hx'⟩ := mapRingEquiv_hodgePointFun_x₀ D a ha σ
  refine ⟨x', Shimura.cocharacter_ext fun f => ?_⟩
  rw [CocharacterClass.scalarConjCocharacter_hom_one_tmul,
    hodgeCocharacter_deligneHom_hom_one_tmul, hodgeCocharacter_deligneHom_hom_one_tmul, hx']

/-- Every `h_y` lies in the real class of `h_x` (`G(ℝ)` is transitive on `𝒟`). -/
theorem deligneHom_mem_orbit_deligneClass (ha : a ≠ 0) (x y : RealDomain D a) :
    deligneHom D a y ∈ (deligneClass D a x).orbit := by
  obtain ⟨g, hg⟩ := exists_smul_deligneHom_eq D a ha x y
  show deligneHom D a y ∈ (ShimuraData.ConjugacyClass.ofHom (deligneHom D a x)).orbit
  rw [ShimuraData.ConjugacyClass.orbit_ofHom]
  exact ⟨g, hg⟩

/-- **`E(G, X) = ℚ` for the GSpin datum** (`gt-short.tex`, thm:main(1); Madapusi Pera 2016,
§3.1 states the reflex field is `ℚ`). -/
theorem reflexField_deligneClass (ha : 0 < a) (x : RealDomain D a) :
    Shimura.reflexField (deligneClass D a x) = ⊥ := by
  have hx₀ := deligneHom_mem_orbit_deligneClass D a ha.ne' x (x₀ D a ha)
  apply Shimura.reflexField_eq_bot_of_forall_smul_eq
  intro σ
  obtain ⟨x', hx'⟩ := exists_scalarConjCocharacter_eq D a ha σ
  rw [Shimura.hodgeCocharacterClass_eq_of_mem_orbit hx₀, CocharacterClass.smul_ofHom, hx',
    ← Shimura.hodgeCocharacterClass_eq_of_mem_orbit
      (deligneHom_mem_orbit_deligneClass D a ha.ne' x x')]
  exact Shimura.hodgeCocharacterClass_eq_of_mem_orbit hx₀

end

end RealLocus.Concrete

#print axioms TauCeti.Shimura.hodgeCocharacter_hom_one_tmul
#print axioms TauCeti.Shimura.hodgeCocharacterClass_ofHom
#print axioms TauCeti.Shimura.mem_reflexField_iff
#print axioms TauCeti.Shimura.reflexField_eq_bot_of_forall_smul_eq
#print axioms TauCeti.Shimura.PureDatum.reflexField
#print axioms RealLocus.Concrete.hodgeCocharacter_deligneHom_hom_one_tmul
#print axioms RealLocus.Concrete.mapRingEquiv_hodgePointFun_x₀
#print axioms RealLocus.Concrete.exists_scalarConjCocharacter_eq
#print axioms RealLocus.Concrete.reflexField_deligneClass
