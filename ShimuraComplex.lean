import GPlus
import GSpinScheme
import ClassNumber
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# The complex points `Sh_K(ℂ)`, the involution `σ` and the components

`latex/real-locus/gt-short.tex`, §1.1 ("Shimura varieties"), Lemma 3.2 (`lem:sigma`, first
claims) and §2/§5 (the imported Milne Lemma 5.13, proved here).

Throughout `G = GSpin(M̃_a)` over `ℚ` (`RealLocus.Concrete.G D a`, the rational points of the
group scheme `RealLocus.Concrete.gspinHopf D a`), `𝒟` is the real domain of oriented positive
planes (`RealLocus.Concrete.RealDomain D a`), and `G(𝔸_f)` is
`FiniteAdelicPoints R ℚ (gspinHopf D a)` for a Dedekind domain `R` with fraction field `ℚ`
(`R = ℤ` gives `RealLocus.Concrete.finiteAdelicPoints D a`; `R = 𝓞 ℚ` is the ring the class
number black box is stated over). `K ≤ G(𝔸_f)` is an arbitrary subgroup; the properties used
are hypotheses that are properties of `K` (e-stability `eKe⁻¹ ⊆ K`, openness).

## Contents

1. **Base change and the actions.** `cliffToReal : C(M̃_a) → C(M̃_a ⊗ ℝ)` (the `ℚ`-algebra map
   induced by `M̃_a → M̃_a ⊗ ℝ`) maps `G(ℚ)` into `G(ℝ)` (`toReal`); `G(ℚ)` acts on `𝒟` through
   `ratIso = Ad ∘ toReal` (GPlus.lean's `adIso`) and on `G(𝔸_f)` through the diagonal
   `diagQ` (Tau Ceti `finiteDiagonal`). `GPlusQ := {γ : Ns(γ) > 0} = toReal⁻¹(G(ℝ)₊)`.
2. **`Sh_K(ℂ) := G(ℚ) \ (𝒟 × G(𝔸_f) / K)`** (`Sh`), the quotient of `𝒟 × G(𝔸_f)` by
   `(x, g) ~ (γ x, γ g k)`, with the quotient topology (the product topology on `𝒟 × G(𝔸_f)`;
   for open `K` this is the topology of `𝒟 × G(𝔸_f)/K` with `G(𝔸_f)/K` discrete).
3. **`Ad(e)` on points.** On `A`-points of the group scheme, for every `ℚ`-algebra `A`,
   `g ↦ (1 ⊗ e) g (1 ⊗ e)⁻¹` (`adEPoints`), natural in `A`, hence a Hopf endomorphism
   (`adEHopf`, Tau Ceti `NatTrans.homFromCommHopfAlgCatOfCorepresentableBy`) and a continuous
   involution of `G(𝔸_f)` (`adEAdelic`) restricting to Grading.lean's `conjEHom` on `G(ℚ)`
   (`adEAdelic_diagQ`). `σ[x, g] = [r_e x̄, e g e⁻¹]` (`sigmaSh`) is well defined when
   `eKe⁻¹ ⊆ K`, an involution, and continuous (`sigmaSh_sigmaSh`, `continuous_sigmaSh`).
4. **Components (Milne, Lemma 5.13).** For `a > 0`: `γ₀ = e w` with `Q̃(w) = -1` has
   `Ns(γ₀) = -a < 0` (`Ns_toReal_gamma0`), so every class has a representative in `𝒟⁺`, and
   `compMap : Σ_j Γ_j\𝒟⁺ → Sh_K(ℂ)`, `(j, [x]) ↦ [x, g_j]`, is a continuous bijection
   (`compMap_bijective`, `continuous_compMap`, `compEquiv`), and a homeomorphism when `K` is
   open (`isOpenMap_compMap`, `compHomeomorph`), where `j` runs over
   `G(ℚ)₊ \ G(𝔸_f) / K`, `g_j` is a representative and `Γ_j = G(ℚ)₊ ∩ g_j K g_j⁻¹`.
   The index set is finite if `G(ℚ)\G(𝔸_f)/K` is (`finite_compIndex_of_finite`, using
   `[G(ℚ) : G(ℚ)₊] ≤ 2`), in particular, over `R = 𝓞 ℚ`, for open `K` as soon as `G` has an
   integral model over `𝓞 ℚ` (`finite_compIndex`, from the approved box B2 through
   ClassNumber.lean).

## Remaining gaps

* No complex structure: holomorphy of the action and antiholomorphy of `σ` are not stated.
* `GPlusQ` is defined through the real spinor norm of the image in `G(ℝ)`; its agreement with
  Tau Ceti's rational `gSpinNorm` is not proved here (GSpinNorm.lean).
* `finite_compIndex` needs an integral model over `𝓞 ℚ` (`SIntegerModel (𝓞 ℚ) ℚ _ ∅`), and our
  `G(𝔸_f)` must then be taken over `R = 𝓞 ℚ`; no transport between the `ℤ`- and `𝓞 ℚ`-versions
  of `FiniteAdelicPoints` exists yet.
* Lemma 3.3 (neat ⇒ torsion-free, trivial stabilisers, `Stab_{Γ_K}(ℋ_e)`) is not done here.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory TensorProduct CliffordAlgebra

noncomputable section

namespace RealLocus.ShimuraComplex

open RealLocus.GSpinScheme

universe u

/-! ### `Ad(e)` on the points of `GSpin(M̃)` over any algebra -/

section Generic

variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
  (Q₀ : QuadraticForm K V) {a : K} (ha : a ≠ 0)

include ha

/-- `Ad(e)` as a `K`-algebra endomorphism of `C(M̃)`, `M̃ = M ⊥ K e`. -/
def adEAlgHom : CliffordAlgebra (Grading.Qt Q₀ a) →ₐ[K] CliffordAlgebra (Grading.Qt Q₀ a) where
  toFun := Grading.adE Q₀ ha
  map_one' := by simp [Grading.adE, cliffordAdjoint]
  map_mul' := Grading.adE_mul Q₀ ha
  map_zero' := by simp [Grading.adE, cliffordAdjoint]
  map_add' := Grading.adE_add Q₀ ha
  commutes' r := cliffordAdjoint_algebraMap _ _ r

theorem adEAlgHom_apply (x : CliffordAlgebra (Grading.Qt Q₀ a)) :
    adEAlgHom Q₀ ha x = Grading.adE Q₀ ha x := rfl

omit ha in
/-- An endomorphism `p` with `p(W) ⊆ W` preserves `A ⊗ W ⊆ A ⊗ N`. -/
theorem lTensor_mem_range_lTensor_subtype (A : Type u) [CommRing A] [Algebra K A]
    {N : Type u} [AddCommGroup N] [Module K N] (W : Submodule K N) (p : N →ₗ[K] N)
    (hp : ∀ w ∈ W, p w ∈ W) {z : A ⊗[K] N} (hz : z ∈ LinearMap.range (W.subtype.lTensor A)) :
    p.lTensor A z ∈ LinearMap.range (W.subtype.lTensor A) := by
  obtain ⟨t, rfl⟩ := hz
  refine ⟨(p.restrict hp).lTensor A t, ?_⟩
  have h : W.subtype ∘ₗ p.restrict hp = p ∘ₗ W.subtype := LinearMap.ext fun _ => rfl
  calc W.subtype.lTensor A ((p.restrict hp).lTensor A t)
      = (W.subtype ∘ₗ p.restrict hp).lTensor A t := by rw [LinearMap.lTensor_comp]; rfl
    _ = (p ∘ₗ W.subtype).lTensor A t := by rw [h]
    _ = p.lTensor A (W.subtype.lTensor A t) := by rw [LinearMap.lTensor_comp]; rfl

variable (A : Type u) [CommRing A] [Algebra K A]

/-- `id ⊗ Ad(e)` on `A ⊗ C(M̃)`, i.e. conjugation by `1 ⊗ e`. -/
abbrev tensorAdE :
    A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a) →ₐ[K] A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a) :=
  Algebra.TensorProduct.map (AlgHom.id K A) (adEAlgHom Q₀ ha)

theorem tensorAdE_eq_lTensor (z : A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a)) :
    tensorAdE Q₀ ha A z = (adEAlgHom Q₀ ha).toLinearMap.lTensor A z := by
  induction z with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tensorAdE_tensorAdE (z : A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a)) :
    tensorAdE Q₀ ha A (tensorAdE Q₀ ha A z) = z := by
  induction z with
  | tmul x y => simp [adEAlgHom_apply, Grading.adE_adE]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tensorAdE_mem_tensorEven {z : A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a)}
    (hz : z ∈ tensorEven (Grading.Qt Q₀ a) A) :
    tensorAdE Q₀ ha A z ∈ tensorEven (Grading.Qt Q₀ a) A := by
  rw [tensorAdE_eq_lTensor]
  exact lTensor_mem_range_lTensor_subtype A _ _
    (fun w hw => Grading.adE_mem_evenOdd_zero Q₀ ha hw) hz

theorem tensorAdE_mem_tensorVectors {z : A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a)}
    (hz : z ∈ tensorVectors (Grading.Qt Q₀ a) A) :
    tensorAdE Q₀ ha A z ∈ tensorVectors (Grading.Qt Q₀ a) A := by
  rw [tensorAdE_eq_lTensor]
  exact lTensor_mem_range_lTensor_subtype A _ _
    (fun w hw => Grading.adE_mem_range_ι Q₀ ha hw) hz

theorem tensorAdE_mem_pointsGroup {g : (A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a))ˣ}
    (hg : g ∈ pointsGroup (Grading.Qt Q₀ a) A) :
    Units.map (tensorAdE Q₀ ha A : A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a) →*
      A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a)) g ∈ pointsGroup (Grading.Qt Q₀ a) A := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ : _ ∧ _ ∧ _ ∧ _ := hg
  have hV : ∀ v ∈ tensorVectors (Grading.Qt Q₀ a) A,
      tensorAdE Q₀ ha A v ∈ tensorVectors (Grading.Qt Q₀ a) A :=
    fun v hv => tensorAdE_mem_tensorVectors Q₀ ha A hv
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, fun v hv => ?_, fun v hv => ?_⟩
  · simpa only [Units.coe_map, MonoidHom.coe_ofClass] using tensorAdE_mem_tensorEven Q₀ ha A h₁
  · simpa only [Units.coe_map_inv, MonoidHom.coe_ofClass] using
      tensorAdE_mem_tensorEven Q₀ ha A h₂
  · have := hV _ (h₃ _ (hV v hv))
    rw [map_mul, map_mul, tensorAdE_tensorAdE] at this
    simpa only [Units.coe_map, Units.coe_map_inv, MonoidHom.coe_ofClass] using this
  · have := hV _ (h₄ _ (hV v hv))
    rw [map_mul, map_mul, tensorAdE_tensorAdE] at this
    simpa only [Units.coe_map, Units.coe_map_inv, MonoidHom.coe_ofClass] using this

/-- **`Ad(e)` on `A`-points**: `g ↦ (1 ⊗ e) g (1 ⊗ e)⁻¹` on `GSpin(M̃)(A)`. -/
def adEPoints : pointsGroup (Grading.Qt Q₀ a) A →* pointsGroup (Grading.Qt Q₀ a) A where
  toFun g := ⟨Units.map (tensorAdE Q₀ ha A : A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a) →*
      A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a)) (g : (A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a))ˣ),
    tensorAdE_mem_pointsGroup Q₀ ha A g.2⟩
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp]
theorem coe_adEPoints (g : pointsGroup (Grading.Qt Q₀ a) A) :
    ((adEPoints Q₀ ha A g : (A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a))ˣ) :
      A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a)) =
      tensorAdE Q₀ ha A ((g : (A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a))ˣ) :
        A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a)) := rfl

theorem adEPoints_adEPoints (g : pointsGroup (Grading.Qt Q₀ a) A) :
    adEPoints Q₀ ha A (adEPoints Q₀ ha A g) = g := by
  ext
  simp only [coe_adEPoints, tensorAdE_tensorAdE]

theorem tmap_tensorAdE {B : Type u} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (z : A ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a)) :
    tmap (Grading.Qt Q₀ a) φ (tensorAdE Q₀ ha A z) =
      tensorAdE Q₀ ha B (tmap (Grading.Qt Q₀ a) φ z) := by
  induction z with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `Ad(e)` on points commutes with base change. -/
theorem pointsMap_adEPoints {B : Type u} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (g : pointsGroup (Grading.Qt Q₀ a) A) :
    pointsMap (Grading.Qt Q₀ a) φ (adEPoints Q₀ ha A g) =
      adEPoints Q₀ ha B (pointsMap (Grading.Qt Q₀ a) φ g) := by
  ext
  simp only [coe_pointsMap, coe_adEPoints, tmap_tensorAdE]

/-- `Ad(e)` as an endomorphism of the functor of points. -/
def adENatTrans : pointsFunctor (Grading.Qt Q₀ a) ⟶ pointsFunctor (Grading.Qt Q₀ a) where
  app A := GrpCat.ofHom (adEPoints Q₀ ha A)
  naturality A B φ := by
    ext g
    exact (pointsMap_adEPoints Q₀ ha A φ.hom g).symm

variable [FiniteDimensional K V]

/-- **`Ad(e)` as an endomorphism of the Hopf algebra of `GSpin(M̃)`** (Yoneda). -/
def adEHopf : hopf (Grading.Qt Q₀ a) ⟶ hopf (Grading.Qt Q₀ a) :=
  NatTrans.homFromCommHopfAlgCatOfCorepresentableBy (e := corepresentableBy (Grading.Qt Q₀ a))
    ((Functor.commHopfAlgCatOfCorepresentableByPointsIso (pointsFunctor (Grading.Qt Q₀ a))
      (corepresentableBy (Grading.Qt Q₀ a))).hom ≫ adENatTrans Q₀ ha)

/-- On `A`-points, `adEHopf` is `adEPoints`. -/
theorem pointsMulEquiv_mapDomain_adEHopf (A : CommAlgCat.{u} K)
    (x : WithConv (hopf (Grading.Qt Q₀ a) →ₐ[K] A)) :
    pointsMulEquiv (Grading.Qt Q₀ a) A (BialgHom.mapDomain (adEHopf Q₀ ha).hom x) =
      adEPoints Q₀ ha A (pointsMulEquiv (Grading.Qt Q₀ a) A x) := by
  have h := NatTrans.mapDomain_homFromCommHopfAlgCatOfCorepresentableBy
    (e := corepresentableBy (Grading.Qt Q₀ a)) (K := hopf (Grading.Qt Q₀ a))
    ((Functor.commHopfAlgCatOfCorepresentableByPointsIso (pointsFunctor (Grading.Qt Q₀ a))
      (corepresentableBy (Grading.Qt Q₀ a))).hom ≫ adENatTrans Q₀ ha) A x
  exact (congrArg (pointsMulEquiv (Grading.Qt Q₀ a) A) h).trans (MulEquiv.apply_symm_apply _ _)

omit [FiniteDimensional K V] in
theorem lid_tensorAdE (z : K ⊗[K] CliffordAlgebra (Grading.Qt Q₀ a)) :
    Algebra.TensorProduct.lid K _ (tensorAdE Q₀ ha K z) =
      Grading.adE Q₀ ha (Algebra.TensorProduct.lid K _ z) := by
  induction z with
  | tmul k c => simp [adEAlgHom_apply, Grading.adE_smul]
  | add x y hx hy => simp only [map_add, hx, hy, Grading.adE_add]

omit [FiniteDimensional K V] in
theorem pointsGroupSelfMulEquiv_adEPoints (z : pointsGroup (Grading.Qt Q₀ a) K) :
    pointsGroupSelfMulEquiv (Grading.Qt Q₀ a) (adEPoints Q₀ ha K z) =
      Grading.conjEHom Q₀ ha (pointsGroupSelfMulEquiv (Grading.Qt Q₀ a) z) := by
  apply Subtype.ext
  apply Units.ext
  exact lid_tensorAdE Q₀ ha _

/-- On rational points, `adEHopf` is Grading.lean's `conjEHom` (`g ↦ e g e⁻¹`). -/
theorem rationalPointsMulEquiv_mapDomain_adEHopf
    (x : WithConv (hopf (Grading.Qt Q₀ a) →ₐ[K] K)) :
    rationalPointsMulEquiv (Grading.Qt Q₀ a) (BialgHom.mapDomain (adEHopf Q₀ ha).hom x) =
      Grading.conjEHom Q₀ ha (rationalPointsMulEquiv (Grading.Qt Q₀ a) x) :=
  (congrArg (pointsGroupSelfMulEquiv (Grading.Qt Q₀ a))
    (pointsMulEquiv_mapDomain_adEHopf Q₀ ha (CommAlgCat.of K K) x)).trans
    (pointsGroupSelfMulEquiv_adEPoints Q₀ ha _)

end Generic

/-! ### The concrete group `G = GSpin(M̃_a)` -/

open RealLocus.Concrete TauCeti.AdelicPoints OrientedPositivePlanes IsDedekindDomain

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (D : Datum) (a : ℚ)

section Adelic

/-! `formMtilde D a` is (definitionally) `Grading.Qt (formM D) a`; the wrappers below restate the
generic constructions with the concrete types, so that rewriting works. -/

variable {a} in
/-- `Ad(e) : g ↦ e g e⁻¹` on `G(ℚ)` (Grading.lean's `conjEHom`). -/
def conjEG (ha : a ≠ 0) : G D a →* G D a := Grading.conjEHom (formM D) ha

variable {a} in
theorem conjEG_conjEG (ha : a ≠ 0) (γ : G D a) : conjEG D ha (conjEG D ha γ) = γ :=
  Grading.conjEHom_conjEHom (formM D) ha γ

variable {a} in
/-- `Ad(e)` on the `A`-points of `G`. -/
def adEPointsG (ha : a ≠ 0) (A : Type) [CommRing A] [Algebra ℚ A] :
    pointsGroup (formMtilde D a) A →* pointsGroup (formMtilde D a) A :=
  adEPoints (formM D) ha A

variable {a} in
theorem adEPointsG_adEPointsG (ha : a ≠ 0) (A : Type) [CommRing A] [Algebra ℚ A]
    (g : pointsGroup (formMtilde D a) A) : adEPointsG D ha A (adEPointsG D ha A g) = g :=
  adEPoints_adEPoints (formM D) ha A g

variable {a} in
/-- `Ad(e)` as a Hopf endomorphism of `gspinHopf D a`. -/
def adEHopfG (ha : a ≠ 0) : gspinHopf D a ⟶ gspinHopf D a := adEHopf (formM D) ha

variable {a} in
theorem pointsMulEquiv_adEHopfG (ha : a ≠ 0) (A : CommAlgCat.{0} ℚ)
    (x : WithConv (gspinHopf D a →ₐ[ℚ] A)) :
    pointsMulEquiv (formMtilde D a) A (BialgHom.mapDomain (adEHopfG D ha).hom x) =
      adEPointsG D ha A (pointsMulEquiv (formMtilde D a) A x) :=
  pointsMulEquiv_mapDomain_adEHopf (formM D) ha A x

variable {a} in
theorem ratEquiv_adEHopfG (ha : a ≠ 0) (x : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :
    gspinHopfRationalPointsMulEquiv D a (BialgHom.mapDomain (adEHopfG D ha).hom x) =
      conjEG D ha (gspinHopfRationalPointsMulEquiv D a x) :=
  rationalPointsMulEquiv_mapDomain_adEHopf (formM D) ha x

variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]

/-- `G(𝔸_f)` over a Dedekind domain `R` with fraction field `ℚ`. -/
abbrev GAf : Type := FiniteAdelicPoints R ℚ (gspinHopf D a)

/-- **`Ad(e)` on `G(𝔸_f)`**: `g ↦ e g e⁻¹`, through the Hopf endomorphism `adEHopf`. -/
def adEAdelic (ha : a ≠ 0) : GAf D a R →* GAf D a R :=
  BialgHom.mapDomain (adEHopfG D ha).hom

theorem continuous_adEAdelic (ha : a ≠ 0) : Continuous (adEAdelic D a R ha) :=
  BialgHom.continuous_mapDomain _

theorem pointsMulEquiv_adEAdelic (ha : a ≠ 0) (g : GAf D a R) :
    pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ))
        (adEAdelic D a R ha g) =
      adEPointsG D ha (FiniteAdeleRing R ℚ)
        (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ)) g) :=
  pointsMulEquiv_adEHopfG D ha (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ)) g

/-- `Ad(e)` is an involution of `G(𝔸_f)`. -/
theorem adEAdelic_adEAdelic (ha : a ≠ 0) (g : GAf D a R) :
    adEAdelic D a R ha (adEAdelic D a R ha g) = g := by
  apply (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ))).injective
  rw [pointsMulEquiv_adEAdelic, pointsMulEquiv_adEAdelic, adEPointsG_adEPointsG]

/-- The rational diagonal `G(ℚ) → G(𝔸_f)`. -/
def diagQ : G D a →* GAf D a R :=
  (finiteDiagonal R ℚ (gspinHopf D a)).comp
    (gspinHopfRationalPointsMulEquiv D a).symm.toMonoidHom

theorem diagQ_apply (γ : G D a) :
    diagQ D a R γ = finiteDiagonal R ℚ (gspinHopf D a)
      ((gspinHopfRationalPointsMulEquiv D a).symm γ) := rfl

theorem finiteDiagonal_eq_diagQ (y : WithConv (gspinHopf D a →ₐ[ℚ] ℚ)) :
    finiteDiagonal R ℚ (gspinHopf D a) y =
      diagQ D a R (gspinHopfRationalPointsMulEquiv D a y) := by
  rw [diagQ_apply, MulEquiv.symm_apply_apply]

/-- `Ad(e)` on `G(𝔸_f)` restricts to `Ad(e)` on `G(ℚ)`. -/
theorem adEAdelic_diagQ (ha : a ≠ 0) (γ : G D a) :
    adEAdelic D a R ha (diagQ D a R γ) = diagQ D a R (conjEG D ha γ) := by
  obtain ⟨x, rfl⟩ := (gspinHopfRationalPointsMulEquiv D a).surjective γ
  rw [← ratEquiv_adEHopfG, ← finiteDiagonal_eq_diagQ, ← finiteDiagonal_eq_diagQ, adEAdelic,
    finiteDiagonal_def]
  exact BialgHom.mapDomain_mapValue_apply _ _ _

end Adelic

/-! ### Base change `G(ℚ) → G(ℝ)` and the action on `𝒟` -/

section BaseChange

/-- `M̃_a → M̃_a ⊗ ℝ` as a `ℚ`-linear map. -/
def ratToReal : Mtilde D →ₗ[ℚ] RealMtilde D where
  toFun := MtildeToReal D
  map_add' x y := by ext <;> simp [MtildeToReal, MToReal, vectorCoordsToReal]
  map_smul' c x := by ext <;> simp [MtildeToReal, MToReal, vectorCoordsToReal, Rat.smul_def]

theorem ratToReal_apply (v : Mtilde D) : ratToReal D v = MtildeToReal D v := rfl

/-- The `ℚ`-algebra map `C(M̃_a) → C(M̃_a ⊗ ℝ)` induced by `M̃_a → M̃_a ⊗ ℝ`. -/
def cliffToReal : CliffordAlgebra (formMtilde D a) →ₐ[ℚ] CliffordAlgebra (realFormMtilde D a) :=
  CliffordAlgebra.lift (formMtilde D a)
    ⟨((ι (realFormMtilde D a)).restrictScalars ℚ).comp (ratToReal D), fun v => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, ι_sq_scalar,
        ratToReal_apply, realFormMtilde_rat]
      rw [IsScalarTower.algebraMap_apply ℚ ℝ (CliffordAlgebra (realFormMtilde D a))]
      rfl⟩

@[simp]
theorem cliffToReal_ι (v : Mtilde D) :
    cliffToReal D a (ι (formMtilde D a) v) = ι (realFormMtilde D a) (MtildeToReal D v) := by
  simp [cliffToReal, ratToReal_apply]

theorem cliffToReal_mem_evenOdd_zero {x : CliffordAlgebra (formMtilde D a)}
    (hx : x ∈ evenOdd (formMtilde D a) 0) :
    cliffToReal D a x ∈ evenOdd (realFormMtilde D a) 0 := by
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ ℝ (CliffordAlgebra (realFormMtilde D a))]
    exact SetLike.algebraMap_mem_graded _ _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    rw [map_mul, map_mul, cliffToReal_ι, cliffToReal_ι]
    simpa only [zero_add] using
      SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero (realFormMtilde D a) _ _) hx

variable {D a} in
theorem toReal_mem (ha : a ≠ 0) (g : G D a) :
    Units.map (cliffToReal D a : CliffordAlgebra (formMtilde D a) →* _)
      (g : (CliffordAlgebra (formMtilde D a))ˣ) ∈ RealG D a := by
  have hg : (g : (CliffordAlgebra (formMtilde D a))ˣ) ∈
      CliffordAlgebra.gSpinGroup (formMtilde D a) := G_eq_gSpinGroup D ha ▸ g.2
  obtain ⟨hl, he⟩ := hg
  obtain ⟨l, hlu, hx⟩ := mem_lipschitzGroup_iff_exists_list.mp hl
  show _ ∈ GSpin (realFormMtilde D a)
  rw [RealLocus.GSpin_eq_gSpinGroup _ (realFormMtilde_nondegenerate D a ha)
    (exists_isUnit_realFormMtilde D a ha)]
  refine ⟨mem_lipschitzGroup_of_coe_eq_prod_map_ι (l.map (MtildeToReal D)) ?_ ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    rw [realFormMtilde_rat]
    exact isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr (hlu v hv).ne_zero)
  · rw [Units.coe_map, MonoidHom.coe_ofClass, hx, map_list_prod, List.map_map, List.map_map]
    congr 1
  · exact cliffToReal_mem_evenOdd_zero D a he

/-- **Base change `G(ℚ) → G(ℝ)`.** -/
def toReal (ha : a ≠ 0) : G D a →* RealG D a where
  toFun g := ⟨Units.map (cliffToReal D a : CliffordAlgebra (formMtilde D a) →* _) g,
    toReal_mem ha g⟩
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

theorem coe_toReal (ha : a ≠ 0) (g : G D a) :
    (((toReal D a ha g : RealG D a) : (CliffordAlgebra (realFormMtilde D a))ˣ) :
      CliffordAlgebra (realFormMtilde D a)) =
      cliffToReal D a ((g : (CliffordAlgebra (formMtilde D a))ˣ) :
        CliffordAlgebra (formMtilde D a)) := rfl

/-- **The action of `G(ℚ)` on `𝒟`**: `γ ↦ Ad(γ ⊗ 1)` as an isometry of `M̃_a ⊗ ℝ`. -/
def ratIso (ha : a ≠ 0) : G D a →* isometryGroup (realFormMtilde D a) :=
  (adIso (realFormMtilde D a)).comp (toReal D a ha)

variable {a} in
/-- `e` as a unit of `C(M̃_a)`. -/
def eUQ (ha : a ≠ 0) : (CliffordAlgebra (formMtilde D a))ˣ := Grading.eU (formM D) ha

variable {a} in
/-- `e` as a unit of `C(M̃_a ⊗ ℝ)`. -/
def eUR (ha : a ≠ 0) : (CliffordAlgebra (realFormMtilde D a))ˣ :=
  Grading.eU (realFormM D) (Rat.cast_ne_zero.mpr ha)

variable {a} in
theorem coe_conjEG (ha : a ≠ 0) (γ : G D a) :
    ((conjEG D ha γ : G D a) : (CliffordAlgebra (formMtilde D a))ˣ) =
      eUQ D ha * (γ : (CliffordAlgebra (formMtilde D a))ˣ) * (eUQ D ha)⁻¹ := rfl

variable {a} in
/-- `e ∈ C(M̃_a)` maps to `e ∈ C(M̃_a ⊗ ℝ)`. -/
theorem units_map_eUQ (ha : a ≠ 0) :
    Units.map (cliffToReal D a : CliffordAlgebra (formMtilde D a) →*
      CliffordAlgebra (realFormMtilde D a)) (eUQ D ha) = eUR D ha := by
  apply Units.ext
  show cliffToReal D a (ι (formMtilde D a) (0, 1)) = ι (realFormMtilde D a) (0, 1)
  rw [cliffToReal_ι]
  congr 1

theorem coe_toReal_conjEG (ha : a ≠ 0) (γ : G D a) :
    ((toReal D a ha (conjEG D ha γ) : RealG D a) : (CliffordAlgebra (realFormMtilde D a))ˣ) =
      eUR D ha * ((toReal D a ha γ : RealG D a) : (CliffordAlgebra (realFormMtilde D a))ˣ) *
        (eUR D ha)⁻¹ := by
  rw [← units_map_eUQ D ha]
  change Units.map _ ((conjEG D ha γ : G D a) : (CliffordAlgebra (formMtilde D a))ˣ) = _
  rw [coe_conjEG, map_mul, map_mul, map_inv]
  rfl

theorem cliffordAdjoint_eUR_inv (ha : a ≠ 0) (x : CliffordAlgebra (realFormMtilde D a)) :
    cliffordAdjoint (realFormMtilde D a) (eUR D ha)⁻¹ x =
      cliffordAdjoint (realFormMtilde D a) (eUR D ha) x :=
  Grading.cliffordAdjoint_eU_inv (realFormM D) (Rat.cast_ne_zero.mpr ha) x

/-- `e (m, t) e⁻¹ = (-m, t) = -r_e(m, t)` in `C(M̃_a ⊗ ℝ)`. -/
theorem cliffordAdjoint_eUR_ι (ha : a ≠ 0) (w : RealMtilde D) :
    cliffordAdjoint (realFormMtilde D a) (eUR D ha) (ι (realFormMtilde D a) w) =
      -ι (realFormMtilde D a) (realReflectE D w) := by
  obtain ⟨m, t⟩ := w
  refine (Grading.adE_ι (realFormM D) (Rat.cast_ne_zero.mpr ha) m t).trans ?_
  rw [← map_neg]
  congr 1
  ext <;> simp [realReflectE_apply]

theorem cliffordAdjoint_neg {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (g : (CliffordAlgebra Q)ˣ) (x : CliffordAlgebra Q) :
    cliffordAdjoint Q g (-x) = -cliffordAdjoint Q g x := by
  simp [cliffordAdjoint]

/-- **`Ad(e γ e⁻¹) = r_e Ad(γ) r_e`** on `M̃_a ⊗ ℝ`. -/
theorem ratIso_conjEG (ha : a ≠ 0) (γ : G D a) :
    ratIso D a ha (conjEG D ha γ) = reflectionE D a * ratIso D a ha γ * reflectionE D a := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro w
  rw [coe_isometry_mul_apply, coe_isometry_mul_apply]
  simp only [ratIso, MonoidHom.comp_apply, adIso_apply]
  apply ι_injective (realFormMtilde D a)
  rw [ι_vectorAdjointLinear, coe_toReal_conjEG, cliffordAdjoint_mul, cliffordAdjoint_mul,
    cliffordAdjoint_eUR_inv, cliffordAdjoint_eUR_ι, cliffordAdjoint_neg,
    ← ι_vectorAdjointLinear, cliffordAdjoint_neg, cliffordAdjoint_eUR_ι, neg_neg]
  rfl

/-- `σ_𝒟(γ x) = (e γ e⁻¹) σ_𝒟(x)`. -/
theorem sigmaD_ratIso_smul (ha : a ≠ 0) (γ : G D a) (x : RealDomain D a) :
    sigmaD D a (ratIso D a ha γ • x) = ratIso D a ha (conjEG D ha γ) • sigmaD D a x := by
  simp only [sigmaD, conj_smul, ratIso_conjEG, smul_smul, mul_assoc, reflectionE_mul_self,
    mul_one]

/-! #### `G(ℚ)₊` and an element with negative spinor norm -/

/-- `G(ℚ)₊ := {γ ∈ G(ℚ) : Ns(γ) > 0}`, i.e. `G(ℚ) ∩ G(ℝ)₊`. -/
def GPlusQ (ha : a ≠ 0) : Subgroup (G D a) := (GPlus ha).comap (toReal D a ha)

theorem mem_GPlusQ_iff (ha : a ≠ 0) (γ : G D a) :
    γ ∈ GPlusQ D a ha ↔ 0 < (Ns ha (toReal D a ha γ) : ℝ) := Iff.rfl

/-- For `x ∈ 𝒟⁺`: `γ x ∈ 𝒟⁺` iff `γ ∈ G(ℚ)₊`. -/
theorem ratIso_smul_mem_domainPlus_iff (ha : 0 < a) (γ : G D a) {x : RealDomain D a}
    (hx : x ∈ domainPlus D a) :
    ratIso D a ha.ne' γ • x ∈ domainPlus D a ↔ γ ∈ GPlusQ D a ha.ne' := by
  simp only [ratIso, MonoidHom.comp_apply]
  rw [adIso_smul_mem_domainPlus_iff ha, mem_GPlusQ_iff]
  simp [hx]

/-- A rational vector with `Q̃(w) = -1`. -/
def wNeg : Mtilde D := (((1, -1), 0), 0)

theorem formMtilde_wNeg : formMtilde D a (wNeg D) = -1 := by
  simp [wNeg, formMtilde_apply, formM_apply]

/-- `γ₀ = e w ∈ G(ℚ)`, with `Q̃(e) = a > 0 > -1 = Q̃(w)`. -/
def gamma0 (ha : a ≠ 0) : G D a :=
  letI : Invertible (formMtilde D a (e D)) :=
    invertibleOfNonzero (by rw [formMtilde_e]; exact ha)
  letI : Invertible (formMtilde D a (wNeg D)) :=
    invertibleOfNonzero (by rw [formMtilde_wNeg]; norm_num)
  ⟨unitι _ (e D) * unitι _ (wNeg D), by
    rw [G_eq_gSpinGroup D ha]
    refine ⟨mul_mem (unitι_mem_lipschitzGroup _) (unitι_mem_lipschitzGroup _), ?_⟩
    rw [Units.val_mul, coe_unitι, coe_unitι]
    exact ι_mul_ι_mem_evenOdd_zero _ _ _⟩

theorem coe_gamma0 (ha : a ≠ 0) :
    (((gamma0 D a ha : G D a) : (CliffordAlgebra (formMtilde D a))ˣ) :
      CliffordAlgebra (formMtilde D a)) = ι _ (e D) * ι _ (wNeg D) := by
  simp [gamma0, coe_unitι]

/-- `Ns(γ₀) = Q̃(e) Q̃(w) = -a < 0`. -/
theorem Ns_toReal_gamma0 (ha : 0 < a) : (Ns ha.ne' (toReal D a ha.ne' (gamma0 D a ha.ne')) : ℝ) < 0 := by
  have hx : (((toReal D a ha.ne' (gamma0 D a ha.ne') : RealG D a) :
      (CliffordAlgebra (realFormMtilde D a))ˣ) : CliffordAlgebra (realFormMtilde D a)) =
      ([MtildeToReal D (e D), MtildeToReal D (wNeg D)].map (ι (realFormMtilde D a))).prod := by
    rw [coe_toReal, coe_gamma0, map_mul, cliffToReal_ι, cliffToReal_ι]
    simp
  rw [Ns, realNs_eq_prod _ _ _ _ hx]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    realFormMtilde_rat, formMtilde_e, formMtilde_wNeg]
  have : (0 : ℝ) < a := Rat.cast_pos.mpr ha
  push_cast
  linarith

theorem gamma0_not_mem (ha : 0 < a) : gamma0 D a ha.ne' ∉ GPlusQ D a ha.ne' := by
  rw [mem_GPlusQ_iff]
  exact not_lt.mpr (Ns_toReal_gamma0 D a ha).le

/-- `[G(ℚ) : G(ℚ)₊] ≤ 2`: if `γ ∉ G(ℚ)₊` then `γ γ₀⁻¹ ∈ G(ℚ)₊`. -/
theorem mul_inv_gamma0_mem (ha : 0 < a) {γ : G D a} (hγ : γ ∉ GPlusQ D a ha.ne') :
    γ * (gamma0 D a ha.ne')⁻¹ ∈ GPlusQ D a ha.ne' := by
  rw [mem_GPlusQ_iff] at hγ ⊢
  rw [map_mul, map_inv, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  have h1 : (Ns ha.ne' (toReal D a ha.ne' γ) : ℝ) < 0 :=
    lt_of_le_of_ne (not_lt.mp hγ) (Units.ne_zero _)
  exact mul_pos_of_neg_of_neg h1 (inv_lt_zero.mpr (Ns_toReal_gamma0 D a ha))

/-- Every point of `𝒟` is moved into `𝒟⁺` by `1` or by `γ₀`. -/
theorem exists_ratIso_smul_mem_domainPlus (ha : 0 < a) (x : RealDomain D a) :
    ∃ γ : G D a, ratIso D a ha.ne' γ • x ∈ domainPlus D a := by
  by_cases hx : x ∈ domainPlus D a
  · exact ⟨1, by simpa using hx⟩
  · refine ⟨gamma0 D a ha.ne', ?_⟩
    simp only [ratIso, MonoidHom.comp_apply]
    rw [adIso_smul_mem_domainPlus_iff_of_neg ha _ (Ns_toReal_gamma0 D a ha), ← compl_domainPlus]
    exact hx

end BaseChange

/-! ### `Sh_K(ℂ)` and `σ` -/

section Shimura

variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (ha : 0 < a) (K : Subgroup (GAf D a R))

/-- `(x, g) ~ (γ x, γ g k)` for `γ ∈ G(ℚ)`, `k ∈ K`. -/
def ShRel (p q : RealDomain D a × GAf D a R) : Prop :=
  ∃ γ : G D a, ∃ k ∈ K, q.1 = ratIso D a ha.ne' γ • p.1 ∧ q.2 = diagQ D a R γ * p.2 * k

/-- The equivalence relation defining `Sh_K(ℂ)`. -/
def shSetoid : Setoid (RealDomain D a × GAf D a R) where
  r := ShRel D a R ha K
  iseqv := {
    refl := fun p => ⟨1, 1, K.one_mem, by simp, by simp⟩
    symm := fun {p q} ⟨γ, k, hk, h1, h2⟩ => ⟨γ⁻¹, k⁻¹, K.inv_mem hk,
      by rw [h1, map_inv, inv_smul_smul], by rw [h2, map_inv]; group⟩
    trans := fun {p q r} ⟨γ, k, hk, h1, h2⟩ ⟨γ', k', hk', h1', h2'⟩ =>
      ⟨γ' * γ, k * k', K.mul_mem hk hk', by rw [h1', h1, map_mul, mul_smul],
        by rw [h2', h2, map_mul]; group⟩ }

/-- **`Sh_K(ℂ) = G(ℚ) \ (𝒟 × G(𝔸_f) / K)`**, with the quotient topology. -/
def Sh : Type := Quotient (shSetoid D a R ha K)

instance : TopologicalSpace (Sh D a R ha K) :=
  inferInstanceAs (TopologicalSpace (Quotient (shSetoid D a R ha K)))

/-- The class `[x, g]`. -/
def Sh.mk (x : RealDomain D a) (g : GAf D a R) : Sh D a R ha K :=
  Quotient.mk (shSetoid D a R ha K) (x, g)

theorem Sh.mk_eq_mk_iff {x y : RealDomain D a} {g h : GAf D a R} :
    Sh.mk D a R ha K x g = Sh.mk D a R ha K y h ↔
      ∃ γ : G D a, ∃ k ∈ K, y = ratIso D a ha.ne' γ • x ∧ h = diagQ D a R γ * g * k :=
  Quotient.eq

theorem continuous_Sh_mk : Continuous fun p : RealDomain D a × GAf D a R => Sh.mk D a R ha K p.1 p.2 :=
  continuous_quotient_mk'

theorem Sh.mk_surjective (z : Sh D a R ha K) : ∃ x g, Sh.mk D a R ha K x g = z := by
  induction z using Quotient.inductionOn with
  | h p => exact ⟨p.1, p.2, rfl⟩

/-- `(x, g) ↦ (r_e x̄, e g e⁻¹)`. -/
def sigmaPair (p : RealDomain D a × GAf D a R) : RealDomain D a × GAf D a R :=
  (sigmaD D a p.1, adEAdelic D a R ha.ne' p.2)

variable {D a R ha K} in
theorem sigmaPair_rel (hK : ∀ k ∈ K, adEAdelic D a R ha.ne' k ∈ K)
    {p q : RealDomain D a × GAf D a R} (h : ShRel D a R ha K p q) :
    ShRel D a R ha K (sigmaPair D a R ha p) (sigmaPair D a R ha q) := by
  obtain ⟨γ, k, hk, h1, h2⟩ := h
  refine ⟨conjEG D ha.ne' γ, adEAdelic D a R ha.ne' k, hK k hk, ?_, ?_⟩
  · simp only [sigmaPair, h1, sigmaD_ratIso_smul]
  · simp only [sigmaPair, h2, map_mul, adEAdelic_diagQ]

/-- **The involution `σ[x, g] = [r_e x̄, e g e⁻¹]`** of `Sh_K(ℂ)`, for `eKe⁻¹ ⊆ K`. -/
def sigmaSh (hK : ∀ k ∈ K, adEAdelic D a R ha.ne' k ∈ K) : Sh D a R ha K → Sh D a R ha K :=
  Quotient.map' (sigmaPair D a R ha) fun _ _ h => sigmaPair_rel hK h

theorem sigmaSh_mk (hK : ∀ k ∈ K, adEAdelic D a R ha.ne' k ∈ K) (x : RealDomain D a)
    (g : GAf D a R) :
    sigmaSh D a R ha K hK (Sh.mk D a R ha K x g) =
      Sh.mk D a R ha K (sigmaD D a x) (adEAdelic D a R ha.ne' g) := rfl

/-- **Lemma 3.2: `σ` is an involution.** -/
theorem sigmaSh_sigmaSh (hK : ∀ k ∈ K, adEAdelic D a R ha.ne' k ∈ K) (z : Sh D a R ha K) :
    sigmaSh D a R ha K hK (sigmaSh D a R ha K hK z) = z := by
  obtain ⟨x, g, rfl⟩ := Sh.mk_surjective D a R ha K z
  rw [sigmaSh_mk, sigmaSh_mk, sigmaD_sigmaD, adEAdelic_adEAdelic]

/-- **Lemma 3.2: `σ` is continuous.** -/
theorem continuous_sigmaSh (hK : ∀ k ∈ K, adEAdelic D a R ha.ne' k ∈ K) :
    Continuous (sigmaSh D a R ha K hK) :=
  Continuous.quotient_map' (((continuous_sigmaD D a).comp continuous_fst).prodMk
    ((continuous_adEAdelic D a R ha.ne').comp continuous_snd)) _

/-! ### The components (Milne, Lemma 5.13) -/

/-- The image of `G(ℚ)₊` in `G(𝔸_f)`. -/
abbrev GPlusQf : Subgroup (GAf D a R) := (GPlusQ D a ha.ne').map (diagQ D a R)

/-- The index set `G(ℚ)₊ \ G(𝔸_f) / K` of the components. -/
abbrev CompIndex : Type :=
  DoubleCoset.Quotient (GPlusQf D a R ha : Set (GAf D a R)) (K : Set (GAf D a R))

/-- A representative `g_j` of `j ∈ G(ℚ)₊ \ G(𝔸_f) / K`. -/
def compRep (j : CompIndex D a R ha K) : GAf D a R := Quotient.out j

/-- `Γ_j = G(ℚ)₊ ∩ g_j K g_j⁻¹`. -/
def Gamma (j : CompIndex D a R ha K) : Subgroup (G D a) :=
  GPlusQ D a ha.ne' ⊓
    K.comap ((MulAut.conj (compRep D a R ha K j)⁻¹).toMonoidHom.comp (diagQ D a R))

theorem mem_Gamma_iff (j : CompIndex D a R ha K) (γ : G D a) :
    γ ∈ Gamma D a R ha K j ↔ γ ∈ GPlusQ D a ha.ne' ∧
      (compRep D a R ha K j)⁻¹ * diagQ D a R γ * compRep D a R ha K j ∈ K := by
  simp [Gamma]

/-- `𝒟⁺` as a space. -/
abbrev DPlus : Type := {x : RealDomain D a // x ∈ domainPlus D a}

/-- `x ~ γ x` for `γ ∈ Γ_j`, on `𝒟⁺`. -/
def gammaSetoid (j : CompIndex D a R ha K) : Setoid (DPlus D a) where
  r x y := ∃ γ ∈ Gamma D a R ha K j, (y : RealDomain D a) = ratIso D a ha.ne' γ • x
  iseqv := {
    refl := fun x => ⟨1, (Gamma D a R ha K j).one_mem, by simp⟩
    symm := fun {x y} ⟨γ, hγ, h⟩ => ⟨γ⁻¹, (Gamma D a R ha K j).inv_mem hγ,
      by rw [h, map_inv, inv_smul_smul]⟩
    trans := fun {x y z} ⟨γ, hγ, h⟩ ⟨γ', hγ', h'⟩ =>
      ⟨γ' * γ, (Gamma D a R ha K j).mul_mem hγ' hγ, by rw [h', h, map_mul, mul_smul]⟩ }

/-- `Γ_j \ 𝒟⁺`. -/
def GammaQuot (j : CompIndex D a R ha K) : Type := Quotient (gammaSetoid D a R ha K j)

instance (j : CompIndex D a R ha K) : TopologicalSpace (GammaQuot D a R ha K j) :=
  inferInstanceAs (TopologicalSpace (Quotient (gammaSetoid D a R ha K j)))

theorem Sh.mk_compRep_eq (j : CompIndex D a R ha K) {x y : DPlus D a}
    (h : gammaSetoid D a R ha K j x y) :
    Sh.mk D a R ha K x (compRep D a R ha K j) = Sh.mk D a R ha K y (compRep D a R ha K j) := by
  obtain ⟨γ, hγ, hy⟩ := h
  obtain ⟨-, hk⟩ := (mem_Gamma_iff D a R ha K j γ).mp hγ
  rw [Sh.mk_eq_mk_iff]
  refine ⟨γ, ((compRep D a R ha K j)⁻¹ * diagQ D a R γ * compRep D a R ha K j)⁻¹, K.inv_mem hk,
    hy, ?_⟩
  group

/-- **The component map** `Σ_j Γ_j\𝒟⁺ → Sh_K(ℂ)`, `(j, [x]) ↦ [x, g_j]`. -/
def compMap (s : Σ j : CompIndex D a R ha K, GammaQuot D a R ha K j) : Sh D a R ha K :=
  Quotient.liftOn' s.2 (fun x => Sh.mk D a R ha K x (compRep D a R ha K s.1))
    fun _ _ h => Sh.mk_compRep_eq D a R ha K s.1 h

theorem continuous_compMap : Continuous (compMap D a R ha K) := by
  refine continuous_sigma fun j => ?_
  change Continuous fun q : Quotient (gammaSetoid D a R ha K j) =>
    Quotient.liftOn' q (fun x : DPlus D a => Sh.mk D a R ha K x (compRep D a R ha K j))
      (fun _ _ h => Sh.mk_compRep_eq D a R ha K j h)
  exact Continuous.quotient_liftOn' ((continuous_Sh_mk D a R ha K).comp
    (continuous_subtypeVal.prodMk (continuous_const (y := compRep D a R ha K j)))) _

theorem compMap_surjective : Function.Surjective (compMap D a R ha K) := by
  intro z
  obtain ⟨x, g, rfl⟩ := Sh.mk_surjective D a R ha K z
  obtain ⟨δ, hδ⟩ := exists_ratIso_smul_mem_domainPlus D a ha x
  set j : CompIndex D a R ha K := DoubleCoset.mk (GPlusQf D a R ha) K (diagQ D a R δ * g)
  obtain ⟨h, hh, k, hk, hout⟩ := DoubleCoset.mk_out_eq_mul (GPlusQf D a R ha) K
    (diagQ D a R δ * g)
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hh
  have hγx : ratIso D a ha.ne' γ • ratIso D a ha.ne' δ • x ∈ domainPlus D a :=
    (ratIso_smul_mem_domainPlus_iff D a ha γ hδ).mpr hγ
  refine ⟨⟨j, Quotient.mk'' ⟨_, hγx⟩⟩, ?_⟩
  show Sh.mk D a R ha K _ (compRep D a R ha K j) = _
  rw [eq_comm, Sh.mk_eq_mk_iff]
  refine ⟨γ * δ, k, hk, by rw [map_mul, mul_smul], ?_⟩
  rw [compRep, hout, map_mul]
  group

theorem compMap_injective : Function.Injective (compMap D a R ha K) := by
  rintro ⟨j, q⟩ ⟨j', q'⟩ h
  induction q using Quotient.inductionOn with
  | h x =>
  induction q' using Quotient.inductionOn with
  | h x' =>
  have h' : Sh.mk D a R ha K x (compRep D a R ha K j) =
      Sh.mk D a R ha K x' (compRep D a R ha K j') := h
  obtain ⟨γ, k, hk, h1, h2⟩ := (Sh.mk_eq_mk_iff D a R ha K).mp h'
  have hγ : γ ∈ GPlusQ D a ha.ne' :=
    (ratIso_smul_mem_domainPlus_iff D a ha γ x.2).mp (h1 ▸ x'.2)
  have hj : j = j' := by
    rw [← DoubleCoset.out_eq' j, ← DoubleCoset.out_eq' j', DoubleCoset.eq]
    exact ⟨diagQ D a R γ, Subgroup.mem_map_of_mem _ hγ, k, hk, h2⟩
  subst hj
  have hk' : (compRep D a R ha K j)⁻¹ * diagQ D a R γ * compRep D a R ha K j ∈ K := by
    have : (compRep D a R ha K j)⁻¹ * diagQ D a R γ * compRep D a R ha K j = k⁻¹ := by
      calc (compRep D a R ha K j)⁻¹ * diagQ D a R γ * compRep D a R ha K j
          = (diagQ D a R γ * compRep D a R ha K j * k)⁻¹ * diagQ D a R γ *
              compRep D a R ha K j := by rw [← h2]
        _ = k⁻¹ := by group
    rw [this]
    exact K.inv_mem hk
  exact congrArg (fun q : GammaQuot D a R ha K j =>
    (⟨j, q⟩ : Σ j : CompIndex D a R ha K, GammaQuot D a R ha K j))
    (Quotient.sound ⟨γ, (mem_Gamma_iff D a R ha K j γ).mpr ⟨hγ, hk'⟩, h1⟩)

theorem compMap_bijective : Function.Bijective (compMap D a R ha K) :=
  ⟨compMap_injective D a R ha K, compMap_surjective D a R ha K⟩

/-- **Milne, Lemma 5.13**: `Sh_K(ℂ) = ⊔_j Γ_j \ 𝒟⁺` (as a continuous bijection). -/
def compEquiv : (Σ j : CompIndex D a R ha K, GammaQuot D a R ha K j) ≃ Sh D a R ha K :=
  Equiv.ofBijective _ (compMap_bijective D a R ha K)

theorem compEquiv_apply (j : CompIndex D a R ha K) (x : DPlus D a) :
    compEquiv D a R ha K ⟨j, Quotient.mk'' x⟩ = Sh.mk D a R ha K x (compRep D a R ha K j) :=
  rfl

/-- For open `K`, `compMap` is open: near `(x, g) = (γ y, γ g_j k)`, the points `(x', g k')`
with `γ⁻¹ x'` near `y` and `k' ∈ K` all come from the component `j`. -/
theorem isOpenMap_compMap (hKo : IsOpen (K : Set (GAf D a R))) :
    IsOpenMap (compMap D a R ha K) := by
  intro U hU
  rw [isOpen_sigma_iff] at hU
  refine (isQuotientMap_quotient_mk' (s := shSetoid D a R ha K)).isOpen_preimage.mp ?_
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x, g⟩ ⟨⟨j, q⟩, hqU, hpq⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  have hpq' : Sh.mk D a R ha K y (compRep D a R ha K j) = Sh.mk D a R ha K x g := hpq
  obtain ⟨γ, k, hk, h1, h2⟩ := (Sh.mk_eq_mk_iff D a R ha K).mp hpq'
  set W : Set (DPlus D a) :=
    (fun y : DPlus D a => (⟨j, Quotient.mk (gammaSetoid D a R ha K j) y⟩ :
      Σ j : CompIndex D a R ha K, GammaQuot D a R ha K j)) ⁻¹' U with hW
  have hWo : IsOpen W := (hU j).preimage (continuous_quotient_mk' (s := gammaSetoid D a R ha K j))
  have hVo : IsOpen ((↑) '' W : Set (RealDomain D a)) :=
    (isOpen_domainPlus D a).isOpenMap_subtypeVal W hWo
  refine ⟨{p' | ratIso D a ha.ne' γ⁻¹ • p'.1 ∈ ((↑) '' W : Set (RealDomain D a))} ∩
    {p' | g⁻¹ * p'.2 ∈ K}, ?_, ?_, ?_⟩
  · rintro ⟨x', g'⟩ ⟨⟨w, hw, hwx⟩, hg'⟩
    refine ⟨⟨j, Quotient.mk _ w⟩, hw, ?_⟩
    show Sh.mk D a R ha K w (compRep D a R ha K j) = Sh.mk D a R ha K x' g'
    rw [Sh.mk_eq_mk_iff]
    refine ⟨γ, k * (g⁻¹ * g'), K.mul_mem hk hg', ?_, ?_⟩
    · rw [hwx, map_inv, smul_inv_smul]
    · rw [← mul_assoc, ← h2]
      group
  · exact (hVo.preimage ((continuous_smul_const _ _).comp continuous_fst)).inter
      (hKo.preimage (continuous_const.mul continuous_snd))
  · refine ⟨⟨y, hqU, ?_⟩, ?_⟩
    · show (y : RealDomain D a) = ratIso D a ha.ne' γ⁻¹ • x
      rw [h1, map_inv, inv_smul_smul]
    · show g⁻¹ * g ∈ K
      rw [inv_mul_cancel]
      exact K.one_mem

/-- **Milne, Lemma 5.13, as a homeomorphism** (for open `K`):
`Sh_K(ℂ) ≃ₜ ⊔_j Γ_j \ 𝒟⁺`. -/
def compHomeomorph (hKo : IsOpen (K : Set (GAf D a R))) :
    (Σ j : CompIndex D a R ha K, GammaQuot D a R ha K j) ≃ₜ Sh D a R ha K :=
  (compEquiv D a R ha K).toHomeomorphOfContinuousOpen (continuous_compMap D a R ha K)
    (isOpenMap_compMap D a R ha K hKo)

/-- **Finiteness of the components** from finiteness of `G(ℚ) \ G(𝔸_f) / K`, using
`[G(ℚ) : G(ℚ)₊] ≤ 2`. -/
theorem finite_compIndex_of_finite
    (hfin : Finite (DoubleCoset.Quotient
      ((finiteDiagonal R ℚ (gspinHopf D a)).range : Set (GAf D a R)) (K : Set (GAf D a R)))) :
    Finite (CompIndex D a R ha K) := by
  let f : DoubleCoset.Quotient ((finiteDiagonal R ℚ (gspinHopf D a)).range : Set (GAf D a R))
      (K : Set (GAf D a R)) × Bool → CompIndex D a R ha K := fun p =>
    DoubleCoset.mk (GPlusQf D a R ha) K
      (diagQ D a R (if p.2 then gamma0 D a ha.ne' else 1) * Quotient.out p.1)
  refine Finite.of_surjective f fun j => ?_
  induction j using Quotient.inductionOn with
  | h g =>
  let q := DoubleCoset.mk (finiteDiagonal R ℚ (gspinHopf D a)).range K g
  obtain ⟨h, hh, k, hk, hq⟩ := DoubleCoset.mk_out_eq_mul
    (finiteDiagonal R ℚ (gspinHopf D a)).range K g
  obtain ⟨y, rfl⟩ := hh
  rw [finiteDiagonal_eq_diagQ] at hq
  set δ := gspinHopfRationalPointsMulEquiv D a y
  by_cases hδ : δ⁻¹ ∈ GPlusQ D a ha.ne'
  · refine ⟨(q, false), ?_⟩
    show DoubleCoset.mk _ _ _ = DoubleCoset.mk _ _ g
    rw [DoubleCoset.eq]
    refine ⟨diagQ D a R δ⁻¹, Subgroup.mem_map_of_mem _ hδ, k⁻¹, K.inv_mem hk, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, map_one, one_mul, q, hq, map_inv]
    group
  · refine ⟨(q, true), ?_⟩
    show DoubleCoset.mk _ _ _ = DoubleCoset.mk _ _ g
    rw [DoubleCoset.eq]
    refine ⟨diagQ D a R (δ⁻¹ * (gamma0 D a ha.ne')⁻¹),
      Subgroup.mem_map_of_mem _ (mul_inv_gamma0_mem D a ha hδ), k⁻¹, K.inv_mem hk, ?_⟩
    simp only [↓reduceIte, q, hq, map_inv, map_mul]
    group

open NumberField in
/-- **The index set is finite** for open `K`, given an integral model of `G` over `𝓞 ℚ`
(Borel–Platonov–Rapinchuk, box B2, through ClassNumber.lean). -/
theorem finite_compIndex (K : Subgroup (GAf D a (𝓞 ℚ)))
    (M : TauCeti.IntegralModel.SIntegerModel (𝓞 ℚ) ℚ (gspinHopf D a) ∅)
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) : Finite (CompIndex D a (𝓞 ℚ) ha K) :=
  finite_compIndex_of_finite D a (𝓞 ℚ) ha K
    (TauCeti.IntegralModel.SIntegerModel.finite_doubleCoset_range_finiteDiagonal_of_isOpen M K hKo)

end Shimura

end RealLocus.ShimuraComplex

#print axioms RealLocus.ShimuraComplex.adEAdelic_adEAdelic
#print axioms RealLocus.ShimuraComplex.adEAdelic_diagQ
#print axioms RealLocus.ShimuraComplex.ratIso_conjEG
#print axioms RealLocus.ShimuraComplex.sigmaSh_sigmaSh
#print axioms RealLocus.ShimuraComplex.continuous_sigmaSh
#print axioms RealLocus.ShimuraComplex.compMap_bijective
#print axioms RealLocus.ShimuraComplex.continuous_compMap
#print axioms RealLocus.ShimuraComplex.compHomeomorph
#print axioms RealLocus.ShimuraComplex.finite_compIndex_of_finite
#print axioms RealLocus.ShimuraComplex.finite_compIndex
