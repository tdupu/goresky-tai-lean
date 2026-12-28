import FinalTheorem
import PartOneFinal
import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.SpecialOrthogonal

/-!
# Residues of `gt-short` Theorem 1.1 and Theorem 1.3(1): real points, `SO`, and `j = 1`

Three residues of `FinalTheorem.lean` (divergences D5, D7) and of Theorem 1.3(1), closed here.

## 1. Real points (D7)

gt-short Theorem 1.1(2)–(4) are about `Sh̃_{K,F}(ℝ)`, the real points of the `ℚ`-model of part
(1). For a scheme `f : X ⟶ Spec ℚ`, `X(ℝ)` (`RealPoints f`) is Tau Ceti's
`SchemePointTopology.Points (R := ℝ) f` with Tau Ceti's chart topology, exactly as `X(ℂ)`
(`ComplexPoints f`).

* `realToComplex f : X(ℝ) → X(ℂ)` is composition with `Spec ℂ ⟶ Spec ℝ` (`mapAlgHom` along
  `ℝ ⊆ ℂ`). It is a topological embedding (`isEmbedding_realToComplex`) with image the fixed
  points of complex conjugation (`range_realToComplex`). Proof: on an affine chart `Spec A ⊆ X`
  the points are `ℚ`-algebra maps `A → ℝ`, resp. `A → ℂ`; the chart point spaces are open
  (Tau Ceti `isOpenEmbedding_chartPoint`), `Hom(A, ℝ) → Hom(A, ℂ)` is an embedding (Tau Ceti
  `isEmbedding_map_codomain`), and a real point lies in a chart iff its complex point does,
  because `Spec ℝ` is a single point. A conjugation-fixed `x : A → ℂ` takes real values.
  Tau Ceti has no such statement (`pointsBaseChangeHomeomorph` is base change of the scheme, not
  of the coefficient ring), so it is proved here.
* `realPoints_of_model`: for any `(X, φ)` as in `StatementOne.ThmMainPartOne`,
  `ψ = φ ∘ realToComplex : X(ℝ) → Sh_K(ℂ)` is an embedding with image `Sh_K(ℂ)^σ`; hence
  `X(ℝ) ≃ₜ Sh_K(ℂ)^σ` (`realPointsHomeomorph`).
* `gt_short_thm_main_realPoints`: Theorem 1.1(1)–(4) with `X(ℝ)` in place of `Sh_K(ℂ)^σ`,
  for every neat (Pink) compact open `e`-stable `K` (part (4) for `K ≤ K_O(N)`, `N ≥ 3`): there
  is a smooth quasi-projective `X/ℚ` with `φ : X(ℂ) ≃ₜ Sh_K(ℂ)` (holomorphic inverse,
  `φ ∘ conj = σ ∘ φ`), and, transported through `ψ`:
  (2) `Γ\ℋ_M → X(ℝ)` (lifting `[w] ↦ [x_w, 1]`) is an embedding onto a connected component;
  (3) `X(ℝ)` is the disjoint union of the finitely many preimages of the pieces, each clopen
  and the image of an embedding of `Γ_{j,γ}\𝒟_j^{(γ)}`, and the term of `j = 1` is the component
  of (2) (in this generality, see 3. below); (4) the preimages of the pieces are connected
  components of `X(ℝ)`. The statements of 1.1(3)–(4) that do not mention `Sh̃(ℝ)` (`H¹` finite,
  Lemma 3.3, the shape of `𝒟_j^{(γ)}`) are unchanged and stay in `gt_short_thm_main_general`.

**The field `F`.** In gt-short, `F` enters only through `imp:descent` (Poonen §4.5): the model
`Sh̃_{K,F}` is the twist of the canonical model along `F/ℚ`, so `Sh̃_{K,F} ×_ℚ F` is the
canonical model over `F`. The theorem asserts no property involving `F`: items (1)–(4) speak of
`Sh̃_{K,F}(ℂ) = Sh_K(ℂ)`, its complex conjugation `σ`, and `Sh̃_{K,F}(ℝ)`, and by
`realPoints_of_model` every model with the properties of (1) has `X(ℝ) ≅ Sh_K(ℂ)^σ`, whatever
`F`. So adding `∀ F` would be a vacuous quantifier. The `F`-dependent property
"`X_F ≅ (canonical model)_F`" is not in the manuscript's statement and is not formalized: the
proof of part (1) (`PartOne.thmMainPartOne_of`, frozen) twists along `ℚ(i)` only and does not
export the isomorphism over `F` (Twist.lean's `TwistDatum.φ` has it for any quadratic `F`, but
`TwistTargetAnalytic` forgets it); exposing it would mean re-running that assembly for general
`F` with `IsCanonicalModel` in the conclusion.

## 2. `SO` (Theorem 1.3(1))

`det_rhoSheet`: every `Ad(γ)|_{M_ℝ}`, `γ ∈ G(ℚ)₊^e`, has determinant `1`. Proof: `Ad(γ)` on
`M̃_ℝ` is Tau Ceti's `gSpinToSpecialOrthogonal` of `γ ⊗ 1` (an even Clifford element), so
`det = 1`; it fixes `e` and preserves `M_ℝ = e^⊥`, so it is `Ad(γ)|_{M_ℝ} ⊕ id` and the two
determinants agree. `rhoSO : G(ℚ)₊^e →* SO(M_ℝ, Q)` (Tau Ceti `specialOrthogonalGroup`) and
`gammaSpin_acts_through_SO`: `Γ = Spin_M(ℚ) ∩ K` acts on `ℋ_M` through sheet-preserving
elements of `SO_M(ℝ)`. (So the "e-twist" never produces `det = -1` here: `Γ` lies in the
centraliser of `e`, and `Ad` of an even element has determinant `1`.) That the image lies in the
identity component `SO_M(ℝ)°` is not stated (sheet-preserving and `det = 1` is the usual
description of `SO(1, n+1)°`, but Mathlib has no identity-component API for it).

## 3. D5: the term for `j = 1` and the trivial class, for every neat `K`

gt-short Theorem 1.1(3) asserts it for every neat `K`, not only under (4). Here it is proved in
that generality (`exists_fixPiece_identity_eq_range`): for **every** choice `T` of normalised
twist data, the identity component meets `Fix(σ)` and has a class whose piece is the image of
`Φ`; explicitly, writing `g₁ = h k` (`h ∈ G(ℚ)₊`, `k ∈ K`) for the chosen representative of the
identity component, the class of `q⁻¹ θ(h) h⁻¹` (`θ = Ad(e)`, `q` the datum's `q₁`). The
manuscript's own sentence uses `g₁ = 1`, `q₁ = 1` (`trivialDatum`) and the trivial class `[1]`:
`range_spinComponentMap_eq_fixPiece_trivial` (every `K`, no hypothesis of (4)). Both are the
last conjuncts of `gt_short_thm_main_part3` (Theorem 1.1(3) for every neat `K`, B1 and B2) and
appear in `gt_short_thm_main_realPoints`. No connectedness is used: the transport
`y ↦ h⁻¹ y` maps `𝒟_{g₁}^{(γ)}` onto `𝒟_1^{(1)}` (`image_piece_transport`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory AlgebraicGeometry Topology TauCeti.SchemePointTopology NumberField
open TauCeti.AdelicPoints IsDedekindDomain

open scoped TauCeti.SchemePointTopology TauCeti.PointTopology

set_option linter.unusedSectionVars false

noncomputable section

namespace RealLocus.Residues

open RealLocus.StatementOne

/-! ## 1. Real points of a scheme over `ℚ` inside its complex points -/

section RealPoints

/-- The inclusion `ℝ ⊆ ℂ` as a `ℚ`-algebra map. -/
def ofRealQ : ℝ →ₐ[ℚ] ℂ :=
  { Complex.ofRealHom with
    commutes' := fun r => by
      change Complex.ofRealHom (algebraMap ℚ ℝ r) = algebraMap ℚ ℂ r
      rw [eq_ratCast (algebraMap ℚ ℝ) r, eq_ratCast (algebraMap ℚ ℂ) r]
      exact map_ratCast Complex.ofRealHom r }

@[simp]
theorem ofRealQ_apply (r : ℝ) : ofRealQ r = (r : ℂ) := rfl

theorem conjQ_comp_ofRealQ : conjQ.comp ofRealQ = ofRealQ :=
  AlgHom.ext fun r => by simp

theorem isEmbedding_ofRealQ : IsEmbedding ofRealQ := Complex.isometry_ofReal.isEmbedding

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℚ))

/-- **`X(ℝ)`**: the morphisms `Spec ℝ ⟶ X` over `Spec ℚ`, with Tau Ceti's chart topology. -/
abbrev RealPoints : Type := Points (R := ℝ) f

/-- `X(ℝ) → X(ℂ)`: composition with `Spec ℂ ⟶ Spec ℝ`. -/
def realToComplex : RealPoints f → ComplexPoints f := mapAlgHom ofRealQ

theorem realToComplex_chartPoint (A : CommAlgCat.{0} ℚ) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ f = Spec.algebraMap ℚ A) (u : A →ₐ[ℚ] ℝ) :
    realToComplex f (chartPoint f A i hi u) = chartPoint f A i hi (ofRealQ.comp u) :=
  mapAlgHom_chartPoint f A i hi ofRealQ u

/-- A real point is fixed by complex conjugation. -/
theorem conjPoints_realToComplex (y : RealPoints f) :
    conjPoints f (realToComplex f y) = realToComplex f y := by
  simp only [conjPoints, realToComplex, mapAlgHom_mapAlgHom, conjQ_comp_ofRealQ]

/-- The closed point of `Spec ℂ` lands where the closed point of `Spec ℝ` does. -/
theorem realToComplex_val_closedPoint (y : RealPoints f) :
    (realToComplex f y).val (IsLocalRing.closedPoint ℂ) = y.val (IsLocalRing.closedPoint ℝ) :=
  (Scheme.Hom.comp_apply _ y.val _).trans
    (congrArg y.val (@Subsingleton.elim (PrimeSpectrum ℝ) inferInstance _ _))

/-- A real point lies in an affine chart iff its complex point does. -/
theorem realToComplex_mem_range_chartPoint_iff (A : CommAlgCat.{0} ℚ) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ f = Spec.algebraMap ℚ A) [IsOpenImmersion i] (y : RealPoints f) :
    realToComplex f y ∈ Set.range (chartPoint (R := ℂ) f A i hi) ↔
      y ∈ Set.range (chartPoint (R := ℝ) f A i hi) := by
  rw [mem_range_chartPoint_iff_closedPoint, mem_range_chartPoint_iff_closedPoint,
    realToComplex_val_closedPoint]

theorem ofRealQ_comp_injective {A : Type} [CommRing A] [Algebra ℚ A] :
    Function.Injective fun u : A →ₐ[ℚ] ℝ => ofRealQ.comp u := fun u v h =>
  AlgHom.ext fun x => Complex.ofReal_injective (DFunLike.congr_fun h x)

theorem realToComplex_injective : Function.Injective (realToComplex f) := by
  intro y₁ y₂ h
  obtain ⟨A, i, hi, _, u₁, rfl⟩ := exists_mem_range_chartPoint f y₁
  have h₂ : realToComplex f y₂ ∈ Set.range (chartPoint (R := ℂ) f A i hi) :=
    ⟨ofRealQ.comp u₁, by rw [← h, realToComplex_chartPoint]⟩
  obtain ⟨u₂, rfl⟩ := (realToComplex_mem_range_chartPoint_iff f A i hi y₂).1 h₂
  rw [realToComplex_chartPoint, realToComplex_chartPoint] at h
  rw [ofRealQ_comp_injective (chartPoint_injective f A i hi h)]

/-- **The real points are the conjugation-fixed complex points.** -/
theorem range_realToComplex :
    Set.range (realToComplex f) = {z | conjPoints f z = z} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact conjPoints_realToComplex f y
  · intro hz
    obtain ⟨A, i, hi, _, x, rfl⟩ := exists_mem_range_chartPoint (R := ℂ) f z
    have hx : conjQ.comp x = x := chartPoint_injective f A i hi (by
      rw [← mapAlgHom_chartPoint]
      exact hz)
    have him : ∀ c, (x c).im = 0 := fun c =>
      Complex.conj_eq_iff_im.mp (DFunLike.congr_fun hx c)
    let u : A →ₐ[ℚ] ℝ :=
      { toFun := fun c => (x c).re
        map_one' := by simp
        map_mul' := fun c d => by simp [Complex.mul_re, him]
        map_zero' := by simp
        map_add' := fun c d => by simp
        commutes' := fun r => by
          change (x (algebraMap ℚ A r)).re = algebraMap ℚ ℝ r
          rw [x.commutes, eq_ratCast (algebraMap ℚ ℂ) r, eq_ratCast (algebraMap ℚ ℝ) r]
          exact Complex.ratCast_re r }
    refine ⟨chartPoint f A i hi u, ?_⟩
    rw [realToComplex_chartPoint]
    congr 1
    refine AlgHom.ext fun c => Complex.ext ?_ ?_
    · rfl
    · simp [u, him c]

theorem continuous_realToComplex : Continuous (realToComplex f) := by
  refine (continuous_iff f _).2 fun A i hi _ => ?_
  have h : realToComplex f ∘ chartPoint f A i hi =
      chartPoint f A i hi ∘ fun u => ofRealQ.comp u :=
    funext fun u => realToComplex_chartPoint f A i hi u
  rw [h]
  exact (continuous_chartPoint f A i hi).comp
    (TauCeti.PointTopology.continuous_map_codomain ofRealQ isEmbedding_ofRealQ.continuous)

/-- Every open set of `X(ℝ)` is, near each of its points, cut out by an open set of `X(ℂ)`. -/
theorem exists_isOpen_preimage_subset {U : Set (RealPoints f)} (hU : IsOpen U)
    {p : RealPoints f} (hp : p ∈ U) :
    ∃ W : Set (ComplexPoints f), IsOpen W ∧ realToComplex f p ∈ W ∧
      realToComplex f ⁻¹' W ⊆ U := by
  obtain ⟨A, i, hi, _, u, rfl⟩ := exists_mem_range_chartPoint f p
  have hS : IsOpen (chartPoint f A i hi ⁻¹' U) := hU.preimage (continuous_chartPoint f A i hi)
  have hemb : IsEmbedding fun v : A →ₐ[ℚ] ℝ => ofRealQ.comp v :=
    TauCeti.PointTopology.isEmbedding_map_codomain ofRealQ isEmbedding_ofRealQ
  obtain ⟨T, hT, hTS⟩ := hemb.isInducing.isOpen_iff.1 hS
  refine ⟨chartPoint f A i hi '' T,
    (isOpenEmbedding_chartPoint (R := ℂ) f A i hi).isOpenMap _ hT,
    ⟨ofRealQ.comp u, ?_, (realToComplex_chartPoint f A i hi u).symm⟩, ?_⟩
  · have : u ∈ (fun v : A →ₐ[ℚ] ℝ => ofRealQ.comp v) ⁻¹' T := by rw [hTS]; exact hp
    exact this
  · rintro y ⟨t, ht, hty⟩
    obtain ⟨u', rfl⟩ := (realToComplex_mem_range_chartPoint_iff f A i hi y).1 ⟨t, hty⟩
    rw [realToComplex_chartPoint] at hty
    have htu : t = ofRealQ.comp u' := chartPoint_injective f A i hi hty
    have hu' : u' ∈ (fun v : A →ₐ[ℚ] ℝ => ofRealQ.comp v) ⁻¹' T := by
      show ofRealQ.comp u' ∈ T
      rw [← htu]
      exact ht
    rw [hTS] at hu'
    exact hu'

/-- **`X(ℝ) → X(ℂ)` is a topological embedding.** -/
theorem isEmbedding_realToComplex : IsEmbedding (realToComplex f) := by
  refine ⟨⟨le_antisymm (continuous_realToComplex f).le_induced ?_⟩, realToComplex_injective f⟩
  rw [TopologicalSpace.le_def]
  intro U hU
  rw [isOpen_induced_iff]
  choose W hWo hWp hWU using fun p : U => exists_isOpen_preimage_subset f hU p.2
  refine ⟨⋃ p : U, W p, isOpen_iUnion hWo, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨p, hp⟩
    exact hWU p hp
  · intro hy
    exact ⟨⟨y, hy⟩, hWp ⟨y, hy⟩⟩

/-- **`X(ℝ) ≃ₜ X(ℂ)^{conj}`.** -/
def realPointsFixedHomeomorph : RealPoints f ≃ₜ {z : ComplexPoints f | conjPoints f z = z} :=
  (isEmbedding_realToComplex f).toHomeomorph.trans (Homeomorph.setCongr (range_realToComplex f))

theorem coe_realPointsFixedHomeomorph (y : RealPoints f) :
    (realPointsFixedHomeomorph f y : ComplexPoints f) = realToComplex f y := rfl

end RealPoints

/-! ### Transport along an embedding with prescribed range -/

section Transport

variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S] {ψ : Y → S} {F : Set S}

/-- The homeomorphism `Y ≃ₜ F` of an embedding `ψ` with range `F`. -/
def embHomeomorph (hψ : IsEmbedding ψ) (hF : Set.range ψ = F) : Y ≃ₜ F :=
  hψ.toHomeomorph.trans (Homeomorph.setCongr hF)

theorem coe_embHomeomorph (hψ : IsEmbedding ψ) (hF : Set.range ψ = F) (y : Y) :
    (embHomeomorph hψ hF y : S) = ψ y := rfl

theorem preimage_connectedComponent_homeomorph {Z : Type*} [TopologicalSpace Z] (e : Y ≃ₜ Z)
    (y : Y) : e ⁻¹' connectedComponent (e y) = connectedComponent y := by
  apply Set.Subset.antisymm
  · intro x hx
    have := e.symm.continuous.image_connectedComponent_subset (e y) ⟨e x, hx, e.symm_apply_apply x⟩
    rwa [e.symm_apply_apply] at this
  · intro x hx
    exact e.continuous.image_connectedComponent_subset y ⟨x, hx, rfl⟩

theorem preimage_eq_connectedComponent (hψ : IsEmbedding ψ) (hF : Set.range ψ = F) {A : Set S}
    {y : Y} {z : F} (hz : (z : S) = ψ y) (h : ((↑) ⁻¹' A : Set F) = connectedComponent z) :
    ψ ⁻¹' A = connectedComponent y := by
  have hz' : z = embHomeomorph hψ hF y := Subtype.ext hz
  have h1 : ψ ⁻¹' A = embHomeomorph hψ hF ⁻¹' ((↑) ⁻¹' A : Set F) := rfl
  rw [h1, h, hz', preimage_connectedComponent_homeomorph]

theorem isClopen_preimage (hψ : IsEmbedding ψ) (hF : Set.range ψ = F) {A : Set S}
    (h : IsClopen ((↑) ⁻¹' A : Set F)) : IsClopen (ψ ⁻¹' A) :=
  h.preimage (embHomeomorph hψ hF).continuous

theorem mem_of_range (hF : Set.range ψ = F) (y : Y) : ψ y ∈ F := hF ▸ ⟨y, rfl⟩

/-- An embedding into `S` with image in `F` lifts to an embedding into `Y`, with range the
preimage. -/
theorem exists_lift (hψ : IsEmbedding ψ) (hF : Set.range ψ = F) {P : Type*} [TopologicalSpace P]
    {g : P → S} (hg : IsEmbedding g) (hgF : Set.range g ⊆ F) :
    ∃ gY : P → Y, ψ ∘ gY = g ∧ IsEmbedding gY ∧ Set.range gY = ψ ⁻¹' Set.range g := by
  let e := embHomeomorph hψ hF
  let gY : P → Y := fun p => e.symm ⟨g p, hgF ⟨p, rfl⟩⟩
  have hcomp : ψ ∘ gY = g := funext fun p => by
    change ((e (e.symm ⟨g p, hgF ⟨p, rfl⟩⟩) : F) : S) = g p
    rw [e.apply_symm_apply]
  refine ⟨gY, hcomp, (hψ.of_comp_iff).mp (hcomp ▸ hg), ?_⟩
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, (congrFun hcomp p).symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, hψ.injective ((congrFun hcomp p).trans hp)⟩

end Transport

/-! ## 2. `Γ` acts on `ℋ_M` through `SO_M(ℝ)` (Theorem 1.3(1)) -/

section SO

open RealLocus.Concrete RealLocus.ShimuraComplex RealLocus.MainTheorem

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

theorem toReal_mem_gSpinGroup (γ : G D a) :
    ((toReal D a (ha0 a).ne' γ : RealG D a) : (CliffordAlgebra (realFormMtilde D a))ˣ) ∈
      CliffordAlgebra.gSpinGroup (realFormMtilde D a) := by
  rw [← RealLocus.GSpin_eq_gSpinGroup _ (realFormMtilde_nondegenerate D a (ha0 a).ne')
    (exists_isUnit_realFormMtilde D a (ha0 a).ne')]
  exact (toReal D a (ha0 a).ne' γ).2

/-- `Ad(γ)` on `M̃_ℝ` is Tau Ceti's vector action of `γ ⊗ 1 ∈ GSpin(M̃_ℝ)`. -/
theorem adR_eq_gSpinToSpecialOrthogonal (γ : G D a) :
    adR γ = ((CliffordAlgebra.gSpinToSpecialOrthogonal (realFormMtilde D a)
      ⟨_, toReal_mem_gSpinGroup D a γ⟩ : TauCeti.QuadraticMap.specialOrthogonalGroup _) :
        RealMtilde D ≃ₗ[ℝ] RealMtilde D) := by
  refine LinearEquiv.ext fun v => CliffordAlgebra.ι_injective (realFormMtilde D a) ?_
  rw [CliffordAlgebra.ι_gSpinToSpecialOrthogonal_apply]
  simp only [adR, ratIso, MonoidHom.comp_apply, adIso_apply]
  rw [ι_vectorAdjointLinear]
  rfl

/-- `det Ad(γ) = 1` on `M̃_ℝ`. -/
theorem det_adR (γ : G D a) : LinearMap.det (adR γ).toLinearMap = 1 := by
  have h := TauCeti.QuadraticMap.det_coe_specialOrthogonalGroup
    (CliffordAlgebra.gSpinToSpecialOrthogonal (realFormMtilde D a) ⟨_, toReal_mem_gSpinGroup D a γ⟩)
  rw [← adR_eq_gSpinToSpecialOrthogonal] at h
  have := congrArg Units.val h
  rwa [LinearEquiv.coe_det] at this

variable {D a} in
/-- For `e γ e⁻¹ = γ`, `Ad(γ) = Ad(γ)|_{M_ℝ} ⊕ id` on `M̃_ℝ = M_ℝ × ℝ e`. -/
theorem adR_toLinearMap_eq_prodMap {γ : G D a} (hγ : conjEG D (ha0 a).ne' γ = γ) :
    (adR γ).toLinearMap = (adM γ).prodMap LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨m, t⟩ := v
  have hv : ((m, t) : RealMtilde D) = (m, 0) + t • realE D := by
    simp [realE]
  rw [LinearEquiv.coe_toLinearMap, hv, map_add, map_smul, adR_inl hγ, adR_realE hγ]
  simp [realE]

variable {D a} in
/-- **`det Ad(γ)|_{M_ℝ} = 1`** for `γ ∈ G(ℚ)₊^e`. -/
theorem det_adM {γ : G D a} (hγ : conjEG D (ha0 a).ne' γ = γ) : LinearMap.det (adM γ) = 1 := by
  have h := det_adR D a γ
  rw [adR_toLinearMap_eq_prodMap hγ, LinearMap.det_prodMap, LinearMap.det_id, mul_one] at h
  exact h

/-- **`rhoSheet` lands in `SO`**: `det Ad(γ)|_{M_ℝ} = 1` for every `γ ∈ G(ℚ)₊^e`. -/
theorem det_rhoSheet (γ : GPlusE D a) :
    LinearEquiv.det ((rhoSheet D a γ : sheetOrthogonalGroup D) : RealM D ≃ₗ[ℝ] RealM D) = 1 :=
  Units.ext (by
    rw [LinearEquiv.coe_det]
    exact det_adM ((mem_GPlusE_iff _).mp γ.2).1)

theorem rhoSheet_mem_specialOrthogonalGroup (γ : GPlusE D a) :
    ((rhoSheet D a γ : sheetOrthogonalGroup D) : RealM D ≃ₗ[ℝ] RealM D) ∈
      TauCeti.QuadraticMap.specialOrthogonalGroup (realFormM D) :=
  TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mpr
    ⟨TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun m =>
      adM_form ((mem_GPlusE_iff _).mp γ.2).1 m, det_rhoSheet D a γ⟩

/-- **`Ad : G(ℚ)₊^e → SO(M_ℝ, Q)`**, `γ ↦ Ad(γ)|_{M_ℝ}`. -/
def rhoSO : GPlusE D a →* TauCeti.QuadraticMap.specialOrthogonalGroup (realFormM D) :=
  ((sheetOrthogonalGroup D).subtype.comp (rhoSheet D a)).codRestrict _
    (rhoSheet_mem_specialOrthogonalGroup D a)

theorem coe_rhoSO (γ : GPlusE D a) :
    ((rhoSO D a γ : TauCeti.QuadraticMap.specialOrthogonalGroup (realFormM D)) :
      RealM D ≃ₗ[ℝ] RealM D) = (rhoSheet D a γ : sheetOrthogonalGroup D) := rfl

variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (K : Subgroup (GAf D a R))

/-- **Theorem 1.3(1), `SO`**: `Γ = Spin_M(ℚ) ∩ K` acts on `ℋ_M` through `SO_M(ℝ)`: each `γ`
acts by `w ↦ s w` for an `s ∈ SO(M_ℝ, Q)` (determinant `1`) preserving the sheet. -/
theorem gammaSpin_acts_through_SO (γ : GammaSpin D a R K) :
    ∃ s ∈ TauCeti.QuadraticMap.specialOrthogonalGroup (realFormM D),
      s ∈ sheetOrthogonalGroup D ∧ ∀ w : UpperHyperboloid D, (γ • w).1 = s w.1 :=
  ⟨_, rhoSheet_mem_specialOrthogonalGroup D a (gammaSpinToGPlusE D a R K γ),
    (rhoSheet D a (gammaSpinToGPlusE D a R K γ)).2, fun _ => rfl⟩

end SO

/-! ## 3. D5: the term for `j = 1` and the trivial class, for every neat `K` -/

section D5

open RealLocus.Concrete RealLocus.ShimuraComplex RealLocus.MainTheorem RealLocus.Rohlfs

variable {D : Datum} {a : ℚ} [Fact (0 < a)] {K : Subgroup (GAf D a (𝓞 ℚ))}
  (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K)

include hKe in
/-- For a twist datum `T` at `g = h k` (`h ∈ G(ℚ)₊`, `k ∈ K`), `q⁻¹ θ(h) h⁻¹ ∈ Γ_g`. -/
theorem transport_mem {g : GAf D a (𝓞 ℚ)} (T : TwistDatum D a (𝓞 ℚ) K g) {h : G D a}
    (hh : h ∈ GPlusQ D a (ha0 a).ne') {k : GAf D a (𝓞 ℚ)} (hk : k ∈ K)
    (hg : g = diagQ D a (𝓞 ℚ) h * k) :
    T.q⁻¹ * conjEG D (ha0 a).ne' h * h⁻¹ ∈ gammaG D a (𝓞 ℚ) K g := by
  subst hg
  refine (mem_gammaG_iff D a (𝓞 ℚ) K _ _).mpr ⟨?_, ?_⟩
  · exact mul_mem (mul_mem (inv_mem T.q_mem) ((conjEG_mem_GPlusQ_iff D a h).mpr hh))
      (inv_mem hh)
  · rw [mem_levelGroup_iff]
    have e := T.adE_eq
    rw [map_mul, adEAdelic_diagQ] at e
    have e' : diagQ D a (𝓞 ℚ) (conjEG D (ha0 a).ne' h) =
        diagQ D a (𝓞 ℚ) T.q * (diagQ D a (𝓞 ℚ) h * k) * T.k *
          (adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k)⁻¹ := by
      rw [← e]; group
    have hcalc : (diagQ D a (𝓞 ℚ) h * k)⁻¹ *
        diagQ D a (𝓞 ℚ) (T.q⁻¹ * conjEG D (ha0 a).ne' h * h⁻¹) * (diagQ D a (𝓞 ℚ) h * k) =
        T.k * (adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k)⁻¹ * k := by
      simp only [map_mul, map_inv]
      rw [e']
      group
    rw [hcalc]
    exact K.mul_mem (K.mul_mem T.k_mem (K.inv_mem (hKe k hk))) hk

/-- **Transport of a piece of the identity component.** For a twist datum `T` at `g = h k`,
`y ↦ h⁻¹ y` maps `𝒟_g^{(γ)}`, `γ = q⁻¹ θ(h) h⁻¹`, onto `𝒟_1^{(1)} = {x ∈ 𝒟⁺ : σ_𝒟 x = x}`
and `[y, g] = [h⁻¹ y, 1]`; so the image of the `γ`-piece in `Sh_K(ℂ)` is that of the trivial
piece of the trivial datum. -/
theorem image_piece_transport {g : GAf D a (𝓞 ℚ)} (T : TwistDatum D a (𝓞 ℚ) K g) {h : G D a}
    (hh : h ∈ GPlusQ D a (ha0 a).ne') {k : GAf D a (𝓞 ℚ)} (hk : k ∈ K)
    (hg : g = diagQ D a (𝓞 ℚ) h * k) :
    chart D a (𝓞 ℚ) K g '' (T.rohlfs hKe).piece ⟨_, transport_mem hKe T hh hk hg⟩ =
      chart D a (𝓞 ℚ) K 1 '' ((trivialDatum D a (𝓞 ℚ) K).rohlfs hKe).piece 1 := by
  set c := conjEG D (ha0 a).ne' h with hc
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy' : T.q⁻¹ • sigmaD D a (y : RealDomain D a) =
        (T.q⁻¹ * c * h⁻¹) • (y : RealDomain D a) := congrArg Subtype.val hy
    have hσy : sigmaD D a (y : RealDomain D a) = (c * h⁻¹) • (y : RealDomain D a) := by
      calc sigmaD D a (y : RealDomain D a)
          = T.q • T.q⁻¹ • sigmaD D a (y : RealDomain D a) := (smul_inv_smul _ _).symm
        _ = T.q • (T.q⁻¹ * c * h⁻¹) • (y : RealDomain D a) := by rw [hy']
        _ = (c * h⁻¹) • (y : RealDomain D a) := by rw [smul_smul]; congr 1; group
    refine ⟨Quotient.mk _ ⟨h⁻¹ • (y : RealDomain D a),
      (smul_mem_domainPlus_iff D a h⁻¹ y.2).mpr (inv_mem hh)⟩, ⟨_, ?_, rfl⟩, ?_⟩
    · apply Subtype.ext
      show (1 : G D a)⁻¹ • sigmaD D a (h⁻¹ • (y : RealDomain D a)) =
        ((1 : gammaG D a (𝓞 ℚ) K 1) : G D a) • h⁻¹ • (y : RealDomain D a)
      rw [inv_one, one_smul, Subgroup.coe_one, one_smul, sigmaD_smul, hσy, smul_smul, map_inv,
        ← hc]
      congr 1
      group
    · show Sh.mk D a (𝓞 ℚ) (ha0 a) K (h⁻¹ • (y : RealDomain D a)) 1 =
        Sh.mk D a (𝓞 ℚ) (ha0 a) K y g
      rw [Sh.mk_eq_mk_iff]
      refine ⟨h, k, hk, ?_, by rw [hg, mul_one]⟩
      show (y : RealDomain D a) = h • h⁻¹ • (y : RealDomain D a)
      rw [smul_inv_smul]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : (1 : G D a)⁻¹ • sigmaD D a (x : RealDomain D a) =
        ((1 : gammaG D a (𝓞 ℚ) K 1) : G D a) • (x : RealDomain D a) := congrArg Subtype.val hx
    rw [inv_one, one_smul, Subgroup.coe_one, one_smul] at hx'
    refine ⟨Quotient.mk _ ⟨h • (x : RealDomain D a),
      (smul_mem_domainPlus_iff D a h x.2).mpr hh⟩, ⟨_, ?_, rfl⟩, ?_⟩
    · apply Subtype.ext
      show T.q⁻¹ • sigmaD D a (h • (x : RealDomain D a)) =
        (T.q⁻¹ * c * h⁻¹) • h • (x : RealDomain D a)
      rw [sigmaD_smul, hx', ← hc, smul_smul, smul_smul]
      congr 1
      group
    · show Sh.mk D a (𝓞 ℚ) (ha0 a) K (h • (x : RealDomain D a)) g =
        Sh.mk D a (𝓞 ℚ) (ha0 a) K x 1
      rw [Sh.mk_eq_mk_iff]
      refine ⟨h⁻¹, k⁻¹, K.inv_mem hk, ?_, ?_⟩
      · show (x : RealDomain D a) = h⁻¹ • h • (x : RealDomain D a)
        rw [inv_smul_smul]
      · rw [hg, map_inv]
        group

theorem sh_mk_transport {g : GAf D a (𝓞 ℚ)} {h : G D a} {k : GAf D a (𝓞 ℚ)} (hk : k ∈ K)
    (hg : g = diagQ D a (𝓞 ℚ) h * k) (x : RealDomain D a) :
    Sh.mk D a (𝓞 ℚ) (ha0 a) K (h • x) g = Sh.mk D a (𝓞 ℚ) (ha0 a) K x 1 := by
  rw [Sh.mk_eq_mk_iff]
  refine ⟨h⁻¹, k⁻¹, K.inv_mem hk, ?_, ?_⟩
  · show x = h⁻¹ • h • x
    rw [inv_smul_smul]
  · rw [hg, map_inv]
    group

variable (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))

include hKc in
/-- **The manuscript's sentence "the term for `j = 1` and the trivial class is the component of
(2)"**, for every `K`: with `g₁ = 1` and `q₁ = 1` (`trivialDatum`), the piece of the trivial
class `[1]` is `Φ(Γ\ℋ_M)`. -/
theorem range_spinComponentMap_eq_fixPiece_trivial :
    Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) =
      fixPiece D a (𝓞 ℚ) K hKe (trivialDatum D a (𝓞 ℚ) K)
        (Quotient.mk _ ⟨1, trivialDatum_isCocycle_one hKe⟩) := by
  rw [← range_componentMap_eq_fixPiece, ← range_hyperbolicComponentMap]
  show Set.range (hyperbolicComponentMap D a (𝓞 ℚ) K hKe ∘ _) = _
  rw [Set.range_comp, Homeomorph.range_coe, Set.image_univ]

include hKc in
theorem exists_mem_piece_trivial :
    ∃ x : DPlus D a, x ∈ ((trivialDatum D a (𝓞 ℚ) K).rohlfs hKe).twistedFixed 1 := by
  have hz : Sh.mk D a (𝓞 ℚ) (ha0 a) K
      (planeOfHyperboloid D a (ha0 a) (hyperboloidBasepoint D)) 1 ∈
      Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) :=
    ⟨Quotient.mk _ (hyperboloidBasepoint D), rfl⟩
  rw [range_spinComponentMap_eq_fixPiece_trivial hKe hKc] at hz
  obtain ⟨_, ⟨x, hx, rfl⟩, -⟩ := hz
  exact ⟨x, hx⟩

include hKc in
/-- **The transported trivial class.** For a twist datum `T` at `g = h k` (`h ∈ G(ℚ)₊`, `k ∈ K`),
`γ = q⁻¹ θ(h) h⁻¹` is a cocycle and its piece is `Φ(Γ\ℋ_M)`. -/
theorem fixPiece_transport_eq_range (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a (𝓞 ℚ) K) {g : GAf D a (𝓞 ℚ)}
    (T : TwistDatum D a (𝓞 ℚ) K g) {h : G D a} (hh : h ∈ GPlusQ D a (ha0 a).ne')
    {k : GAf D a (𝓞 ℚ)} (hk : k ∈ K) (hg : g = diagQ D a (𝓞 ℚ) h * k) :
    ∃ hγ : (T.rohlfs hKe).IsCocycle ⟨_, transport_mem hKe T hh hk hg⟩,
      fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨_, hγ⟩) =
        Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) := by
  have heq := image_piece_transport hKe T hh hk hg
  have hne : ((T.rohlfs hKe).twistedFixed ⟨_, transport_mem hKe T hh hk hg⟩).Nonempty := by
    obtain ⟨x, hx⟩ := exists_mem_piece_trivial hKe hKc
    have hz : chart D a (𝓞 ℚ) K 1 (Quotient.mk _ x) ∈
        chart D a (𝓞 ℚ) K 1 '' ((trivialDatum D a (𝓞 ℚ) K).rohlfs hKe).piece 1 :=
      ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [← heq] at hz
    obtain ⟨_, ⟨y, hy, -⟩, -⟩ := hz
    exact ⟨y, hy⟩
  refine ⟨(T.rohlfs hKe).isCocycle_of_nonempty (gammaG_free D a (𝓞 ℚ) K hneat hP g) hne, ?_⟩
  rw [range_spinComponentMap_eq_fixPiece_trivial hKe hKc]
  exact heq

include hKc in
/-- **The identity component for an arbitrary choice of twist data**, for every neat `K`: the
identity component `j₁` meets `Fix(σ)`; its chosen representative is `g₁ = h k` with
`h ∈ G(ℚ)₊`, `k ∈ K`; and the class of `q⁻¹ θ(h) h⁻¹` in `H¹(θ_{j₁}, Γ_{j₁})` has piece
`Φ(Γ\ℋ_M)`. -/
theorem exists_fixPiece_identity_eq_range' (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a (𝓞 ℚ) K)
    (T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
      TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)) :
    ∃ (hm : MeetsFix D a (𝓞 ℚ) K hKe (DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1))
      (h : G D a) (hh : h ∈ GPlusQ D a (ha0 a).ne') (k : GAf D a (𝓞 ℚ)) (hk : k ∈ K)
      (hg : compRep D a (𝓞 ℚ) (ha0 a) K (DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1) =
        diagQ D a (𝓞 ℚ) h * k)
      (hγ : ((T _ hm).rohlfs hKe).IsCocycle ⟨_, transport_mem hKe (T _ hm) hh hk hg⟩),
      fixPiece D a (𝓞 ℚ) K hKe (T _ hm) (Quotient.mk _ ⟨_, hγ⟩) =
        Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) := by
  obtain ⟨h', hh', k, hk, hout⟩ :=
    DoubleCoset.mk_out_eq_mul (GPlusQf D a (𝓞 ℚ) (ha0 a)) K (1 : GAf D a (𝓞 ℚ))
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hh'
  have hg : compRep D a (𝓞 ℚ) (ha0 a) K (DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1) =
      diagQ D a (𝓞 ℚ) h * k := by
    have h1 : compRep D a (𝓞 ℚ) (ha0 a) K (DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1) =
        diagQ D a (𝓞 ℚ) h * 1 * k := hout
    rw [h1, mul_one]
  have hm : MeetsFix D a (𝓞 ℚ) K hKe (DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1) := by
    obtain ⟨x, hx⟩ := exists_mem_piece_trivial hKe hKc
    have hzF : chart D a (𝓞 ℚ) K 1 (Quotient.mk _ x) ∈ fixSh D a (𝓞 ℚ) K hKe :=
      fixPiece_subset_fixSh hKe (trivialDatum D a (𝓞 ℚ) K)
        (Quotient.mk _ ⟨1, trivialDatum_isCocycle_one hKe⟩) ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨h • (x : RealDomain D a), (smul_mem_domainPlus_iff D a h x.2).mpr hh⟩, ?_⟩
    show Sh.mk D a (𝓞 ℚ) (ha0 a) K (h • (x : RealDomain D a)) _ ∈ fixSh D a (𝓞 ℚ) K hKe
    rw [sh_mk_transport hk hg]
    exact hzF
  obtain ⟨hγ, heq⟩ := fixPiece_transport_eq_range hKe hKc hneat hP (T _ hm) hh hk hg
  exact ⟨hm, h, hh, k, hk, hg, hγ, heq⟩

include hKc in
/-- The identity-component statement in the form of `gt_short_thm_main_general`'s `part4.3`,
without the hypotheses of part (4). -/
theorem exists_fixPiece_identity_eq_range (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a (𝓞 ℚ) K)
    (T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
      TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)) :
    ∃ (hm : MeetsFix D a (𝓞 ℚ) K hKe (DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1))
      (cl : ((T _ hm).rohlfs hKe).H1),
      fixPiece D a (𝓞 ℚ) K hKe (T _ hm) cl =
        Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) := by
  obtain ⟨hm, _, _, _, _, _, hγ, hpc⟩ := exists_fixPiece_identity_eq_range' hKe hKc hneat hP T
  exact ⟨hm, _, hpc⟩

end D5

/-! ### Theorem 1.1(3) with the manuscript's last sentence, for every neat `K` -/

section PartThree

open RealLocus.Concrete RealLocus.ShimuraComplex RealLocus.MainTheorem RealLocus.LevelN
open RealLocus.FinalTheorem RealLocus.Rohlfs

variable (D : Datum) (c : Fin D.rank → ℤ) (hc : ∀ i, (c i : ℚ) = D.coefficient i) (a' : ℤ)
  (a : ℚ) [Fact (0 < a)] (ha' : (a' : ℚ) = a)

include c hc a' ha' in
/-- **gt-short Theorem 1.1(3), every neat `K`, with its last sentence.** For every compact open
neat `e`-stable `K` (B1, B2): twist data exist; for every choice `T`, `Fix(σ)` is the disjoint
union of the finitely many pieces, each clopen in `Fix(σ)` and the image of an embedding of
`Γ_{j,γ}\𝒟_j^{(γ)}`; and **the term for `j = 1` (`g₁ = 1`, `q₁ = 1`) and the trivial class
`[1]` is the component `Φ(Γ\ℋ_M)` of (2)**. The chart of `g₁ = 1` is the identity component
(`range_chart_eq`); for an arbitrary `T`, the identity component also has a class with piece
`Φ(Γ\ℋ_M)` (last conjunct). No hypothesis of part (4) is used. -/
theorem gt_short_thm_main_part3 (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    (hneat : IsPinkNeat K ∨ IsNeatLevel ℂ K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K) :
    (Nonempty (∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
        TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)) ∧
      ∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
          TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
        fixSh D a (𝓞 ℚ) K hKe =
            ⋃ (j : CompIndex D a (𝓞 ℚ) (ha0 a) K) (h : MeetsFix D a (𝓞 ℚ) K hKe j),
              ⋃ cl : ((T j h).rohlfs hKe).H1, fixPiece D a (𝓞 ℚ) K hKe (T j h) cl ∧
        Pairwise (fun s s' : (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j},
            ((T j.1 j.2).rohlfs hKe).H1) =>
          Disjoint (fixPiece D a (𝓞 ℚ) K hKe (T s.1.1 s.1.2) s.2)
            (fixPiece D a (𝓞 ℚ) K hKe (T s'.1.1 s'.1.2) s'.2)) ∧
        Finite {j // MeetsFix D a (𝓞 ℚ) K hKe j} ∧
        (∀ j h, Finite ((T j h).rohlfs hKe).H1) ∧
        Finite (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j}, ((T j.1 j.2).rohlfs hKe).H1) ∧
        (∀ j h (cl : ((T j h).rohlfs hKe).H1),
          IsClopen ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (T j h) cl :
            Set (fixSh D a (𝓞 ℚ) K hKe))) ∧
        (∀ j h (γ : gammaG D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j))
            (hγ : ((T j h).rohlfs hKe).IsCocycle γ),
          IsEmbedding (fun p => chart D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)
            (((T j h).rohlfs hKe).pieceMap γ p)) ∧
          Set.range (fun p => chart D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)
            (((T j h).rohlfs hKe).pieceMap γ p)) =
            fixPiece D a (𝓞 ℚ) K hKe (T j h) (Quotient.mk _ ⟨γ, hγ⟩)) ∧
        ∃ (hm : MeetsFix D a (𝓞 ℚ) K hKe (DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1))
          (cl : ((T _ hm).rohlfs hKe).H1),
          fixPiece D a (𝓞 ℚ) K hKe (T _ hm) cl =
            Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc)) ∧
    -- the manuscript's last sentence: `j = 1`, `g₁ = 1`, `q₁ = 1`, trivial class `[1]`
    Set.range (chart D a (𝓞 ℚ) K 1) = Set.range (chart D a (𝓞 ℚ) K
      (compRep D a (𝓞 ℚ) (ha0 a) K (DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1))) ∧
    fixPiece D a (𝓞 ℚ) K hKe (trivialDatum D a (𝓞 ℚ) K)
        (Quotient.mk _ ⟨1, trivialDatum_isCocycle_one hKe⟩) =
      Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc) := by
  obtain ⟨-, ⟨hT, h3⟩, -, -⟩ := gt_short_thm_main_general D c hc a' a ha' K hKo hKc hneat hKe
  have hneat' : IsNeatLevel ℂ K := hneat.elim IsPinkNeat.isNeatLevel_complex id
  have hP : ProperlyDiscontinuousLevel D a (𝓞 ℚ) K :=
    ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers D a K hKc
  refine ⟨⟨hT, fun T => ?_⟩, range_chart_eq D a (𝓞 ℚ) K 1,
    (range_spinComponentMap_eq_fixPiece_trivial hKe hKc).symm⟩
  obtain ⟨hU, hD, hJ, hH, hfin, hcl, hemb⟩ := h3 T
  exact ⟨hU, hD, hJ, hH, hfin, hcl, hemb,
    exists_fixPiece_identity_eq_range hKe hKc hneat' hP T⟩

end PartThree

/-! ## 1, continued. Theorem 1.1(1)–(4) with `Sh̃_{K,F}(ℝ) = X(ℝ)` -/

section MainReal

open RealLocus.Concrete RealLocus.ShimuraComplex RealLocus.MainTheorem RealLocus.LevelN
open RealLocus.FinalTheorem RealLocus.Rohlfs

variable {D : Datum} {a : ℚ} [Fact (0 < a)]

/-- `ψ = φ ∘ (X(ℝ) → X(ℂ)) : X(ℝ) → Sh_K(ℂ)`. -/
def realToSh {K : Subgroup (GAf D a (𝓞 ℚ))} {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ)}
    (φ : ComplexPoints f ≃ₜ Sh D a (𝓞 ℚ) (ha0 a) K) : RealPoints f → Sh D a (𝓞 ℚ) (ha0 a) K :=
  fun y => φ (realToComplex f y)

/-- **Real points of a model.** For `(X, φ)` as in Theorem 1.1(1) (`φ : X(ℂ) ≃ₜ Sh_K(ℂ)` with
`φ ∘ conj = σ ∘ φ`), `ψ : X(ℝ) → Sh_K(ℂ)` is a topological embedding with image `Sh_K(ℂ)^σ`. -/
theorem realPoints_of_model {K : Subgroup (GAf D a (𝓞 ℚ))}
    {hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K} {X : Scheme.{0}}
    {f : X ⟶ Spec (.of ℚ)} (φ : ComplexPoints f ≃ₜ Sh D a (𝓞 ℚ) (ha0 a) K)
    (hφ : ∀ z, φ (conjPoints f z) = sigmaSh D a (𝓞 ℚ) (ha0 a) K hKe (φ z)) :
    IsEmbedding (realToSh φ) ∧ Set.range (realToSh φ) = fixSh D a (𝓞 ℚ) K hKe := by
  refine ⟨φ.isEmbedding.comp (isEmbedding_realToComplex f), ?_⟩
  rw [show realToSh φ = φ ∘ realToComplex f from rfl, Set.range_comp, range_realToComplex]
  exact image_fixed_of_thmMainPartOne D a φ hφ

/-- **`X(ℝ) ≃ₜ Sh_K(ℂ)^σ`** for a model as in Theorem 1.1(1). -/
def realPointsHomeomorph {K : Subgroup (GAf D a (𝓞 ℚ))}
    {hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K} {X : Scheme.{0}}
    {f : X ⟶ Spec (.of ℚ)} (φ : ComplexPoints f ≃ₜ Sh D a (𝓞 ℚ) (ha0 a) K)
    (hφ : ∀ z, φ (conjPoints f z) = sigmaSh D a (𝓞 ℚ) (ha0 a) K hKe (φ z)) :
    RealPoints f ≃ₜ fixSh D a (𝓞 ℚ) K hKe :=
  embHomeomorph (realPoints_of_model φ hφ).1 (realPoints_of_model φ hφ).2

theorem coe_realPointsHomeomorph {K : Subgroup (GAf D a (𝓞 ℚ))}
    {hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K} {X : Scheme.{0}}
    {f : X ⟶ Spec (.of ℚ)} (φ : ComplexPoints f ≃ₜ Sh D a (𝓞 ℚ) (ha0 a) K)
    (hφ : ∀ z, φ (conjPoints f z) = sigmaSh D a (𝓞 ℚ) (ha0 a) K hKe (φ z)) (y : RealPoints f) :
    (realPointsHomeomorph φ hφ y : Sh D a (𝓞 ℚ) (ha0 a) K) = φ (realToComplex f y) := rfl

variable (D) (c : Fin D.rank → ℤ) (hc : ∀ i, (c i : ℚ) = D.coefficient i) (a' : ℤ) (a)
  (ha' : (a' : ℚ) = a)

include c hc a' ha' in
/-- **gt-short Theorem 1.1(1)–(4) with `Sh̃_{K,F}(ℝ)`** (`R = 𝓞 ℚ`, `G = GSpin(M̃_a)`,
integer data). For every Pink-neat compact open `K` with `e K e⁻¹ ⊆ K` there is a smooth
quasi-projective `X/ℚ` with a homeomorphism `φ : X(ℂ) ≃ₜ Sh_K(ℂ)` (holomorphic inverse along
the charts, complex conjugation `↦ σ`) such that, for `ψ = φ ∘ (X(ℝ) → X(ℂ))`:

* `ψ : X(ℝ) → Sh_K(ℂ)` is an embedding with image `Sh_K(ℂ)^σ` (so `X(ℝ) ≃ₜ Sh_K(ℂ)^σ`);
* (2) `[w] ↦ [x_w, 1]` lifts to an embedding `Φ_ℝ : Γ\ℋ_M → X(ℝ)` onto a connected component;
* (3) the preimage of the term `j = 1` (`g₁ = 1`, `q₁ = 1`), trivial class, is `Φ_ℝ(Γ\ℋ_M)`;
  for every choice `T` of twist data, `X(ℝ)` is the union of the `ψ`-preimages of the pieces,
  pairwise disjoint, over finitely many `j` and finite `H¹`s; each is open and closed in `X(ℝ)`
  and is the image of an embedding of `Γ_{j,γ}\𝒟_j^{(γ)}` lifting `[x] ↦ [x, g_j]`; and some
  class of the identity component has preimage `Φ_ℝ(Γ\ℋ_M)`;
* (4) if `K ≤ K_O(N)`, `N ≥ 3`, each preimage of a piece is a connected component of `X(ℝ)`.

Black boxes: B1, B2 (parts (2)–(4)), B3′, P4b′, B4′ (part (1)). -/
theorem gt_short_thm_main_realPoints (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    (hpink : IsPinkNeat K) (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K) :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of ℚ)), Smooth f ∧ IsQuasiProjectiveOver f ∧
    ∃ φ : ComplexPoints f ≃ₜ Sh D a (𝓞 ℚ) (ha0 a) K,
      -- Theorem 1.1(1): holomorphy and complex conjugation
      (∀ (g : GAf D a (𝓞 ℚ)) (x : RealDomain D a),
        IsAnalyticFamilyAt
          (fun τ : TubeSpace D =>
            φ.symm (Sh.mk D a (𝓞 ℚ) (ha0 a) K ((domainChartHomeomorph D a).symm τ) g))
          (domainChartHomeomorph D a x)) ∧
      (∀ z, φ (conjPoints f z) = sigmaSh D a (𝓞 ℚ) (ha0 a) K hKe (φ z)) ∧
      -- `X(ℝ) ≅ Sh_K(ℂ)^σ`
      IsEmbedding (realToSh φ) ∧ Set.range (realToSh φ) = fixSh D a (𝓞 ℚ) K hKe ∧
      -- Theorem 1.1(2) on `X(ℝ)`
      ∃ ΦR : MulAction.orbitRel.Quotient (GammaSpin D a (𝓞 ℚ) K) (UpperHyperboloid D) →
          RealPoints f,
        realToSh φ ∘ ΦR = spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc ∧
        IsEmbedding ΦR ∧ (∀ y ∈ Set.range ΦR, Set.range ΦR = connectedComponent y) ∧
      -- Theorem 1.1(3), last sentence: `j = 1`, trivial class
      realToSh φ ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (trivialDatum D a (𝓞 ℚ) K)
          (Quotient.mk _ ⟨1, trivialDatum_isCocycle_one hKe⟩) = Set.range ΦR ∧
      -- Theorem 1.1(3) on `X(ℝ)`
      (∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
          TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
        Set.univ = ⋃ (j : CompIndex D a (𝓞 ℚ) (ha0 a) K) (h : MeetsFix D a (𝓞 ℚ) K hKe j),
          ⋃ cl : ((T j h).rohlfs hKe).H1, realToSh φ ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (T j h) cl ∧
        Pairwise (fun s s' : (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j},
            ((T j.1 j.2).rohlfs hKe).H1) =>
          Disjoint (realToSh φ ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (T s.1.1 s.1.2) s.2)
            (realToSh φ ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (T s'.1.1 s'.1.2) s'.2)) ∧
        Finite {j // MeetsFix D a (𝓞 ℚ) K hKe j} ∧
        (∀ j h, Finite ((T j h).rohlfs hKe).H1) ∧
        Finite (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j}, ((T j.1 j.2).rohlfs hKe).H1) ∧
        (∀ j h (cl : ((T j h).rohlfs hKe).H1),
          IsClopen (realToSh φ ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (T j h) cl)) ∧
        (∀ j h (γ : gammaG D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j))
            (hγ : ((T j h).rohlfs hKe).IsCocycle γ),
          ∃ pR : MulAction.orbitRel.Quotient (((T j h).rohlfs hKe).twistedCentralizer γ)
              (((T j h).rohlfs hKe).twistedFixed γ) → RealPoints f,
            realToSh φ ∘ pR = (fun p => chart D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)
              (((T j h).rohlfs hKe).pieceMap γ p)) ∧
            IsEmbedding pR ∧
            Set.range pR =
              realToSh φ ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (T j h) (Quotient.mk _ ⟨γ, hγ⟩)) ∧
        ∃ (h : MeetsFix D a (𝓞 ℚ) K hKe (DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1))
          (cl : ((T _ h).rohlfs hKe).H1),
          realToSh φ ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (T _ h) cl = Set.range ΦR) ∧
      -- Theorem 1.1(4) on `X(ℝ)`, for `K ⊆ K_O(N)`, `N ≥ 3`
      (∀ {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB]
          [DecidableEq ιB], OrderBasis D a O ιB → ∀ {N : ℕ}, 3 ≤ N →
          K ≤ KN D a (𝓞 ℚ) O N →
        ∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
          (hγ : (T.rohlfs hKe).IsCocycle γ) (y : RealPoints f),
          realToSh φ y ∈ fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) →
            realToSh φ ⁻¹' fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) =
              connectedComponent y) := by
  obtain ⟨X, f, hsm, hqp, φ, hhol, hφ⟩ := PartOne.thmMainPartOne D a K hKo hKc hpink hKe
  obtain ⟨h2, h3, -, h4⟩ :=
    gt_short_thm_main_general D c hc a' a ha' K hKo hKc (Or.inl hpink) hKe
  obtain ⟨hψ, hψF⟩ := realPoints_of_model (hKe := hKe) φ hφ
  have hneat : IsNeatLevel ℂ K := hpink.isNeatLevel_complex
  have hP : ProperlyDiscontinuousLevel D a (𝓞 ℚ) K :=
    ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers D a K hKc
  obtain ⟨-, hΦemb, hΦF, hΦcc⟩ := h2
  obtain ⟨ΦR, hΦR, hΦRemb, hΦRrange⟩ := exists_lift hψ hψF hΦemb hΦF
  refine ⟨X, f, hsm, hqp, φ, hhol, hφ, hψ, hψF, ΦR, hΦR, hΦRemb, ?_, ?_, fun T => ?_, ?_⟩
  · rintro y ⟨p, rfl⟩
    rw [hΦRrange]
    exact preimage_eq_connectedComponent hψ hψF (z := ⟨realToSh φ (ΦR p), mem_of_range hψF _⟩)
      rfl (hΦcc ⟨_, mem_of_range hψF _⟩ ⟨p, (congrFun hΦR p).symm⟩)
  · rw [← range_spinComponentMap_eq_fixPiece_trivial hKe hKc, hΦRrange]
  · obtain ⟨hU, hD, hJ, hH, hfin, hcl, hemb⟩ := h3.2 T
    refine ⟨?_, fun s s' hss => Disjoint.preimage _ (hD hss), hJ, hH, hfin,
      fun j h cl => isClopen_preimage hψ hψF (hcl j h cl), fun j h γ hγ => ?_, ?_⟩
    · have hu : (Set.univ : Set (RealPoints f)) = realToSh φ ⁻¹' fixSh D a (𝓞 ℚ) K hKe := by
        rw [← hψF, Set.preimage_range]
      rw [hu, hU]
      simp only [Set.preimage_iUnion]
    · obtain ⟨hemb1, hrange1⟩ := hemb j h γ hγ
      obtain ⟨pR, hp1, hp2, hp3⟩ := exists_lift hψ hψF hemb1 (by
        rw [hrange1]
        exact fixPiece_subset_fixSh hKe _ _)
      exact ⟨pR, hp1, hp2, hp3.trans (by rw [hrange1])⟩
    · obtain ⟨hm, cl, hcl'⟩ := exists_fixPiece_identity_eq_range hKe hKc hneat hP T
      exact ⟨hm, cl, by rw [hcl', hΦRrange]⟩
  · intro O ιB _ _ hb N hN hKN g T γ hγ y hy
    obtain ⟨-, hcc, -⟩ := h4 hb hN hKN
    exact preimage_eq_connectedComponent hψ hψF (z := ⟨realToSh φ y, mem_of_range hψF y⟩) rfl
      (hcc g T γ hγ ⟨_, mem_of_range hψF y⟩ hy)

end MainReal

end RealLocus.Residues

end

#print axioms RealLocus.Residues.isEmbedding_realToComplex
#print axioms RealLocus.Residues.range_realToComplex
#print axioms RealLocus.Residues.realPoints_of_model
#print axioms RealLocus.Residues.realPointsHomeomorph
#print axioms RealLocus.Residues.gt_short_thm_main_realPoints
#print axioms RealLocus.Residues.det_rhoSheet
#print axioms RealLocus.Residues.rhoSO
#print axioms RealLocus.Residues.gammaSpin_acts_through_SO
#print axioms RealLocus.Residues.range_spinComponentMap_eq_fixPiece_trivial
#print axioms RealLocus.Residues.exists_fixPiece_identity_eq_range'
#print axioms RealLocus.Residues.exists_fixPiece_identity_eq_range
#print axioms RealLocus.Residues.gt_short_thm_main_part3
