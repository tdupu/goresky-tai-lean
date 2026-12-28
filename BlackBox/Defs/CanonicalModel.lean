import BlackBox.Defs.ReflexField
import TauCeti.Geometry.Shimura.ShimuraData.SpecialPair
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction
import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.EssentialImage
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Coalgebra.GroupLike.BaseChange
import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Canonical models of Shimura varieties: the definition

Project-free definitions for the canonical-model boxes B3′ and B4′ (`BLACKBOXES.md`, "Part (1)
boxes for approval"). This `Defs` file imports only Mathlib, Tau Ceti and other `BlackBox/Defs`
files, as the box contract requires. (Moved here from `CanonicalModel.lean` on 2026-12-21,
declaration names unchanged; `CanonicalModel.lean` imports it and keeps the GSpin results.)

For a pure Shimura datum `D = (G, X)` (Tau Ceti `TauCeti.Shimura.PureDatum`) and a subgroup
`K ≤ G(𝔸_f)`:

* `PureDatum.ShPoints D K = Sh_K(G,X)(ℂ) = G(ℚ)\(X × G(𝔸_f)/K)`, the orbit set of `G(ℚ)` acting
  by `q·(x, aK) = (qx, qaK)`, with `G(ℚ)` acting on `X` through `G(ℚ) → G(ℝ)` (`ratToReal`) and on
  `G(𝔸_f)/K` through the rational diagonal; `ShPoints.mk x a = [x, a]_K` and
  `ShPoints.mk_eq_mk_iff`. This is the generic version of the project's `ShimuraComplex.Sh`, as a
  set (roadmap ShimuraVarieties §1.1).
* Special pairs are Tau Ceti's `PureDatum.SpecialPair` (Milne SVI Def. 12.5). For a special pair
  `P = (T, x)`: `P.reflexField = E(x)`, the reflex field of the torus datum `(T, {h_x})`
  (`ReflexField.lean`); `P.cocharacter = μ_x`; `P.IsCocharacterModel μE`, `μE` a model of `μ_x`
  over `E(x)`; `P.reflexNormPoints μE A : (E(x) ⊗ A)ˣ → T(A)`, the morphism
  `Nm_{E/ℚ} ∘ Res_{E/ℚ}(μ_E)` on `A`-points (Deligne 1979, 2.2.2; Milne SVI (60), read
  multiplicatively); `P.reflexNorm μE : 𝔸_{E(x)}^× → T(𝔸_f)` (Milne SVI (61)); and
  `P.reflexNormG`, its composite with `T(𝔸_f) → G(𝔸_f)`.
* The norm `normPoints E A : T(E ⊗ A) → T(A)` of a commutative affine `ℚ`-group along a number
  field `E ⊆ ℂ` is constructed, not assumed: `∏_{ρ : E → ℂ} (ρ ⊗ id)(x) ∈ T(ℂ ⊗ A)` is fixed by
  `Aut(ℂ/ℚ)` (`mapValue_normProduct`), hence lies in `T(A)` by Galois descent along `ℂ/ℚ`
  (`mem_range_includeRight_of_forall_fixed`, from Tau Ceti's `Aut(ℂ/ℚ)`-fixed field `ℚ`).
* `PureDatum.reflexField_le : E(G,X) ≤ E(T,x)`, proved.
* `IsArtinLift E s σ`: `art_E(s) = σ|_{E^ab}` in Milne's normalisation `art = rec⁻¹`
  (SVI (59)), tested on every finite abelian `L/E` inside `ℂ` with Tau Ceti's
  `ideleClassArtinMap` (arithmetic normalisation, hence the inverse).
* `galoisPoints f σ`: `σ ∈ Aut(ℂ/k)` acting on `X(ℂ)` for a `k`-scheme `X`.
* **`E(x)` is a number field and `μ_x` is defined over it**, proved for every special pair:
  the torus is split by a finite `L ⊆ ℚ̄` (Tau Ceti), so the coefficients of `μ_x` lie in a number
  field `F ⊆ ℂ` (`exists_finiteDimensional_forall_coeff_mem`, via group-like elements), hence
  `E(x) ⊆ F` (`reflexField_le_of_forall_coeff_mem`, fixed field of `Aut(ℂ/F)` is `F`) and
  `numberField_reflexField`; every automorphism fixing `μ_x`'s class fixes its coefficients, so
  they lie in `E(x)` (`cocharacter_coeff_mem_reflexField`), giving the model `cocharacterModel`
  (`isCocharacterModel_cocharacterModel`), unique (`IsCocharacterModel.eq_cocharacterModel`).
* **`IsCanonicalModel D K f φ`**: Milne SVI Definition 12.8 (p. 114), condition (62), for one
  level `K`: for every special pair `(T,x)`, `a ∈ G(𝔸_f)`, `σ ∈ Aut(ℂ/E(x))` and `s ∈ 𝔸_{E(x)}^×`
  with `art(s) = σ|_{E(x)^ab}`, `σ φ⁻¹[x,a]_K = φ⁻¹[x, r_x(s) a]_K`, with `r_x` built from
  `cocharacterModel`. No side condition is assumed (`isCanonicalModel_iff_forall_model`: same
  condition for any model of `μ_x`).
* **Complex conjugation.** `deligneConj : 𝕊 → 𝕊` (`c ⊗ id` on `(ℂ ⊗_ℝ A)ˣ`, a Hopf morphism via
  Tau Ceti's Yoneda `homOfPointsMap`, `c ∘ c = id`); `conjHom h = h ∘ c`, `G(ℝ)`-equivariant
  (`smul_conjHom`); `conjClass`; `PureDatum.IsConjStable` (`X` stable under `h ↦ h ∘ c`, assumed,
  not proved for general data); `PureDatum.ShPoints.conj : [h,a]_K ↦ [h ∘ c, a]_K`, well defined
  and an involution (`ShPoints.conj_conj`).
* **`ComplexConjugationFormula IsModel`**: statement (a `Prop`, not a box) of Milne 1990 II.7.2 /
  Milne–Shih 1981 Thm 7.2 at level `K`: for `E(G,X) ⊆ ℝ`, `X` conj-stable, `K` compact open and
  a canonical model `(X,φ)` satisfying `IsModel`, `φ(c z) = conj (φ z)`.

## Sources (pinpoints read in the source PDFs this session)

* Milne, *Introduction to Shimura varieties* (2017 revision): Def. 12.5 (special pair) p. 113;
  (60), (61) p. 114; Def. 12.8 (canonical model at level `K`, condition (62)) p. 114; Def. 12.10
  (tower) p. 115; (59) `art_E = rec_E⁻¹` p. 107. Verified.
* Deligne, *Variétés de Shimura* (1979), Milne's translation: 2.2.2 (`NR = N_{E/ℚ} ∘ R_{E/ℚ}(μ)`),
  2.2.3–2.2.4 (reciprocity and the action on special points), 2.2.5 (canonical model of the tower
  `M_ℂ(G,X)` with its `G(𝔸_f)`-action). Verified. Deligne's 2.2.5 is the tower version; this file
  formalizes Milne's single-level 12.8.

## What is not encoded (and what remains before box P45′ can be stated)

* `φ` is only a bijection of complex points. Milne's "model" also requires `φ` to come from an
  isomorphism of complex varieties `X_ℂ ≅ Sh_K(G,X)`; Tau Ceti has no analytic or algebraic
  structure on `Sh_K(G,X)(ℂ)` for a general datum (roadmap §§1.2, 3.3). The holomorphy predicate
  `IsAnalyticModel` (`BlackBox/Defs/AnalyticModel.lean`) supplies this for neat levels;
  `ComplexConjugationFormula` takes the "model" predicate `IsModel` as a parameter.
* `IsConjStable` is assumed, not proved, for a general datum (true by Milne–Shih Remark 3.3(a));
  it is proved for the GSpin class (`conjClass_deligneClass`).
* The tower version (Milne 12.10, Deligne 2.2.5) and the theory (§4.3 idele independence,
  uniqueness) are not done.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All definitions and proofs are AI-generated and kernel-checked; not reviewed by a
human.
-/
open CategoryTheory TensorProduct NumberField

namespace TauCeti.Shimura

noncomputable section

/-! ### Galois descent from `ℂ ⊗_ℚ A` to `A` -/

section Descent

variable {A : Type} [CommRing A] [Algebra ℚ A]

/-- `σ ⊗ id` on `ℂ ⊗_ℚ A` has coordinates `σ` applied to the coordinates, in the `ℂ`-basis of
`ℂ ⊗_ℚ A` induced by a `ℚ`-basis of `A`. -/
theorem basis_repr_map_tensor {ι : Type} (b : Module.Basis ι ℚ A) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (z : ℂ ⊗[ℚ] A) :
    (Algebra.TensorProduct.basis ℂ b).repr
        (Algebra.TensorProduct.map (σ : ℂ →ₐ[ℚ] ℂ) (AlgHom.id ℚ A) z) =
      Finsupp.mapRange σ (map_zero σ) ((Algebra.TensorProduct.basis ℂ b).repr z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    ext i
    simp [Algebra.TensorProduct.basis_repr_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add σ)]

/-- **Galois descent along `ℂ/ℚ`.** An element of `ℂ ⊗_ℚ A` fixed by `σ ⊗ id` for every
`σ ∈ Aut(ℂ/ℚ)` lies in `1 ⊗ A`. -/
theorem mem_range_includeRight_of_forall_fixed (z : ℂ ⊗[ℚ] A)
    (h : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, Algebra.TensorProduct.map (σ : ℂ →ₐ[ℚ] ℂ) (AlgHom.id ℚ A) z = z) :
    z ∈ (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] ℂ ⊗[ℚ] A).range := by
  let b := Module.Basis.ofVectorSpace ℚ A
  let B := Algebra.TensorProduct.basis ℂ b
  have hc : ∀ i, B.repr z i ∈ Set.range (algebraMap ℚ ℂ) := fun i =>
    (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed _).2 fun τ => by
      have := congrArg (fun w => B.repr w i) (h τ)
      simpa [B, basis_repr_map_tensor] using this
  choose q hq using hc
  refine ⟨∑ i ∈ (B.repr z).support, q i • b i, ?_⟩
  show (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] ℂ ⊗[ℚ] A)
    (∑ i ∈ (B.repr z).support, q i • b i) = z
  conv_rhs => rw [← B.linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hq i, algebraMap_smul, Algebra.TensorProduct.basis_apply, map_smul,
    Algebra.TensorProduct.includeRight_apply]

theorem includeRight_injective_complex :
    Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] ℂ ⊗[ℚ] A) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℂ).injective

end Descent

/-! ### The norm `Res_{E/ℚ} T_E → T` on points of a commutative group -/

section Norm

variable (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
variable {O : Type} [CommRing O] [HopfAlgebra ℚ O] [Coalgebra.IsCocomm ℚ O]
variable (A : Type) [CommRing A] [Algebra ℚ A]

/-- For a point `x ∈ T(E ⊗ A)` of a commutative group `T = Spec O`, the product
`∏_{ρ : E → ℂ} (ρ ⊗ id)(x) ∈ T(ℂ ⊗ A)` over the embeddings of `E` into `ℂ`. -/
def normProduct (x : WithConv (O →ₐ[ℚ] E ⊗[ℚ] A)) : WithConv (O →ₐ[ℚ] ℂ ⊗[ℚ] A) :=
  ∏ᶠ ρ : E →ₐ[ℚ] ℂ, AlgHom.mapValue (Algebra.TensorProduct.map ρ (AlgHom.id ℚ A)) x

/-- `normProduct` is fixed by every `σ ∈ Aut(ℂ/ℚ)`, which permutes the embeddings `ρ`. -/
theorem mapValue_normProduct (σ : ℂ ≃ₐ[ℚ] ℂ) (x : WithConv (O →ₐ[ℚ] E ⊗[ℚ] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.map (σ : ℂ →ₐ[ℚ] ℂ) (AlgHom.id ℚ A))
        (normProduct E A x) = normProduct E A x := by
  rw [normProduct, MonoidHom.map_finprod _ (Set.toFinite _)]
  let e : (E →ₐ[ℚ] ℂ) ≃ (E →ₐ[ℚ] ℂ) :=
    { toFun := fun ρ => (σ : ℂ →ₐ[ℚ] ℂ).comp ρ
      invFun := fun ρ => (σ.symm : ℂ →ₐ[ℚ] ℂ).comp ρ
      left_inv := fun ρ => AlgHom.ext fun x => by simp
      right_inv := fun ρ => AlgHom.ext fun x => by simp }
  calc ∏ᶠ ρ : E →ₐ[ℚ] ℂ, AlgHom.mapValue (Algebra.TensorProduct.map (σ : ℂ →ₐ[ℚ] ℂ)
          (AlgHom.id ℚ A)) (AlgHom.mapValue (Algebra.TensorProduct.map ρ (AlgHom.id ℚ A)) x)
      = ∏ᶠ ρ : E →ₐ[ℚ] ℂ,
          AlgHom.mapValue (Algebra.TensorProduct.map (e ρ) (AlgHom.id ℚ A)) x := by
        refine finprod_congr fun ρ => ?_
        rw [AlgHom.mapValue_mapValue, ← Algebra.TensorProduct.map_comp]
        rfl
    _ = normProduct E A x :=
        finprod_comp_equiv e (f := fun ρ =>
          AlgHom.mapValue (Algebra.TensorProduct.map ρ (AlgHom.id ℚ A)) x)

theorem normProduct_mem_range (x : WithConv (O →ₐ[ℚ] E ⊗[ℚ] A)) (f : O) :
    (normProduct E A x).ofConv f ∈
      (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] ℂ ⊗[ℚ] A).range :=
  mem_range_includeRight_of_forall_fixed _ fun σ => by
    have := congrArg (fun y : WithConv (O →ₐ[ℚ] ℂ ⊗[ℚ] A) => y.ofConv f)
      (mapValue_normProduct E A σ x)
    simpa [AlgHom.mapValue_apply] using this

/-- **The norm `T(E ⊗ A) → T(A)`** of a commutative affine group `T = Spec O` over `ℚ` along a
finite extension `E/ℚ` inside `ℂ`: the unique `t ∈ T(A)` whose image in `T(ℂ ⊗ A)` is
`∏_{ρ : E → ℂ} (ρ ⊗ id)(x)` (Galois descent, `mem_range_includeRight_of_forall_fixed`). This is the
norm morphism `Res_{E/ℚ} T_E → T` on `A`-points. -/
def normPoints (x : WithConv (O →ₐ[ℚ] E ⊗[ℚ] A)) : WithConv (O →ₐ[ℚ] A) :=
  WithConv.toConv
    ((AlgEquiv.ofInjective _ (includeRight_injective_complex (A := A))).symm.toAlgHom.comp
      ((normProduct E A x).ofConv.codRestrict _ (normProduct_mem_range E A x)))

/-- The image of `normPoints x` in `T(ℂ ⊗ A)` is `∏_ρ (ρ ⊗ id)(x)`. -/
theorem mapValue_includeRight_normPoints (x : WithConv (O →ₐ[ℚ] E ⊗[ℚ] A)) :
    AlgHom.mapValue (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] ℂ ⊗[ℚ] A)
      (normPoints E A x) = normProduct E A x := by
  apply WithConv.ofConv_injective
  ext f
  simp only [normPoints, AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
  exact congrArg Subtype.val ((AlgEquiv.ofInjective _ (includeRight_injective_complex (A := A))).apply_symm_apply
    ⟨_, normProduct_mem_range E A x f⟩)

end Norm

/-! ### The finite-level Shimura set `Sh_K(G,X)(ℂ) = G(ℚ)\(X × G(𝔸_f)/K)` -/

local notation "S₀" => _root_.CommHopfAlgCat.of ℝ DeligneTorus.S

open scoped TensorProduct in
/-- The conjugation action on homomorphisms into a real scalar extension (as in Tau Ceti's
`ShimuraData/Pure.lean`: instance search needs the point type unfolded). -/
noncomputable local instance {A : _root_.CommHopfAlgCat.{0} ℚ} {B : _root_.CommHopfAlgCat ℝ} :
    MulAction (HopfAlgebra.points (R := ℝ) (H := ℝ ⊗[ℚ] A) (CommAlgCat.of ℝ ℝ))
      (CommHopfAlgCat.baseChange (K := ℝ) A ⟶ B) :=
  CommHopfAlgCat.instMulActionHom (H := CommHopfAlgCat.baseChange (K := ℝ) A) (L := B)

namespace PureDatum

variable (D : PureDatum)

/-- The rational points `G(ℚ)` of the group of a pure Shimura datum. -/
abbrev RatPoints : Type := WithConv (D.G.obj.obj →ₐ[ℚ] ℚ)

/-- The real points `G(ℝ)`, as the points of `G_ℝ` that act on the marked class. -/
abbrev RealPoints : Type :=
  HopfAlgebra.points (R := ℝ) (H := ℝ ⊗[ℚ] D.G.obj.obj) (CommAlgCat.of ℝ ℝ)

/-- The finite adelic points `G(𝔸_f)`. -/
abbrev FinAdelicPoints : Type := AdelicPoints.FiniteAdelicPoints (𝓞 ℚ) ℚ D.G.obj.obj

/-- The inclusion `G(ℚ) → G(ℝ)`: extend a rational point to `ℝ` and base change it to `G_ℝ`. -/
def ratToReal : D.RatPoints →* D.RealPoints :=
  (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (A := D.G.obj.obj) (R := ℝ)).toMonoidHom.comp
    (AlgHom.mapValue (Algebra.ofId ℚ ℝ))

/-- `G(ℚ)` acts on the marked class `X` through `G(ℚ) → G(ℝ)`. -/
instance : MulAction D.RatPoints D.Point := MulAction.compHom _ D.ratToReal

/-- `G(ℚ)` acts on `G(𝔸_f)/K` by left multiplication through the rational diagonal. -/
instance (K : Subgroup D.FinAdelicPoints) : MulAction D.RatPoints (D.FinAdelicPoints ⧸ K) :=
  MulAction.compHom _ (AdelicPoints.finiteDiagonal (𝓞 ℚ) ℚ D.G.obj.obj)

/-- **The complex points of the Shimura variety at level `K`**:
`Sh_K(G,X)(ℂ) = G(ℚ)\(X × G(𝔸_f)/K)`, the orbit set of `G(ℚ)` acting diagonally,
`q·(x, aK) = (qx, qaK)` (Milne, *Introduction to Shimura varieties*, §5, p. 57; Tau Ceti roadmap
ShimuraVarieties §1.1 `AnalyticPoints`, as a set). -/
abbrev ShPoints (K : Subgroup D.FinAdelicPoints) : Type :=
  MulAction.orbitRel.Quotient D.RatPoints (D.Point × (D.FinAdelicPoints ⧸ K))

/-- The class `[x, a]_K` of `(x, a) ∈ X × G(𝔸_f)`. -/
def ShPoints.mk {K : Subgroup D.FinAdelicPoints} (x : D.Point) (a : D.FinAdelicPoints) :
    D.ShPoints K :=
  Quotient.mk _ (x, (a : D.FinAdelicPoints ⧸ K))

/-- `[x, a]_K = [y, b]_K` iff `y = qx` and `bK = qaK` for some `q ∈ G(ℚ)`. -/
theorem ShPoints.mk_eq_mk_iff {K : Subgroup D.FinAdelicPoints} (x y : D.Point)
    (a b : D.FinAdelicPoints) :
    (ShPoints.mk D x a : D.ShPoints K) = ShPoints.mk D y b ↔
      ∃ q : D.RatPoints, q • x = y ∧ q • (a : D.FinAdelicPoints ⧸ K) = (b : _ ⧸ K) := by
  change (Quotient.mk (MulAction.orbitRel D.RatPoints (D.Point × (D.FinAdelicPoints ⧸ K))) _ =
    Quotient.mk _ _) ↔ _
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨q, hq⟩
    rw [Prod.smul_mk, Prod.mk.injEq] at hq
    exact ⟨q⁻¹, by rw [← hq.1, inv_smul_smul], by rw [← hq.2, inv_smul_smul]⟩
  · rintro ⟨q, hx, ha⟩
    exact ⟨q⁻¹, by rw [Prod.smul_mk, ← hx, ← ha, inv_smul_smul, inv_smul_smul]⟩

end PureDatum

/-! ### Special pairs: reflex field, model of the cocharacter, reflex norm -/

local notation "Lℂ" => _root_.CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)

/-- The coordinate Hopf algebra of a rational torus is cocommutative. -/
local instance (T : TorusCommHopfAlgCat ℚ) : Coalgebra.IsCocomm ℚ T.obj.obj :=
  torusCommHopfAlgProperty.isCocomm ℚ T.obj T.property

namespace PureDatum.SpecialPair

variable {D : PureDatum} (P : D.SpecialPair)

/-- The coordinate Hopf algebra of the torus of a special pair is cocommutative. -/
instance isCocomm_torus : Coalgebra.IsCocomm ℚ P.torus.obj.obj :=
  torusCommHopfAlgProperty.isCocomm ℚ P.torus.obj P.torus.property

/-- **The reflex field `E(T,h) ⊆ ℂ` of a special pair**: the reflex field of the torus datum
`(T, {h})`, i.e. the fixed field of the stabiliser in `Aut(ℂ/ℚ)` of the cocharacter `μ_h` of
`T_ℂ` (for a torus its conjugacy class is `{μ_h}`). This is Milne's `E(x)`, "the field of
definition of `μ_x`" (SVI §12, before (61)). -/
def reflexField : IntermediateField ℚ ℂ :=
  PureDatum.reflexField P.datum

/-- The Hodge cocharacter `μ_h : 𝔾_{m,ℂ} → T_ℂ` of a special pair. -/
def cocharacter : CommHopfAlgCat.baseChange (K := ℂ) P.torus.obj.obj ⟶ Lℂ :=
  hodgeCocharacter P.lift

/-- The coordinate `T ∈ ℂ[T^{±1}]` as a unit. -/
def laurentUnitT : (LaurentPolynomial ℂ)ˣ := (LaurentPolynomial.isUnit_T 1).unit

/-- `μ_E : O(T) → E[T^{±1}]` is **a model of `μ_h` over `E = E(T,h)`**: extending its
coefficients along `E ⊆ ℂ` gives `μ_h` on the rational coordinate functions. A model exists
(`isCocharacterModel_cocharacterModel`) and is unique (`IsCocharacterModel.eq_cocharacterModel`). -/
def IsCocharacterModel (μE : P.torus.obj.obj →ₐ[ℚ] LaurentPolynomial P.reflexField) : Prop :=
  ∀ f : P.torus.obj.obj, P.cocharacter.hom ((1 : ℂ) ⊗ₜ[ℚ] f) =
    laurentEval (R := P.reflexField) laurentUnitT (μE f)

/-! #### `μ_x` is defined over `E(x)`, and `E(x)` is a number field -/

/-- `μ_h` lies in the class `c(X)` of the torus datum, which is therefore `{μ_h}`. -/
theorem hodgeCocharacterClass_datum :
    hodgeCocharacterClass P.datum.X = CocharacterClass.ofHom P.cocharacter := by
  have hm : P.lift ∈ P.datum.X.orbit := by
    have := (PureDatum.ofTorus.point P.torus P.lift).property
    rwa [PureDatum.coe_point_ofTorus] at this
  exact hodgeCocharacterClass_eq_of_mem_orbit hm

/-- For a torus, `σ ∈ Aut(ℂ/ℚ)` fixes the class `c(X) = {μ_h}` iff it fixes `μ_h`. -/
theorem smul_hodgeCocharacterClass_eq_iff (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ • hodgeCocharacterClass P.datum.X = hodgeCocharacterClass P.datum.X ↔
      CocharacterClass.scalarConjCocharacter σ P.cocharacter = P.cocharacter := by
  rw [hodgeCocharacterClass_datum]
  exact ⟨fun h => CocharacterClass.ofHom_inj_of_isCocomm.mp
      ((CocharacterClass.smul_ofHom σ P.cocharacter).symm.trans h),
    fun h => (CocharacterClass.smul_ofHom σ P.cocharacter).trans
      (CocharacterClass.ofHom_inj_of_isCocomm.mpr h)⟩

/-- `σ μ_h = μ_h` as soon as `σ` fixes every coefficient of `μ_h` on rational functions. -/
theorem scalarConjCocharacter_eq_of_forall_coeff (σ : ℂ ≃ₐ[ℚ] ℂ)
    (h : ∀ (f : P.torus.obj.obj) (m : ℤ),
      σ ((P.cocharacter.hom ((1 : ℂ) ⊗ₜ[ℚ] f)).coeff m) =
        (P.cocharacter.hom ((1 : ℂ) ⊗ₜ[ℚ] f)).coeff m) :
    CocharacterClass.scalarConjCocharacter σ P.cocharacter = P.cocharacter := by
  refine cocharacter_ext fun f => ?_
  rw [CocharacterClass.scalarConjCocharacter_hom_one_tmul]
  ext m
  rw [AddMonoidAlgebra.coeff_mapRingEquiv]
  exact h f m

/-- **The coefficients of `μ_x` lie in `E(x)`.** An automorphism fixing the class fixes `μ_x`,
hence fixes each coefficient. -/
theorem cocharacter_coeff_mem_reflexField (f : P.torus.obj.obj) (m : ℤ) :
    (P.cocharacter.hom ((1 : ℂ) ⊗ₜ[ℚ] f)).coeff m ∈ P.reflexField := by
  rw [reflexField, PureDatum.reflexField, mem_reflexField_iff]
  intro σ hσ
  have h := congrArg (fun ν : CommHopfAlgCat.baseChange (K := ℂ) P.torus.obj.obj ⟶ Lℂ =>
    (ν.hom ((1 : ℂ) ⊗ₜ[ℚ] f)).coeff m) ((P.smul_hodgeCocharacterClass_eq_iff σ).1 hσ)
  simp only at h
  rw [CocharacterClass.scalarConjCocharacter_hom_one_tmul,
    AddMonoidAlgebra.coeff_mapRingEquiv] at h
  exact h

/-- If every coefficient of `μ_x` lies in a subfield `F ⊆ ℂ`, then `E(x) ⊆ F`: every
automorphism of `ℂ` over `F` fixes `μ_x`, and the fixed field of `Aut(ℂ/F)` is `F` (Tau Ceti
`IsAlgClosed.mem_range_algebraMap_iff_fixed`). -/
theorem reflexField_le_of_forall_coeff_mem (F : IntermediateField ℚ ℂ)
    (hF : ∀ (f : P.torus.obj.obj) (m : ℤ), (P.cocharacter.hom ((1 : ℂ) ⊗ₜ[ℚ] f)).coeff m ∈ F) :
    P.reflexField ≤ F := by
  intro z hz
  rw [reflexField, PureDatum.reflexField, mem_reflexField_iff] at hz
  obtain ⟨y, rfl⟩ := (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := F) z).2
    fun τ => hz (τ.restrictScalars ℚ) ((P.smul_hodgeCocharacterClass_eq_iff _).2
      (P.scalarConjCocharacter_eq_of_forall_coeff _ fun f m =>
        τ.commutes ⟨_, hF f m⟩))
  exact y.2

/-- **The coefficients of `μ_x` lie in a number field.** The torus `T` is split by a finite
extension `L ⊆ ℚ̄` (Tau Ceti `exists_finiteDimensional_groupLikeSpanned_baseChange`): `L ⊗ O(T)`
is spanned over `L` by group-like elements. Embed `L` in `ℂ` by `j`. The tower isomorphism
`ℂ ⊗_L (L ⊗_ℚ O(T)) ≅ ℂ ⊗_ℚ O(T)` carries `1 ⊗ g`, for `g` group-like, to a group-like element,
which the Hopf map `μ_x` sends to a group-like element `T^k` of `ℂ[T^{±1}]` (Mathlib
`isGroupLikeElem_iff_mem_range_single_one`). Writing `1 ⊗ f = Σ c_i g_i`, `c_i ∈ L`, gives
`μ_x(1 ⊗ f) = Σ j(c_i) T^{k_i}`, with coefficients in `j(L)`. -/
theorem exists_finiteDimensional_forall_coeff_mem :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧
      ∀ (f : P.torus.obj.obj) (m : ℤ), (P.cocharacter.hom ((1 : ℂ) ⊗ₜ[ℚ] f)).coeff m ∈ F := by
  have hmt := torusCommHopfAlgProperty.multiplicativeType ℚ P.torus.obj P.torus.property
  obtain ⟨L, hLfin, hspl⟩ := hmt.exists_finiteDimensional_groupLikeSpanned_baseChange
  have hspan := Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp hspl)
  let j : L →ₐ[ℚ] ℂ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).comp L.val
  let : Algebra L ℂ := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ L ℂ := IsScalarTower.of_algHom j
  let e := TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv ℚ L P.torus.obj.obj ℂ
  let μ := P.cocharacter.hom
  have key : ∀ y : L ⊗[ℚ] P.torus.obj.obj, ∀ m : ℤ,
      (μ (e ((1 : ℂ) ⊗ₜ[L] y))).coeff m ∈ j.fieldRange := by
    intro y
    have hy : y ∈ Submodule.span L (Set.range (GroupLike.val (R := L)
        (A := L ⊗[ℚ] P.torus.obj.obj))) := by
      rw [hspan]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      have h1 : IsGroupLikeElem ℂ ((1 : ℂ) ⊗ₜ[L] g.val) :=
        (TauCeti.isGroupLikeElem_one_tmul_iff _).mpr g.isGroupLikeElem_val
      obtain ⟨k, hk⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.mp
        ((h1.map e).map μ)
      intro m
      rw [← hk, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | zero => intro m; simp
    | add x y _ _ hx hy =>
      intro m
      rw [TensorProduct.tmul_add, map_add, map_add, AddMonoidAlgebra.coeff_add,
        FunLike.coe_add, Pi.add_apply]
      exact add_mem (hx m) (hy m)
    | smul c x _ hx =>
      intro m
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ c, map_smul, map_smul,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      exact mul_mem ⟨c, rfl⟩ (hx m)
  refine ⟨j.fieldRange, ?_, fun f m => ?_⟩
  · exact LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField j).toLinearEquiv
  · have := key ((1 : L) ⊗ₜ[ℚ] f) m
    rwa [TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul, one_smul] at this

/-- **`E(x)` is a finite extension of `ℚ`.** -/
instance finiteDimensional_reflexField : FiniteDimensional ℚ P.reflexField := by
  obtain ⟨F, hF, hcoeff⟩ := P.exists_finiteDimensional_forall_coeff_mem
  exact FiniteDimensional.of_injective
    (IntermediateField.inclusion (P.reflexField_le_of_forall_coeff_mem F hcoeff)).toLinearMap
    fun a b hab => by
      have := congrArg (fun z : F => (z : ℂ)) hab
      exact Subtype.ext this

/-- **`E(x)` is a number field.** -/
instance numberField_reflexField : NumberField P.reflexField where

/-- Extending coefficients along `E ⊆ ℂ`: evaluation at `T` is the coefficientwise inclusion. -/
theorem coeff_laurentEval_laurentUnitT (E : IntermediateField ℚ ℂ) (p : LaurentPolynomial E)
    (m : ℤ) : (laurentEval (R := E) laurentUnitT p).coeff m = (p.coeff m : ℂ) := by
  have h : laurentEval (R := E) laurentUnitT =
      AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId E ℂ) :=
    (laurentEval_unique _ _ (by rw [LaurentPolynomial.mapAlgHom_T]; rfl)).symm
  rw [h, AddMonoidAlgebra.coeff_mapAlgHom]
  rfl

theorem laurentEval_laurentUnitT_injective (E : IntermediateField ℚ ℂ) :
    Function.Injective ((laurentEval (R := E) laurentUnitT).restrictScalars ℚ) := by
  intro p q h
  ext m
  have := congrArg (fun r : LaurentPolynomial ℂ => r.coeff m) h
  simpa only [AlgHom.coe_restrictScalars', coeff_laurentEval_laurentUnitT] using this

/-- A Laurent polynomial over `ℂ` with coefficients in `E` comes from `E[T^{±1}]`. -/
theorem mem_range_laurentEval_laurentUnitT (E : IntermediateField ℚ ℂ) (p : LaurentPolynomial ℂ)
    (hp : ∀ m, p.coeff m ∈ E) :
    p ∈ ((laurentEval (R := E) laurentUnitT).restrictScalars ℚ).range := by
  refine ⟨AddMonoidAlgebra.ofCoeff
    (Finsupp.ofSupportFinite (fun m => (⟨p.coeff m, hp m⟩ : E)) ?_), ?_⟩
  · refine p.coeff.support.finite_toSet.subset fun m hm => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    exact hm (Subtype.ext h0)
  · ext m
    show (laurentEval (R := E) laurentUnitT _).coeff m = _
    rw [coeff_laurentEval_laurentUnitT]
    rfl

/-- `μ_x` on rational coordinate functions, `f ↦ μ_x(1 ⊗ f)`. -/
def cocharacterRat : P.torus.obj.obj →ₐ[ℚ] LaurentPolynomial ℂ :=
  (P.cocharacter.hom.toAlgHom.restrictScalars ℚ).comp
    (Algebra.TensorProduct.includeRight : P.torus.obj.obj →ₐ[ℚ] ℂ ⊗[ℚ] P.torus.obj.obj)

theorem cocharacterRat_apply (f : P.torus.obj.obj) :
    P.cocharacterRat f = P.cocharacter.hom ((1 : ℂ) ⊗ₜ[ℚ] f) := rfl

theorem cocharacterRat_mem_range (f : P.torus.obj.obj) :
    P.cocharacterRat f ∈
      ((laurentEval (R := P.reflexField) laurentUnitT).restrictScalars ℚ).range :=
  mem_range_laurentEval_laurentUnitT _ _ (P.cocharacter_coeff_mem_reflexField f)

/-- **The model `μ_E` of `μ_x` over `E(x)`**, constructed: `μ_x` with its coefficients, which lie in
`E(x)` (`cocharacter_coeff_mem_reflexField`), read in `E(x)`. -/
def cocharacterModel : P.torus.obj.obj →ₐ[ℚ] LaurentPolynomial P.reflexField :=
  (AlgEquiv.ofInjective _ (laurentEval_laurentUnitT_injective P.reflexField)).symm.toAlgHom.comp
    (P.cocharacterRat.codRestrict _ P.cocharacterRat_mem_range)

/-- **`μ_x` has a model over `E(x)`.** -/
theorem isCocharacterModel_cocharacterModel : P.IsCocharacterModel P.cocharacterModel := by
  intro f
  rw [← cocharacterRat_apply]
  exact (congrArg Subtype.val ((AlgEquiv.ofInjective _
    (laurentEval_laurentUnitT_injective P.reflexField)).apply_symm_apply
      ⟨_, P.cocharacterRat_mem_range f⟩)).symm

/-- **The model is unique.** -/
theorem IsCocharacterModel.eq_cocharacterModel
    {μE : P.torus.obj.obj →ₐ[ℚ] LaurentPolynomial P.reflexField} (h : P.IsCocharacterModel μE) :
    μE = P.cocharacterModel :=
  AlgHom.ext fun f => laurentEval_laurentUnitT_injective P.reflexField <| by
    simp only [AlgHom.coe_restrictScalars']
    rw [← h f, ← P.isCocharacterModel_cocharacterModel f]

/-- The point `μ_E(s) ∈ T(E ⊗ A)` for `s ∈ (E ⊗ A)ˣ = (Res_{E/ℚ} 𝔾ₘ)(A)`. -/
def cocharacterPoint (μE : P.torus.obj.obj →ₐ[ℚ] LaurentPolynomial P.reflexField)
    (A : Type) [CommRing A] [Algebra ℚ A] (s : (P.reflexField ⊗[ℚ] A)ˣ) :
    WithConv (P.torus.obj.obj →ₐ[ℚ] P.reflexField ⊗[ℚ] A) :=
  WithConv.toConv (((laurentEval (R := P.reflexField) s).restrictScalars ℚ).comp μE)

/-- **The reflex norm on `A`-points** `r(T,μ) : (E ⊗ A)ˣ → T(A)`,
`r(s) = N_{E/ℚ}(μ_E(s))`, i.e. `Nm_{E/ℚ} ∘ Res_{E/ℚ}(μ_E)` (Milne SVI (60), read
multiplicatively: `r(T,μ)(P) = ∏_{ρ : E → ℂ} ρ(μ(P))`; roadmap ShimuraVarieties §4.2). -/
def reflexNormPoints (μE : P.torus.obj.obj →ₐ[ℚ] LaurentPolynomial P.reflexField)
    (A : Type) [CommRing A] [Algebra ℚ A] (s : (P.reflexField ⊗[ℚ] A)ˣ) :
    WithConv (P.torus.obj.obj →ₐ[ℚ] A) :=
  normPoints P.reflexField A (P.cocharacterPoint μE A s)

/-- **The reflex norm on ideles** `r_x : 𝔸_E^× → T(𝔸) → T(𝔸_f)` (Milne SVI (61)): identify
`𝔸_E^× = (Res_{E/ℚ} 𝔾ₘ)(𝔸) = (E ⊗ 𝔸)ˣ` (Tau Ceti
`multiplicativeGroupAdelicPointsContinuousMulEquiv`), apply `reflexNormPoints` over `𝔸`, and take
the finite component. -/
def reflexNorm (μE : P.torus.obj.obj →ₐ[ℚ] LaurentPolynomial P.reflexField)
    (s : IdeleGroup (𝓞 P.reflexField) P.reflexField) :
    AdelicPoints.FiniteAdelicPoints (𝓞 ℚ) ℚ P.torus.obj.obj :=
  AdelicPoints.finiteProjection (𝓞 ℚ) ℚ P.torus.obj.obj
    (P.reflexNormPoints μE (AdeleRing (𝓞 ℚ) ℚ)
      (Algebra.WeilRestriction.multiplicativeGroupPoints ℚ P.reflexField (AdeleRing (𝓞 ℚ) ℚ)
        ((Algebra.WeilRestriction.multiplicativeGroupAdelicPointsContinuousMulEquiv ℚ
          P.reflexField).symm s)))

/-- The reflex norm followed by the inclusion `T(𝔸_f) → G(𝔸_f)` of the special torus. -/
def reflexNormG (μE : P.torus.obj.obj →ₐ[ℚ] LaurentPolynomial P.reflexField)
    (s : IdeleGroup (𝓞 P.reflexField) P.reflexField) : D.FinAdelicPoints :=
  BialgHom.mapDomain P.inclusion.comap.hom (P.reflexNorm μE s)

end PureDatum.SpecialPair

/-! ### `E(G,X) ⊆ E(T,h)` -/

section ReflexLE

/-- The tower comparison `ℂ ⊗ O(G) ≅ ℂ ⊗_ℝ (ℝ ⊗ O(G))` is natural in `G`. -/
theorem baseChangeTowerIso_inv_naturality {G H : _root_.CommHopfAlgCat.{0} ℚ} (c : G ⟶ H) :
    (CommHopfAlgCat.baseChangeTowerIso (E := ℝ) ℚ ℂ G).inv ≫
        CommHopfAlgCat.baseChangeMap (K := ℂ) (CommHopfAlgCat.baseChangeMap (K := ℝ) c) =
      CommHopfAlgCat.baseChangeMap (K := ℂ) c ≫
        (CommHopfAlgCat.baseChangeTowerIso (E := ℝ) ℚ ℂ H).inv := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply (AlgHom.liftEquiv ℚ ℂ G _).symm.injective
  refine AlgHom.ext fun f => ?_
  simp only [AlgHom.liftEquiv_symm_apply, BialgHom.coe_toAlgHom, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply]
  rw [CommHopfAlgCat.baseChangeTowerIso_inv_apply, CommHopfAlgCat.baseChangeMap_apply_tmul,
    CommHopfAlgCat.baseChangeMap_apply_tmul, CommHopfAlgCat.baseChangeMap_apply_tmul,
    CommHopfAlgCat.baseChangeTowerIso_inv_apply]

/-- The Hodge cocharacter class of the ambient datum is the image of that of a special pair. -/
theorem hodgeCocharacterClass_eq_map {D : PureDatum} (P : D.SpecialPair) :
    hodgeCocharacterClass D.X =
      CocharacterClass.map (CommHopfAlgCat.baseChangeMap (K := ℂ) P.inclusion.comap)
        (hodgeCocharacterClass P.datum.X) := by
  rw [hodgeCocharacterClass, hodgeCocharacterClass, ← CocharacterClass.map_comp,
    ← baseChangeTowerIso_inv_naturality, CocharacterClass.map_comp, ← P.inclusion.map_X,
    ShimuraData.ConjugacyClass.cocharacterClass_map]

/-- **`E(G,X) ⊆ E(T,h)`** for every special pair `(T,h)` of `(G,X)`: a morphism of data can only
shrink the field of definition of the cocharacter class. -/
theorem PureDatum.reflexField_le {D : PureDatum} (P : D.SpecialPair) :
    D.reflexField ≤ P.reflexField := by
  rw [PureDatum.reflexField, PureDatum.SpecialPair.reflexField, PureDatum.reflexField,
    Shimura.reflexField, Shimura.reflexField, hodgeCocharacterClass_eq_map P]
  exact CocharacterClass.fieldOfDefinition_map_baseChangeMap_le _ _

end ReflexLE

/-! ### Galois actions -/

/-- An automorphism of `ℂ` over `E` is an endomorphism over any subfield `F ≤ E`. -/
def algHomOfLE {E F : IntermediateField ℚ ℂ} (h : F ≤ E) (σ : ℂ ≃ₐ[E] ℂ) : ℂ →ₐ[F] ℂ :=
  { (σ : ℂ →+* ℂ) with commutes' := fun x => σ.commutes ⟨x, h x.2⟩ }

/-- **`art_E(s) = σ|_{E^ab}`** for an idele `s` of a number field `E ⊆ ℂ` and `σ ∈ Aut(ℂ/E)`:
for every finite abelian extension `L/E` inside `ℂ`, the Artin symbol of `s` in `Gal(L/E)` in
Milne's normalisation `art_E = rec_E⁻¹` (SVI (59); Tau Ceti's `ideleClassArtinMap` is the
arithmetic one, see `finiteIdeleArtinMap`) is the restriction of `σ`. Since `E^ab ⊆ ℂ` is the
union of these `L`, this says `art_E(s) = σ|_{E^ab}`. -/
def IsArtinLift (E : IntermediateField ℚ ℂ) [NumberField E] (s : IdeleGroup (𝓞 E) E)
    (σ : ℂ ≃ₐ[E] ℂ) : Prop :=
  ∀ (L : IntermediateField E ℂ) [NumberField L] [IsAbelianGalois E L],
    (ClassFieldTheory.ideleClassArtinMap E L (s : IdeleClassGroup (𝓞 E) E))⁻¹ =
      σ.restrictNormal L

/-- The action of `σ ∈ Aut(ℂ/k)` on the complex points `X(ℂ)` of a `k`-scheme `X`, `k ⊆ ℂ`:
`x ↦ x ∘ Spec σ`, i.e. `σ` applied to coordinates. -/
def galoisPoints {k : IntermediateField ℚ ℂ} {X : AlgebraicGeometry.Scheme.{0}}
    (f : X ⟶ AlgebraicGeometry.Spec (.of k)) (σ : ℂ →ₐ[k] ℂ) :
    SchemePointTopology.Points (R := ℂ) f → SchemePointTopology.Points (R := ℂ) f :=
  SchemePointTopology.mapAlgHom σ

/-! ### Canonical models -/

/-- **Canonical model at level `K`** (Deligne, *Variétés de Shimura*, 1979, 2.2.5; Milne,
*Introduction to Shimura varieties*, 2017, Definition 12.8, p. 114). Let `X` be a scheme over the
reflex field `E(G,X) ⊆ ℂ` with complex points identified with `Sh_K(G,X)(ℂ)` by `φ`. Then `(X, φ)`
satisfies the canonical-model condition if for every special pair `(T,x)` of `(G,X)`, every
`a ∈ G(𝔸_f)`, every `σ ∈ Aut(ℂ/E(x))` and every idele `s ∈ 𝔸_{E(x)}^×` with
`art_{E(x)}(s) = σ|_{E(x)^ab}`,
`σ · φ⁻¹[x, a]_K = φ⁻¹[x, r_x(s) a]_K` (Milne's (62)).

Taking `σ ∈ Aut(ℂ/E(x)^ab)` and `s = 1` shows that `φ⁻¹[x,a]_K` is fixed by `Aut(ℂ/E(x)^ab)`,
which is Milne's "has coordinates in `E(x)^ab`". Here `r_x(s)` is `reflexNormG` built from the
model `μ_E = cocharacterModel` of `μ_x` over `E(x)`. Both side conditions of Milne's definition
are proved, not assumed: `E(x)` is a number field (`numberField_reflexField`) and `μ_x` has a model
over `E(x)` (`isCocharacterModel_cocharacterModel`), which is unique
(`IsCocharacterModel.eq_cocharacterModel`). So the condition quantifies over all special pairs
unconditionally.

This is the condition for a single level `K` (Milne Def. 12.8). Milne Def. 12.10 (the tower)
asks it at every `K`, together with a right `G(𝔸_f)`-action on the inverse system.

Not encoded: that `φ` comes from an isomorphism of complex varieties `X_ℂ ≅ Sh_K(G,X)` (Milne's
"model"). The analytic or algebraic structure on `Sh_K(G,X)(ℂ)` (roadmap ShimuraVarieties §§1.2,
3.3) is not yet available for a general datum; the holomorphy predicate `IsAnalyticModel`
(`BlackBox/Defs/AnalyticModel.lean`) supplies it separately. -/
def IsCanonicalModel (D : PureDatum) (K : Subgroup D.FinAdelicPoints)
    {X : AlgebraicGeometry.Scheme.{0}} (f : X ⟶ AlgebraicGeometry.Spec (.of D.reflexField))
    (φ : SchemePointTopology.Points (R := ℂ) f ≃ D.ShPoints K) : Prop :=
  ∀ (P : D.SpecialPair) (σ : ℂ ≃ₐ[P.reflexField] ℂ)
    (s : IdeleGroup (𝓞 P.reflexField) P.reflexField),
      IsArtinLift P.reflexField s σ → ∀ a : D.FinAdelicPoints,
        galoisPoints f (algHomOfLE (PureDatum.reflexField_le P) σ)
            (φ.symm (PureDatum.ShPoints.mk D P.point a)) =
          φ.symm (PureDatum.ShPoints.mk D P.point (P.reflexNormG P.cocharacterModel s * a))

/-- The canonical-model condition does not depend on the choice of model of `μ_x`: stating it with
an arbitrary model `μ_E` of `μ_x` over `E(x)` gives the same condition, since the model is unique. -/
theorem isCanonicalModel_iff_forall_model (D : PureDatum) (K : Subgroup D.FinAdelicPoints)
    {X : AlgebraicGeometry.Scheme.{0}} (f : X ⟶ AlgebraicGeometry.Spec (.of D.reflexField))
    (φ : SchemePointTopology.Points (R := ℂ) f ≃ D.ShPoints K) :
    IsCanonicalModel D K f φ ↔
      ∀ (P : D.SpecialPair) (μE : P.torus.obj.obj →ₐ[ℚ] LaurentPolynomial P.reflexField),
        P.IsCocharacterModel μE → ∀ (σ : ℂ ≃ₐ[P.reflexField] ℂ)
        (s : IdeleGroup (𝓞 P.reflexField) P.reflexField),
          IsArtinLift P.reflexField s σ → ∀ a : D.FinAdelicPoints,
            galoisPoints f (algHomOfLE (PureDatum.reflexField_le P) σ)
                (φ.symm (PureDatum.ShPoints.mk D P.point a)) =
              φ.symm (PureDatum.ShPoints.mk D P.point (P.reflexNormG μE s * a)) := by
  constructor
  · intro h P μE hμ
    rw [hμ.eq_cocharacterModel]
    exact h P
  · intro h P
    exact h P _ P.isCocharacterModel_cocharacterModel

/-! ### Complex conjugation `h ↦ h ∘ c` on `X` and on `Sh_K(G,X)(ℂ)` -/

section Conj

/-- Complex conjugation on the first factor of `ℂ ⊗_ℝ A`. -/
def conjTensor (A : Type) [CommRing A] [Algebra ℝ A] : ℂ ⊗[ℝ] A →ₐ[ℝ] ℂ ⊗[ℝ] A :=
  Algebra.TensorProduct.map (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) (AlgHom.id ℝ A)

@[simp]
theorem conjTensor_tmul {A : Type} [CommRing A] [Algebra ℝ A] (z : ℂ) (r : A) :
    conjTensor A (z ⊗ₜ r) = (starRingEnd ℂ z) ⊗ₜ r := by
  simp [conjTensor]

theorem conjTensor_conjTensor {A : Type} [CommRing A] [Algebra ℝ A] (x : ℂ ⊗[ℝ] A) :
    conjTensor A (conjTensor A x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z r => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem lTensor_conjTensor {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (h : A →ₐ[ℝ] B) (x : ℂ ⊗[ℝ] A) :
    Algebra.TensorProduct.lTensor (S := ℂ) ℂ h (conjTensor A x) =
      conjTensor B (Algebra.TensorProduct.lTensor (S := ℂ) ℂ h x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z r => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Complex conjugation `z ↦ z̄` on the points `𝕊(A) = (ℂ ⊗_ℝ A)ˣ` of the Deligne torus. -/
def deligneConjComp (A : CommAlgCat.{0} ℝ) :
    WithConv (DeligneTorus.S →ₐ[ℝ] A) →* WithConv (DeligneTorus.S →ₐ[ℝ] A) :=
  (DeligneTorus.pointsMulEquiv A).symm.toMonoidHom.comp
    ((Units.map (conjTensor A : ℂ ⊗[ℝ] A →* ℂ ⊗[ℝ] A)).comp
      (DeligneTorus.pointsMulEquiv A).toMonoidHom)

theorem pointsMulEquiv_deligneConjComp (A : CommAlgCat.{0} ℝ)
    (p : WithConv (DeligneTorus.S →ₐ[ℝ] A)) :
    DeligneTorus.pointsMulEquiv A (deligneConjComp A p) =
      Units.map (conjTensor A : ℂ ⊗[ℝ] A →* ℂ ⊗[ℝ] A) (DeligneTorus.pointsMulEquiv A p) := by
  simp [deligneConjComp]

theorem deligneConjComp_natural {A B : CommAlgCat.{0} ℝ} (φ : A ⟶ B)
    (p : WithConv (DeligneTorus.S →ₐ[ℝ] A)) :
    deligneConjComp B (AlgHom.mapValue φ.hom p) = AlgHom.mapValue φ.hom (deligneConjComp A p) := by
  apply (DeligneTorus.pointsMulEquiv B).injective
  rw [pointsMulEquiv_deligneConjComp, DeligneTorus.pointsMulEquiv_mapValue,
    DeligneTorus.pointsMulEquiv_mapValue, pointsMulEquiv_deligneConjComp]
  ext1
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  exact (lTensor_conjTensor φ.hom _).symm

theorem deligneConjComp_deligneConjComp (A : CommAlgCat.{0} ℝ)
    (p : WithConv (DeligneTorus.S →ₐ[ℝ] A)) : deligneConjComp A (deligneConjComp A p) = p := by
  apply (DeligneTorus.pointsMulEquiv A).injective
  rw [pointsMulEquiv_deligneConjComp, pointsMulEquiv_deligneConjComp]
  ext1
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  exact conjTensor_conjTensor _

/-- Complex conjugation as a natural transformation of the functor of points of `𝕊`. -/
def deligneConjNat :
    HopfAlgebra.pointsFunctor (R := ℝ) (H := S₀) ⟶ HopfAlgebra.pointsFunctor (R := ℝ) (H := S₀) where
  app A := GrpCat.ofHom (deligneConjComp A)
  naturality A B φ := by
    ext p
    exact deligneConjComp_natural φ p

/-- **Complex conjugation `c : 𝕊 → 𝕊`**, as a morphism of commutative Hopf `ℝ`-algebras: on
`A`-points `(ℂ ⊗_ℝ A)ˣ` it is `c ⊗ id` (so `z ↦ z̄` on `ℂ ⊗_ℝ ℝ = ℂ`). -/
def deligneConj : S₀ ⟶ S₀ :=
  CommHopfAlgCat.homOfPointsMap deligneConjNat

/-- On `A`-points, `c` is `deligneConjComp`. -/
theorem deligneConj_points (A : CommAlgCat.{0} ℝ) (p : WithConv (DeligneTorus.S →ₐ[ℝ] A)) :
    (CommHopfAlgCat.Hom.mapPointsFunctor deligneConj).app A p = deligneConjComp A p := by
  rw [deligneConj, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap]
  rfl

theorem deligneConjNat_comp_self : deligneConjNat ≫ deligneConjNat = 𝟙 _ := by
  ext A p
  exact deligneConjComp_deligneConjComp A p

/-- `c ∘ c = id`. -/
@[simp]
theorem deligneConj_comp_self : deligneConj ≫ deligneConj = 𝟙 S₀ := by
  rw [deligneConj, ← CommHopfAlgCat.homOfPointsMap_comp, deligneConjNat_comp_self,
    CommHopfAlgCat.homOfPointsMap_id]

variable {H : _root_.CommHopfAlgCat.{0} ℝ}

/-- **`h ↦ h ∘ c`**: precompose `h : 𝕊 → G_ℝ` with complex conjugation of `𝕊`. In Hopf coordinates
(`h : 𝒪(G_ℝ) → 𝒪(𝕊)`) this is `h ≫ c`. -/
def conjHom (h : H ⟶ S₀) : H ⟶ S₀ := h ≫ deligneConj

@[simp]
theorem conjHom_conjHom (h : H ⟶ S₀) : conjHom (conjHom h) = h := by
  rw [conjHom, conjHom, Category.assoc, deligneConj_comp_self, Category.comp_id]

/-- `h ↦ h ∘ c` commutes with conjugation by `G(ℝ)`: `(g h g⁻¹) ∘ c = g (h ∘ c) g⁻¹`. -/
theorem smul_conjHom (g : HopfAlgebra.points (R := ℝ) (H := H) (CommAlgCat.of ℝ ℝ))
    (h : H ⟶ S₀) : g • conjHom h = conjHom (g • h) := by
  change (H.innerConjugationIso g).hom ≫ (h ≫ deligneConj) =
    ((H.innerConjugationIso g).hom ≫ h) ≫ deligneConj
  rw [Category.assoc]

/-- `h ↦ h ∘ c` on conjugacy classes. -/
def conjClass (X : ShimuraData.ConjugacyClass H) : ShimuraData.ConjugacyClass H :=
  Quotient.map conjHom (by
    intro h h' hh'
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hh'
    exact MulAction.orbitRel_apply.mpr ⟨g, by
      change g • conjHom h' = conjHom h
      rw [smul_conjHom]
      exact congrArg conjHom hg⟩) X

@[simp]
theorem conjClass_ofHom (h : H ⟶ S₀) :
    conjClass (ShimuraData.ConjugacyClass.ofHom h) = ShimuraData.ConjugacyClass.ofHom (conjHom h) :=
  rfl

theorem conjClass_conjClass (X : ShimuraData.ConjugacyClass H) : conjClass (conjClass X) = X := by
  induction X using Quotient.inductionOn with
  | h h => exact congrArg ShimuraData.ConjugacyClass.ofHom (conjHom_conjHom h)

theorem conjHom_mem_orbit_conjClass {X : ShimuraData.ConjugacyClass H} {h : H ⟶ S₀}
    (hh : h ∈ X.orbit) : conjHom h ∈ (conjClass X).orbit := by
  rw [ShimuraData.ConjugacyClass.mem_orbit_iff, ← ShimuraData.ConjugacyClass.mem_orbit_iff.mp hh]
  rfl

end Conj

namespace PureDatum

variable (D : PureDatum)

/-- **`X` is stable under `h ↦ h ∘ c`.** This holds for every Shimura datum (Milne–Shih 1981,
Remark 3.3(a); Milne 1990, II.7.1), but is not proved here in general. -/
def IsConjStable : Prop := conjClass D.X = D.X

variable {D}

/-- `h ↦ h ∘ c` on `X`, for `X` stable under it. -/
def pointConj (hD : D.IsConjStable) (x : D.Point) : D.Point :=
  ⟨conjHom x.val, by
    have h := conjHom_mem_orbit_conjClass x.property
    rwa [hD] at h⟩

@[simp]
theorem coe_pointConj (hD : D.IsConjStable) (x : D.Point) :
    (pointConj hD x).val = conjHom x.val := rfl

@[simp]
theorem pointConj_pointConj (hD : D.IsConjStable) (x : D.Point) :
    pointConj hD (pointConj hD x) = x :=
  Subtype.ext (conjHom_conjHom _)

theorem pointConj_smul (hD : D.IsConjStable) (g : D.RealPoints) (x : D.Point) :
    pointConj hD (g • x) = g • pointConj hD x := by
  apply Subtype.ext
  exact (smul_conjHom (H := CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj) g x.val).symm

theorem pointConj_ratSmul (hD : D.IsConjStable) (q : D.RatPoints) (x : D.Point) :
    pointConj hD (q • x) = q • pointConj hD x :=
  pointConj_smul hD (D.ratToReal q) x

/-- **Complex conjugation on `Sh_K(G,X)(ℂ)`**: `[h, a]_K ↦ [h ∘ c, a]_K`, for `X` stable under
`h ↦ h ∘ c`. It is well defined because `h ↦ h ∘ c` commutes with `G(ℚ)` (`pointConj_ratSmul`). -/
def ShPoints.conj (hD : D.IsConjStable) (K : Subgroup D.FinAdelicPoints) :
    D.ShPoints K → D.ShPoints K :=
  Quotient.map (fun p => (pointConj hD p.1, p.2)) (by
    intro p p' hp
    obtain ⟨q, hq⟩ := MulAction.orbitRel_apply.mp hp
    refine MulAction.orbitRel_apply.mpr ⟨q, ?_⟩
    rw [← hq]
    exact Prod.ext (pointConj_ratSmul hD q p'.1).symm rfl)

@[simp]
theorem ShPoints.conj_mk (hD : D.IsConjStable) {K : Subgroup D.FinAdelicPoints} (x : D.Point)
    (a : D.FinAdelicPoints) :
    ShPoints.conj hD K (ShPoints.mk D x a) = ShPoints.mk D (pointConj hD x) a :=
  rfl

/-- Complex conjugation on `Sh_K(G,X)(ℂ)` is an involution. -/
@[simp]
theorem ShPoints.conj_conj (hD : D.IsConjStable) {K : Subgroup D.FinAdelicPoints}
    (z : D.ShPoints K) : ShPoints.conj hD K (ShPoints.conj hD K z) = z := by
  induction z using Quotient.inductionOn with
  | h p => exact congrArg (Quotient.mk _) (Prod.ext (pointConj_pointConj hD p.1) rfl)

theorem ShPoints.conj_involutive (hD : D.IsConjStable) (K : Subgroup D.FinAdelicPoints) :
    Function.Involutive (ShPoints.conj hD K) :=
  ShPoints.conj_conj hD

end PureDatum

/-- Complex conjugation as an automorphism of `ℂ` over a subfield `E ⊆ ℝ`. -/
def conjAlgHomOfReal (E : IntermediateField ℚ ℂ) (hE : ∀ z ∈ E, starRingEnd ℂ z = z) :
    ℂ →ₐ[E] ℂ :=
  { (starRingEnd ℂ : ℂ →+* ℂ) with commutes' := fun e => hE e e.2 }

/-- **Statement form of Milne 1990, Ch. II, Thm 7.2 (p. 343) / Milne–Shih 1981, Thm 7.2
(p. 595)**, the complex conjugation formula, at one level `K`: if the reflex field `E(G,X)` is real
and `X` is stable under `h ↦ h ∘ c`, then on a canonical model `(X, φ)` complex conjugation of
`X(ℂ)` is `[h, a]_K ↦ [h ∘ c, a]_K`.

The parameter `IsModel D K f φ` must say that `φ` comes from an isomorphism of complex varieties
`X_ℂ ≅ Sh_K(G,X)`; `IsCanonicalModel` only constrains `φ` as a bijection, and the formula is false
for an arbitrary bijection. Tau Ceti has no analytic structure on `Sh_K(G,X)(ℂ)` for a general
datum, so it is a parameter here; the intended instance is `IsAnalyticModel` together with neat
`K` and a smooth quasi-projective `X` (`BlackBox/Defs/AnalyticModel.lean`, box B4′).

Divergences from the sources, recorded for vetting: (1) Milne states the theorem for the inverse
system `(M_K)_K` (Milne–Shih for `Sh(G,X)/Z(ℚ)⁻`), here it is one compact open `K`; (2) Milne's
`η` is the unique `G(ℝ)`-equivariant antiholomorphic map with `η(x) = x̄` at a special point,
here `η(h) = h ∘ c`, which is the same map when `X` is stable under `h ↦ h ∘ c` (Milne–Shih
Remark 3.3(a), p. 581); `IsConjStable` is assumed rather than proved. Not a black box: a `Prop`
only, nothing assumes it. -/
def ComplexConjugationFormula
    (IsModel : ∀ (D : PureDatum) (K : Subgroup D.FinAdelicPoints)
      {X : AlgebraicGeometry.Scheme.{0}} (f : X ⟶ AlgebraicGeometry.Spec (.of D.reflexField)),
      (SchemePointTopology.Points (R := ℂ) f ≃ D.ShPoints K) → Prop) : Prop :=
  ∀ (D : PureDatum) (hD : D.IsConjStable) (hE : ∀ z ∈ D.reflexField, starRingEnd ℂ z = z)
    (K : Subgroup D.FinAdelicPoints), IsOpen (K : Set D.FinAdelicPoints) →
      IsCompact (K : Set D.FinAdelicPoints) →
    ∀ {X : AlgebraicGeometry.Scheme.{0}} (f : X ⟶ AlgebraicGeometry.Spec (.of D.reflexField))
      (φ : SchemePointTopology.Points (R := ℂ) f ≃ D.ShPoints K),
      IsModel D K f φ → IsCanonicalModel D K f φ →
        ∀ z, φ (galoisPoints f (conjAlgHomOfReal D.reflexField hE) z) =
          PureDatum.ShPoints.conj hD K (φ z)

end

end TauCeti.Shimura
