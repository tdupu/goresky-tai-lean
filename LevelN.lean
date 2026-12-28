import ShimuraComplex
import GSpinIntegral
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NeatLevel
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Neat
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.Topology.Algebra.PointTopology.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Adjoin
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The levels `K_{𝒪'}(N)` and Proposition 1.2

`latex/real-locus/gt-short.tex`, §1.1 ("Levels"), Proposition 1.2 (`prop:KN-neat`) with its proof,
and the congruence step of the proof of Theorem 1.1(4).

`G = GSpin(M̃_a)` is the group scheme `RealLocus.Concrete.gspinHopf D a` over `ℚ`, and
`G(𝔸_f) = FiniteAdelicPoints R ℚ (gspinHopf D a)` (`GAf D a R`) for a Dedekind domain `R` with
fraction field `ℚ`; a point `g` is read as a unit of `𝔸_f ⊗ C(M̃)` through
`GSpinScheme.pointsMulEquiv` (`toUnits`).

## Definitions

* `congrUnits S N ≤ Bˣ`: `{g : g, g⁻¹ ∈ S, g - 1 ∈ N S}` for a subring `S` of a ring `B`.
* `hatO D a R O`: for a subring `𝒪' = O` of `C(M̃)`, `𝒪̂' = Ẑ ⊗ 𝒪'`, the image of
  `Ẑ ⊗_ℤ 𝒪' → 𝔸_f ⊗_ℚ C(M̃)` (`Ẑ` = Tau Ceti `integralAdeles`).
* `KN D a R O N`: **`K_{𝒪'}(N) = {g ∈ G(𝔸_f) : g, g⁻¹ ∈ 𝒪̂', g - 1 ∈ N 𝒪̂'}`**, exactly the
  manuscript's definition, for any subring `𝒪'`.
* `OrderBasis D a O ι`: a `ℚ`-basis of `C(M̃)` that is a `ℤ`-basis of `𝒪'` (a full order).
* `cliffLat D c hc a' a ha'`: the order `C(L)` of the coordinate lattice
  `L = ℤ² ⊕ ℤ ⊕ ℤⁿ ⊕ ℤe` (integer `dᵢ = cᵢ`, `a = a'`), with its monomial basis
  (`cliffLatOrderBasis`); it is `e`-stable (`adEC_mem_cliffLat`).
* `leftComodule Q`: left multiplication of `GSpin(Q)` on `C(Q)` as a finite-dimensional comodule
  (built as a Tau Ceti `PointRepresentation`, `leftRep`).

## Results

| gt-short | Lean |
|---|---|
| `K(N)` is a group | `KN` is a `Subgroup` (`congrUnits`) |
| `e K(N) e⁻¹ = K(N)` for `e`-stable `𝒪'` | `adEAdelic_mem_KN`, `map_adEAdelic_KN` |
| `K(N)` open, compact | `isOpen_KN`, `isCompact_KN` (given an `OrderBasis`), `isClosed_KN` |
| `ρ` = left multiplication is faithful | `isFaithful_leftComodule` |
| eigenvalues of `ρ(x_p)` lie in `1 + p^v 𝒪_E`, torsion free | `eigen_mem_congrOne`, `eq_one_of_mem_congrOne_of_isOfFinOrder`, `isNeat_local` |
| choice of `p ∣ N`, `(p, v_p N) ≠ (2, 1)` | `exists_good_prime`, `local_hyps` |
| `K(N)` neat, `N ≥ 3` | `isNeatLevel_KN` (over algebraic `L`), `isNeatLevel_KN_complex` (over `ℂ`) |
| Prop. 1.2 for `𝒪' = C(L)` | `prop_KN_neat` (open, compact, `e`-stable, `IsNeatLevel ℂ`) |
| `𝒪' = C(L) ∩ C⁺(M̃)` is an `e`-stable order of `C⁺(M̃)` | `cliffLatEven`, `mem_even_of_mem_cliffLatEven`, `adEC_mem_cliffLatEven` |
| `K_{C(L) ∩ C⁺}(N) = K_{C(L)}(N)` | `KN_cliffLatEven` |
| Pink neatness (§0.6), Prop. 1.2 in Pink's sense | `LevelNPink.lean`: `IsPinkNeat`, `isPinkNeat_KN`, `prop_KN_neat_pink` |
| Thm 1.1(4): `Ad(k) v - v ∈ N L'` | `adK_mem_and_sub_mem` (adelic, `L̂' = 𝒪̂' ∩ (𝔸_f ⊗ M̃)`) |

The neatness argument is the manuscript's, at the place `v` over a prime `p ∣ N` with
`p² ∣ N^{p-1}`: for `k ∈ K(N)`, `k_v = 1 + N y` with `y ∈ 𝒪_v ⊗ 𝒪'`, so every eigenvalue of
`ρ(k_v)` on `Ω_v ⊗ C(M̃)` (`Ω_v` an algebraic closure of `K_v = ℚ_p`) is `1 + N μ` with `μ` a root
of the characteristic polynomial of a matrix over `𝒪_v`, hence integral over `𝒪_v`. Such an
element of finite order is `1`: for a prime order `q ≠ p`, `q` is a unit of `𝒪_v` and the
binomial expansion makes `1/N` integral; for `q = p` it makes `1/r` or `1/N` integral, where
`N^{p-1} = p r`, `p ∣ r`. This is the valuation estimate `v_p(ζ - 1) = 1/φ(p^k)` of the
manuscript, written with integrality over the valuation ring `𝒪_v`. Neatness at one place gives
adelic neatness (Tau Ceti `IsAdelicallyNeat.of_isNeat`), hence neatness of every rational point
of `G(ℚ) ∩ x K(N) x⁻¹` on the faithful representation and so on every representation
(`IsAdelicallyNeat.isNeatPoint_of_finiteDiagonal`).

## Remaining gaps

* The manuscript's `𝒪'` is an `e`-stable order in `C⁺(M̃)`. Openness, compactness and neatness
  here need a full order of `C(M̃)` (`OrderBasis`). For the order `𝒪' = C(L) ∩ C⁺(M̃)` this is
  bridged by `KN_cliffLatEven`: `K_{𝒪'}(N) = K_{C(L)}(N)` (points of `G` are even). CLOSED
  (divergence D3) for an arbitrary `e`-stable order `𝒪' ⊆ C⁺`: `LevelOrder.lean` passes to
  `𝒪' + 𝒪'ε` (`orderE`, `KN_orderE`, `prop_KN_neat_evenOrder`), and `OrderBasisExists.lean`
  derives the `ℤ`-basis from the definition of an order (`IsOrder`, `exists_evenOrderBasis`,
  `exists_orderBasis`, `prop_KN_neat_isOrder`). The `e`-stability and group statements hold for
  every subring `𝒪'`.
* The congruence step is stated adelically; the per-prime form `(Ad(k_p) - 1)(L'_p) ⊆ N L'_p` is
  its image at `v` and is not stated separately. `L'` is `𝒪̂' ∩ (𝔸_f ⊗ M̃)`; for `𝒪' = C(L)`,
  `e ∈ 𝒪'`, so `𝒪' + 𝒪'e = 𝒪'`.
* Neatness here is Pink's adelic neatness (`IsPinkNeat`, divergence D2), as in gt-short.
* Neatness needs `R` to be the integral closure of `ℤ` in `ℚ` (`R = ℤ` or `𝓞 ℚ`), so that every
  prime has a place.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory TensorProduct CliffordAlgebra IsDedekindDomain

noncomputable section

namespace RealLocus.LevelN

/-! ### Units congruent to `1` modulo `N` -/

section Ring

variable {B : Type*} [Ring B] (S : Subring B) (N : ℕ)

/-- **Units congruent to `1` modulo `N S`**: `{g ∈ Bˣ : g, g⁻¹ ∈ S, g - 1 ∈ N S}`. -/
def congrUnits : Subgroup Bˣ where
  carrier := {g | (g : B) ∈ S ∧ ((g⁻¹ : Bˣ) : B) ∈ S ∧ ∃ y ∈ S, (g : B) - 1 = N * y}
  one_mem' := ⟨S.one_mem, by simp [S.one_mem], 0, S.zero_mem, by simp⟩
  mul_mem' := by
    rintro g h ⟨hg, hg', y, hy, hgy⟩ ⟨hh, hh', z, hz, hhz⟩
    refine ⟨by simpa using S.mul_mem hg hh, by simpa [mul_inv_rev] using S.mul_mem hh' hg',
      y + z + y * (N * z),
      S.add_mem (S.add_mem hy hz) (S.mul_mem hy (S.mul_mem (natCast_mem S N) hz)), ?_⟩
    have hg1 : (g : B) = 1 + N * y := by rw [← hgy]; abel
    have hh1 : (h : B) = 1 + N * z := by rw [← hhz]; abel
    rw [Units.val_mul, hg1, hh1]
    simp only [mul_add, add_mul, one_mul, mul_one, mul_assoc]
    abel
  inv_mem' := by
    rintro g ⟨hg, hg', y, hy, hgy⟩
    refine ⟨hg', by simpa using hg, -(((g⁻¹ : Bˣ) : B) * y), S.neg_mem (S.mul_mem hg' hy), ?_⟩
    have h1 : ((g⁻¹ : Bˣ) : B) - 1 = ((g⁻¹ : Bˣ) : B) * (1 - g) := by
      rw [mul_sub, mul_one, Units.inv_mul]
    have h2 : (1 : B) - g = -(N * y) := by rw [← hgy]; abel
    rw [h1, h2, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
      (Nat.cast_commute N ((g⁻¹ : Bˣ) : B)).eq]

variable {S N}

theorem mem_congrUnits_iff {g : Bˣ} :
    g ∈ congrUnits S N ↔
      (g : B) ∈ S ∧ ((g⁻¹ : Bˣ) : B) ∈ S ∧ ∃ y ∈ S, (g : B) - 1 = N * y :=
  Iff.rfl

/-- A ring endomorphism preserving `S` preserves the congruence units. -/
theorem map_mem_congrUnits (σ : B →+* B) (hσ : ∀ x ∈ S, σ x ∈ S) {g : Bˣ}
    (hg : g ∈ congrUnits S N) : Units.map σ.toMonoidHom g ∈ congrUnits S N := by
  obtain ⟨hg, hg', y, hy, hgy⟩ := hg
  refine ⟨hσ _ hg, ?_, σ y, hσ y hy, ?_⟩
  · simpa using hσ _ hg'
  · simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [← map_one σ, ← map_sub, hgy, map_mul, map_natCast]

/-- Over a `ℚ`-algebra, `w ∈ N S` iff `N⁻¹ w ∈ S`. -/
theorem exists_mem_eq_natCast_mul_iff [Algebra ℚ B] (hN : N ≠ 0) (w : B) :
    (∃ y ∈ S, w = N * y) ↔ algebraMap ℚ B (N : ℚ)⁻¹ * w ∈ S := by
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hc : algebraMap ℚ B (N : ℚ)⁻¹ * (N : B) = 1 := by
    rw [← map_natCast (algebraMap ℚ B), ← map_mul, inv_mul_cancel₀ hN', map_one]
  have hc' : (N : B) * algebraMap ℚ B (N : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ B), ← map_mul, mul_inv_cancel₀ hN', map_one]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [← mul_assoc, hc, one_mul]
  · intro h
    exact ⟨_, h, by rw [← mul_assoc, hc', one_mul]⟩

end Ring

/-! ### Coordinates in two bases -/

section Coords

variable {K : Type*} [Field K] {C : Type*} [Ring C] [Algebra K C] {A : Type*} [CommRing A]
  [Algebra K A] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Change of basis for base-changed coordinates. -/
theorem repr_baseChange_eq_sum (b : Module.Basis ι K C) (b' : Module.Basis κ K C)
    (z : A ⊗[K] C) (i : κ) :
    (b'.baseChange A).repr z i =
      ∑ j, (b.baseChange A).repr z j * algebraMap K A (b'.repr (b j) i) := by
  rw [← (b'.baseChange A).coord_apply]
  conv_lhs => rw [← (b.baseChange A).sum_repr z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Module.Basis.coord_apply, Module.Basis.baseChange_apply,
    Module.Basis.baseChange_repr_tmul, smul_eq_mul, Algebra.smul_def, mul_one]

end Coords

/-! ### Coordinates of points of `GSpin` -/

section PointCoords

open RealLocus.GSpinScheme

universe u

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M]
  {Q : QuadraticForm K M} [FiniteDimensional K M]

variable (Q) in
/-- The coordinate functions of `GSpin(Q)`: `(false, j)` is the `j`-th coordinate of `g`,
`(true, j)` that of `g⁻¹`, in `GSpinScheme.basis`. -/
def gen (v : Var Q) : hopf Q :=
  (hopfAlgEquiv Q).symm (Ideal.Quotient.mk (ideal Q) (MvPolynomial.X v))

theorem coe_pointsMulEquiv (A : CommAlgCat.{u} K) (x : WithConv (hopf Q →ₐ[K] A)) :
    (((pointsMulEquiv Q A x : pointsGroup Q A) : (A ⊗[K] CliffordAlgebra Q)ˣ) :
        A ⊗[K] CliffordAlgebra Q) = eltOf Q (fun v => x.ofConv (gen Q v)) false := by
  have h := (pointsFunctor Q).commHopfAlgCatOfCorepresentableByPointsMulEquiv_apply
    (corepresentableBy Q) A x
  simp only [pointsMulEquiv]
  erw [h]
  rfl

theorem coe_pointsMulEquiv_inv (A : CommAlgCat.{u} K) (x : WithConv (hopf Q →ₐ[K] A)) :
    ((((pointsMulEquiv Q A x : pointsGroup Q A) : (A ⊗[K] CliffordAlgebra Q)ˣ)⁻¹ :
        (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) =
      eltOf Q (fun v => x.ofConv (gen Q v)) true := by
  have h := (pointsFunctor Q).commHopfAlgCatOfCorepresentableByPointsMulEquiv_apply
    (corepresentableBy Q) A x
  simp only [pointsMulEquiv]
  erw [h]
  rfl

theorem coords_pointsMulEquiv (A : CommAlgCat.{u} K) (x : WithConv (hopf Q →ₐ[K] A))
    (j : Idx Q) :
    coords Q A (((pointsMulEquiv Q A x : pointsGroup Q A) : (A ⊗[K] CliffordAlgebra Q)ˣ) :
        A ⊗[K] CliffordAlgebra Q) j = x.ofConv (gen Q (false, j)) := by
  rw [coe_pointsMulEquiv, eltOf, LinearEquiv.apply_symm_apply]

theorem coords_pointsMulEquiv_inv (A : CommAlgCat.{u} K) (x : WithConv (hopf Q →ₐ[K] A))
    (j : Idx Q) :
    coords Q A ((((pointsMulEquiv Q A x : pointsGroup Q A) : (A ⊗[K] CliffordAlgebra Q)ˣ)⁻¹ :
        (A ⊗[K] CliffordAlgebra Q)ˣ) : A ⊗[K] CliffordAlgebra Q) j =
      x.ofConv (gen Q (true, j)) := by
  rw [coe_pointsMulEquiv_inv, eltOf, LinearEquiv.apply_symm_apply]

variable (Q) in
/-- The coordinate functions generate the Hopf algebra. -/
theorem adjoin_range_gen : Algebra.adjoin K (Set.range (gen Q)) = ⊤ := by
  have hrange : Set.range (gen Q) =
      ((hopfAlgEquiv Q).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K (ideal Q))) ''
        Set.range MvPolynomial.X := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, Algebra.adjoin_image, MvPolynomial.adjoin_range_X, Algebra.map_top,
    AlgHom.range_eq_top]
  exact (hopfAlgEquiv Q).symm.surjective.comp (Ideal.Quotient.mkₐ_surjective K _)

end PointCoords

/-! ### The level `K_{𝒪'}(N)` in `G(𝔸_f)` -/

section Adelic

open RealLocus.GSpinScheme RealLocus.ShimuraComplex RealLocus.Concrete FiniteAdeleRing

variable (D : Datum) (a : ℚ) (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ]
  [IsFractionRing R ℚ]

/-- `𝔸_f ⊗ C(M̃)`, where `G(𝔸_f)` lives. -/
abbrev AfC : Type := FiniteAdeleRing R ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a)

/-- `G(𝔸_f) → (𝔸_f ⊗ C(M̃))ˣ`, the points of the group scheme as units of `𝔸_f ⊗ C(M̃)`. -/
def toUnits : GAf D a R →* (AfC D a R)ˣ :=
  (pointsGroup (formMtilde D a) (FiniteAdeleRing R ℚ)).subtype.comp
    (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ))).toMonoidHom

theorem toUnits_injective : Function.Injective (toUnits D a R) := by
  intro g h hgh
  exact (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ))).injective
    (Subtype.ext hgh)

variable (O : Subring (CliffordAlgebra (formMtilde D a)))

/-- The map `Ẑ ⊗_ℤ 𝒪' → 𝔸_f ⊗_ℚ C(M̃)`, `x ⊗ o ↦ x ⊗ o`. -/
def hatOMap : integralAdeles R ℚ ⊗[ℤ] O →ₐ[ℤ] AfC D a R :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeftRingHom.comp
      (integralAdeles R ℚ).val.toRingHom).toIntAlgHom)
    (((Algebra.TensorProduct.includeRight : CliffordAlgebra (formMtilde D a) →ₐ[ℚ] AfC D a R
      ).toRingHom.comp O.subtype).toIntAlgHom)
    (fun x y => by
      change Commute (((x : FiniteAdeleRing R ℚ)) ⊗ₜ[ℚ] (1 : CliffordAlgebra (formMtilde D a)))
        ((1 : FiniteAdeleRing R ℚ) ⊗ₜ[ℚ] (y : CliffordAlgebra (formMtilde D a)))
      simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul])

theorem hatOMap_tmul (x : integralAdeles R ℚ) (o : O) :
    hatOMap D a R O (x ⊗ₜ o) =
      (x : FiniteAdeleRing R ℚ) ⊗ₜ[ℚ] (o : CliffordAlgebra (formMtilde D a)) := by
  change ((x : FiniteAdeleRing R ℚ) ⊗ₜ[ℚ] (1 : CliffordAlgebra (formMtilde D a))) *
    ((1 : FiniteAdeleRing R ℚ) ⊗ₜ[ℚ] (o : CliffordAlgebra (formMtilde D a))) = _
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- **`𝒪̂' = Ẑ ⊗ 𝒪'`** inside `𝔸_f ⊗ C(M̃)`: the image of `Ẑ ⊗_ℤ 𝒪'`, a subring. -/
def hatO : Subring (AfC D a R) := (hatOMap D a R O).toRingHom.range

variable {D a R O}

theorem tmul_mem_hatO {x : FiniteAdeleRing R ℚ} (hx : x ∈ integralAdeles R ℚ)
    {o : CliffordAlgebra (formMtilde D a)} (ho : o ∈ O) : x ⊗ₜ[ℚ] o ∈ hatO D a R O :=
  ⟨⟨x, hx⟩ ⊗ₜ ⟨o, ho⟩, hatOMap_tmul D a R O _ _⟩

theorem hatO_induction {P : AfC D a R → Prop} (h0 : P 0)
    (htmul : ∀ x ∈ integralAdeles R ℚ, ∀ o ∈ O, P (x ⊗ₜ[ℚ] o))
    (hadd : ∀ z w, P z → P w → P (z + w)) {z : AfC D a R} (hz : z ∈ hatO D a R O) : P z := by
  obtain ⟨t, rfl⟩ := hz
  induction t using TensorProduct.induction_on with
  | zero => simpa using h0
  | tmul x o =>
    change P (hatOMap D a R O (x ⊗ₜ o))
    rw [hatOMap_tmul]
    exact htmul _ x.2 _ o.2
  | add t u ht hu =>
    change P (hatOMap D a R O (t + u))
    rw [map_add]
    exact hadd _ _ ht hu

variable (D a R O) in
/-- **The level `K_{𝒪'}(N) = {g ∈ G(𝔸_f) : g, g⁻¹ ∈ 𝒪̂', g - 1 ∈ N 𝒪̂'}`** (gt-short.tex §1.1). -/
def KN (N : ℕ) : Subgroup (GAf D a R) :=
  (congrUnits (hatO D a R O) N).comap (toUnits D a R)

theorem mem_KN_iff {N : ℕ} {g : GAf D a R} :
    g ∈ KN D a R O N ↔
      ((toUnits D a R g : (AfC D a R)ˣ) : AfC D a R) ∈ hatO D a R O ∧
      (((toUnits D a R g)⁻¹ : (AfC D a R)ˣ) : AfC D a R) ∈ hatO D a R O ∧
      ∃ y ∈ hatO D a R O, ((toUnits D a R g : (AfC D a R)ˣ) : AfC D a R) - 1 = N * y :=
  Iff.rfl

/-- `K(N)` decreases with divisibility of `N`: `K(N M) ≤ K(N)`. -/
theorem KN_mul_le (N M : ℕ) : KN D a R O (N * M) ≤ KN D a R O N := by
  rintro g ⟨h1, h2, y, hy, hgy⟩
  refine ⟨h1, h2, M * y, (hatO D a R O).mul_mem (natCast_mem _ M) hy, ?_⟩
  rw [hgy, Nat.cast_mul, mul_assoc]

/-! #### `e`-stability -/

variable (ha : a ≠ 0)

variable (D) in
/-- `Ad(e)` on `C(M̃)`, stated with the type `formMtilde D a`. -/
def adEC : CliffordAlgebra (formMtilde D a) →ₐ[ℚ] CliffordAlgebra (formMtilde D a) :=
  adEAlgHom (formM D) ha

theorem adEC_apply (o : CliffordAlgebra (formMtilde D a)) :
    adEC D ha o = Grading.adE (formM D) ha o := rfl

variable (D R) in
/-- `Ad(e) = id ⊗ Ad(e)` on `𝔸_f ⊗ C(M̃)`. -/
def adEAf : AfC D a R →ₐ[ℚ] AfC D a R :=
  Algebra.TensorProduct.map (AlgHom.id ℚ (FiniteAdeleRing R ℚ)) (adEC D ha)

theorem adEAf_tmul (x : FiniteAdeleRing R ℚ) (o : CliffordAlgebra (formMtilde D a)) :
    adEAf D R ha (x ⊗ₜ[ℚ] o) = x ⊗ₜ[ℚ] adEC D ha o := rfl

/-- If `𝒪'` is `e`-stable then so is `𝒪̂'`. -/
theorem adEAf_mem_hatO (hO : ∀ o ∈ O, adEC D ha o ∈ O) {z : AfC D a R}
    (hz : z ∈ hatO D a R O) : adEAf D R ha z ∈ hatO D a R O := by
  refine hatO_induction (P := fun z => adEAf D R ha z ∈ hatO D a R O) ?_ ?_ ?_ hz
  · rw [map_zero]; exact (hatO D a R O).zero_mem
  · intro x hx o ho
    rw [adEAf_tmul]
    exact tmul_mem_hatO hx (hO o ho)
  · intro z w hz hw
    rw [map_add]
    exact (hatO D a R O).add_mem hz hw

theorem toUnits_adEAdelic (g : GAf D a R) :
    toUnits D a R (adEAdelic D a R ha g) =
      Units.map (adEAf D R ha).toRingHom.toMonoidHom (toUnits D a R g) := by
  apply Units.ext
  change ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ))
    (adEAdelic D a R ha g) : (AfC D a R)ˣ) : AfC D a R) = _
  rw [pointsMulEquiv_adEAdelic]
  rfl

/-- **`e`-stability of `K_{𝒪'}(N)`** (Prop. 1.2, second claim): for an `e`-stable `𝒪'`,
`Ad(e)` maps `K(N)` into itself. -/
theorem adEAdelic_mem_KN (hO : ∀ o ∈ O, adEC D ha o ∈ O) {N : ℕ}
    {g : GAf D a R} (hg : g ∈ KN D a R O N) : adEAdelic D a R ha g ∈ KN D a R O N := by
  change toUnits D a R (adEAdelic D a R ha g) ∈ congrUnits (hatO D a R O) N
  rw [toUnits_adEAdelic]
  exact map_mem_congrUnits _ (fun z hz => adEAf_mem_hatO ha hO hz) hg

theorem adEAdelic_mem_KN_iff (hO : ∀ o ∈ O, adEC D ha o ∈ O) {N : ℕ}
    {g : GAf D a R} : adEAdelic D a R ha g ∈ KN D a R O N ↔ g ∈ KN D a R O N :=
  ⟨fun h => by simpa only [adEAdelic_adEAdelic] using adEAdelic_mem_KN ha hO h,
    adEAdelic_mem_KN ha hO⟩

/-- `e K(N) e⁻¹ = K(N)`. -/
theorem map_adEAdelic_KN (hO : ∀ o ∈ O, adEC D ha o ∈ O) (N : ℕ) :
    (KN D a R O N).map (adEAdelic D a R ha) = KN D a R O N := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact adEAdelic_mem_KN ha hO hh
  · intro hg
    exact ⟨adEAdelic D a R ha g, adEAdelic_mem_KN ha hO hg, adEAdelic_adEAdelic D a R ha g⟩

/-! #### Coordinates, openness and compactness -/

variable (D a O) in
/-- An **order with a `ℤ`-basis**: a `ℚ`-basis `b` of `C(M̃)` contained in `𝒪'` whose `ℤ`-span
contains `𝒪'` (so `𝒪' = ⊕ ℤ bᵢ` is a lattice of full rank). -/
structure OrderBasis (ι : Type) [Fintype ι] where
  /-- The basis. -/
  basis : Module.Basis ι ℚ (CliffordAlgebra (formMtilde D a))
  basis_mem : ∀ i, basis i ∈ O
  repr_int : ∀ o ∈ O, ∀ i, ∃ n : ℤ, basis.repr o i = n

variable {ι : Type} [Fintype ι]

variable (R) in
/-- Coordinates of `z ∈ 𝔸_f ⊗ C(M̃)` in a base-changed `ℚ`-basis of `C(M̃)`. -/
def coordB (b : Module.Basis ι ℚ (CliffordAlgebra (formMtilde D a))) (z : AfC D a R) (i : ι) :
    FiniteAdeleRing R ℚ :=
  (b.baseChange (FiniteAdeleRing R ℚ)).repr z i

/-- `𝒪̂'` is the set of elements with integral coordinates in a `ℤ`-basis of `𝒪'`. -/
theorem mem_hatO_iff (hb : OrderBasis D a O ι) {z : AfC D a R} :
    z ∈ hatO D a R O ↔ ∀ i, coordB R hb.basis z i ∈ integralAdeles R ℚ := by
  constructor
  · intro hz
    refine hatO_induction (P := fun z => ∀ i, coordB R hb.basis z i ∈ integralAdeles R ℚ)
      ?_ ?_ ?_ hz
    · intro i
      rw [coordB, map_zero, Finsupp.zero_apply]
      exact zero_mem _
    · intro x hx o ho i
      obtain ⟨n, hn⟩ := hb.repr_int o ho i
      rw [coordB, Module.Basis.baseChange_repr_tmul, hn, Algebra.smul_def, map_intCast]
      exact mul_mem (intCast_mem _ n) hx
    · intro z w hz hw i
      rw [coordB, map_add, Finsupp.add_apply]
      exact add_mem (hz i) (hw i)
  · intro h
    rw [← (hb.basis.baseChange (FiniteAdeleRing R ℚ)).sum_repr z]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact tmul_mem_hatO (h i) (hb.basis_mem i)

theorem coordB_algebraMap_mul (b : Module.Basis ι ℚ (CliffordAlgebra (formMtilde D a))) (q : ℚ)
    (w : AfC D a R) (i : ι) :
    coordB R b (algebraMap ℚ (AfC D a R) q * w) i =
      algebraMap ℚ (FiniteAdeleRing R ℚ) q * coordB R b w i := by
  rw [IsScalarTower.algebraMap_apply ℚ (FiniteAdeleRing R ℚ) (AfC D a R), ← Algebra.smul_def,
    coordB, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

theorem coordB_sub (b : Module.Basis ι ℚ (CliffordAlgebra (formMtilde D a))) (z w : AfC D a R)
    (i : ι) : coordB R b (z - w) i = coordB R b z i - coordB R b w i := by
  rw [coordB, map_sub, Finsupp.sub_apply]
  rfl

/-- **`K(N)` in coordinates.** -/
theorem mem_KN_iff_coordB (hb : OrderBasis D a O ι) {N : ℕ} (hN : N ≠ 0) {g : GAf D a R} :
    g ∈ KN D a R O N ↔ ∀ i,
      (coordB R hb.basis ((toUnits D a R g : (AfC D a R)ˣ) : AfC D a R) i ∈
          integralAdeles R ℚ ∧
        coordB R hb.basis (((toUnits D a R g)⁻¹ : (AfC D a R)ˣ) : AfC D a R) i ∈
          integralAdeles R ℚ) ∧
      algebraMap ℚ (FiniteAdeleRing R ℚ) (N : ℚ)⁻¹ *
          (coordB R hb.basis ((toUnits D a R g : (AfC D a R)ˣ) : AfC D a R) i -
            coordB R hb.basis 1 i) ∈ integralAdeles R ℚ := by
  rw [mem_KN_iff, exists_mem_eq_natCast_mul_iff hN, mem_hatO_iff hb, mem_hatO_iff hb,
    mem_hatO_iff hb]
  simp only [coordB_algebraMap_mul, coordB_sub, ← forall_and, and_assoc]

theorem coordB_toUnits (b : Module.Basis ι ℚ (CliffordAlgebra (formMtilde D a)))
    (g : GAf D a R) (i : ι) :
    coordB R b ((toUnits D a R g : (AfC D a R)ˣ) : AfC D a R) i =
      ∑ j, g.ofConv (gen (formMtilde D a) (false, j)) *
        algebraMap ℚ (FiniteAdeleRing R ℚ) (b.repr (GSpinScheme.basis (formMtilde D a) j) i) := by
  rw [coordB, repr_baseChange_eq_sum (GSpinScheme.basis (formMtilde D a)) b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coords_pointsMulEquiv (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ)) g j]
  rfl

theorem coordB_toUnits_inv (b : Module.Basis ι ℚ (CliffordAlgebra (formMtilde D a)))
    (g : GAf D a R) (i : ι) :
    coordB R b (((toUnits D a R g)⁻¹ : (AfC D a R)ˣ) : AfC D a R) i =
      ∑ j, g.ofConv (gen (formMtilde D a) (true, j)) *
        algebraMap ℚ (FiniteAdeleRing R ℚ) (b.repr (GSpinScheme.basis (formMtilde D a) j) i) := by
  rw [coordB, repr_baseChange_eq_sum (GSpinScheme.basis (formMtilde D a)) b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coords_pointsMulEquiv_inv (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ)) g j]
  rfl

theorem continuous_coordB_toUnits (b : Module.Basis ι ℚ (CliffordAlgebra (formMtilde D a)))
    (i : ι) :
    Continuous fun g : GAf D a R =>
      coordB R b ((toUnits D a R g : (AfC D a R)ˣ) : AfC D a R) i := by
  simp only [coordB_toUnits]
  exact continuous_finsetSum _ fun j _ =>
    (TauCeti.PointTopology.continuous_eval_ofConv _).mul continuous_const

theorem continuous_coordB_toUnits_inv (b : Module.Basis ι ℚ (CliffordAlgebra (formMtilde D a)))
    (i : ι) :
    Continuous fun g : GAf D a R =>
      coordB R b (((toUnits D a R g)⁻¹ : (AfC D a R)ˣ) : AfC D a R) i := by
  simp only [coordB_toUnits_inv]
  exact continuous_finsetSum _ fun j _ =>
    (TauCeti.PointTopology.continuous_eval_ofConv _).mul continuous_const

theorem KN_eq_iInter (hb : OrderBasis D a O ι) {N : ℕ} (hN : N ≠ 0) :
    (KN D a R O N : Set (GAf D a R)) = ⋂ i,
      ((fun g : GAf D a R => coordB R hb.basis ((toUnits D a R g : (AfC D a R)ˣ) : AfC D a R) i)
          ⁻¹' (integralAdeles R ℚ : Set (FiniteAdeleRing R ℚ)) ∩
        (fun g : GAf D a R =>
          coordB R hb.basis (((toUnits D a R g)⁻¹ : (AfC D a R)ˣ) : AfC D a R) i)
          ⁻¹' (integralAdeles R ℚ : Set (FiniteAdeleRing R ℚ))) ∩
      (fun g : GAf D a R => algebraMap ℚ (FiniteAdeleRing R ℚ) (N : ℚ)⁻¹ *
          (coordB R hb.basis ((toUnits D a R g : (AfC D a R)ˣ) : AfC D a R) i -
            coordB R hb.basis 1 i)) ⁻¹' (integralAdeles R ℚ : Set (FiniteAdeleRing R ℚ)) := by
  ext g
  simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
  exact mem_KN_iff_coordB hb hN

/-- **`K(N)` is open** in `G(𝔸_f)`. -/
theorem isOpen_KN (hb : OrderBasis D a O ι) {N : ℕ} (hN : N ≠ 0) :
    IsOpen (KN D a R O N : Set (GAf D a R)) := by
  rw [KN_eq_iInter hb hN]
  have hZ := isOpen_integralAdeles R ℚ
  exact isOpen_iInter_of_finite fun i =>
    ((hZ.preimage (continuous_coordB_toUnits _ i)).inter
      (hZ.preimage (continuous_coordB_toUnits_inv _ i))).inter
      (hZ.preimage (continuous_const.mul
        ((continuous_coordB_toUnits _ i).sub continuous_const)))

/-- **`K(N)` is closed** in `G(𝔸_f)`. -/
theorem isClosed_KN (hb : OrderBasis D a O ι) {N : ℕ} (hN : N ≠ 0) :
    IsClosed (KN D a R O N : Set (GAf D a R)) := by
  rw [KN_eq_iInter hb hN]
  have hZ := isClosed_integralAdeles R ℚ
  exact isClosed_iInter fun i =>
    ((hZ.preimage (continuous_coordB_toUnits _ i)).inter
      (hZ.preimage (continuous_coordB_toUnits_inv _ i))).inter
      (hZ.preimage (continuous_const.mul
        ((continuous_coordB_toUnits _ i).sub continuous_const)))

open scoped TauCeti.PointTopology in
variable (D a R) in
/-- Evaluation at the coordinate functions, `G(𝔸_f) → 𝔸_f^{Var}`. -/
def evalGen (g : GAf D a R) (v : Var (formMtilde D a)) : FiniteAdeleRing R ℚ :=
  g.ofConv (gen (formMtilde D a) v)

open scoped TauCeti.PointTopology in
theorem isClosedEmbedding_evalGen : Topology.IsClosedEmbedding (evalGen D a R) :=
  (TauCeti.PointTopology.isClosedEmbedding_eval_generators
    (adjoin_range_gen (formMtilde D a))).comp
    TauCeti.PointTopology.isHomeomorph_ofConv.isClosedEmbedding

/-- **`K(N)` is compact.** -/
theorem isCompact_KN [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers ℚ)]
    (hb : OrderBasis D a O ι) {N : ℕ} (hN : N ≠ 0) :
    IsCompact (KN D a R O N : Set (GAf D a R)) := by
  classical
  -- the image of the integral coordinates under the change of basis
  let F : Idx (formMtilde D a) → (ι → integralAdeles R ℚ) → FiniteAdeleRing R ℚ := fun j c =>
    ∑ i, (c i : FiniteAdeleRing R ℚ) * algebraMap ℚ (FiniteAdeleRing R ℚ)
      ((GSpinScheme.basis (formMtilde D a)).repr (hb.basis i) j)
  have hF : ∀ j, Continuous (F j) := fun j => continuous_finsetSum _ fun i _ =>
    (continuous_subtype_val.comp (continuous_apply i)).mul continuous_const
  let C : Var (formMtilde D a) → Set (FiniteAdeleRing R ℚ) := fun v => Set.range (F v.2)
  have hC : ∀ v, IsCompact (C v) := fun v => isCompact_range (hF v.2)
  have hsub : (KN D a R O N : Set (GAf D a R)) ⊆ evalGen D a R ⁻¹' Set.univ.pi C := by
    intro g hg v _
    have hg' := (mem_KN_iff_coordB hb hN).mp hg
    obtain ⟨s, j⟩ := v
    cases s
    · refine ⟨fun i => ⟨_, (hg' i).1.1⟩, ?_⟩
      change ∑ i, (hb.basis.baseChange (FiniteAdeleRing R ℚ)).repr
        ((toUnits D a R g : (AfC D a R)ˣ) : AfC D a R) i * algebraMap ℚ (FiniteAdeleRing R ℚ)
          ((GSpinScheme.basis (formMtilde D a)).repr (hb.basis i) j) = evalGen D a R g (false, j)
      rw [← repr_baseChange_eq_sum hb.basis (GSpinScheme.basis (formMtilde D a)), evalGen,
        ← coords_pointsMulEquiv (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ)) g j]
      rfl
    · refine ⟨fun i => ⟨_, (hg' i).1.2⟩, ?_⟩
      change ∑ i, (hb.basis.baseChange (FiniteAdeleRing R ℚ)).repr
        (((toUnits D a R g)⁻¹ : (AfC D a R)ˣ) : AfC D a R) i * algebraMap ℚ (FiniteAdeleRing R ℚ)
          ((GSpinScheme.basis (formMtilde D a)).repr (hb.basis i) j) = evalGen D a R g (true, j)
      rw [← repr_baseChange_eq_sum hb.basis (GSpinScheme.basis (formMtilde D a)), evalGen,
        ← coords_pointsMulEquiv_inv (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ)) g j]
      rfl
  exact ((isClosedEmbedding_evalGen.isCompact_preimage (isCompact_univ_pi hC)).of_isClosed_subset
    (isClosed_KN hb hN) hsub)

/-! #### The congruence property of Theorem 1.1(4) -/

/-- **Congruence on the lattice `L̂' = 𝒪̂' ∩ (𝔸_f ⊗ M̃)`** (proof of Theorem 1.1(4)): for
`k ∈ K(N)` and `w ∈ L̂'`, `Ad(k) w = k w k⁻¹ ∈ L̂'` and `Ad(k) w - w ∈ N L̂'`. Writing
`k = 1 + N y`, `Ad(k) w - w = N (y w - w y) k⁻¹`. -/
theorem adK_mem_and_sub_mem {N : ℕ} (hN : N ≠ 0) {k : GAf D a R} (hk : k ∈ KN D a R O N)
    {w : AfC D a R} (hw : w ∈ hatO D a R O)
    (hwv : w ∈ tensorVectors (formMtilde D a) (FiniteAdeleRing R ℚ)) :
    (((toUnits D a R k : (AfC D a R)ˣ) : AfC D a R) * w *
        (((toUnits D a R k)⁻¹ : (AfC D a R)ˣ) : AfC D a R) ∈ hatO D a R O ∧
      ((toUnits D a R k : (AfC D a R)ˣ) : AfC D a R) * w *
        (((toUnits D a R k)⁻¹ : (AfC D a R)ˣ) : AfC D a R) ∈
          tensorVectors (formMtilde D a) (FiniteAdeleRing R ℚ)) ∧
    ∃ y ∈ hatO D a R O, y ∈ tensorVectors (formMtilde D a) (FiniteAdeleRing R ℚ) ∧
      ((toUnits D a R k : (AfC D a R)ˣ) : AfC D a R) * w *
        (((toUnits D a R k)⁻¹ : (AfC D a R)ˣ) : AfC D a R) - w = N * y := by
  obtain ⟨hk1, hk2, y, hy, hky⟩ := hk
  set K := ((toUnits D a R k : (AfC D a R)ˣ) : AfC D a R)
  set Ki := (((toUnits D a R k)⁻¹ : (AfC D a R)ˣ) : AfC D a R)
  have hpts := (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ)) k).2
  have hconj : K * w * Ki ∈ tensorVectors (formMtilde D a) (FiniteAdeleRing R ℚ) :=
    hpts.2.2.1 w hwv
  have hK : K = 1 + N * y := by rw [← hky]; abel
  have hwy : w * ((N : AfC D a R) * y) = (N : AfC D a R) * (w * y) := by
    rw [← mul_assoc, ← (Nat.cast_commute N w).eq, mul_assoc]
  have hKKi : K * Ki = 1 := Units.mul_inv _
  have key : K * w * Ki - w = N * ((y * w - w * y) * Ki) := by
    have h1 : K * w * Ki - w = (K * w - w * K) * Ki := by
      rw [sub_mul, mul_assoc w K Ki, hKKi, mul_one]
    rw [h1, hK, mul_add, add_mul, hwy]
    simp only [add_mul, one_mul, mul_one, mul_sub, sub_mul, mul_assoc]
    abel
  refine ⟨⟨(hatO D a R O).mul_mem ((hatO D a R O).mul_mem hk1 hw) hk2, hconj⟩,
    (y * w - w * y) * Ki,
    (hatO D a R O).mul_mem ((hatO D a R O).sub_mem ((hatO D a R O).mul_mem hy hw)
      ((hatO D a R O).mul_mem hw hy)) hk2, ?_, key⟩
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hmem : (N : AfC D a R) * ((y * w - w * y) * Ki) ∈
      tensorVectors (formMtilde D a) (FiniteAdeleRing R ℚ) := by
    rw [← key]
    exact Submodule.sub_mem _ hconj hwv
  have heq : ((y * w - w * y) * Ki) =
      ((N : ℚ)⁻¹ : ℚ) • ((N : AfC D a R) * ((y * w - w * y) * Ki)) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ (AfC D a R)), ← map_mul,
      inv_mul_cancel₀ hN', map_one, one_mul]
  rw [heq]
  exact Submodule.smul_mem _ _ hmem

end Adelic

/-! ### The order `C(L)` of the coordinate lattice -/

section Lattice

open RealLocus.GSpinIntegral RealLocus.Concrete RealLocus.ShimuraComplex

variable (D : Datum) (c : Fin D.rank → ℤ) (hc : ∀ i, (c i : ℚ) = D.coefficient i) (a' : ℤ)
  (a : ℚ) (ha' : (a' : ℚ) = a)

/-- The `ℤ`-algebra map `C(L) → C(M̃)` for the coordinate lattice
`L = ℤ² ⊕ ℤ ⊕ ℤⁿ ⊕ ℤ e`. -/
def cliffLatMap : CliffordAlgebra (formLat ℤ D.rank c a') →ₐ[ℤ]
    CliffordAlgebra (formMtilde D a) :=
  ((Algebra.TensorProduct.lid ℚ (CliffordAlgebra (formMtilde D a))).toAlgHom.restrictScalars
    ℤ).comp (liftL (latticeData (S := ℤ) D c hc a' a ha') ℚ)

theorem cliffLatMap_ι (l : Lat ℤ D.rank) :
    cliffLatMap D c hc a' a ha' (ι _ l) = ι (formMtilde D a) (latMap D.rank l) := by
  simp [cliffLatMap, liftL_ι, latticeData]

theorem cliffLatMap_monomial (s : Finset (Fin (Fintype.card (LatIdx D.rank)))) :
    cliffLatMap D c hc a' a ha' (monomial _ (latBasisFin ℤ D.rank) s) =
      monomial (formMtilde D a) (latBasisFin ℚ D.rank) s := by
  simp [cliffLatMap, liftL_monomial]

/-- **The order `𝒪' = C(L)`** of the coordinate lattice, inside `C(M̃)`. -/
def cliffLat : Subring (CliffordAlgebra (formMtilde D a)) :=
  (cliffLatMap D c hc a' a ha').range.toSubring

/-- `C(L)` has the `ℤ`-basis of ordered monomials in the coordinate basis, which is a `ℚ`-basis
of `C(M̃)`. -/
def cliffLatOrderBasis :
    OrderBasis D a (cliffLat D c hc a' a ha') (Finset (Fin (Fintype.card (LatIdx D.rank)))) where
  basis := monomialBasis (formMtilde D a) (latBasisFin ℚ D.rank)
  basis_mem s := by
    rw [monomialBasis_apply, ← cliffLatMap_monomial D c hc a' a ha']
    exact ⟨_, rfl⟩
  repr_int o ho s := by
    obtain ⟨x, rfl⟩ := ho
    let bZ := monomialBasis (formLat ℤ D.rank c a') (latBasisFin ℤ D.rank)
    let bQ := monomialBasis (formMtilde D a) (latBasisFin ℚ D.rank)
    have hx : cliffLatMap D c hc a' a ha' x = bQ.equivFun.symm (fun t => (bZ.repr x t : ℚ)) := by
      conv_lhs => rw [← bZ.sum_repr x]
      rw [map_sum, Module.Basis.equivFun_symm_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_zsmul, monomialBasis_apply, cliffLatMap_monomial, ← Int.cast_smul_eq_zsmul ℚ,
        monomialBasis_apply]
    refine ⟨bZ.repr x s, ?_⟩
    change bQ.repr (cliffLatMap D c hc a' a ha' x) s = _
    rw [hx, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem cliffLat_eq_adjoin :
    ((cliffLatMap D c hc a' a ha').range : Set (CliffordAlgebra (formMtilde D a))) =
      Algebra.adjoin ℤ (Set.range fun l : Lat ℤ D.rank => ι (formMtilde D a) (latMap D.rank l)) := by
  rw [← Algebra.map_top, ← CliffordAlgebra.adjoin_range_ι, ← Algebra.adjoin_image,
    ← Set.range_comp]
  congr 3
  funext l
  exact cliffLatMap_ι D c hc a' a ha' l

/-- **`C(L)` is `e`-stable**: `Ad(e)(m, t) = (-m, t)` preserves the coordinate lattice. -/
theorem adEC_mem_cliffLat (ha : a ≠ 0) {o : CliffordAlgebra (formMtilde D a)}
    (ho : o ∈ cliffLat D c hc a' a ha') : adEC D ha o ∈ cliffLat D c hc a' a ha' := by
  change o ∈ ((cliffLatMap D c hc a' a ha').range : Set _) at ho
  change adEC D ha o ∈ ((cliffLatMap D c hc a' a ha').range : Set _)
  rw [cliffLat_eq_adjoin] at ho ⊢
  have hle : (Algebra.adjoin ℤ (Set.range fun l : Lat ℤ D.rank =>
      ι (formMtilde D a) (latMap D.rank l))).map ((adEC D ha).restrictScalars ℤ) ≤
      Algebra.adjoin ℤ (Set.range fun l : Lat ℤ D.rank => ι (formMtilde D a) (latMap D.rank l)) := by
    rw [← Algebra.adjoin_image]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    refine ⟨(-l.1, l.2), ?_⟩
    change ι (formMtilde D a) (latMap D.rank (-l.1, l.2)) =
      Grading.adE (formM D) ha (ι (Grading.Qt (formM D) a) ((latMap D.rank l).1,
        (latMap D.rank l).2))
    rw [Grading.adE_ι]
    show ι (formMtilde D a) _ = ι (formMtilde D a) (-((latMap D.rank) l).1, ((latMap D.rank) l).2)
    congr 1
  exact hle ⟨o, ho, rfl⟩

end Lattice

/-! ### The even order `𝒪' = C(L) ∩ C⁺(M̃)`: the manuscript's level -/

section EvenOrder

open RealLocus.GSpinIntegral RealLocus.Concrete RealLocus.ShimuraComplex

section Monotone

variable {D : Datum} {a : ℚ} {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ]
  [IsFractionRing R ℚ]

/-- `𝒪₁ ⊆ 𝒪₂` gives `𝒪̂₁ ⊆ 𝒪̂₂`. -/
theorem hatO_mono {O₁ O₂ : Subring (CliffordAlgebra (formMtilde D a))} (h : O₁ ≤ O₂) :
    hatO D a R O₁ ≤ hatO D a R O₂ := fun _ hz =>
  hatO_induction (P := (· ∈ hatO D a R O₂)) (zero_mem _)
    (fun _ hx _ ho => tmul_mem_hatO hx (h ho)) (fun _ _ => add_mem) hz

/-- `𝒪₁ ⊆ 𝒪₂` gives `K_{𝒪₁}(N) ⊆ K_{𝒪₂}(N)`. -/
theorem KN_mono {O₁ O₂ : Subring (CliffordAlgebra (formMtilde D a))} (h : O₁ ≤ O₂) (N : ℕ) :
    KN D a R O₁ N ≤ KN D a R O₂ N := by
  rintro g ⟨h1, h2, y, hy, hgy⟩
  exact ⟨hatO_mono h h1, hatO_mono h h2, y, hatO_mono h hy, hgy⟩

end Monotone

variable (D : Datum) (c : Fin D.rank → ℤ) (hc : ∀ i, (c i : ℚ) = D.coefficient i) (a' : ℤ)
  (a : ℚ) (ha' : (a' : ℚ) = a)

/-- **The order `𝒪' = C(L) ∩ C⁺(M̃)`** of the even Clifford algebra, `L` the coordinate lattice.
This is an `e`-stable order of `C⁺(M̃)` in the sense of gt-short.tex §1.1. -/
def cliffLatEven : Subring (CliffordAlgebra (formMtilde D a)) :=
  cliffLat D c hc a' a ha' ⊓ (CliffordAlgebra.even (formMtilde D a)).toSubring

theorem cliffLatEven_le_cliffLat : cliffLatEven D c hc a' a ha' ≤ cliffLat D c hc a' a ha' :=
  inf_le_left

/-- `𝒪' ⊆ C⁺(M̃)`. -/
theorem mem_even_of_mem_cliffLatEven {o : CliffordAlgebra (formMtilde D a)}
    (ho : o ∈ cliffLatEven D c hc a' a ha') : o ∈ CliffordAlgebra.even (formMtilde D a) :=
  ho.2

/-- **`𝒪' = C(L) ∩ C⁺(M̃)` is `e`-stable.** -/
theorem adEC_mem_cliffLatEven (ha : a ≠ 0) {o : CliffordAlgebra (formMtilde D a)}
    (ho : o ∈ cliffLatEven D c hc a' a ha') : adEC D ha o ∈ cliffLatEven D c hc a' a ha' := by
  refine ⟨adEC_mem_cliffLat D c hc a' a ha' ha ho.1, ?_⟩
  have h2 : o ∈ evenOdd (formMtilde D a) 0 := by
    rw [← CliffordAlgebra.even_toSubmodule]
    exact ho.2
  have h3 := Grading.adE_mem_evenOdd_zero (formM D) ha h2
  rw [← CliffordAlgebra.even_toSubmodule] at h3
  exact h3

/-- The coordinate projection of `C(M̃)` onto the span of the even monomials of the coordinate
basis. -/
abbrev evenProjLat : CliffordAlgebra (formMtilde D a) →ₗ[ℚ] CliffordAlgebra (formMtilde D a) :=
  evenProjM (formMtilde D a) (latBasisFin ℚ D.rank)

/-- The even-monomial projection maps `C(L)` onto `C(L) ∩ C⁺(M̃)`. -/
theorem evenProjLat_mem {o : CliffordAlgebra (formMtilde D a)}
    (ho : o ∈ cliffLat D c hc a' a ha') :
    evenProjLat D a o ∈ cliffLatEven D c hc a' a ha' := by
  refine ⟨?_, evenProjM_mem _ _ o⟩
  rw [evenProjLat, evenProjM, Module.Basis.constr_apply_fintype]
  refine Subring.sum_mem _ fun s _ => ?_
  obtain ⟨n, hn⟩ := (cliffLatOrderBasis D c hc a' a ha').repr_int o ho s
  have hn' : (monomialBasis (formMtilde D a) (latBasisFin ℚ D.rank)).equivFun o s = n := by
    rw [Module.Basis.equivFun_apply]
    exact hn
  rw [hn', Int.cast_smul_eq_zsmul]
  refine zsmul_mem ?_ n
  split_ifs
  · exact (cliffLatOrderBasis D c hc a' a ha').basis_mem s
  · exact zero_mem _

/-- `id ⊗ evenProjLat` fixes `A ⊗ C⁺(M̃)`. -/
theorem lTensor_evenProjLat_of_mem_tensorEven {A : Type} [CommRing A] [Algebra ℚ A]
    {z : A ⊗[ℚ] CliffordAlgebra (formMtilde D a)}
    (hz : z ∈ RealLocus.GSpinScheme.tensorEven (formMtilde D a) A) :
    (evenProjLat D a).lTensor A z = z := by
  obtain ⟨w, rfl⟩ := hz
  have h : evenProjLat D a ∘ₗ (Subalgebra.toSubmodule (CliffordAlgebra.even (formMtilde D a))).subtype =
      (Subalgebra.toSubmodule (CliffordAlgebra.even (formMtilde D a))).subtype :=
    LinearMap.ext fun x => evenProjM_of_mem _ _ x.2
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h]

variable {D c hc a' a ha'} {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ]
  [IsFractionRing R ℚ]

/-- `id ⊗ evenProjLat` maps `Ĉ(L)` into `𝒪̂'`. -/
theorem lTensor_evenProjLat_mem_hatO {z : AfC D a R}
    (hz : z ∈ hatO D a R (cliffLat D c hc a' a ha')) :
    (evenProjLat D a).lTensor (FiniteAdeleRing R ℚ) z ∈
      hatO D a R (cliffLatEven D c hc a' a ha') := by
  refine hatO_induction (P := fun z => (evenProjLat D a).lTensor (FiniteAdeleRing R ℚ) z ∈
      hatO D a R (cliffLatEven D c hc a' a ha')) ?_ ?_ ?_ hz
  · rw [map_zero]
    exact zero_mem _
  · intro x hx o ho
    rw [LinearMap.lTensor_tmul]
    exact tmul_mem_hatO hx (evenProjLat_mem D c hc a' a ha' ho)
  · intro z w hz hw
    rw [map_add]
    exact add_mem hz hw

variable (D c hc a' a ha' R) in
/-- **The final theorem's level is the manuscript's** (gt-short.tex §1.1): for the `e`-stable
order `𝒪' = C(L) ∩ C⁺(M̃)` of `C⁺(M̃)`, `K_{𝒪'}(N) = K_{C(L)}(N)`. Points of `G` are even, and
the even-monomial projection fixes even elements and maps `Ĉ(L)` into `𝒪̂'`; it carries
`g, g⁻¹` and `g - 1 = N y` (`g - 1` is even) into `𝒪̂'`, `N 𝒪̂'`. -/
theorem KN_cliffLatEven (N : ℕ) :
    KN D a R (cliffLatEven D c hc a' a ha') N = KN D a R (cliffLat D c hc a' a ha') N := by
  refine le_antisymm (KN_mono (cliffLatEven_le_cliffLat D c hc a' a ha') N) ?_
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
  refine ⟨?_, ?_, (evenProjLat D a).lTensor (FiniteAdeleRing R ℚ) y,
    lTensor_evenProjLat_mem_hatO hy, ?_⟩
  · rw [← lTensor_evenProjLat_of_mem_tensorEven D a hev]
    exact lTensor_evenProjLat_mem_hatO h1
  · rw [← lTensor_evenProjLat_of_mem_tensorEven D a hev']
    exact lTensor_evenProjLat_mem_hatO h2
  · rw [← lTensor_evenProjLat_of_mem_tensorEven D a hev1, hgy, ← nsmul_eq_mul, map_nsmul,
      nsmul_eq_mul]

end EvenOrder

/-! ### Roots of unity congruent to `1` (the eigenvalue estimate of Prop. 1.2) -/

section Torsion

variable {A Ω : Type*} [CommRing A] [Field Ω] (f : A →+* Ω)

theorem isIntegralElem_sum {ι : Type*} (s : Finset ι) (g : ι → Ω)
    (h : ∀ i ∈ s, f.IsIntegralElem (g i)) : f.IsIntegralElem (∑ i ∈ s, g i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => RingHom.IsIntegralElem.add f ha hb)
    f.isIntegralElem_zero h

theorem isIntegralElem_natCast (n : ℕ) : f.IsIntegralElem (n : Ω) := by
  simpa using f.isIntegralElem_map (x := (n : A))

theorem isIntegralElem_pow {x : Ω} (hx : f.IsIntegralElem x) (n : ℕ) :
    f.IsIntegralElem (x ^ n) := by
  induction n with
  | zero => simpa using f.isIntegralElem_one
  | succ n ih => rw [pow_succ]; exact RingHom.IsIntegralElem.mul f ih hx

/-- The elements `1 + N μ` of `Ω` with `μ` integral over `A`: a submonoid. -/
def congrOne (n0 : A) : Submonoid Ω where
  carrier := {z | ∃ μ, f.IsIntegralElem μ ∧ z = 1 + f n0 * μ}
  one_mem' := ⟨0, f.isIntegralElem_zero, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨μ, hμ, rfl⟩ ⟨ν, hν, rfl⟩
    refine ⟨μ + ν + f n0 * μ * ν, RingHom.IsIntegralElem.add f (RingHom.IsIntegralElem.add f hμ hν)
      (RingHom.IsIntegralElem.mul f (RingHom.IsIntegralElem.mul f f.isIntegralElem_map hμ) hν),
      by ring⟩

/-- **A root of unity of prime order `q` in `1 + N 𝒪` is `1`**, when `N` is not invertible over
`A` and either `q` is a unit of `A` or `N^{q-1} = q r` with `r` not invertible over `A` and
comparable with `N`. -/
theorem eq_zero_of_pow_prime_eq_one [CharZero Ω] {n0 : A}
    (hN : ∀ t, f.IsIntegralElem t → f n0 * t ≠ 1) {q : ℕ} (hqp : q.Prime)
    (hq : IsUnit (q : A) ∨ ∃ r : A, (∀ t, f.IsIntegralElem t → f r * t ≠ 1) ∧
      (q : A) * r = n0 ^ (q - 1) ∧ ∃ s : A, r = n0 * s ∨ n0 = r * s)
    {μ : Ω} (hμ : f.IsIntegralElem μ) (h : (1 + f n0 * μ) ^ q = 1) : f n0 * μ = 0 := by
  by_contra hx
  set x := f n0 * μ with hxdef
  have hxI : f.IsIntegralElem x := RingHom.IsIntegralElem.mul f f.isIntegralElem_map hμ
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_pos hqp.pos).symm⟩
  -- `(1 + x)^q - 1 = x T`, `T = ∑_{m < q} x^m C(q, m+1)`
  set T : Ω := ∑ m ∈ Finset.range (q' + 1), x ^ m * ((q' + 1).choose (m + 1) : Ω) with hT
  have hT0 : T = 0 := by
    have h1 : (x + 1) ^ (q' + 1) = x * T + 1 := by
      rw [add_pow, Finset.sum_range_succ', hT, Finset.mul_sum]
      simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have h2 : x * T = 0 := by
      have h3 : x * T + 1 = 1 := by rw [← h1, add_comm x 1]; exact h
      linear_combination h3
    exact (mul_eq_zero.mp h2).resolve_left hx
  have hq0 : ((q' + 1 : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q')
  rcases hq with ⟨u, hu⟩ | ⟨r, hr, hqr, s, hs⟩
  · -- `q` is a unit: `q + x U = 0`
    set U : Ω := ∑ m ∈ Finset.range q', x ^ m * ((q' + 1).choose (m + 2) : Ω) with hU
    have hTU : T = ((q' + 1 : ℕ) : Ω) + x * U := by
      rw [hT, Finset.sum_range_succ', hU, Finset.mul_sum]
      simp only [pow_zero, one_mul, zero_add, Nat.choose_one_right]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ]
      ring
    have hUI : f.IsIntegralElem U := isIntegralElem_sum f _ _ fun m _ =>
      RingHom.IsIntegralElem.mul f (isIntegralElem_pow f hxI m) (isIntegralElem_natCast f _)
    have hinv : f (↑u⁻¹ : A) * ((q' + 1 : ℕ) : Ω) = 1 := by
      rw [← map_natCast f, ← map_mul, ← hu, Units.inv_mul, map_one]
    apply hN (-(μ * U * f (↑u⁻¹ : A)))
      (RingHom.IsIntegralElem.neg f (RingHom.IsIntegralElem.mul f
        (RingHom.IsIntegralElem.mul f hμ hUI) f.isIntegralElem_map))
    have hsum : f n0 * (μ * U) = -((q' + 1 : ℕ) : Ω) := by
      have e := hT0.symm.trans hTU
      rw [hxdef] at e
      linear_combination -e
    calc f n0 * -(μ * U * f (↑u⁻¹ : A)) = -(f n0 * (μ * U)) * f (↑u⁻¹ : A) := by ring
      _ = 1 := by rw [hsum, neg_neg, mul_comm, hinv]
  · -- `q` is not a unit: `q (1 + x W + r μ^{q-1}) = 0`
    obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, (Nat.succ_pred_eq_of_pos
      (Nat.pos_of_ne_zero fun h0 => by subst h0; exact Nat.not_prime_one hqp)).symm⟩
    have hdvd : ∀ m ∈ Finset.range (q'' + 1), (q'' + 2) ∣ (q'' + 2).choose (m + 1) := by
      intro m hm
      rw [Finset.mem_range] at hm
      exact hqp.dvd_choose_self (Nat.succ_ne_zero m) (by omega)
    set W : Ω := ∑ m ∈ Finset.range q'',
      x ^ m * (((q'' + 2).choose (m + 2) / (q'' + 2) : ℕ) : Ω) with hW
    have hWI : f.IsIntegralElem W := isIntegralElem_sum f _ _ fun m _ =>
      RingHom.IsIntegralElem.mul f (isIntegralElem_pow f hxI m) (isIntegralElem_natCast f _)
    have hfirst : ∑ m ∈ Finset.range (q'' + 1), x ^ m * ((q'' + 2).choose (m + 1) : Ω) =
        ((q'' + 2 : ℕ) : Ω) * (1 + x * W) := by
      have hc : ∀ m ∈ Finset.range (q'' + 1), ((q'' + 2).choose (m + 1) : Ω) =
          ((q'' + 2 : ℕ) : Ω) * (((q'' + 2).choose (m + 1) / (q'' + 2) : ℕ) : Ω) := by
        intro m hm
        rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdvd m hm)]
      rw [Finset.sum_congr rfl fun m hm => by rw [hc m hm], Finset.sum_range_succ', hW,
        Finset.mul_sum, mul_add, Finset.mul_sum]
      simp only [pow_zero, one_mul, zero_add, Nat.choose_one_right,
        Nat.div_self (Nat.succ_pos (q'' + 1)), Nat.cast_one, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ]
      ring
    have hlast : x ^ (q'' + 1) = ((q'' + 2 : ℕ) : Ω) * (f r * μ ^ (q'' + 1)) := by
      rw [hxdef, mul_pow, ← map_pow, ← mul_assoc, ← map_natCast f, ← map_mul]
      congr 3
      have := hqr.symm
      rw [show q'' + 1 + 1 - 1 = q'' + 1 by omega] at this
      exact this
    have hTsplit : T = ((q'' + 2 : ℕ) : Ω) * (1 + x * W + f r * μ ^ (q'' + 1)) := by
      rw [hT, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
      rw [show q'' + 1 + 1 = q'' + 2 by omega, hfirst, hlast]
      ring
    have hq0' : ((q'' + 2 : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmain : 1 + x * W + f r * μ ^ (q'' + 1) = 0 := by
      have := hT0 ▸ hTsplit
      exact (mul_eq_zero.mp this.symm).resolve_left hq0'
    have hμpow := isIntegralElem_pow f hμ (q'' + 1)
    rcases hs with hs | hs
    · apply hN (-(μ * W + f s * μ ^ (q'' + 1)))
        (RingHom.IsIntegralElem.neg f (RingHom.IsIntegralElem.add f
          (RingHom.IsIntegralElem.mul f hμ hWI)
          (RingHom.IsIntegralElem.mul f f.isIntegralElem_map hμpow)))
      rw [hs, map_mul] at hmain
      linear_combination -hmain
    · apply hr (-(f s * μ * W + μ ^ (q'' + 1)))
        (RingHom.IsIntegralElem.neg f (RingHom.IsIntegralElem.add f
          (RingHom.IsIntegralElem.mul f (RingHom.IsIntegralElem.mul f f.isIntegralElem_map hμ) hWI)
          hμpow))
      rw [hxdef, hs, map_mul] at hmain
      linear_combination -hmain

/-- **`1 + N 𝒪` contains no nontrivial root of unity** under the hypotheses of
`eq_zero_of_pow_prime_eq_one` at every prime `q`. -/
theorem eq_one_of_mem_congrOne_of_isOfFinOrder [CharZero Ω] {n0 : A}
    (hN : ∀ t, f.IsIntegralElem t → f n0 * t ≠ 1)
    (hq : ∀ q : ℕ, q.Prime → IsUnit (q : A) ∨ ∃ r : A, (∀ t, f.IsIntegralElem t → f r * t ≠ 1) ∧
      (q : A) * r = n0 ^ (q - 1) ∧ ∃ s : A, r = n0 * s ∨ n0 = r * s)
    {z : Ω} (hz : z ∈ congrOne f n0) (hfin : IsOfFinOrder z) : z = 1 := by
  by_contra hz1
  have hd0 : orderOf z ≠ 0 := (orderOf_pos_iff.mpr hfin).ne'
  have hd1 : orderOf z ≠ 1 := fun h => hz1 (orderOf_eq_one_iff.mp h)
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hd1
  have hord : orderOf (z ^ (orderOf z / q)) = q := orderOf_pow_orderOf_div hd0 hqd
  obtain ⟨μ, hμ, hzμ⟩ := (congrOne f n0).pow_mem hz (orderOf z / q)
  have hpow : (1 + f n0 * μ) ^ q = 1 := by
    rw [← hzμ]
    have := pow_orderOf_eq_one (z ^ (orderOf z / q))
    rwa [hord] at this
  have h0 := eq_zero_of_pow_prime_eq_one f hN hqp (hq q hqp) hμ hpow
  have : z ^ (orderOf z / q) = 1 := by rw [hzμ, h0, add_zero]
  rw [this, orderOf_one] at hord
  exact hqp.one_lt.ne hord

end Torsion

/-! ### The local hypotheses at a prime `p ∣ N` -/

section LocalArith

open HeightOneSpectrum

/-- In a valuation ring `A ⊆ F`, a nonunit `r` has no inverse integral over `A` in any extension
field `Ω` of `F` (`A` is integrally closed). -/
theorem valuationSubring_no_integral_inv {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (A : ValuationSubring F) {r : A} (hr : ¬IsUnit r) (t : Ω)
    (ht : ((algebraMap F Ω).comp A.subtype).IsIntegralElem t) :
    (algebraMap F Ω).comp A.subtype r * t ≠ 1 := by
  intro h1
  have hf : ((algebraMap F Ω).comp A.subtype) r = algebraMap F Ω (r : F) := rfl
  rw [hf] at h1
  have hr0 : (r : F) ≠ 0 := fun h0 => by
    rw [h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have ht' : t = algebraMap F Ω ((r : F)⁻¹) := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_right h1
  rw [ht'] at ht
  have hint : IsIntegral A ((r : F)⁻¹) := RingHom.IsIntegralElem.of_map
    (algebraMap F Ω).injective ht
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  apply hr
  refine isUnit_iff_exists_inv.mpr ⟨y, Subtype.ext ?_⟩
  change (r : F) * (y : F) = 1
  rw [show (y : F) = (r : F)⁻¹ from hy, mul_inv_cancel₀ hr0]

/-- **A good prime**: for `N ≥ 3` there is a prime `p ∣ N` with `p² ∣ N^{p-1}`, i.e.
`(p, v_p N) ≠ (2, 1)`. -/
theorem exists_good_prime {N : ℕ} (hN : 3 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p ^ 2 ∣ N ^ (p - 1) := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := N) (by omega)
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨2, Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ?_) 1, ?_⟩
    · rintro rfl; simp at hN
    · have hk : 2 ≤ k := by
        by_contra h
        interval_cases k <;> simp at hN
      simp only [mul_one, Nat.add_one_sub_one, pow_one]
      exact pow_dvd_pow 2 hk
  · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm)
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    refine ⟨p, hp, dvd_mul_of_dvd_right hpm _, ?_⟩
    exact (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hpm _) 2).trans (pow_dvd_pow _ (by omega))

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  [IsIntegralClosure R ℤ ℚ]

theorem natGenerator_not_isUnit (v : HeightOneSpectrum R) :
    ¬IsUnit ((Rat.HeightOneSpectrum.natGenerator v : ℕ) : v.adicCompletionIntegers ℚ) := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  intro h
  have h' := h.map (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v)
  rw [map_natCast] at h'
  exact (mem_nonunits_iff.mp (PadicInt.p_nonunit (p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ))))
    h'

theorem not_isUnit_natCast_of_dvd (v : HeightOneSpectrum R) {n : ℕ}
    (h : Rat.HeightOneSpectrum.natGenerator v ∣ n) :
    ¬IsUnit ((n : ℕ) : v.adicCompletionIntegers ℚ) := by
  obtain ⟨k, rfl⟩ := h
  intro hu
  rw [Nat.cast_mul] at hu
  exact natGenerator_not_isUnit v (isUnit_of_mul_isUnit_left hu)

theorem isUnit_natCast_of_prime_ne (v : HeightOneSpectrum R) {q : ℕ} (hq : q.Prime)
    (hne : q ≠ Rat.HeightOneSpectrum.natGenerator v) :
    IsUnit ((q : ℕ) : v.adicCompletionIntegers ℚ) := by
  have hcop : IsCoprime (q : ℤ) (Rat.HeightOneSpectrum.natGenerator v : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes hq (Rat.HeightOneSpectrum.prime_natGenerator v)).mpr hne)
  obtain ⟨u, w, huw⟩ := hcop.map (Int.castRingHom (v.adicCompletionIntegers ℚ))
  simp only [eq_intCast, Int.cast_natCast] at huw
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add (huw ▸ isUnit_one) with h | h
  · exact isUnit_of_mul_isUnit_right h
  · exact absurd (isUnit_of_mul_isUnit_right h) (natGenerator_not_isUnit v)

/-- **The local hypotheses of the eigenvalue estimate** at the place `v` over a good prime
`p ∣ N`, for `𝒪_v ⊆ K_v ⊆ Ω`. -/
theorem local_hyps (v : HeightOneSpectrum R) (Ω : Type*) [Field Ω] [Algebra (v.adicCompletion ℚ) Ω]
    {N : ℕ} (hpN : Rat.HeightOneSpectrum.natGenerator v ∣ N)
    (hp2 : Rat.HeightOneSpectrum.natGenerator v ^ 2 ∣
      N ^ (Rat.HeightOneSpectrum.natGenerator v - 1)) :
    let f := (algebraMap (v.adicCompletion ℚ) Ω).comp (v.adicCompletionIntegers ℚ).subtype
    (∀ t, f.IsIntegralElem t → f (N : v.adicCompletionIntegers ℚ) * t ≠ 1) ∧
    ∀ q : ℕ, q.Prime → IsUnit (q : v.adicCompletionIntegers ℚ) ∨
      ∃ r : v.adicCompletionIntegers ℚ, (∀ t, f.IsIntegralElem t → f r * t ≠ 1) ∧
        (q : v.adicCompletionIntegers ℚ) * r = (N : v.adicCompletionIntegers ℚ) ^ (q - 1) ∧
        ∃ s : v.adicCompletionIntegers ℚ, r = N * s ∨ (N : v.adicCompletionIntegers ℚ) = r * s := by
  intro f
  set p := Rat.HeightOneSpectrum.natGenerator v with hpdef
  refine ⟨fun t ht => valuationSubring_no_integral_inv _ (not_isUnit_natCast_of_dvd v hpN) t ht,
    fun q hq => ?_⟩
  by_cases hqp : q = p
  · subst hqp
    right
    have hdvd : p ∣ N ^ (p - 1) := (dvd_pow_self p two_ne_zero).trans hp2
    refine ⟨((N ^ (p - 1) / p : ℕ) : v.adicCompletionIntegers ℚ),
      fun t ht => valuationSubring_no_integral_inv _ (not_isUnit_natCast_of_dvd v
        (Nat.dvd_div_of_mul_dvd (by rw [← sq]; exact hp2))) t ht, ?_, ?_⟩
    · rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, Nat.cast_pow]
    · rcases ValuationRing.dvd_total (N : v.adicCompletionIntegers ℚ)
        ((N ^ (p - 1) / p : ℕ) : v.adicCompletionIntegers ℚ) with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact ⟨s, Or.inl hs⟩
      · exact ⟨s, Or.inr hs⟩
  · exact Or.inl (isUnit_natCast_of_prime_ne v hq hqp)

end LocalArith

/-! ### The faithful representation: left multiplication on `C(Q)` -/

section LeftComodule

open TauCeti TauCeti.HopfAlgebra RealLocus.GSpinScheme

variable {K : Type} [Field K] {M : Type} [AddCommGroup M] [Module K M] {Q : QuadraticForm K M}
  [FiniteDimensional K M]

variable (Q) in
/-- Left multiplication of `G(A)` on `A ⊗ C(Q)`. -/
def lmulHom (A : CommAlgCat.{0} K) :
    WithConv (hopf Q →ₐ[K] A) →* LinearMap.GeneralLinearGroup A (A ⊗[K] CliffordAlgebra Q) :=
  (Units.map (Algebra.lmul A (A ⊗[K] CliffordAlgebra Q)).toMonoidHom).comp
    ((pointsGroup Q A).subtype.comp (pointsMulEquiv Q A).toMonoidHom)

theorem lmulHom_apply (A : CommAlgCat.{0} K) (x : WithConv (hopf Q →ₐ[K] A))
    (z : A ⊗[K] CliffordAlgebra Q) :
    (lmulHom Q A x).val z =
      (((pointsMulEquiv Q A x : pointsGroup Q A) : (A ⊗[K] CliffordAlgebra Q)ˣ) :
        A ⊗[K] CliffordAlgebra Q) * z := rfl

theorem scalarExtensionMap_eq_tmap {A B : CommAlgCat.{0} K} (φ : A ⟶ B)
    (w : A ⊗[K] CliffordAlgebra Q) :
    GeneralLinear.scalarExtensionMap (V := CliffordAlgebra Q) φ w = tmap Q φ.hom w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem lmulHom_naturality {A B : CommAlgCat.{0} K} (φ : A ⟶ B)
    (x : WithConv (hopf Q →ₐ[K] A)) :
    lmulHom Q B (AlgHom.mapValue φ.hom x) =
      GeneralLinear.mapScalarExtensionAutomorphisms (V := CliffordAlgebra Q) φ (lmulHom Q A x) := by
  apply GeneralLinear.eq_mapScalarExtensionAutomorphisms_of_apply_scalarExtensionMap_eq
  intro z
  rw [lmulHom_apply, lmulHom_apply, scalarExtensionMap_eq_tmap, scalarExtensionMap_eq_tmap,
    ← map_pointsMulEquiv, coe_pointsMap, map_mul]

variable (Q) in
/-- **Left multiplication** as a natural point representation of `G = GSpin(Q)` on `C(Q)`. -/
def leftRep : PointRepresentation (R := K) (H := hopf Q) (V := CliffordAlgebra Q) where
  app A := GrpCat.ofHom (lmulHom Q A) ≫
    eqToHom (GeneralLinear.scalarExtensionAutomorphismsFunctor_obj
      (V := CliffordAlgebra Q) A).symm
  naturality A B φ := by
    change
      HopfAlgebra.mapPoints (H := hopf Q) φ ≫ GrpCat.ofHom (lmulHom Q B) ≫
          eqToHom (GeneralLinear.scalarExtensionAutomorphismsFunctor_obj
            (V := CliffordAlgebra Q) B).symm =
        GrpCat.ofHom (lmulHom Q A) ≫
          eqToHom (GeneralLinear.scalarExtensionAutomorphismsFunctor_obj
            (V := CliffordAlgebra Q) A).symm ≫
          (GeneralLinear.scalarExtensionAutomorphismsFunctor (V := CliffordAlgebra Q)).map φ
    have hraw :
        HopfAlgebra.mapPoints (H := hopf Q) φ ≫ GrpCat.ofHom (lmulHom Q B) =
          GrpCat.ofHom (lmulHom Q A) ≫
            GeneralLinear.mapScalarExtensionAutomorphisms (V := CliffordAlgebra Q) φ := by
      apply GrpCat.ext
      intro x
      exact lmulHom_naturality φ x
    rw [GeneralLinear.scalarExtensionAutomorphismsFunctor_map]
    rw [← Category.assoc, hraw]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem leftRep_action (A : CommAlgCat.{0} K) (x : WithConv (hopf Q →ₐ[K] A)) :
    (leftRep Q).action A x = lmulHom Q A x := by
  have h : (leftRep Q).action A = GrpCat.ofHom (lmulHom Q A) := by
    rw [PointRepresentation.action_def]
    change (GrpCat.ofHom (lmulHom Q A) ≫
      eqToHom (GeneralLinear.scalarExtensionAutomorphismsFunctor_obj
        (V := CliffordAlgebra Q) A).symm) ≫
      eqToHom (GeneralLinear.scalarExtensionAutomorphismsFunctor_obj (V := CliffordAlgebra Q) A) = _
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [h]
  rfl

variable (Q) in
/-- The comodule structure of left multiplication. -/
def leftComoduleStr : Comodule K (hopf Q) (CliffordAlgebra Q) :=
  PointRepresentation.toComodule (leftRep Q)

theorem endOfPoint_left (A : CommAlgCat.{0} K) (x : WithConv (hopf Q →ₐ[K] A))
    (z : A ⊗[K] CliffordAlgebra Q) :
    letI := leftComoduleStr Q
    Comodule.endOfPoint (CliffordAlgebra Q) x.ofConv z =
      (((pointsMulEquiv Q A x : pointsGroup Q A) : (A ⊗[K] CliffordAlgebra Q)ˣ) :
        A ⊗[K] CliffordAlgebra Q) * z := by
  letI := leftComoduleStr Q
  rw [← PointRepresentation.ofComodule_action_val_eq_endOfPoint (leftComoduleStr Q) A x]
  rw [leftComoduleStr, PointRepresentation.ofComodule_toComodule, leftRep_action]
  rfl

variable (Q) in
/-- **The left-multiplication comodule** `C(Q)`, finite-dimensional. -/
def leftComodule : FGComoduleCat.{0, 0, 0} K (hopf Q) :=
  letI := leftComoduleStr Q
  FGComoduleCat.of (R := K) (C := hopf Q) (CliffordAlgebra Q)

theorem coords_eq_lid (A : Type) [CommRing A] [Algebra K A] (z : A ⊗[K] CliffordAlgebra Q)
    (j : Idx Q) :
    coords Q A z j = TensorProduct.lid K A (TensorProduct.map ((GSpinScheme.basis Q).coord j)
      LinearMap.id (TensorProduct.comm K A (CliffordAlgebra Q) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    simp [coords, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul]
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

theorem matrixCoefficient_left (j : Idx Q) :
    letI := leftComoduleStr Q
    Comodule.matrixCoefficient (R := K) (C := hopf Q) ((GSpinScheme.basis Q).coord j)
      (1 : CliffordAlgebra Q) = gen Q (false, j) := by
  letI := leftComoduleStr Q
  set x : WithConv (hopf Q →ₐ[K] CommAlgCat.of K (hopf Q)) := WithConv.toConv (AlgHom.id K _)
  have h := endOfPoint_left (CommAlgCat.of K (hopf Q)) x (1 ⊗ₜ 1)
  rw [Comodule.endOfPoint_tmul, one_smul, ← Algebra.TensorProduct.one_def, mul_one] at h
  have hco : Comodule.coact (R := K) (C := hopf Q) (1 : CliffordAlgebra Q) =
      TensorProduct.comm K (hopf Q) (CliffordAlgebra Q)
        (((pointsMulEquiv Q (CommAlgCat.of K (hopf Q)) x : pointsGroup Q _) :
          (hopf Q ⊗[K] CliffordAlgebra Q)ˣ) : hopf Q ⊗[K] CliffordAlgebra Q) := by
    rw [← h]
    simp [x]
  rw [Comodule.matrixCoefficient_def, hco, ← coords_eq_lid]
  exact coords_pointsMulEquiv (CommAlgCat.of K (hopf Q)) x j

theorem antipode_gen (j : Idx Q) :
    HopfAlgebra.antipode K (gen Q (false, j)) = gen Q (true, j) := by
  set x : WithConv (hopf Q →ₐ[K] CommAlgCat.of K (hopf Q)) := WithConv.toConv (AlgHom.id K _)
  have h1 := coords_pointsMulEquiv (CommAlgCat.of K (hopf Q)) x⁻¹ j
  rw [map_inv, Subgroup.coe_inv, coords_pointsMulEquiv_inv] at h1
  exact h1.symm

/-- **Left multiplication on `C(Q)` is a faithful representation of `GSpin(Q)`**: its matrix
coefficients are the coordinates of `g`, their antipodes those of `g⁻¹`, and these generate the
coordinate ring. -/
theorem isFaithful_leftComodule :
    Comodule.IsFaithful (k := K) (H := hopf Q) (V := leftComodule Q) := by
  letI := leftComoduleStr Q
  have h : Comodule.IsFaithful (k := K) (H := hopf Q) (V := CliffordAlgebra Q) := by
    rw [Comodule.isFaithful_iff_matrixCoefficientSubalgebra_sup_antipode_eq_top
      (GSpinScheme.basis Q)]
    apply eq_top_iff.mpr
    rw [← adjoin_range_gen Q, Algebra.adjoin_le_iff]
    rintro _ ⟨⟨s, j⟩, rfl⟩
    cases s
    · refine Algebra.mem_sup_left ?_
      rw [← matrixCoefficient_left j]
      exact Comodule.matrixCoefficient_mem_subalgebra _ _
    · refine Algebra.mem_sup_right ⟨_, Comodule.matrixCoefficient_mem_subalgebra
        ((GSpinScheme.basis Q).coord j) (1 : CliffordAlgebra Q), ?_⟩
      change HopfAlgebra.antipodeAlgHom K (hopf Q) _ = _
      rw [HopfAlgebra.antipodeAlgHom_apply, matrixCoefficient_left, antipode_gen]
  exact h

end LeftComodule

/-! ### Proposition 1.2: `K(N)` is neat for `N ≥ 3` -/

section Neat

-- `ℚ`-algebra structures on `K_v` and `Ω_v` must be the ones Tau Ceti's adelic API uses.
attribute [-instance] DivisionRing.toRatAlgebra

open TauCeti TauCeti.HopfAlgebra TauCeti.AdelicPoints RealLocus.GSpinScheme
  RealLocus.ShimuraComplex RealLocus.Concrete HeightOneSpectrum

variable {D : Datum} {a : ℚ} {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ]
  [IsFractionRing R ℚ] {O : Subring (CliffordAlgebra (formMtilde D a))}

variable (R) in
/-- `𝔸_f → K_v → Ω_v`, `Ω_v` an algebraic closure of `K_v`. -/
def toOmega (v : HeightOneSpectrum R) :
    FiniteAdeleRing R ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ) :=
  (IsScalarTower.toAlgHom ℚ (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))).comp
    (FiniteAdeleRing.proj ℚ v).toAlgHom

theorem toOmega_apply (v : HeightOneSpectrum R) (x : FiniteAdeleRing R ℚ) :
    toOmega R v x =
      algebraMap (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) (x v) := by
  simp [toOmega, FiniteAdeleRing.proj_apply]

variable (R) in
/-- `𝒪_v → K_v → Ω_v`. -/
def fv (v : HeightOneSpectrum R) :
    v.adicCompletionIntegers ℚ →+* AlgebraicClosure (v.adicCompletion ℚ) :=
  (algebraMap (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))).comp
    (v.adicCompletionIntegers ℚ).subtype

theorem closureLocalProjection_eq (v : HeightOneSpectrum R) (k : GAf D a R) :
    closureLocalProjection R ℚ (gspinHopf D a) v k = AlgHom.mapValue (toOmega R v) k := by
  apply WithConv.ofConv_injective
  ext h
  simp [closureLocalProjection_apply, AlgHom.mapValue_apply, toOmega_apply,
    finiteLocalProjection_apply_apply]

/-- The component `k_v ∈ G(Ω_v)` of `k ∈ G(𝔸_f)`, as an element of `Ω_v ⊗ C(M̃)`. -/
theorem coe_pointsMulEquiv_closureLocalProjection (v : HeightOneSpectrum R) (k : GAf D a R) :
    (((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (AlgebraicClosure (v.adicCompletion ℚ)))
        (closureLocalProjection R ℚ (gspinHopf D a) v k) : pointsGroup _ _) :
          (AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
        AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a)) =
      tmap (formMtilde D a) (toOmega R v)
        ((toUnits D a R k : (AfC D a R)ˣ) : AfC D a R) := by
  rw [closureLocalProjection_eq]
  have h := map_pointsMulEquiv (Q := formMtilde D a)
    (CommAlgCat.ofHom (toOmega R v)) k
  simp only [CommAlgCat.hom_ofHom] at h
  rw [← h, coe_pointsMap]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix of left multiplication by an element of `𝒪̂'` at `v`, in a `ℤ`-basis of `𝒪'`, has
entries in `𝒪_v`. -/
theorem entry_mem (hb : OrderBasis D a O ι) (v : HeightOneSpectrum R) {z : AfC D a R}
    (hz : z ∈ hatO D a R O) (i j : ι) :
    ∃ c : v.adicCompletionIntegers ℚ,
      (hb.basis.baseChange (AlgebraicClosure (v.adicCompletion ℚ))).repr
        (tmap (formMtilde D a) (toOmega R v) z *
          ((1 : AlgebraicClosure (v.adicCompletion ℚ)) ⊗ₜ[ℚ] hb.basis j)) i = fv R v c := by
  refine hatO_induction (P := fun z => ∃ c : v.adicCompletionIntegers ℚ,
      (hb.basis.baseChange (AlgebraicClosure (v.adicCompletion ℚ))).repr
        (tmap (formMtilde D a) (toOmega R v) z *
          ((1 : AlgebraicClosure (v.adicCompletion ℚ)) ⊗ₜ[ℚ] hb.basis j)) i = fv R v c)
    ?_ ?_ ?_ hz
  · exact ⟨0, by simp⟩
  · intro x hx o ho
    obtain ⟨n, hn⟩ := hb.repr_int (o * hb.basis j) (O.mul_mem ho (hb.basis_mem j)) i
    refine ⟨n * ⟨x v, hx v⟩, ?_⟩
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Module.Basis.baseChange_repr_tmul, AlgHom.id_apply, hn, toOmega_apply]
    simp [fv, Algebra.smul_def]
  · rintro z w ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', by rw [map_add, add_mul, map_add, Finsupp.add_apply, hc, hc', map_add]⟩

/-- **The eigenvalue estimate.** If `k ∈ K(N)` then every eigenvalue `λ` of `k_v` acting on
`Ω_v ⊗ C(M̃)` by left multiplication is `1 + N μ` with `μ` integral over `𝒪_v`. -/
theorem eigen_mem_congrOne (hb : OrderBasis D a O ι) (v : HeightOneSpectrum R) {N : ℕ}
    (hN : N ≠ 0) {k : GAf D a R} (hk : k ∈ KN D a R O N)
    {l : AlgebraicClosure (v.adicCompletion ℚ)}
    {w : AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a)}
    (hw : w ≠ 0)
    (h : (((pointsMulEquiv (formMtilde D a)
        (CommAlgCat.of ℚ (AlgebraicClosure (v.adicCompletion ℚ)))
        (closureLocalProjection R ℚ (gspinHopf D a) v k) : pointsGroup _ _) :
          (AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) :
        AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a)) * w = l • w) :
    l ∈ congrOne (fv R v) (N : v.adicCompletionIntegers ℚ) := by
  obtain ⟨-, -, y, hy, hky⟩ := hk
  set zΩ := tmap (formMtilde D a) (toOmega R v) y
  have hK : (((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (AlgebraicClosure (v.adicCompletion ℚ)))
        (closureLocalProjection R ℚ (gspinHopf D a) v k) : pointsGroup _ _) :
          (AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) : AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a)) =
      1 + (N : AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a)) * zΩ := by
    rw [coe_pointsMulEquiv_closureLocalProjection,
      show ((toUnits D a R k : (AfC D a R)ˣ) : AfC D a R) = 1 + N * y by rw [← hky]; abel,
      map_add, map_one, map_mul, map_natCast]
  have hNΩ : (N : AlgebraicClosure (v.adicCompletion ℚ)) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN)
  have hcast : ∀ u : AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a),
      (N : AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a)) * u = (N : AlgebraicClosure (v.adicCompletion ℚ)) • u := by
    intro u
    rw [Algebra.smul_def, map_natCast]
  set μ : AlgebraicClosure (v.adicCompletion ℚ) := (N : AlgebraicClosure (v.adicCompletion ℚ))⁻¹ * (l - 1)
  have hzw : zΩ * w = μ • w := by
    rw [hK, add_mul, one_mul, mul_assoc, hcast] at h
    have h2 : (N : AlgebraicClosure (v.adicCompletion ℚ)) • (zΩ * w) = (l - 1) • w := by
      rw [sub_smul, one_smul, ← h]
      abel
    rw [show μ • w = (N : AlgebraicClosure (v.adicCompletion ℚ))⁻¹ • ((l - 1) • w) by rw [smul_smul], ← h2, smul_smul,
      inv_mul_cancel₀ hNΩ, one_smul]
  set Lz : Module.End (AlgebraicClosure (v.adicCompletion ℚ)) (AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a)) := Algebra.lmul (AlgebraicClosure (v.adicCompletion ℚ)) _ zΩ
  have hμ : Module.End.HasEigenvalue Lz μ :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Lz] using hzw), hw⟩
  let Amat : Matrix ι ι (v.adicCompletionIntegers ℚ) := fun i j =>
    (entry_mem hb v hy i j).choose
  have hmat : LinearMap.toMatrix (hb.basis.baseChange (AlgebraicClosure (v.adicCompletion ℚ))) (hb.basis.baseChange (AlgebraicClosure (v.adicCompletion ℚ))) Lz =
      Amat.map (fv R v) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.baseChange_apply, Matrix.map_apply]
    exact (entry_mem hb v hy i j).choose_spec
  have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly Lz μ).mp hμ
  rw [← LinearMap.charpoly_toMatrix Lz (hb.basis.baseChange (AlgebraicClosure (v.adicCompletion ℚ))), hmat, Matrix.charpoly_map]
    at hroot
  have hint : (fv R v).IsIntegralElem μ :=
    ⟨Amat.charpoly, Amat.charpoly_monic, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hroot⟩
  refine ⟨μ, hint, ?_⟩
  rw [map_natCast, ← mul_assoc, mul_inv_cancel₀ hNΩ, one_mul]
  ring

/-- **Neatness at the place `v` over a good prime `p ∣ N`** (proof of Prop. 1.2): for
`k ∈ K(N)`, the eigenvalues of `k_v` on the faithful representation `C(M̃)` generate a
torsion-free subgroup of `Ω_vˣ`. They lie in `1 + N 𝒪`, `𝒪` the integral closure of `𝒪_v`, which
contains no nontrivial root of unity. -/
theorem isNeat_local [IsIntegralClosure R ℤ ℚ] (hb : OrderBasis D a O ι) (v : HeightOneSpectrum R)
    {N : ℕ} (hN : N ≠ 0) (hpN : Rat.HeightOneSpectrum.natGenerator v ∣ N)
    (hp2 : Rat.HeightOneSpectrum.natGenerator v ^ 2 ∣
      N ^ (Rat.HeightOneSpectrum.natGenerator v - 1))
    {k : GAf D a R} (hk : k ∈ KN D a R O N) :
    LinearMap.GeneralLinearGroup.IsNeat (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (Comodule.pointsAction (leftComodule (formMtilde D a))
        (closureLocalProjection R ℚ (gspinHopf D a) v k))) := by
  obtain ⟨hNnu, hq⟩ := local_hyps v (AlgebraicClosure (v.adicCompletion ℚ)) hpN hp2
  let S : Subgroup (AlgebraicClosure (v.adicCompletion ℚ))ˣ :=
    { carrier := {u | (u : AlgebraicClosure (v.adicCompletion ℚ)) ∈
          congrOne (fv R v) (N : v.adicCompletionIntegers ℚ) ∧
        ((u⁻¹ : (AlgebraicClosure (v.adicCompletion ℚ))ˣ) : AlgebraicClosure (v.adicCompletion ℚ)) ∈
          congrOne (fv R v) (N : v.adicCompletionIntegers ℚ)}
      mul_mem' := fun {u u'} hu hu' => ⟨by simpa using (congrOne _ _).mul_mem hu.1 hu'.1,
        by simpa [mul_inv_rev] using (congrOne _ _).mul_mem hu'.2 hu.2⟩
      one_mem' := ⟨by simpa using (congrOne (fv R v) (N : v.adicCompletionIntegers ℚ)).one_mem,
        by simpa using (congrOne (fv R v) (N : v.adicCompletionIntegers ℚ)).one_mem⟩
      inv_mem' := fun {u} hu => ⟨hu.2, by simpa using hu.1⟩ }
  have hle : LinearMap.GeneralLinearGroup.eigenvalueSubgroup
      (LinearMap.GeneralLinearGroup.ofLinearEquiv
        (Comodule.pointsAction (leftComodule (formMtilde D a))
          (closureLocalProjection R ℚ (gspinHopf D a) v k))) ≤ S := by
    rw [eigenvalueSubgroup_ofLinearEquiv_pointsAction, Subgroup.closure_le]
    intro u hu
    obtain ⟨w, hw⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hu
    have hfw := Module.End.mem_eigenspace_iff.mp hw.1
    have hE := endOfPoint_left (Q := formMtilde D a)
      (CommAlgCat.of ℚ (AlgebraicClosure (v.adicCompletion ℚ)))
      (closureLocalProjection R ℚ (gspinHopf D a) v k) w
    let w' : AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a) := w
    set U := ((pointsMulEquiv (formMtilde D a)
        (CommAlgCat.of ℚ (AlgebraicClosure (v.adicCompletion ℚ)))
        (closureLocalProjection R ℚ (gspinHopf D a) v k) : pointsGroup _ _) :
          (AlgebraicClosure (v.adicCompletion ℚ) ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ)
      with hU
    have hfw' : U.val * w' = (u : AlgebraicClosure (v.adicCompletion ℚ)) • w' :=
      hE.symm.trans hfw
    refine ⟨eigen_mem_congrOne hb v hN hk hw.2 hfw', ?_⟩
    have key : (U⁻¹).val * w' =
        ((u⁻¹ : (AlgebraicClosure (v.adicCompletion ℚ))ˣ) : AlgebraicClosure (v.adicCompletion ℚ)) • w' := by
      calc (U⁻¹).val * w'
          = (U⁻¹).val * ((((u⁻¹ : (AlgebraicClosure (v.adicCompletion ℚ))ˣ) :
              AlgebraicClosure (v.adicCompletion ℚ)) * (u : AlgebraicClosure (v.adicCompletion ℚ))) • w') := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        _ = ((u⁻¹ : (AlgebraicClosure (v.adicCompletion ℚ))ˣ) : AlgebraicClosure (v.adicCompletion ℚ)) •
              ((U⁻¹).val * ((u : AlgebraicClosure (v.adicCompletion ℚ)) • w')) := by
            rw [mul_smul, mul_smul_comm]
        _ = _ := by rw [← hfw', ← mul_assoc, Units.inv_mul, one_mul]
    apply eigen_mem_congrOne hb v hN ((KN D a R O N).inv_mem hk) hw.2
    rw [map_inv, map_inv, Subgroup.coe_inv]
    exact key
  rw [LinearMap.GeneralLinearGroup.isNeat_iff]
  intro z hz hfin
  have hzS := hle hz
  have : CharZero (AlgebraicClosure (v.adicCompletion ℚ)) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  exact Units.ext (eq_one_of_mem_congrOne_of_isOfFinOrder (fv R v) hNnu hq hzS.1
    ((Units.coeHom _).isOfFinOrder hfin))

/-- **Proposition 1.2 (neatness).** For an order `𝒪'` with a `ℤ`-basis and `N ≥ 3`, the level
`K_{𝒪'}(N)` is neat (Tau Ceti `IsNeatLevel`) over every algebraic extension `L` of `ℚ`, e.g.
`L = \overline{ℚ}`: every `γ ∈ G(ℚ) ∩ x K(N) x⁻¹` is a neat point. The proof: neatness of
`x⁻¹ γ x ∈ K(N)` at the place over a good prime `p ∣ N` (`isNeat_local`) certifies adelic
neatness of `γ` (Tau Ceti `IsAdelicallyNeat.of_isNeat`, conjugation invariance), hence neatness on
the faithful representation `C(M̃)` and so on every representation
(`IsAdelicallyNeat.isNeatPoint_of_finiteDiagonal`). -/
theorem isNeatLevel_KN [IsIntegralClosure R ℤ ℚ] (hb : OrderBasis D a O ι) {N : ℕ} (hN : 3 ≤ N)
    (L : Type) [Field L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] :
    IsNeatLevel L (KN D a R O N) := by
  obtain ⟨p, hp, hpN, hp2⟩ := exists_good_prime hN
  set v : HeightOneSpectrum R := (Rat.HeightOneSpectrum.primesEquiv (R := R)).symm ⟨p, hp⟩
  have hv : Rat.HeightOneSpectrum.natGenerator v = p :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := R)).apply_symm_apply ⟨p, hp⟩)
  let ιv : ∀ w : HeightOneSpectrum R, L →ₐ[ℚ] AlgebraicClosure (w.adicCompletion ℚ) :=
    fun w => IsAlgClosed.lift
  intro x γ hγ
  rw [mem_levelArithmetic_iff] at hγ
  have hloc := isNeat_local hb v (by omega) (hv ▸ hpN) (hv ▸ hp2) hγ
  have had : IsAdelicallyNeat (leftComodule (formMtilde D a)) ιv {v}
      (x⁻¹ * finiteDiagonal R ℚ (gspinHopf D a) γ * x) :=
    IsAdelicallyNeat.of_isNeat (Set.mem_singleton v) hloc
  have had' : IsAdelicallyNeat (leftComodule (formMtilde D a)) ιv {v}
      (finiteDiagonal R ℚ (gspinHopf D a) γ) := by
    have := (isAdelicallyNeat_conj_iff x).mpr had
    simpa [mul_assoc] using this
  exact had'.isNeatPoint_of_finiteDiagonal isFaithful_leftComodule

end Neat

/-! ### Neatness over `ℂ` -/

section NeatComplex

open TauCeti TauCeti.HopfAlgebra TauCeti.AdelicPoints RealLocus.ShimuraComplex RealLocus.Concrete

variable {D : Datum} {a : ℚ} {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ]
  [IsFractionRing R ℚ] {O : Subring (CliffordAlgebra (formMtilde D a))}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition 1.2 (neatness), over `ℂ`**, in the form used by `MainTheorem.lean`
(`IsNeatLevel ℂ K`): a rational point neat over `\overline{ℚ}` is neat over `ℂ`. -/
theorem isNeatLevel_KN_complex [IsIntegralClosure R ℤ ℚ] (hb : OrderBasis D a O ι) {N : ℕ}
    (hN : 3 ≤ N) : IsNeatLevel ℂ (KN D a R O N) := by
  have hQ := isNeatLevel_KN (R := R) hb hN (AlgebraicClosure ℚ)
  intro x γ hγ
  have h := hQ x γ hγ
  let j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  rw [← AlgHom.mapValue_mapValue_ofId j γ]
  intro M'
  rw [LinearMap.GeneralLinearGroup.isNeat_iff]
  intro z hz hfin
  rw [eigenvalueSubgroup_ofLinearEquiv_pointsAction_mapValue M' j] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hinj : Function.Injective (Units.map (j : AlgebraicClosure ℚ →* ℂ)) :=
    Units.map_injective j.toRingHom.injective
  have hwfin : IsOfFinOrder w := by
    rw [← orderOf_pos_iff] at hfin ⊢
    rwa [orderOf_injective _ hinj w] at hfin
  rw [LinearMap.GeneralLinearGroup.isNeat_iff.mp (h M') w hw hwfin, map_one]

end NeatComplex

/-! ### Proposition 1.2 for the order `C(L)` of the coordinate lattice -/

section Prop12

open TauCeti.AdelicPoints RealLocus.ShimuraComplex RealLocus.Concrete HeightOneSpectrum

/-- The local integer rings of `ℚ` are compact (through `𝒪_v ≅ ℤ_p`). -/
theorem compactSpace_adicCompletionIntegers_rat {R : Type} [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] [IsIntegralClosure R ℤ ℚ] (v : HeightOneSpectrum R) :
    CompactSpace (v.adicCompletionIntegers ℚ) := by
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toHomeomorph.symm.compactSpace

variable (D : Datum) (c : Fin D.rank → ℤ) (hc : ∀ i, (c i : ℚ) = D.coefficient i) (a' : ℤ)
  (a : ℚ) (ha' : (a' : ℚ) = a) (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ]
  [IsFractionRing R ℚ] [IsIntegralClosure R ℤ ℚ]

/-- **Proposition 1.2** (gt-short.tex, `prop:KN-neat`) for `𝒪' = C(L)`, `L` the coordinate
lattice of `M̃_a` (integer `dᵢ` and `a`), over any `R` with fraction field `ℚ` and integral
closure of `ℤ` (`R = ℤ` or `𝓞 ℚ`): for `N ≥ 3`, `K(N) ≤ G(𝔸_f)` is open, compact, `e`-stable
and neat (over `ℂ`, Tau Ceti `IsNeatLevel`, as `MainTheorem.lean` uses it). -/
theorem prop_KN_neat (ha : a ≠ 0) {N : ℕ} (hN : 3 ≤ N) :
    IsOpen (KN D a R (cliffLat D c hc a' a ha') N : Set (GAf D a R)) ∧
    IsCompact (KN D a R (cliffLat D c hc a' a ha') N : Set (GAf D a R)) ∧
    (∀ k ∈ KN D a R (cliffLat D c hc a' a ha') N,
      adEAdelic D a R ha k ∈ KN D a R (cliffLat D c hc a' a ha') N) ∧
    IsNeatLevel ℂ (KN D a R (cliffLat D c hc a' a ha') N) := by
  have hN0 : N ≠ 0 := by omega
  have : ∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers ℚ) :=
    compactSpace_adicCompletionIntegers_rat
  exact ⟨isOpen_KN (cliffLatOrderBasis D c hc a' a ha') hN0,
    isCompact_KN (cliffLatOrderBasis D c hc a' a ha') hN0,
    fun k hk => adEAdelic_mem_KN ha (fun o ho => adEC_mem_cliffLat D c hc a' a ha' ha ho) hk,
    isNeatLevel_KN_complex (cliffLatOrderBasis D c hc a' a ha') hN⟩

example : IsIntegralClosure (NumberField.RingOfIntegers ℚ) ℤ ℚ := inferInstance

end Prop12

end RealLocus.LevelN

#print axioms RealLocus.LevelN.adEAdelic_mem_KN
#print axioms RealLocus.LevelN.isOpen_KN
#print axioms RealLocus.LevelN.isCompact_KN
#print axioms RealLocus.LevelN.adK_mem_and_sub_mem
#print axioms RealLocus.LevelN.cliffLatOrderBasis
#print axioms RealLocus.LevelN.adEC_mem_cliffLat
#print axioms RealLocus.LevelN.isFaithful_leftComodule
#print axioms RealLocus.LevelN.eq_one_of_mem_congrOne_of_isOfFinOrder
#print axioms RealLocus.LevelN.isNeat_local
#print axioms RealLocus.LevelN.isNeatLevel_KN
#print axioms RealLocus.LevelN.isNeatLevel_KN_complex
#print axioms RealLocus.LevelN.prop_KN_neat
#print axioms RealLocus.LevelN.KN_cliffLatEven
#print axioms RealLocus.LevelN.adEC_mem_cliffLatEven
