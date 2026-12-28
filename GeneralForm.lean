import FinalTheorem
import LevelOrder

/-!
# Theorem 1.1(2)–(4) for every positive definite rational form (divergence D8)

gt-short.tex §1.1 starts from any positive definite quadratic form `q` on `ℚ^{n-1}` and any
positive integer `a`. `FinalTheorem.gt_short_thm_main_general` is stated for a `Datum`: a diagonal
`q = ∑ dᵢ xᵢ²` with `dᵢ > 0`, and it asks for integers `cᵢ = dᵢ` and `a' = a` (they build the
integral model that black box B2 needs). This file removes these restrictions in two steps.

## Step 1: any diagonal form, any rational `a > 0`

The integers were only used for the integral model of `G` (input of B2). For any `Datum` and any
rational `a`, the lattice spanned by `e₁, e₂, e₃, den(dᵢ) fᵢ, den(a) e` is integral, with form
`yz - (x₀² + ∑ num(dᵢ) den(dᵢ) xᵢ²) + num(a) den(a) t²` (`scaledLatticeData`), and the
construction of `GSpinIntegral.lean` (its `LatticeData` takes any basis of the rational space)
gives an integral model `integralModelRat` for every `Datum` and every `a`. So:

* `mainStatement_holds D a`: Theorem 1.1(2)–(4) (`MainStatement`, the conclusion of
  `gt_short_thm_main_general`) for **every `Datum` and every rational `a > 0`**, with part (4) also
  for every `e`-stable order of `C⁺(M̃)` (the manuscript's hypothesis; `LevelOrder.lean`).

## Step 2: any positive definite form

* `exists_isometryEquiv_int`: every positive definite rational `q` on a finite-dimensional `V` is
  isometric to `∑ cᵢ xᵢ²` with `cᵢ ∈ ℤ_{>0}` (Mathlib's diagonalisation, then rescaling the
  coordinates by the denominators). `datumOfInt c` is the corresponding `Datum`.
* For `q` on `V` the manuscript's spaces are `M_q = ℚ² ⊕ (ℚ ⊕ V)`,
  `Q(y,z,r,w) = yz - (r² + q(w))`, `M̃_q = M_q ⊥ ℚe`, `Q̃(e) = a` (`formMOf`, `formMtildeOf`). An
  isometry `φ : q ≅ q_D` gives the isometry `Ψ = id ⊕ (id ⊕ φ) ⊕ id : M̃_q ≅ M̃_D` (`mtildeIso`),
  with `Ψ e = e` and `Ψ(M_q) = M_D`, and along it:
  - `C(M̃_q) ≅ C(M̃_D)` (`cliffIso`), carrying `C⁺` onto `C⁺` and `Ad(e)` to `Ad(e)`;
  - `GSpin(M̃_q)(ℚ) ≅ GSpin(M̃_D)(ℚ) = G(ℚ)` (`gspinIso`), compatible with the adjoint action on
    vectors and with `g ↦ e g e⁻¹`;
  - `e`-stable orders of `C⁺(M̃_q)` with a `ℤ`-basis go to `e`-stable orders of `C⁺(M̃_D)` with a
    `ℤ`-basis (`EvenOrderBasis.map`), so the levels `K_{𝒪'}(N)` are transported to
    `K_{Ψ(𝒪')}(N)`, to which Proposition 1.2 (`LevelOrder.prop_KN_neat_evenOrder`) and part (4)
    apply.
* `gt_short_thm_main_quadraticForm`: for every positive definite `q` and every rational `a > 0`
  there are `D` (with integer coefficients) and `φ : q ≅ q_D` with all of the above, and
  `MainStatement D a`.

## What is not transported (remaining divergence)

The real domain `𝒟`, `G(𝔸_f)`, `Sh_K(ℂ)`, `σ` and the fixed locus are defined in this project
only for a `Datum` (`RealDomain D a`, `GAf D a R`, `Sh D a R _ K`, `sigmaSh`, `fixSh`); there are
no such objects for a general `q` to transport to. So for general `q` the theorem is stated for
the isometric `Datum` together with the explicit isometry `Ψ` and its effect on the Clifford
algebra, `GSpin(ℚ)`, `Ad(e)` and the orders/levels; the identification of `𝒟_q`,
`G_q(𝔸_f)`, `Sh_K(ℂ)_q`, `σ_q` with those of `D` is by definition (transport of structure along
`Ψ`) and is not a Lean statement.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open TauCeti.AdelicPoints IsDedekindDomain NumberField CliffordAlgebra

set_option linter.unusedSectionVars false

noncomputable section

namespace RealLocus.GeneralForm

open RealLocus.ShimuraComplex RealLocus.Concrete RealLocus.GSpinScheme RealLocus.Rohlfs
open RealLocus.LevelN RealLocus.MainTheorem OrientedPositivePlanes RealLocus.GSpinIntegral
open RealLocus.LevelOrder

/-! ### An integral model for every `Datum` and every rational `a` -/

section IntegralModel

/-- The integer `num(dᵢ) den(dᵢ) = den(dᵢ)² dᵢ`. -/
abbrev intCoeff (D : Datum) (i : Fin D.rank) : ℤ := epsSq (D.coefficient i)

/-- Rescaling the coordinates of the `Fin n` part by `den(dᵢ)` and of `e` by `den(a)`. -/
def scaleEquiv (D : Datum) (a : ℚ) : Lat ℚ D.rank ≃ₗ[ℚ] Mtilde D where
  toFun l := ((l.1.1, (l.1.2.1, fun i => ((D.coefficient i).den : ℚ) * l.1.2.2 i)),
    (a.den : ℚ) * l.2)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' r x := by ext <;> simp <;> ring
  invFun v := ((v.1.1, (v.1.2.1, fun i => ((D.coefficient i).den : ℚ)⁻¹ * v.1.2.2 i)),
    (a.den : ℚ)⁻¹ * v.2)
  left_inv l := by
    have h1 : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
    have h2 : ∀ i, ((D.coefficient i).den : ℚ) ≠ 0 := fun i => by
      exact_mod_cast (D.coefficient i).den_nz
    ext <;> simp [inv_mul_cancel_left₀, h1, h2]
  right_inv v := by
    have h1 : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
    have h2 : ∀ i, ((D.coefficient i).den : ℚ) ≠ 0 := fun i => by
      exact_mod_cast (D.coefficient i).den_nz
    ext <;> simp [mul_inv_cancel_left₀, h1, h2]

/-- The rescaled basis of `M̃_D`. -/
def scaledBasis (D : Datum) (a : ℚ) :
    Module.Basis (Fin (Fintype.card (LatIdx D.rank))) ℚ (Mtilde D) :=
  (latBasisFin ℚ D.rank).map (scaleEquiv D a)

variable {S : Type} [CommRing S] [Algebra S ℚ]

theorem latMap_smul (n : ℕ) (r : S) (l : Lat S n) :
    latMap n (r • l) = algebraMap S ℚ r • latMap n l := by
  ext <;> simp [latMap, Algebra.smul_def]

/-- **The rescaled coordinate lattice** of `M̃_D`: an integral lattice for every `Datum` `D` and
every rational `a`, with form `yz - (x₀² + ∑ num(dᵢ) den(dᵢ) xᵢ²) + num(a) den(a) t²`. -/
def scaledLatticeData (D : Datum) (a : ℚ) :
    LatticeData (formLat S D.rank (intCoeff D) (epsSq a)) (formMtilde D a)
      (latBasisFin S D.rank) (scaledBasis D a) where
  j := (scaleEquiv D a).toLinearMap.toAddMonoidHom.comp (latMap D.rank)
  map_smul r l := by
    change scaleEquiv D a (latMap D.rank (r • l)) =
      algebraMap S ℚ r • scaleEquiv D a (latMap D.rank l)
    rw [latMap_smul, map_smul]
  map_basis i := by
    change scaleEquiv D a (latMap D.rank (latBasisFin S D.rank i)) = scaledBasis D a i
    simp only [scaledBasis, Module.Basis.map_apply, latBasisFin, Module.Basis.reindex_apply,
      latMap_basis]
  map_form l := by
    change formMtilde D a (scaleEquiv D a (latMap D.rank l)) =
      algebraMap S ℚ (formLat S D.rank (intCoeff D) (epsSq a) l)
    simp only [formMtilde_apply, formM_apply, smallForm, formLat, latMap, scaleEquiv,
      QuadraticMap.prod_apply, QuadraticMap.linMulLin_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, QuadraticMap.neg_apply, QuadraticMap.sq_apply,
      QuadraticMap.weightedSumSquares_apply, QuadraticMap.smul_apply, smul_eq_mul,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    simp only [map_add, map_mul, map_neg, map_sum, map_intCast, epsSq_cast]
    have hs : ∀ i, D.coefficient i * (((D.coefficient i).den : ℚ) * algebraMap S ℚ (l.1.2.2 i) *
        (((D.coefficient i).den : ℚ) * algebraMap S ℚ (l.1.2.2 i))) =
        ((D.coefficient i).den : ℚ) ^ 2 * D.coefficient i *
          (algebraMap S ℚ (l.1.2.2 i) * algebraMap S ℚ (l.1.2.2 i)) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => hs i]
    ring

variable (O : Type) [CommRing O] [IsDedekindDomain O] [Algebra O ℚ] [IsFractionRing O ℚ]

/-- **An integral model of `G = GSpin(M̃_a)` for every `Datum` and every rational `a`**, over
`𝒪_{ℚ,∅}` of any Dedekind domain `O` with fraction field `ℚ`: the Hopf algebra of `GSpin` of the
rescaled coordinate lattice, with generic fibre `gspinHopf D a`. No integrality of `dᵢ` or `a`
is assumed (compare `Concrete.integralModel`). -/
def integralModelRat (D : Datum) (a : ℚ) :
    TauCeti.IntegralModel.SIntegerModel O ℚ (gspinHopf D a) ∅ where
  coord := hopf (formLat ((∅ : Set (HeightOneSpectrum O)).integer ℚ) D.rank (intCoeff D)
    (epsSq a)) (latBasisFin _ D.rank)
  finitePresentation := inferInstance
  genericFiberEquiv := genericFiberEquiv (scaledLatticeData D a)

end IntegralModel

/-! ### Theorem 1.1(2)–(4) for every `Datum` and every rational `a > 0` -/

section Main

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

/-- The conclusion of Theorem 1.1(4) for a level `K` (the three conjuncts of part (4) of
`FinalTheorem.gt_short_thm_main_general`). -/
abbrev Part4Conclusion (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K)
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) : Prop :=
  (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
      (_hγ : (T.rohlfs hKe).IsCocycle γ), ((T.rohlfs hKe).twistedFixed γ).Nonempty →
    ∃ e' : Mtilde D, 0 < formMtilde D a e' ∧
      (∀ x : DPlus D a, x ∈ (T.rohlfs hKe).twistedFixed γ ↔
        ContainsVector (realFormMtilde D a) (x : RealDomain D a) (MtildeToReal D e')) ∧
      Nonempty ((T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D)) ∧
  (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
      (hγ : (T.rohlfs hKe).IsCocycle γ) (z : fixSh D a (𝓞 ℚ) K hKe),
    (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈ fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) →
      ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) :
        Set (fixSh D a (𝓞 ℚ) K hKe)) = connectedComponent z) ∧
  (∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
      TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
    ∃ (h : MeetsFix D a (𝓞 ℚ) K hKe (DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1))
      (cl : ((T _ h).rohlfs hKe).H1),
      fixPiece D a (𝓞 ℚ) K hKe (T _ h) cl =
        Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc))

/-- **Theorem 1.1 (2)–(4) of `gt-short`** for the data `(D, a)`: the conclusion of
`FinalTheorem.gt_short_thm_main_general` for every compact open neat `e`-stable level `K`, with
part (4) both for `K ⊆ K_O(N)`, `O` an order of `C(M̃)` with a `ℤ`-basis, and for `K ⊆ K_{𝒪'}(N)`,
`𝒪'` an `e`-stable order of `C⁺(M̃)` with a `ℤ`-basis (the manuscript's hypothesis), `N ≥ 3`. -/
abbrev MainStatement : Prop :=
  ∀ (K : Subgroup (GAf D a (𝓞 ℚ))) (_hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ))))
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) (_hneat : IsPinkNeat K ∨ IsNeatLevel ℂ K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K),
    -- `Sh_K(ℂ)^σ`
    let Fix : Set (Sh D a (𝓞 ℚ) (ha0 a) K) := fixSh D a (𝓞 ℚ) K hKe
    -- `Φ : Γ \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, `Γ = Spin_M(ℚ) ∩ K`
    let Φ := spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc
    -- Theorem 1.1(2)
    ((Set.range Φ).Nonempty ∧ Topology.IsEmbedding Φ ∧ Set.range Φ ⊆ Fix ∧
      ∀ z : Fix, (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈ Set.range Φ →
        ((↑) ⁻¹' Set.range Φ : Set Fix) = connectedComponent z) ∧
    -- Theorem 1.1(3)
    (Nonempty (∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
        TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)) ∧
      ∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
          TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
        Fix = ⋃ (j : CompIndex D a (𝓞 ℚ) (ha0 a) K) (h : MeetsFix D a (𝓞 ℚ) K hKe j),
                ⋃ cl : ((T j h).rohlfs hKe).H1, fixPiece D a (𝓞 ℚ) K hKe (T j h) cl ∧
        Pairwise (fun s s' : (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j},
            ((T j.1 j.2).rohlfs hKe).H1) =>
          Disjoint (fixPiece D a (𝓞 ℚ) K hKe (T s.1.1 s.1.2) s.2)
            (fixPiece D a (𝓞 ℚ) K hKe (T s'.1.1 s'.1.2) s'.2)) ∧
        Finite {j // MeetsFix D a (𝓞 ℚ) K hKe j} ∧
        (∀ j h, Finite ((T j h).rohlfs hKe).H1) ∧
        Finite (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j}, ((T j.1 j.2).rohlfs hKe).H1) ∧
        (∀ j h (cl : ((T j h).rohlfs hKe).H1),
          IsClopen ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (T j h) cl : Set Fix)) ∧
        (∀ j h (γ : gammaG D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j))
            (hγ : ((T j h).rohlfs hKe).IsCocycle γ),
          Topology.IsEmbedding (fun p => chart D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)
            (((T j h).rohlfs hKe).pieceMap γ p)) ∧
          Set.range (fun p => chart D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j)
            (((T j h).rohlfs hKe).pieceMap γ p)) =
            fixPiece D a (𝓞 ℚ) K hKe (T j h) (Quotient.mk _ ⟨γ, hγ⟩))) ∧
    -- Lemma 3.3 for `Γ_{g,γ}` (torsion free, free, properly discontinuous)
    (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g),
      (∀ δ : (T.rohlfs hKe).twistedCentralizer γ, IsOfFinOrder δ → δ = 1) ∧
      (∀ (δ : (T.rohlfs hKe).twistedCentralizer γ) (x : (T.rohlfs hKe).twistedFixed γ),
        δ • x = x → δ = 1) ∧
      ProperlyDiscontinuousSMul ((T.rohlfs hKe).twistedCentralizer γ)
        ((T.rohlfs hKe).twistedFixed γ)) ∧
    -- Theorem 1.1(4), for `K ⊆ K_O(N)`, `O` an order of `C(M̃)`, `N ≥ 3`
    (∀ {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB]
        [DecidableEq ιB], OrderBasis D a O ιB → ∀ {N : ℕ}, 3 ≤ N →
        K ≤ KN D a (𝓞 ℚ) O N → Part4Conclusion D a K hKe hKc) ∧
    -- Theorem 1.1(4), for `K ⊆ K_{𝒪'}(N)`, `𝒪'` an `e`-stable order of `C⁺(M̃)`, `N ≥ 3`
    (∀ {O : Subring (CliffordAlgebra (formMtilde D a))} {ι : Type} [Fintype ι],
        EvenOrderBasis (formMtilde D a) O ι → (∀ o ∈ O, adEC D (ha0 a).ne' o ∈ O) →
        ∀ {N : ℕ}, 3 ≤ N → K ≤ KN D a (𝓞 ℚ) O N → Part4Conclusion D a K hKe hKc)

/-- **Theorem 1.1 (2)–(4) of `gt-short` for every `Datum` and every rational `a > 0`** (any
diagonal positive definite `q`, no integrality of the coefficients or of `a`). Black boxes: B1
(finite `H¹`) and B2 (finitely many `j`, through `integralModelRat`). The proof is that of
`FinalTheorem.gt_short_thm_main_general`, with the integral model `integralModelRat`, and part (4)
for orders of `C⁺(M̃)` through `LevelOrder.le_KN_orderE`. -/
theorem mainStatement_holds : MainStatement D a := by
  intro K hKo hKc hneat hKe Fix Φ
  replace hneat : IsNeatLevel ℂ K := hneat.elim IsPinkNeat.isNeatLevel_complex id
  have hP : ProperlyDiscontinuousLevel D a (𝓞 ℚ) K :=
    ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers D a K hKc
  have h2 := main_component_spin hKe ringOfIntegers_hR hneat hP hKo hKc
  have hne : (Set.range Φ).Nonempty := ⟨_, Quotient.mk _ (hyperboloidBasepoint D), rfl⟩
  have hH1 : ∀ {g : GAf D a (𝓞 ℚ)} (T : TwistDatum D a (𝓞 ℚ) K g),
      Finite (T.rohlfs hKe).H1 := fun {g} T =>
    letI : MulAction (GPlusQ D a (ha0 a).ne' ⊓
        K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp (diagQ D a (𝓞 ℚ))) : Subgroup (G D a))
        (DPlus D a) := instMulActionGammaG D a (𝓞 ℚ) K g
    H1Finite.finite_h1_gammaG (ha0 a) K hKc hKo g (T.rohlfs hKe) T.cocycle (fun _ => rfl)
  have hrange : Set.range Φ = fixPiece D a (𝓞 ℚ) K hKe (trivialDatum D a (𝓞 ℚ) K)
      (Quotient.mk _ ⟨1, trivialDatum_isCocycle_one hKe⟩) := by
    rw [← range_componentMap_eq_fixPiece, ← range_hyperbolicComponentMap]
    show Set.range (hyperbolicComponentMap D a (𝓞 ℚ) K hKe ∘ _) = _
    rw [Set.range_comp, Homeomorph.range_coe, Set.image_univ]
  have hfinJ : Finite {j // MeetsFix D a (𝓞 ℚ) K hKe j} :=
    finite_meetsFix_of_integralModel hKe (integralModelRat (𝓞 ℚ) D a) hKo
  have h4 : ∀ {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB]
      [DecidableEq ιB], OrderBasis D a O ιB → ∀ {N : ℕ}, 3 ≤ N →
      K ≤ KN D a (𝓞 ℚ) O N → Part4Conclusion D a K hKe hKc := by
    intro O ιB _ _ hb N hN hKN
    refine ⟨fun g T γ hγ hne' => twistedFixed_hyperbolic hb hN hKN hKe T γ hγ hne',
      fun g T γ hγ z hz => fixPiece_eq_connectedComponent hb hN hKN hKe hneat hP hKo T γ hγ z hz,
      fun T => ?_⟩
    -- the image of `Φ` is the piece of the identity component containing one of its points
    obtain ⟨_, p, rfl⟩ := hne
    have hzF : Φ p ∈ fixSh D a (𝓞 ℚ) K hKe := h2.2.1 ⟨p, rfl⟩
    have hz := (Set.ext_iff.mp (fixSh_eq_iUnion hKe hneat hP T) (Φ p)).mp hzF
    simp only [Set.mem_iUnion] at hz
    obtain ⟨j, h, cl, hzc⟩ := hz
    have hj : j = DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1 := by
      by_contra hjj
      have h1 : Φ p ∈ Set.range (chart D a (𝓞 ℚ) K 1) := by
        refine fixPiece_subset_range hKe (trivialDatum D a (𝓞 ℚ) K)
          (Quotient.mk _ ⟨1, trivialDatum_isCocycle_one hKe⟩) ?_
        rw [← hrange]
        exact ⟨p, rfl⟩
      rw [range_chart_eq] at h1
      exact Set.disjoint_left.mp (disjoint_range_chart_compRep D a (𝓞 ℚ) K hjj)
        (fixPiece_subset_range hKe (T j h) cl hzc) h1
    subst hj
    refine ⟨h, cl, ?_⟩
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := Quotient.exists_rep cl
    refine FinalTheorem.eq_of_preimage_coe_eq (fixPiece_subset_fixSh hKe _ _) h2.2.1 ?_
    exact (fixPiece_eq_connectedComponent hb hN hKN hKe hneat hP hKo (T _ h) γ hγ ⟨_, hzF⟩
      hzc).trans (h2.2.2 ⟨_, hzF⟩ ⟨p, rfl⟩).symm
  refine ⟨⟨hne, h2⟩,
    ⟨⟨fun j h => (exists_twistDatum_of_meetsFix hKe hneat hP h).some⟩, fun T => ?_⟩,
    fun g T γ => FinalTheorem.twistedCentralizer_torsionFree_free_properlyDiscontinuous hKe
      hneat hP T γ, h4, ?_⟩
  · have : ∀ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j}, Finite ((T j.1 j.2).rohlfs hKe).H1 :=
      fun j => hH1 (T j.1 j.2)
    exact ⟨fixSh_eq_iUnion hKe hneat hP T, pairwise_disjoint_fixPiece hKe hneat hP T, hfinJ,
      fun j h => hH1 (T j h), inferInstance,
      fun j h cl => isClopen_fixPiece hKe hneat hP hKo (T j h) cl,
      fun j h γ hγ => ⟨isEmbedding_chart_pieceMap hKe hneat hP hKo (T j h) γ,
        range_chart_pieceMap hKe (T j h) γ hγ⟩⟩
  · intro O ι _ hb hOe N hN hKN
    classical
    exact h4 (orderBasisE (ha0 a).ne' hOe hb) hN (le_KN_orderE (ha0 a).ne' hOe hb hKN)

end Main

/-! ### Diagonalising a positive definite form over `ℤ_{>0}` -/

section Diagonal

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Rescaling the coordinates of `∑ wᵢ xᵢ²` by `den(wᵢ)⁻¹` gives `∑ num(wᵢ) den(wᵢ) xᵢ²`. -/
def scaleIsometry {m : ℕ} (w : Fin m → ℚ) :
    (QuadraticMap.weightedSumSquares ℚ w).IsometryEquiv
      (QuadraticMap.weightedSumSquares ℚ (fun i => ((epsSq (w i) : ℤ) : ℚ))) where
  toLinearEquiv := LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfNeZero ℚ ℚ (((w i).den : ℚ)⁻¹) (by
      have : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (w i).den_nz
      exact inv_ne_zero this)
  map_app' x := by
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((w i).den : ℚ) ≠ 0 := by exact_mod_cast (w i).den_nz
    change ((epsSq (w i) : ℤ) : ℚ) * ((((w i).den : ℚ)⁻¹ * x i) * (((w i).den : ℚ)⁻¹ * x i)) =
      w i * (x i * x i)
    rw [epsSq_cast]
    field_simp

/-- **Every positive definite rational quadratic form is isometric to a diagonal form with
positive integer coefficients** (D8, first half): `q ≅ ∑ cᵢ xᵢ²` on `ℚ^{dim V}`, `cᵢ ∈ ℤ_{>0}`. -/
theorem exists_isometryEquiv_int (q : QuadraticForm ℚ V) (hq : q.PosDef) :
    ∃ c : Fin (Module.finrank ℚ V) → ℤ, (∀ i, 0 < c i) ∧
      Nonempty (q.IsometryEquiv (QuadraticMap.weightedSumSquares ℚ (fun i => (c i : ℚ)))) := by
  obtain ⟨w, ⟨φ⟩⟩ := q.equivalent_weightedSumSquares
  have hw : ∀ i, 0 < w i := by
    intro i
    have hne : φ.symm (Pi.single i 1) ≠ 0 := by
      intro h
      have h' : φ.symm.toLinearEquiv (Pi.single i (1 : ℚ)) = φ.symm.toLinearEquiv 0 := by
        rw [map_zero]; exact h
      have := congrFun (φ.symm.toLinearEquiv.injective h') i
      simp at this
    have h1 := hq _ hne
    rw [φ.symm.map_app] at h1
    simpa [QuadraticMap.weightedSumSquares_apply, Pi.single_apply] using h1
  refine ⟨fun i => epsSq (w i), fun i => ?_, ⟨φ.trans (scaleIsometry w)⟩⟩
  have : (0 : ℚ) < ((epsSq (w i) : ℤ) : ℚ) := by
    rw [epsSq_cast]
    have : (0 : ℚ) < (w i).den := by exact_mod_cast (w i).den_pos
    exact mul_pos (by positivity) (hw i)
  exact_mod_cast this

/-- The `Datum` with positive integer coefficients `cᵢ`. -/
def datumOfInt {m : ℕ} (c : Fin m → ℤ) (hc : ∀ i, 0 < c i) : Datum where
  rank := m
  coefficient i := c i
  positive i := by exact_mod_cast hc i

theorem smallForm_datumOfInt {m : ℕ} (c : Fin m → ℤ) (hc : ∀ i, 0 < c i) :
    smallForm (datumOfInt c hc) = QuadraticMap.weightedSumSquares ℚ (fun i => (c i : ℚ)) := rfl

end Diagonal

/-! ### Transport along an isometry -/

section Transport

variable {R : Type*} [CommRing R] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
  [AddCommGroup V₂] [Module R V₂] {Q₁ : QuadraticForm R V₁} {Q₂ : QuadraticForm R V₂}
  (f : Q₁.IsometryEquiv Q₂)

theorem equivOfIsometry_ι (v : V₁) : equivOfIsometry f (ι Q₁ v) = ι Q₂ (f v) := by
  rw [equivOfIsometry_apply, map_apply_ι]
  rfl

theorem equivOfIsometry_mem_evenOdd_zero {x : CliffordAlgebra Q₁} (hx : x ∈ evenOdd Q₁ 0) :
    equivOfIsometry f x ∈ evenOdd Q₂ 0 := by
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [AlgEquiv.commutes]
    exact SetLike.algebraMap_mem_graded _ _
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    rw [map_mul, map_mul, equivOfIsometry_ι, equivOfIsometry_ι]
    have := evenOdd_mul_le Q₂ 0 0
      (Submodule.mul_mem_mul (ι_mul_ι_mem_evenOdd_zero Q₂ (f m₁) (f m₂)) ih)
    rwa [add_zero] at this

theorem equivOfIsometry_mem_even {x : CliffordAlgebra Q₁} (hx : x ∈ even Q₁) :
    equivOfIsometry f x ∈ even Q₂ := by
  have h : x ∈ evenOdd Q₁ 0 := by rw [← even_toSubmodule]; exact hx
  have h' := equivOfIsometry_mem_evenOdd_zero f h
  rw [← even_toSubmodule] at h'
  exact h'

/-- `C⁺` is carried onto `C⁺`. -/
theorem equivOfIsometry_mem_even_iff (x : CliffordAlgebra Q₁) :
    equivOfIsometry f x ∈ even Q₂ ↔ x ∈ even Q₁ := by
  refine ⟨fun h => ?_, equivOfIsometry_mem_even f⟩
  have := equivOfIsometry_mem_even f.symm h
  rwa [← equivOfIsometry_symm, AlgEquiv.symm_apply_apply] at this

theorem preservesVectors_map {u : (CliffordAlgebra Q₁)ˣ} (hu : PreservesVectors Q₁ u) :
    PreservesVectors Q₂ (Units.mapEquiv (equivOfIsometry f).toMulEquiv u) := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨u', hu'⟩ := hu (ι Q₁ (f.symm w)) ⟨_, rfl⟩
  refine ⟨f u', ?_⟩
  have hw : ι Q₂ w = equivOfIsometry f (ι Q₁ (f.symm w)) := by
    rw [equivOfIsometry_ι]
    congr 1
    exact (f.toLinearEquiv.apply_symm_apply w).symm
  change ι Q₂ (f u') = equivOfIsometry f (u : CliffordAlgebra Q₁) * ι Q₂ w *
    equivOfIsometry f ((u⁻¹ : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁)
  rw [hw, ← map_mul, ← map_mul, ← equivOfIsometry_ι]
  congr 1

theorem mapEquiv_mem_GSpin {g : (CliffordAlgebra Q₁)ˣ} (hg : g ∈ RealLocus.GSpin Q₁) :
    Units.mapEquiv (equivOfIsometry f).toMulEquiv g ∈ RealLocus.GSpin Q₂ := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  refine ⟨equivOfIsometry_mem_even f h1, ?_, preservesVectors_map f h3, ?_⟩
  · rw [← map_inv]
    exact equivOfIsometry_mem_even f h2
  · rw [← map_inv]
    exact preservesVectors_map f h4

/-- **`GSpin(Q₁) ≅ GSpin(Q₂)`** along an isometry, through `C(Q₁) ≅ C(Q₂)`. -/
def gspinEquivOfIsometry : RealLocus.GSpin Q₁ ≃* RealLocus.GSpin Q₂ where
  toFun g := ⟨Units.mapEquiv (equivOfIsometry f).toMulEquiv g, mapEquiv_mem_GSpin f g.2⟩
  invFun g := ⟨Units.mapEquiv (equivOfIsometry f.symm).toMulEquiv g,
    mapEquiv_mem_GSpin f.symm g.2⟩
  left_inv g := Subtype.ext (Units.ext ((equivOfIsometry f).symm_apply_apply _))
  right_inv g := Subtype.ext (Units.ext ((equivOfIsometry f).apply_symm_apply _))
  map_mul' g h := Subtype.ext (map_mul _ _ _)

theorem coe_gspinEquivOfIsometry (g : RealLocus.GSpin Q₁) :
    (((gspinEquivOfIsometry f g : RealLocus.GSpin Q₂) : (CliffordAlgebra Q₂)ˣ) :
      CliffordAlgebra Q₂) =
      equivOfIsometry f ((g : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁) := rfl

/-- The adjoint action on vectors is transported: `Ad(Ψ g)(Ψ v) = Ψ(Ad(g) v)`. -/
theorem cliffordAdjoint_gspinEquivOfIsometry (g : RealLocus.GSpin Q₁) (x : CliffordAlgebra Q₁) :
    cliffordAdjoint Q₂ (gspinEquivOfIsometry f g : (CliffordAlgebra Q₂)ˣ)
        (equivOfIsometry f x) =
      equivOfIsometry f (cliffordAdjoint Q₁ (g : (CliffordAlgebra Q₁)ˣ) x) := by
  simp only [cliffordAdjoint, map_mul]
  rfl

end Transport

/-! ### The spaces `M_q`, `M̃_q` of a general form and the isometry with a `Datum` -/

section Spaces

variable {V : Type} [AddCommGroup V] [Module ℚ V] (q : QuadraticForm ℚ V)

/-- `M_q = ℚ² ⊕ (ℚ ⊕ V)`. -/
abbrev MOf (V : Type) [AddCommGroup V] [Module ℚ V] := (ℚ × ℚ) × (ℚ × V)

/-- `Q(y, z, r, w) = yz - (r² + q(w))` on `M_q`. -/
def formMOf : QuadraticForm ℚ (MOf V) :=
  hypYZ.prod (-((QuadraticMap.sq : QuadraticForm ℚ ℚ).prod q))

/-- `Q̃(m, t) = Q(m) + a t²` on `M̃_q = M_q ⊥ ℚ e`. -/
abbrev formMtildeOf (a : ℚ) : QuadraticForm ℚ (MOf V × ℚ) := Grading.Qt (formMOf q) a

/-- `e = (0, 1) ∈ M̃_q`. -/
def eOf (V : Type) [AddCommGroup V] [Module ℚ V] : MOf V × ℚ := (0, 1)

variable {q}

/-- An isometry `Q₁ ≅ Q₂` is an isometry `-Q₁ ≅ -Q₂`. -/
def negIsometryEquiv {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup W₂]
    [Module ℚ W₂] {Q₁ : QuadraticForm ℚ W₁} {Q₂ : QuadraticForm ℚ W₂}
    (f : Q₁.IsometryEquiv Q₂) : (-Q₁).IsometryEquiv (-Q₂) where
  toLinearEquiv := f.toLinearEquiv
  map_app' x := by
    simp only [QuadraticMap.neg_apply, neg_inj]
    exact f.map_app x

variable {D : Datum} (φ : q.IsometryEquiv (smallForm D)) (a : ℚ)

/-- **`Ψ = id ⊕ (id ⊕ φ) ⊕ id : M̃_q ≅ M̃_D`**, the isometry induced by `φ : q ≅ q_D`. -/
def mtildeIso : (formMtildeOf q a).IsometryEquiv (formMtilde D a) :=
  ((QuadraticMap.IsometryEquiv.refl hypYZ).prod
    (negIsometryEquiv ((QuadraticMap.IsometryEquiv.refl _).prod φ))).prod
    (QuadraticMap.IsometryEquiv.refl _)

theorem mtildeIso_apply (v : MOf V × ℚ) :
    mtildeIso φ a v = ((v.1.1, (v.1.2.1, φ v.1.2.2)), v.2) := rfl

/-- `Ψ` is an isometry. -/
theorem mtildeIso_map_app (v : MOf V × ℚ) :
    formMtilde D a (mtildeIso φ a v) = formMtildeOf q a v :=
  (mtildeIso φ a).map_app v

/-- `Ψ e = e`. -/
theorem mtildeIso_eOf : mtildeIso φ a (eOf V) = e D := by
  rw [mtildeIso_apply]
  simp only [eOf, e, Prod.fst_zero, Prod.snd_zero, map_zero]
  rfl

/-- `Ψ(M_q) = M_D`: `Ψ(m, 0) = (Ψ_M m, 0)`. -/
theorem mtildeIso_inl (m : MOf V) :
    mtildeIso φ a (m, 0) = ((m.1, (m.2.1, φ m.2.2)), 0) := rfl

/-- `C(M̃_q) ≅ C(M̃_D)`. -/
def cliffIso : CliffordAlgebra (formMtildeOf q a) ≃ₐ[ℚ] CliffordAlgebra (formMtilde D a) :=
  equivOfIsometry (mtildeIso φ a)

/-- `Ψ(e) = e` in the Clifford algebras. -/
theorem cliffIso_eC : cliffIso φ a (Grading.eC (formMOf q) a) = eCM D a := by
  rw [cliffIso, Grading.eC, equivOfIsometry_ι]
  exact congrArg (ι (formMtilde D a)) (mtildeIso_eOf φ a)

/-- `e y = Ad(e)(y) e` in `C(M ⊥ ⟨a⟩)`. -/
theorem eC_mul_gen {W : Type} [AddCommGroup W] [Module ℚ W] (Q₀ : QuadraticForm ℚ W) {b : ℚ}
    (hb : b ≠ 0) (y : CliffordAlgebra (Grading.Qt Q₀ b)) :
    Grading.eC Q₀ b * y = Grading.adE Q₀ hb y * Grading.eC Q₀ b := by
  show _ = (Grading.eU Q₀ hb : CliffordAlgebra (Grading.Qt Q₀ b)) * y *
    ((Grading.eU Q₀ hb)⁻¹ : (CliffordAlgebra (Grading.Qt Q₀ b))ˣ) * Grading.eC Q₀ b
  rw [← Grading.coe_eU Q₀ hb, Units.inv_mul_cancel_right]

/-- **`Ad(e)` is transported**: `Ψ(e x e⁻¹) = e Ψ(x) e⁻¹`. -/
theorem cliffIso_adE (ha : a ≠ 0) (x : CliffordAlgebra (formMtildeOf q a)) :
    cliffIso φ a (Grading.adE (formMOf q) ha x) = adEC D ha (cliffIso φ a x) := by
  have h1 := congrArg (cliffIso φ a) (eC_mul_gen (formMOf q) ha x)
  rw [map_mul, map_mul, cliffIso_eC, eCM_mul ha] at h1
  have h2 := congrArg (· * eCM D a) h1
  simp only [mul_assoc, eCM_mul_eCM, ← Algebra.commutes, ← Algebra.smul_def] at h2
  exact (smul_right_injective _ ha h2).symm

/-- **`GSpin(M̃_q)(ℚ) ≅ G(ℚ) = GSpin(M̃_D)(ℚ)`.** -/
def gspinIso : RealLocus.GSpin (formMtildeOf q a) ≃* G D a :=
  gspinEquivOfIsometry (mtildeIso φ a)

/-- `g ↦ e g e⁻¹` is transported. -/
theorem gspinIso_conjE (ha : a ≠ 0) (g : RealLocus.GSpin (formMtildeOf q a)) :
    gspinIso φ a (Grading.conjEHom (formMOf q) ha g) = conjEG D ha (gspinIso φ a g) := by
  apply Subtype.ext
  apply Units.ext
  show cliffIso φ a (Grading.adE (formMOf q) ha
      ((g : (CliffordAlgebra (formMtildeOf q a))ˣ) : CliffordAlgebra (formMtildeOf q a))) =
    adEC D ha (cliffIso φ a
      ((g : (CliffordAlgebra (formMtildeOf q a))ˣ) : CliffordAlgebra (formMtildeOf q a)))
  exact cliffIso_adE φ a ha _

/-! #### Orders and levels -/

/-- The image of an `e`-stable order of `C⁺(M̃_q)` with a `ℤ`-basis is an order of `C⁺(M̃_D)` with
a `ℤ`-basis. -/
def evenOddIso : evenOdd (formMtildeOf q a) 0 ≃ₗ[ℚ] evenOdd (formMtilde D a) 0 where
  toFun x := ⟨cliffIso φ a x, equivOfIsometry_mem_evenOdd_zero _ x.2⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := Subtype.ext (map_smul _ _ _)
  invFun y := ⟨(cliffIso φ a).symm y, equivOfIsometry_mem_evenOdd_zero (mtildeIso φ a).symm y.2⟩
  left_inv x := Subtype.ext ((cliffIso φ a).symm_apply_apply _)
  right_inv y := Subtype.ext ((cliffIso φ a).apply_symm_apply _)

/-- The transported subring `Ψ(𝒪')`. -/
abbrev mapOrder (O : Subring (CliffordAlgebra (formMtildeOf q a))) :
    Subring (CliffordAlgebra (formMtilde D a)) :=
  O.map (cliffIso φ a : CliffordAlgebra (formMtildeOf q a) →+* CliffordAlgebra (formMtilde D a))

/-- **Orders of `C⁺` with a `ℤ`-basis are transported.** -/
def EvenOrderBasis.map {O : Subring (CliffordAlgebra (formMtildeOf q a))} {ι : Type} [Fintype ι]
    (hb : EvenOrderBasis (formMtildeOf q a) O ι) :
    EvenOrderBasis (formMtilde D a) (mapOrder φ a O) ι where
  basis := hb.basis.map (evenOddIso φ a)
  le_even o ho := by
    obtain ⟨o', ho', rfl⟩ := Subring.mem_map.mp ho
    exact equivOfIsometry_mem_evenOdd_zero _ (hb.le_even o' ho')
  basis_mem i := Subring.mem_map.mpr ⟨_, hb.basis_mem i, rfl⟩
  repr_int o ho i := by
    obtain ⟨o', ho', rfl⟩ := Subring.mem_map.mp ho
    obtain ⟨n, hn⟩ := hb.repr_int o' ho' i
    refine ⟨n, ?_⟩
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
    convert hn using 3
    exact Subtype.ext ((cliffIso φ a).symm_apply_apply o')

/-- **`e`-stability is transported.** -/
theorem mapOrder_eStable (ha : a ≠ 0) {O : Subring (CliffordAlgebra (formMtildeOf q a))}
    (hOe : ∀ o ∈ O, Grading.adE (formMOf q) ha o ∈ O) :
    ∀ o ∈ mapOrder φ a O, adEC D ha o ∈ mapOrder φ a O := by
  intro o ho
  obtain ⟨o', ho', rfl⟩ := Subring.mem_map.mp ho
  refine Subring.mem_map.mpr ⟨_, hOe o' ho', ?_⟩
  exact cliffIso_adE φ a ha o'

end Spaces

/-- **Levels are transported** (Proposition 1.2 for `K_{Ψ(𝒪')}(N)`). -/
theorem transport_level {V : Type} [AddCommGroup V] [Module ℚ V] {q : QuadraticForm ℚ V}
    {D : Datum} (φ : q.IsometryEquiv (smallForm D)) (a : ℚ) [Fact (0 < a)]
    {O : Subring (CliffordAlgebra (formMtildeOf q a))} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hb : EvenOrderBasis (formMtildeOf q a) O ι)
    (hOe : ∀ o ∈ O, Grading.adE (formMOf q) (ha0 a).ne' o ∈ O) :
    Nonempty (EvenOrderBasis (formMtilde D a) (mapOrder φ a O) ι) ∧
    (∀ o ∈ mapOrder φ a O, adEC D (ha0 a).ne' o ∈ mapOrder φ a O) ∧
    ∀ {N : ℕ}, 3 ≤ N →
      IsOpen (KN D a (𝓞 ℚ) (mapOrder φ a O) N : Set (GAf D a (𝓞 ℚ))) ∧
      IsCompact (KN D a (𝓞 ℚ) (mapOrder φ a O) N : Set (GAf D a (𝓞 ℚ))) ∧
      (KN D a (𝓞 ℚ) (mapOrder φ a O) N).map (adEAdelic D a (𝓞 ℚ) (ha0 a).ne') =
        KN D a (𝓞 ℚ) (mapOrder φ a O) N ∧
      IsPinkNeat (KN D a (𝓞 ℚ) (mapOrder φ a O) N) := by
  have hb' := EvenOrderBasis.map φ a hb
  have hOe' := mapOrder_eStable φ a (ha0 a).ne' hOe
  refine ⟨⟨hb'⟩, hOe', fun {N} hN => ?_⟩
  obtain ⟨-, -, hO, hC, -, hmap, hpink, -⟩ :=
    prop_KN_neat_evenOrder (R := 𝓞 ℚ) (ha0 a).ne' hb' hOe' hN
  exact ⟨hO, hC, hmap, hpink⟩

/-! ### The theorem for a general positive definite form -/

section GeneralForm

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- **Theorem 1.1 (2)–(4) of `gt-short` for an arbitrary positive definite rational quadratic
form `q`** on a finite-dimensional `V` (any rational `a > 0`), stated through an isometric
`Datum`: there are positive integers `cᵢ` (so `D = datumOfInt c`, `q_D = ∑ cᵢ xᵢ²`) and an
isometry `φ : q ≅ q_D` such that

* `Ψ = mtildeIso φ a : M̃_q ≅ M̃_D` is an isometry with `Ψ e = e`, `Ψ(m, 0) = (Ψ_M m, 0)`;
* `Ψ : C(M̃_q) ≅ C(M̃_D)` carries `C⁺` onto `C⁺` and `Ad(e)` to `Ad(e)`;
* `Ψ : GSpin(M̃_q)(ℚ) ≅ G(ℚ)` is the restriction of `Ψ` on Clifford algebras, compatible with the
  adjoint action and with `g ↦ e g e⁻¹`;
* every `e`-stable order `𝒪'` of `C⁺(M̃_q)` with a `ℤ`-basis goes to an `e`-stable order
  `Ψ(𝒪')` of `C⁺(M̃_D)` with a `ℤ`-basis, so the level `K_{𝒪'}(N)` of the manuscript is
  `K_{Ψ(𝒪')}(N)`, which is open, compact, `e`-stable and Pink-neat for `N ≥ 3`;
* `MainStatement D a`: Theorem 1.1(2)–(4) for `(D, a)`, part (4) for all such levels.

Black boxes: B1, B2 (through `mainStatement_holds`). -/
theorem gt_short_thm_main_quadraticForm (q : QuadraticForm ℚ V) (hq : q.PosDef) (a : ℚ)
    [Fact (0 < a)] :
    ∃ (c : Fin (Module.finrank ℚ V) → ℤ) (hc : ∀ i, 0 < c i)
      (φ : q.IsometryEquiv (smallForm (datumOfInt c hc))),
      let D := datumOfInt c hc
      let Ψ := mtildeIso φ a
      -- `Ψ : M̃_q ≅ M̃_D`, `Ψ e = e`, `Ψ(M_q) = M_D`
      ((∀ v, formMtilde D a (Ψ v) = formMtildeOf q a v) ∧ Ψ (eOf V) = e D ∧
        ∀ m : MOf V, Ψ (m, 0) = ((m.1, (m.2.1, φ m.2.2)), 0)) ∧
      -- `C(M̃_q) ≅ C(M̃_D)`, `C⁺ ↔ C⁺`, `Ad(e) ↔ Ad(e)`
      ((∀ x, cliffIso φ a x ∈ even (formMtilde D a) ↔ x ∈ even (formMtildeOf q a)) ∧
        ∀ x, cliffIso φ a (Grading.adE (formMOf q) (ha0 a).ne' x) =
          adEC D (ha0 a).ne' (cliffIso φ a x)) ∧
      -- `GSpin(M̃_q)(ℚ) ≅ G(ℚ)`
      ((∀ g, (((gspinIso φ a g : G D a) : (CliffordAlgebra (formMtilde D a))ˣ) :
          CliffordAlgebra (formMtilde D a)) =
          cliffIso φ a ((g : (CliffordAlgebra (formMtildeOf q a))ˣ) :
            CliffordAlgebra (formMtildeOf q a))) ∧
        (∀ g x, cliffordAdjoint (formMtilde D a) (gspinIso φ a g : (CliffordAlgebra (formMtilde D a))ˣ)
            (cliffIso φ a x) =
          cliffIso φ a (cliffordAdjoint (formMtildeOf q a) (g : (CliffordAlgebra (formMtildeOf q a))ˣ) x)) ∧
        ∀ g, gspinIso φ a (Grading.conjEHom (formMOf q) (ha0 a).ne' g) =
          conjEG D (ha0 a).ne' (gspinIso φ a g)) ∧
      -- orders and levels (Proposition 1.2 for the transported level)
      (∀ {O : Subring (CliffordAlgebra (formMtildeOf q a))} {ι : Type} [Fintype ι]
          [DecidableEq ι], EvenOrderBasis (formMtildeOf q a) O ι →
          (∀ o ∈ O, Grading.adE (formMOf q) (ha0 a).ne' o ∈ O) →
        Nonempty (EvenOrderBasis (formMtilde D a) (mapOrder φ a O) ι) ∧
        (∀ o ∈ mapOrder φ a O, adEC D (ha0 a).ne' o ∈ mapOrder φ a O) ∧
        ∀ {N : ℕ}, 3 ≤ N →
          IsOpen (KN D a (𝓞 ℚ) (mapOrder φ a O) N : Set (GAf D a (𝓞 ℚ))) ∧
          IsCompact (KN D a (𝓞 ℚ) (mapOrder φ a O) N : Set (GAf D a (𝓞 ℚ))) ∧
          (KN D a (𝓞 ℚ) (mapOrder φ a O) N).map (adEAdelic D a (𝓞 ℚ) (ha0 a).ne') =
            KN D a (𝓞 ℚ) (mapOrder φ a O) N ∧
          IsPinkNeat (KN D a (𝓞 ℚ) (mapOrder φ a O) N)) ∧
      -- Theorem 1.1(2)–(4)
      MainStatement D a := by
  obtain ⟨c, hc, ⟨φ₀⟩⟩ := exists_isometryEquiv_int q hq
  let φ : q.IsometryEquiv (smallForm (datumOfInt c hc)) := φ₀
  refine ⟨c, hc, φ, ?_⟩
  intro D Ψ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun v => mtildeIso_map_app φ a v, mtildeIso_eOf φ a, fun m => mtildeIso_inl φ a m⟩
  · exact ⟨fun x => equivOfIsometry_mem_even_iff (mtildeIso φ a) x,
      fun x => cliffIso_adE φ a (ha0 a).ne' x⟩
  · exact ⟨fun g => coe_gspinEquivOfIsometry (mtildeIso φ a) g,
      fun g x => cliffordAdjoint_gspinEquivOfIsometry (mtildeIso φ a) g x,
      fun g => gspinIso_conjE φ a (ha0 a).ne' g⟩
  · intro O ι _ _ hb hOe
    exact transport_level φ a hb hOe
  · exact mainStatement_holds (datumOfInt c hc) a

end GeneralForm

end RealLocus.GeneralForm

end

#print axioms RealLocus.GeneralForm.integralModelRat
#print axioms RealLocus.GeneralForm.mainStatement_holds
#print axioms RealLocus.GeneralForm.exists_isometryEquiv_int
#print axioms RealLocus.GeneralForm.transport_level
#print axioms RealLocus.GeneralForm.gt_short_thm_main_quadraticForm
