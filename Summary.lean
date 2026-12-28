import PartOneFinal
import GeneralForm
import OrderBasisExists
import RealAnalyticQuotient
import RealAnalyticIsometry
import Similarity
import SimilarityHopf
import Holomorphy
import WittIndex
import GTAdelic
import GTQuotient
import GTComponents
import GTHopf
import Residues
import NonemptyPieces
import FinalResidues

/-!
# Summary: the formalized results of `latex/real-locus/gt-short.tex`

This file collects the final results of the workspace and prints their axioms. Apart from
`gt_short_thm_main_full`, which conjoins existing results, it proves nothing new; each
`theorem` below restates a result of another file without changing its statement.

For each claim the table gives the strongest Lean result, the black boxes it reaches (census of
declarations whose own value contains `sorryAx`, run on UPF with `CoarseBoxesCensus`), and what
still differs from the manuscript.

| gt-short | Lean (strongest form) | boxes | remaining divergence |
|---|---|---|---|
| Thm 1.1(1)–(4), all at once | `Summary.gt_short_thm_main_full` (one `Datum`, integer data, one Pink-neat compact open `e`-stable `K`) | B1, B2, B3′, P4b′, B4′ | those of the rows below |
| Thm 1.1(1) (model `X/ℚ`, `X(ℂ) ≅ Sh_K(ℂ)`, `σ`) | `PartOne.thmMainPartOneStatement` (every `Datum`, rational `a > 0`, no dimension hypothesis) | B3′, P4b′, B4′ | `F` does not appear (the model is over `ℚ`); "variety" is read as "smooth quasi-projective `ℚ`-scheme" |
| Thm 1.1(1), "hence `Sh̃(ℝ) = Sh_K(ℂ)^σ`" | `Residues.realPoints_of_model`, `Residues.realPointsHomeomorph` (`X(ℝ) ≃ₜ Sh_K(ℂ)^σ` for any model as in (1)) | none | none |
| Thm 1.1(2)–(4) on `X(ℝ)` | `Residues.gt_short_thm_main_realPoints` | B1, B2, B3′, P4b′, B4′ | integer data (`cᵢ`, `a ∈ ℤ`; rational `a` via `GeneralForm` on `Sh_K(ℂ)^σ`); the shape of `𝒟_j^{(γ)}` in (4) is stated on `Sh_K(ℂ)^σ` (`gt_short_thm_main_full`) |
| Thm 1.1(2) | `NonemptyPieces.mainStatement_holds_of_noHne` part 2 (every `Datum`, rational `a > 0`, every neat `K`) | B1, B2 | none on `Sh_K(ℂ)^σ`; "component of `Sh̃(ℝ)`" is the `X(ℝ)` row |
| Thm 1.1(2), real-analytic | `RealAnalyticQuotient.gt_short_thm_main_part2_realAnalytic` | none | real-analytic immersion and topological embedding onto a component; analyticity of the inverse is not stated (Mathlib has no embedded analytic submanifolds) |
| Thm 1.1(3), with "`j = 1`, trivial class `↦` component of (2)" | `Residues.gt_short_thm_main_part3` (every neat `K`) | B1, B2 | none |
| Thm 1.1(4), every class | `NonemptyPieces.gt_short_thm_main_general_of_noHne`, `mainStatement_holds_of_noHne`, `part4_isOrder_of_noHne`, `part4_isOrder_even_of_noHne`, `gt_short_thm_main_of_noHne`, `thm_main_KN_of_noHne` | B1, B2 (`thm_main_KN_of_noHne`: B2 only; it keeps `thm_main_KN`'s hypothesis `hP` and states no finiteness of `H¹`) | none |
| Thm 1.1(4), `𝒟_j^{(γ)} ≠ ∅` | `NonemptyPieces.twistedFixed_nonempty` | none | none |
| Thm 1.1(4), quotient of `ℍ^{n+1}` by isometries | `NonemptyPieces.twistedPiece_hyperbolic_quotient_of_noHne` | none | "isometry" means isometry of the quadratic form preserving the sheet (no Riemannian metric on `ℍ^{n+1}` in Mathlib) |
| Thm 1.1(2)–(4), general positive definite `q` | `GeneralForm.gt_short_thm_main_quadraticForm` | B1, B2 | `𝒟`, `Sh_K(ℂ)`, `σ` are defined only for a `Datum`; the theorem is stated for the isometric `Datum` it produces (whose part (4) without `hne` is `mainStatement_holds_of_noHne`) |
| Prop 1.2 (`K_{𝒪'}(N)` neat, `e`-stable) | `OrderBasisExists.prop_KN_neat_isOrder` | none | none |
| Thm 1.3(1) (component `Γ\ℋ_M` for every `a`) | `MainTheorem.main_component_spin`, `MainTheorem.gammaSpin_smul_val`, `Residues.gammaSpin_acts_through_SO`, `Residues.rhoSO`, `Residues.det_rhoSheet`, `FinalResidues.gammaSpin_acts_through_SOPlus`, `FinalResidues.rhoSOPlus` | none | `Γ` acts through `SO(M_ℝ)` (as stated) and through `SO ∩ O⁺` (sheet-preserving); that `SO ∩ O⁺` is the identity component `SO°` for signature `(1, n+1)` is not formalized |
| Thm 1.3(2) (similitudes) | `Concrete.gSimilarityHopfIso` (`G_a ≅ G_{a'}` as `ℚ`-group schemes), `Concrete.ratEquiv_gSimilarityCoordIso`, `Concrete.domainSimilarityBiholomorph`, `Concrete.domainSimilarityBiholomorph_realSmul`, `Concrete.domainSimilarityHomeomorph_realSmul`, `Concrete.domainSimilarityHomeomorph_sigmaD` | none | none |
| Thm 1.3(3) (Witt index) | `Concrete.wittIndex_formMtilde_eq_two_iff_exists_nrd`, `Concrete.wittIndex_formMtilde_eq_two_of_three_le_rank`, `Concrete.wittIndex_quadDatum_eq_two_iff_split` | none | none |
| Thm 1.4(1) (`κ : G ≅ GSp₄`, `ν∘κ = N_s`, `Φ` equivariant) | `GT.Hopf.kappaHopfIso`, `GT.Hopf.pointsMulEquiv_kappaHopfIso`, `GT.Hopf.kappaPointsIso`, `GT.Hopf.nu_kappaPoints`, `GT.Hopf.kappaPoints_rat`, `GT.Hopf.periodMap_real_smul`, `GT.Hopf.kapR_eq`, `FinalResidues.kappa_comp_adE_eq_tau_comp_kappa`, `FinalResidues.kappaPoints_adEPoints_mul_J`; `GT.thm_gt`, `GT.thm_gt_of_split` | none | `κ ∘ Ad e = τ ∘ κ` holds on `A`-points for every `A` (as a matrix identity plus equal multipliers; `τ` is not packaged as an automorphism of `GSp₄`); the biholomorphism is `𝒟⁺ ≅ 𝔥₂` (on `𝒟 → 𝔥₂^±` a bijection with `Φσ = τΦ`); `span [Φ(τ); 1] = h(ker P'_ℂ(ℓ_τ))` is proved as `⊆` only |
| Thm 1.4(2) (`κ(Γ_K) = Γ_N`, `κ(Γ) = Γ(N)`, `𝒪_GT` `e`-stable) | `GT.thm_gt` | none | none (holds for `N ≠ 0`) |
| Thm 1.4(3) (quotients, component, class pieces) | `GT.thm_gt_quotient`, `GT.descentBiholomorph`, `GT.image_descentBiholomorph_component`, `GT.thm_gt_components`, `GT.fixPiece_trivialDatum_eq`, `GT.isOrder_OGTEven`, `GT.KGT_level` | none | none (as in the manuscript, only the component of `g = 1` of `Sh_K(ℂ)` is compared) |

The divergences D1–D9 of `REVIEW-2026-12-21.md` are tracked in `FinalTheorem.lean`'s docstring;
the problems of `REVIEW-2026-12-23.md` and their fixes are in that file's "Resolution" section.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. It restates kernel-checked results; nothing here has been reviewed by a human.
-/

open CategoryTheory AlgebraicGeometry Topology TauCeti.SchemePointTopology NumberField
open TauCeti.AdelicPoints IsDedekindDomain
open scoped TauCeti.SchemePointTopology TauCeti.PointTopology

open RealLocus.Concrete RealLocus.StatementOne

noncomputable section

namespace RealLocus.Summary

/-- **gt-short Theorem 1.1(1)**, for every `Datum` and every rational `a > 0`. -/
theorem thm_main_part1 (D : Datum) (a : ℚ) [Fact (0 < a)] : ThmMainPartOneStatement D a :=
  PartOne.thmMainPartOneStatement D a

/-- **gt-short Theorem 1.1(2)–(4)** (`MainStatementNoHne`), for every `Datum` and every rational
`a > 0`, with part (4) for every class and every `e`-stable order of `C⁺(M̃)`. -/
theorem thm_main_parts234 (D : Datum) (a : ℚ) [Fact (0 < a)] :
    NonemptyPieces.MainStatementNoHne D a :=
  NonemptyPieces.mainStatement_holds_of_noHne D a

section Full

open RealLocus.ShimuraComplex RealLocus.MainTheorem RealLocus.LevelN RealLocus.FinalTheorem
open RealLocus.Rohlfs RealLocus.Residues RealLocus.NonemptyPieces RealLocus.OrderBasisExists

/-- **gt-short Theorem 1.1(1)–(4), all parts at once**, for one `Datum` with integer
coefficients `cᵢ`, an integer `a > 0` and one compact open Pink-neat `K` with `e K e⁻¹ ⊆ K`:

* (4) on `Sh_K(ℂ)^σ`, for every class: if `K ≤ K_𝒪(N)` (`𝒪` any order of `C(M̃)`, or an
  `e`-stable order of `C⁺(M̃)`), `N ≥ 3`, then *every* `𝒟_g^{(γ)}` is `{x ∈ 𝒟⁺ : e' ∈ x}` for a
  rational `e'` with `Q̃(e') > 0` and `≅ ℋ_M`, each piece is a connected component, and the
  identity component has a class whose piece is `Φ(Γ\ℋ_M)` (`Part4ConclusionNoHne`);
* Lemma 3.3: every `Γ_{g,γ}` is torsion free and acts freely and properly discontinuously;
* (1) and (2)–(4) on `X(ℝ)`: `Residues.gt_short_thm_main_realPoints`.

Black boxes: B1, B2, B3′, P4b′, B4′. -/
theorem gt_short_thm_main_full (D : Datum) (c : Fin D.rank → ℤ)
    (hc : ∀ i, (c i : ℚ) = D.coefficient i) (a' : ℤ) (a : ℚ) [Fact (0 < a)]
    (ha' : (a' : ℚ) = a) (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    (hpink : IsPinkNeat K) (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K) :
    -- Theorem 1.1(4) on `Sh_K(ℂ)^σ`, every class, `K ≤ K_𝒪(N)`, `𝒪` an order of `C(M̃)`
    (∀ {O : Subring (CliffordAlgebra (formMtilde D a))}, IsOrder O → ∀ {N : ℕ}, 3 ≤ N →
      K ≤ KN D a (𝓞 ℚ) O N → Part4ConclusionNoHne D a K hKe hKc) ∧
    -- the same for `𝒪` an `e`-stable order of `C⁺(M̃)`
    (∀ {O : Subring (CliffordAlgebra.even (formMtilde D a))}, IsOrder O →
      (∀ o ∈ toCliff _ O, adEC D (ha0 a).ne' o ∈ toCliff _ O) → ∀ {N : ℕ}, 3 ≤ N →
      K ≤ KN D a (𝓞 ℚ) (toCliff _ O) N → Part4ConclusionNoHne D a K hKe hKc) ∧
    -- Lemma 3.3 for `Γ_{g,γ}`
    (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g),
      (∀ δ : (T.rohlfs hKe).twistedCentralizer γ, IsOfFinOrder δ → δ = 1) ∧
      (∀ (δ : (T.rohlfs hKe).twistedCentralizer γ) (x : (T.rohlfs hKe).twistedFixed γ),
        δ • x = x → δ = 1) ∧
      ProperlyDiscontinuousSMul ((T.rohlfs hKe).twistedCentralizer γ)
        ((T.rohlfs hKe).twistedFixed γ)) ∧
    -- Theorem 1.1(1), and (2)–(4) on `X(ℝ)` (`Residues.gt_short_thm_main_realPoints`)
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of ℚ)), Smooth f ∧ IsQuasiProjectiveOver f ∧
    ∃ φ : ComplexPoints f ≃ₜ Sh D a (𝓞 ℚ) (ha0 a) K,
      (∀ (g : GAf D a (𝓞 ℚ)) (x : RealDomain D a),
        IsAnalyticFamilyAt
          (fun τ : TubeSpace D =>
            φ.symm (Sh.mk D a (𝓞 ℚ) (ha0 a) K ((domainChartHomeomorph D a).symm τ) g))
          (domainChartHomeomorph D a x)) ∧
      (∀ z, φ (conjPoints f z) = sigmaSh D a (𝓞 ℚ) (ha0 a) K hKe (φ z)) ∧
      IsEmbedding (realToSh φ) ∧ Set.range (realToSh φ) = fixSh D a (𝓞 ℚ) K hKe ∧
      ∃ ΦR : MulAction.orbitRel.Quotient (GammaSpin D a (𝓞 ℚ) K) (UpperHyperboloid D) →
          RealPoints f,
        realToSh φ ∘ ΦR = spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc ∧
        IsEmbedding ΦR ∧ (∀ y ∈ Set.range ΦR, Set.range ΦR = connectedComponent y) ∧
      realToSh φ ⁻¹' fixPiece D a (𝓞 ℚ) K hKe (trivialDatum D a (𝓞 ℚ) K)
          (Quotient.mk _ ⟨1, trivialDatum_isCocycle_one hKe⟩) = Set.range ΦR ∧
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
      (∀ {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB]
          [DecidableEq ιB], OrderBasis D a O ιB → ∀ {N : ℕ}, 3 ≤ N →
          K ≤ KN D a (𝓞 ℚ) O N →
        ∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
          (hγ : (T.rohlfs hKe).IsCocycle γ) (y : RealPoints f),
          realToSh φ y ∈ fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) →
            realToSh φ ⁻¹' fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) =
              connectedComponent y) := by
  have hneat : IsNeatLevel ℂ K := hpink.isNeatLevel_complex
  have hP : ProperlyDiscontinuousLevel D a (𝓞 ℚ) K :=
    ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers D a K hKc
  exact ⟨fun hO _ hN hKN =>
      part4_isOrder_of_noHne D a K hKo hKc (Or.inl hpink) hKe hO hN hKN,
    fun hO hOe _ hN hKN =>
      part4_isOrder_even_of_noHne D a K hKo hKc (Or.inl hpink) hKe hO hOe hN hKN,
    fun g T γ => twistedCentralizer_torsionFree_free_properlyDiscontinuous hKe hneat hP T γ,
    gt_short_thm_main_realPoints (D := D) (c := c) (hc := hc) (a' := a') (a := a) (ha' := ha')
      K hKo hKc hpink hKe⟩

end Full

end RealLocus.Summary

/-! ## Everything at once -/

#check @RealLocus.Summary.gt_short_thm_main_full

/-! ## Theorem 1.1(1), and `X(ℝ) = Sh_K(ℂ)^σ` -/

#check @RealLocus.PartOne.thmMainPartOneStatement
#check @RealLocus.PartOne.thmMainPartOne
#check @RealLocus.StatementOne.ThmMainPartOneStatement
#check @RealLocus.Residues.realPoints_of_model
#check @RealLocus.Residues.realPointsHomeomorph

/-! ## Theorem 1.1(2)–(4) on `X(ℝ)` -/

#check @RealLocus.Residues.gt_short_thm_main_realPoints

/-! ## Theorem 1.1(2)–(4) on `Sh_K(ℂ)^σ`, and Proposition 1.2 -/

#check @RealLocus.NonemptyPieces.mainStatement_holds_of_noHne
#check @RealLocus.NonemptyPieces.gt_short_thm_main_general_of_noHne
#check @RealLocus.NonemptyPieces.gt_short_thm_main_of_noHne
#check @RealLocus.NonemptyPieces.thm_main_KN_of_noHne
#check @RealLocus.NonemptyPieces.part4_isOrder_of_noHne
#check @RealLocus.NonemptyPieces.part4_isOrder_even_of_noHne
#check @RealLocus.NonemptyPieces.twistedFixed_nonempty
#check @RealLocus.Residues.gt_short_thm_main_part3
#check @RealLocus.Residues.range_spinComponentMap_eq_fixPiece_trivial
#check @RealLocus.GeneralForm.gt_short_thm_main_quadraticForm
#check @RealLocus.OrderBasisExists.prop_KN_neat_isOrder

/-! ## Real-analytic and isometry forms of (2) and (4) -/

#check @RealLocus.RealAnalyticQuotient.gt_short_thm_main_part2_realAnalytic
#check @RealLocus.NonemptyPieces.twistedPiece_hyperbolic_quotient_of_noHne

/-! ## Theorem 1.3 -/

#check @RealLocus.MainTheorem.main_component_spin
#check @RealLocus.MainTheorem.gammaSpin_smul_val
#check @RealLocus.Residues.gammaSpin_acts_through_SO
#check @RealLocus.Residues.rhoSO
#check @RealLocus.Residues.det_rhoSheet
#check @RealLocus.FinalResidues.gammaSpin_acts_through_SOPlus
#check @RealLocus.FinalResidues.rhoSOPlus
#check @RealLocus.Concrete.gSimilarityHopfIso
#check @RealLocus.Concrete.ratEquiv_gSimilarityCoordIso
#check @RealLocus.Concrete.domainSimilarityBiholomorph
#check @RealLocus.Concrete.domainSimilarityBiholomorph_realSmul
#check @RealLocus.Concrete.domainSimilarityHomeomorph_realSmul
#check @RealLocus.Concrete.domainSimilarityHomeomorph_sigmaD
#check @RealLocus.Concrete.wittIndex_formMtilde_le_two
#check @RealLocus.Concrete.wittIndex_formMtilde_eq_two_iff_exists_nrd
#check @RealLocus.Concrete.wittIndex_formMtilde_eq_two_of_three_le_rank
#check @RealLocus.Concrete.wittIndex_quadDatum_eq_two_iff_norm
#check @RealLocus.Concrete.wittIndex_quadDatum_eq_two_iff_split

/-! ## Theorem 1.4 -/

#check @RealLocus.GT.Hopf.kappaHopfIso
#check @RealLocus.GT.Hopf.pointsMulEquiv_kappaHopfIso
#check @RealLocus.GT.Hopf.kappaPointsIso
#check @RealLocus.GT.Hopf.nu_kappaPoints
#check @RealLocus.GT.Hopf.kappaPoints_rat
#check @RealLocus.GT.Hopf.periodMap_real_smul
#check @RealLocus.GT.Hopf.kapR_eq
#check @RealLocus.FinalResidues.kappa_comp_adE_eq_tau_comp_kappa
#check @RealLocus.FinalResidues.kappaPoints_adEPoints_mul_J
#check @RealLocus.GT.thm_gt
#check @RealLocus.GT.thm_gt_of_split
#check @RealLocus.GT.descentBiholomorph
#check @RealLocus.GT.thm_gt_quotient
#check @RealLocus.GT.image_descentBiholomorph_component
#check @RealLocus.GT.thm_gt_components
#check @RealLocus.GT.fixPiece_trivialDatum_eq
#check @RealLocus.GT.isOrder_OGTEven
#check @RealLocus.GT.KGT_level

/-! ## Axioms -/

#print axioms RealLocus.Summary.gt_short_thm_main_full
#print axioms RealLocus.Summary.thm_main_part1
#print axioms RealLocus.PartOne.thmMainPartOneStatement
#print axioms RealLocus.Residues.realPoints_of_model
#print axioms RealLocus.Residues.realPointsHomeomorph
#print axioms RealLocus.Residues.gt_short_thm_main_realPoints
#print axioms RealLocus.Summary.thm_main_parts234
#print axioms RealLocus.NonemptyPieces.mainStatement_holds_of_noHne
#print axioms RealLocus.NonemptyPieces.gt_short_thm_main_general_of_noHne
#print axioms RealLocus.NonemptyPieces.gt_short_thm_main_of_noHne
#print axioms RealLocus.NonemptyPieces.thm_main_KN_of_noHne
#print axioms RealLocus.NonemptyPieces.part4_isOrder_of_noHne
#print axioms RealLocus.NonemptyPieces.part4_isOrder_even_of_noHne
#print axioms RealLocus.NonemptyPieces.twistedFixed_nonempty
#print axioms RealLocus.Residues.gt_short_thm_main_part3
#print axioms RealLocus.Residues.range_spinComponentMap_eq_fixPiece_trivial
#print axioms RealLocus.GeneralForm.gt_short_thm_main_quadraticForm
#print axioms RealLocus.OrderBasisExists.prop_KN_neat_isOrder
#print axioms RealLocus.RealAnalyticQuotient.gt_short_thm_main_part2_realAnalytic
#print axioms RealLocus.NonemptyPieces.twistedPiece_hyperbolic_quotient_of_noHne
#print axioms RealLocus.MainTheorem.main_component_spin
#print axioms RealLocus.MainTheorem.gammaSpin_smul_val
#print axioms RealLocus.Residues.gammaSpin_acts_through_SO
#print axioms RealLocus.Residues.rhoSO
#print axioms RealLocus.Residues.det_rhoSheet
#print axioms RealLocus.Concrete.gSimilarityHopfIso
#print axioms RealLocus.Concrete.ratEquiv_gSimilarityCoordIso
#print axioms RealLocus.Concrete.domainSimilarityBiholomorph
#print axioms RealLocus.Concrete.domainSimilarityBiholomorph_realSmul
#print axioms RealLocus.Concrete.domainSimilarityHomeomorph_realSmul
#print axioms RealLocus.Concrete.domainSimilarityHomeomorph_sigmaD
#print axioms RealLocus.Concrete.wittIndex_formMtilde_le_two
#print axioms RealLocus.Concrete.wittIndex_formMtilde_eq_two_iff_exists_nrd
#print axioms RealLocus.Concrete.wittIndex_formMtilde_eq_two_of_three_le_rank
#print axioms RealLocus.Concrete.wittIndex_quadDatum_eq_two_iff_norm
#print axioms RealLocus.Concrete.wittIndex_quadDatum_eq_two_iff_split
#print axioms RealLocus.GT.Hopf.kappaHopfIso
#print axioms RealLocus.GT.Hopf.pointsMulEquiv_kappaHopfIso
#print axioms RealLocus.GT.Hopf.kappaPointsIso
#print axioms RealLocus.GT.Hopf.nu_kappaPoints
#print axioms RealLocus.GT.Hopf.kappaPoints_rat
#print axioms RealLocus.GT.Hopf.periodMap_real_smul
#print axioms RealLocus.GT.Hopf.kapR_eq
#print axioms RealLocus.GT.thm_gt
#print axioms RealLocus.GT.thm_gt_of_split
#print axioms RealLocus.GT.descentBiholomorph
#print axioms RealLocus.GT.thm_gt_quotient
#print axioms RealLocus.GT.image_descentBiholomorph_component
#print axioms RealLocus.GT.thm_gt_components
#print axioms RealLocus.GT.fixPiece_trivialDatum_eq
#print axioms RealLocus.GT.isOrder_OGTEven
#print axioms RealLocus.GT.KGT_level
