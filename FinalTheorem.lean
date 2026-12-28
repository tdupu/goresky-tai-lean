import MainTheorem
import ProperDiscontinuity
import H1Finite
import LevelNPink

/-!
# The main theorem of `gt-short.tex`, parts (2)–(4), with Proposition 1.2

**Claim.** `gt-short` Theorem 1.1(2)–(4) (`thm:main`, items `item:m-component`,
`item:m-decomposition`, `item:m-hyperbolic`), for every compact open neat `e`-stable level `K`
(part (4) for `K ⊆ K_{𝒪'}(N)`, `N ≥ 3`, `𝒪'` any order of `C(M̃)` with a `ℤ`-basis), and
Proposition 1.2 (`prop:KN-neat`) for the `e`-stable order `𝒪' = C(L) ∩ C⁺(M̃)` of `C⁺(M̃)`,
with Pink neatness, over `R = 𝓞 ℚ`, `G = GSpin(M̃_a)`:
**CONDITIONAL on the approved black boxes B1 and B2 and nothing else**, with the divergences
listed below. Generalizations proved elsewhere: every `Datum`, every rational `a > 0` and every
`e`-stable order (`GeneralForm.mainStatement_holds`, `OrderBasisExists`); every positive definite
`q` (`GeneralForm.gt_short_thm_main_quadraticForm`). Part (1) is proved in `PartOneFinal.lean`
modulo B3′, P4b′, B4′. `Summary.lean` collects all final results.

* `gt_short_thm_main_general`: parts (2), (3) for every `K` with `IsOpen K`, `IsCompact K`,
  `e K e⁻¹ ⊆ K`, and neat (`IsPinkNeat K`, the manuscript's notion, or the weaker
  `IsNeatLevel ℂ K`); part (4) under the extra hypotheses `OrderBasis D a O ιB`, `3 ≤ N`,
  `K ≤ K_O(N)`.
* `gt_short_thm_main`: the instance `K = K_{𝒪'}(N)`, `𝒪' = C(L) ∩ C⁺(M̃)` (`cliffLatEven`),
  `N ≥ 3`, `L` the coordinate lattice, with Proposition 1.2 (Pink-neat) and no hypothesis
  beyond the data.

Black boxes: **B1** (Borel–Serre 1964, Prop. 3.8(ii)) enters through
`H1Finite.finite_h1_gammaG` (finite `H¹(θ_j, Γ_j)`); **B2** (Borel 1963, Thm. 5.1) enters
through `MainTheorem.finite_meetsFix_of_integralModel` (finitely many `j`). Proper
discontinuity is proved without a box (`ProperDiscontinuity.properlyDiscontinuousLevel_ringOfIntegers`).

## Statement vs gt-short

| gt-short | conjunct of `gt_short_thm_main_general` (`gt_short_thm_main`: same, after `prop`) |
|---|---|
| Prop. 1.2: `𝒪' ⊂ C⁺(M̃)` `e`-stable; `K_{𝒪'}(N)` open, compact, neat (Pink §0.6), `eKe⁻¹ ⊆ K` | first conjunct of `gt_short_thm_main` (also `K_{𝒪'}(N) = K_{C(L)}(N)` and `IsNeatLevel ℂ`) |
| Thm 1.1(2): `Γ\ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, `Γ = Spin_M(ℚ) ∩ K` | `part2`: `range Φ` nonempty (V2), `Φ` an embedding, `range Φ ⊆ Fix σ`, `range Φ` a connected component of `Fix σ` |
| Thm 1.1(3): twist data `(q_j, k_j)` exist | `part3.1`: `Nonempty (∀ j, MeetsFix j → TwistDatum (g_j))` (V1) |
| Thm 1.1(3): `Fix σ = ⋃_{j, [γ] ∈ H¹} Γ_{j,γ}\𝒟_j^{(γ)}`, disjoint | `part3.2 T`: union, `Pairwise Disjoint` |
| Thm 1.1(3): finitely many `j`; each `H¹` finite; index set finite | `Finite {j // MeetsFix j}` [B2]; `Finite H¹` [B1]; `Finite (Σ j, H¹)` |
| Thm 1.1(3): pieces open and closed in `Fix σ` | `IsClopen` |
| Thm 1.1(3): each piece *is* `Γ_{j,γ}\𝒟_j^{(γ)}` (D4) | `Γ_{j,γ}\𝒟_j^{(γ)} → Sh_K(ℂ)`, `[x] ↦ [x, g_j]`, is an embedding with range the piece |
| Lemma 3.3 / (4): `Γ_{j,γ}` torsion free, acting freely and properly discontinuously on `𝒟_j^{(γ)}` | `lemma33` |
| Thm 1.1(4): `𝒟_j^{(γ)} = {x ∈ 𝒟⁺ : e' ∈ x}`, `e'` rational, `Q̃(e') > 0`, `≅ ℋ_M` | `part4.1` |
| Thm 1.1(4): the pieces are the connected components | `part4.2` |
| Thm 1.1(3): the term for `j = 1` and the trivial class is the component of (2) (D5) | `part4.3`: for every `T`, the identity component `j₁ = [1]` meets `Fix σ` and some class `cl ∈ H¹(θ_{j₁}, Γ_{j₁})` has `piece(T j₁, cl) = range Φ` |

## Divergences D1–D9 of `REVIEW-2026-12-21.md` (final status 2026-12-23)

| | divergence | status | where / what remains |
|---|---|---|---|
| D1 | scope of `K` (one level only) | closed | `gt_short_thm_main_general` (every compact open neat `e`-stable `K`; (4) for `K ≤ K_O(N)`, `N ≥ 3`); `GeneralForm.mainStatement_holds` |
| D2 | neatness notion | closed | Pink §0.6 neatness `LevelNPink.IsPinkNeat`, proved for `K_{𝒪'}(N)` (`isPinkNeat_KN`), stated in Prop. 1.2; it implies the `IsNeatLevel ℂ` used in the proofs |
| D3 | the order `𝒪' ⊂ C⁺(M̃)` | closed | `LevelOrder.lean` (`𝒪' + 𝒪'ε`, `KN_orderE`, `prop_KN_neat_evenOrder`); `OrderBasisExists.lean` (`IsOrder`, `ℤ`-bases derived; `prop_KN_neat_isOrder`, `part4_isOrder{,_even}`) |
| D4 | pieces are `Γ_{j,γ}\𝒟_j^{(γ)}` | closed | conjunct of `part3` above: `[x] ↦ [x, g_j]` is an embedding with range the piece |
| D5 | "`j = 1`, trivial class" | closed | `Residues.gt_short_thm_main_part3`: for every compact open neat `e`-stable `K` (no hypothesis of (4)), the piece of `g₁ = 1`, `q₁ = 1` (`trivialDatum`) and the class `[1]` is `range Φ` (`Residues.range_spinComponentMap_eq_fixPiece_trivial`, box-free); `part4.3` above remains as the statement for an arbitrary `T` |
| D6 | regularity / geometry | partly closed | `RealAnalyticQuotient.gt_short_thm_main_part2_realAnalytic`: `Φ` is real-analytic, an immersion and a topological embedding onto a component; `NonemptyPieces.twistedPiece_hyperbolic_quotient_of_noHne`: each piece of (4) is `ρ(Γ_{j,γ})\ℋ_M`, `ρ` injective into the form-isometries of `(M_ℝ, Q)` preserving the sheet, image discrete, torsion free, acting freely and properly discontinuously; `Residues.rhoSO`, `gammaSpin_acts_through_SO`: `Γ` acts through `SO(M_ℝ)`; `RealAnalyticSheet`/`RealAnalyticHyperbolic`: `ℋ_M` is analytically the standard hyperboloid. Remains: analyticity of `Φ⁻¹` on the image at the quotient level (Mathlib has no embedded analytic submanifolds; at the cover level it is `planeOfHyperboloid_realAnalyticEmbedding`); no Riemannian metric on `ℍ^{n+1}` (isometries are isometries of the quadratic form); membership in `SO°` not stated |
| D7 | part (1) absent | closed modulo boxes | `PartOneFinal.thmMainPartOneStatement` (every `Datum`, rational `a > 0`, no dimension hypothesis), modulo B3′, P4b′, B4′; statement in `StatementOne.lean` (`F` does not appear; "variety" = smooth quasi-projective scheme). `Residues.realPointsHomeomorph`: `X(ℝ) ≃ₜ Sh_K(ℂ)^σ` for every model as in (1); `Residues.gt_short_thm_main_realPoints` states (2)–(4) on `X(ℝ)`; `Summary.gt_short_thm_main_full` conjoins everything |
| D8 | data (diagonal integral `q`, `a ∈ ℤ`) | partly closed | `GeneralForm.mainStatement_holds` (every `Datum`, rational `a > 0`); `GeneralForm.gt_short_thm_main_quadraticForm` (every positive definite `q`, via an explicit isometry to a `Datum` with integer coefficients). Remains: `𝒟`, `G(𝔸_f)`, `Sh_K(ℂ)`, `σ` are defined only for a `Datum`, so for general `q` the theorem is stated for the isometric `Datum`; the transport of these objects is by definition, not a Lean statement |
| D9 | Theorem 1.4 (Goresky–Tai) | mostly closed | `GT.Hopf.kappaHopfIso` (`κ : G ≅ GSp₄` as `ℚ`-group schemes), `nu_kappaPoints` (`ν∘κ = N_s` on `A`-points), `kappaPoints_rat` (`κ_ℚ = kappaG`), `periodMap_real_smul` (`Φ(gx) = κ_ℝ(g)Φ(x)` for all `g ∈ G(ℝ)`); `GTAdelic.thm_gt`, `thm_gt_of_split`; `GTDomain.periodBiholomorphPlus`; `GTQuotient.descentBiholomorph`, `thm_gt_quotient` (`Γ_K\𝒟⁺ ≅ Γ_N\𝔥₂`, `N ≥ 3`); `GTComponents.image_descentBiholomorph_component` (component at the quotient level), `thm_gt_components`, `fixPiece_trivialDatum_eq` (class pieces = `fixPiece trivialDatum` of Thm 1.1(3) for `K = K_{𝒪_GT}(N)`), `isOrder_OGTEven`, `KGT_level`. Remains: `κ ∘ Ad e = τ ∘ κ` is stated on `ℚ`-points only; the biholomorphism is `𝒟⁺ ≅ 𝔥₂` (on `𝒟 → 𝔥₂^±`, a bijection); `span [Φ(τ); 1] = h(ker P'_ℂ(ℓ_τ))` is proved as `⊆` only |

The nonemptiness hypothesis of part (4) above (`(twistedFixed γ).Nonempty`, problem 1 of
`REVIEW-2026-12-23.md`) is removed in `NonemptyPieces.lean` (`twistedFixed_nonempty`, box-free;
`gt_short_thm_main_general_of_noHne`, `gt_short_thm_main_of_noHne`). `Summary.lean` lists the
strongest form of every claim.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. The Lean statement and proof are AI-generated and checked by the Lean kernel; they
have not been reviewed by a human.
-/

open TauCeti.AdelicPoints IsDedekindDomain NumberField

set_option linter.unusedSectionVars false

noncomputable section

namespace RealLocus.FinalTheorem

open RealLocus.ShimuraComplex RealLocus.Concrete RealLocus.GSpinScheme RealLocus.Rohlfs
open RealLocus.LevelN RealLocus.MainTheorem OrientedPositivePlanes

/-- Two subsets of `S` with the same preimage in `S` are equal. -/
theorem eq_of_preimage_coe_eq {X : Type*} {S A B : Set X} (hA : A ⊆ S) (hB : B ⊆ S)
    (h : ((↑) ⁻¹' A : Set S) = (↑) ⁻¹' B) : A = B := by
  rwa [Subtype.preimage_coe_eq_preimage_coe_iff, Set.inter_eq_right.mpr hA,
    Set.inter_eq_right.mpr hB] at h

variable (D : Datum) (c : Fin D.rank → ℤ) (hc : ∀ i, (c i : ℚ) = D.coefficient i) (a' : ℤ)
  (a : ℚ) [Fact (0 < a)] (ha' : (a' : ℚ) = a)

variable {D a} in
/-- **Lemma 3.3 for `Γ_{g,γ}`.** For a neat level whose arithmetic groups act properly
discontinuously, the twisted centraliser `Γ_{g,γ}` is torsion free and acts freely and properly
discontinuously on `𝒟_g^{(γ)}`. -/
theorem twistedCentralizer_torsionFree_free_properlyDiscontinuous
    {K : Subgroup (GAf D a (𝓞 ℚ))} (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K)
    (hneat : IsNeatLevel ℂ K) (hP : ProperlyDiscontinuousLevel D a (𝓞 ℚ) K)
    {g : GAf D a (𝓞 ℚ)} (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g) :
    (∀ δ : (T.rohlfs hKe).twistedCentralizer γ, IsOfFinOrder δ → δ = 1) ∧
    (∀ (δ : (T.rohlfs hKe).twistedCentralizer γ) (x : (T.rohlfs hKe).twistedFixed γ),
      δ • x = x → δ = 1) ∧
    ProperlyDiscontinuousSMul ((T.rohlfs hKe).twistedCentralizer γ)
      ((T.rohlfs hKe).twistedFixed γ) := by
  refine ⟨fun δ hδ => ?_, fun δ x h => ?_, ⟨fun {C L} hC hL => ?_⟩⟩
  · have h1 : ((δ : gammaG D a (𝓞 ℚ) K g) : G D a) = 1 :=
      levelGroup_eq_one_of_isOfFinOrder D a (𝓞 ℚ) K hneat g
        ((mem_gammaG_iff D a (𝓞 ℚ) K g _).mp (δ : gammaG D a (𝓞 ℚ) K g).2).2
        ((gammaG D a (𝓞 ℚ) K g).subtype.isOfFinOrder
          (((T.rohlfs hKe).twistedCentralizer γ).subtype.isOfFinOrder hδ))
    exact Subtype.ext (Subtype.ext h1)
  · exact Subtype.ext (gammaG_free D a (𝓞 ℚ) K hneat hP g _ x.1 (congrArg Subtype.val h))
  · have := properlyDiscontinuousSMul_gammaG D a (𝓞 ℚ) K hP g
    have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := gammaG D a (𝓞 ℚ) K g) (hC.image continuous_subtypeVal)
      (hL.image continuous_subtypeVal)
    refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
    rintro δ ⟨_, ⟨x, hx, rfl⟩, hxL⟩
    exact ⟨_, ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩, ⟨_, hxL, rfl⟩⟩

include c hc a' ha' in
/-- **Theorem 1.1 (2)–(4) of `gt-short` for a general level** (`R = 𝓞 ℚ`, `G = GSpin(M̃_a)`,
`a ∈ ℤ_{>0}`, integer coefficients `cᵢ`). Let `K ≤ G(𝔸_f)` be compact open, neat and
`e K e⁻¹ ⊆ K`. Neatness may be given in the manuscript's (Pink's) sense, `IsPinkNeat K`, or in
the weaker sense `IsNeatLevel ℂ K` (every `G(ℚ) ∩ xKx⁻¹` neat); the first implies the second
(`IsPinkNeat.isNeatLevel_complex`), which is all the proof uses. Black boxes: B1 (finite `H¹`) and B2 (finitely many `j`).

* (2) With `Γ = Spin_M(ℚ) ∩ K` acting on `ℋ_M` through `Ad`, `Φ : Γ \ ℋ_M → Sh_K(ℂ)`,
  `[w] ↦ [x_w, 1]`, has nonempty image, is a topological embedding, and its image is a
  connected component of `Fix(σ)`.
* (3) Normalised twist data `T` exist; for every such `T`, `Fix(σ)` is the disjoint union over
  the components `j` meeting `Fix(σ)` and the classes of `H¹(θ_j, Γ_j)` of the pieces; there
  are finitely many `j`, each `H¹` is finite, so the index set is finite; every piece is open
  and closed in `Fix(σ)`; and each piece is `Γ_{j,γ} \ 𝒟_j^{(γ)}` (the map
  `[x] ↦ [x, g_j]` is an embedding onto it).
* (Lemma 3.3) Every `Γ_{g,γ}` is torsion free and acts freely and properly discontinuously on
  `𝒟_g^{(γ)}`.
* (4) If moreover `K ⊆ K_O(N)`, `N ≥ 3`, for an order `O` with a `ℤ`-basis: each nonempty
  `𝒟_g^{(γ)}` is `{x ∈ 𝒟⁺ : e' ∈ x}` for a rational `e'` with `Q̃(e') > 0` and is
  homeomorphic to `ℋ_M`; each piece is a connected component of `Fix(σ)`; and for every `T`
  the identity component `j₁` meets `Fix(σ)` and one of its pieces is the image of `Φ`. -/
theorem gt_short_thm_main_general (K : Subgroup (GAf D a (𝓞 ℚ)))
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))))
    (hneat : IsPinkNeat K ∨ IsNeatLevel ℂ K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K) :
    -- `Sh_K(ℂ)^σ`
    let Fix : Set (Sh D a (𝓞 ℚ) (ha0 a) K) := fixSh D a (𝓞 ℚ) K hKe
    -- `Φ : Γ \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, `Γ = Spin_M(ℚ) ∩ K`
    let Φ := spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc
    -- the identity component `j₁ = G(ℚ)₊ · 1 · K`
    let j₁ : CompIndex D a (𝓞 ℚ) (ha0 a) K := DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1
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
    -- Theorem 1.1(4), for `K ⊆ K_O(N)`, `N ≥ 3`
    (∀ {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB]
        [DecidableEq ιB], OrderBasis D a O ιB → ∀ {N : ℕ}, 3 ≤ N →
        K ≤ KN D a (𝓞 ℚ) O N →
      (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
          (_hγ : (T.rohlfs hKe).IsCocycle γ), ((T.rohlfs hKe).twistedFixed γ).Nonempty →
        ∃ e' : Mtilde D, 0 < formMtilde D a e' ∧
          (∀ x : DPlus D a, x ∈ (T.rohlfs hKe).twistedFixed γ ↔
            ContainsVector (realFormMtilde D a) (x : RealDomain D a) (MtildeToReal D e')) ∧
          Nonempty ((T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D)) ∧
      (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
          (hγ : (T.rohlfs hKe).IsCocycle γ) (z : Fix),
        (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈ fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) →
          ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) : Set Fix) =
            connectedComponent z) ∧
      (∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
          TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
        ∃ (h : MeetsFix D a (𝓞 ℚ) K hKe j₁) (cl : ((T j₁ h).rohlfs hKe).H1),
          fixPiece D a (𝓞 ℚ) K hKe (T j₁ h) cl = Set.range Φ)) := by
  intro Fix Φ j₁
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
    finite_meetsFix_of_integralModel hKe (integralModel (𝓞 ℚ) D c hc a' a ha') hKo
  refine ⟨⟨hne, h2⟩,
    ⟨⟨fun j h => (exists_twistDatum_of_meetsFix hKe hneat hP h).some⟩, fun T => ?_⟩,
    fun g T γ => twistedCentralizer_torsionFree_free_properlyDiscontinuous hKe hneat hP T γ, ?_⟩
  · have : ∀ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j}, Finite ((T j.1 j.2).rohlfs hKe).H1 :=
      fun j => hH1 (T j.1 j.2)
    exact ⟨fixSh_eq_iUnion hKe hneat hP T, pairwise_disjoint_fixPiece hKe hneat hP T, hfinJ,
      fun j h => hH1 (T j h), inferInstance,
      fun j h cl => isClopen_fixPiece hKe hneat hP hKo (T j h) cl,
      fun j h γ hγ => ⟨isEmbedding_chart_pieceMap hKe hneat hP hKo (T j h) γ,
        range_chart_pieceMap hKe (T j h) γ hγ⟩⟩
  · intro O ιB _ _ hb N hN hKN
    refine ⟨fun g T γ hγ hne' => twistedFixed_hyperbolic hb hN hKN hKe T γ hγ hne',
      fun g T γ hγ z hz => fixPiece_eq_connectedComponent hb hN hKN hKe hneat hP hKo T γ hγ z hz,
      fun T => ?_⟩
    -- the image of `Φ` is the piece of the identity component containing one of its points
    obtain ⟨_, p, rfl⟩ := hne
    have hzF : Φ p ∈ fixSh D a (𝓞 ℚ) K hKe := h2.2.1 ⟨p, rfl⟩
    have hz := (Set.ext_iff.mp (fixSh_eq_iUnion hKe hneat hP T) (Φ p)).mp hzF
    simp only [Set.mem_iUnion] at hz
    obtain ⟨j, h, cl, hzc⟩ := hz
    have hj : j = j₁ := by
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
    refine eq_of_preimage_coe_eq (fixPiece_subset_fixSh hKe _ _) h2.2.1 ?_
    exact (fixPiece_eq_connectedComponent hb hN hKN hKe hneat hP hKo (T j₁ h) γ hγ ⟨_, hzF⟩
      hzc).trans (h2.2.2 ⟨_, hzF⟩ ⟨p, rfl⟩).symm

/-- **Theorem 1.1 (2)–(4) and Proposition 1.2 of `gt-short`** for `K = K_{𝒪'}(N)`, `N ≥ 3`,
`𝒪' = C(L) ∩ C⁺(M̃)` (`cliffLatEven`, the manuscript's `e`-stable order of `C⁺(M̃)`, `L` the
coordinate lattice), over `R = 𝓞 ℚ`, `G = GSpin(M̃_a)`, `a ∈ ℤ_{>0}`. No hypothesis beyond the
data; the black boxes used are B1 (Borel–Serre, finite `H¹`) and B2 (Borel, finite class set).
The conjuncts after Proposition 1.2 are those of `gt_short_thm_main_general`, with part (4)
unconditional (`O = C(L)`, `K ≤ K_{C(L)}(N)` from `K_{𝒪'}(N) = K_{C(L)}(N)`).

* (Prop. 1.2) `𝒪' ⊆ C⁺(M̃)` is `e`-stable; `K_{𝒪'}(N) = K_{C(L)}(N)`; `K` is open, compact,
  `e K e⁻¹ ⊆ K`, neat in Pink's sense (§0.6), and hence `IsNeatLevel ℂ`.
* (2) `Φ : Γ \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, `Γ = Spin_M(ℚ) ∩ K`, has nonempty image and
  is a topological embedding onto a connected component of `Fix(σ)`.
* (3) Twist data exist; for each choice `T`, `Fix(σ)` is the disjoint union of the finitely
  many pieces `Γ_{j,γ} \ 𝒟_j^{(γ)}` (each `H¹` finite), each open and closed in `Fix(σ)`, and
  each the image of an embedding of `Γ_{j,γ} \ 𝒟_j^{(γ)}`.
* (Lemma 3.3) Each `Γ_{g,γ}` is torsion free and acts freely and properly discontinuously on
  `𝒟_g^{(γ)}`.
* (4) Each nonempty `𝒟_g^{(γ)}` is `{x ∈ 𝒟⁺ : e' ∈ x}` for a rational `e'` with `Q̃(e') > 0`,
  homeomorphic to `ℋ_M ≅ ℍ^{n+1}`; each piece is a connected component of `Fix(σ)`; the
  identity component meets `Fix(σ)` and one of its pieces is the image of `Φ`. -/
theorem gt_short_thm_main (D : Datum) (c : Fin D.rank → ℤ)
    (hc : ∀ i, (c i : ℚ) = D.coefficient i) (a' : ℤ) (a : ℚ) [Fact (0 < a)]
    (ha' : (a' : ℚ) = a) {N : ℕ} (hN : 3 ≤ N) :
    -- `𝒪' = C(L) ∩ C⁺(M̃)` and `K = K_{𝒪'}(N)`
    let O' := cliffLatEven D c hc a' a ha'
    let K := KN D a (𝓞 ℚ) O' N
    let hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K :=
      (prop_KN_neat_pink D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.2.2.2.2.1
    let hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ))) :=
      (prop_KN_neat_pink D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.2.2.2.1
    -- `Sh_K(ℂ)^σ`
    let Fix : Set (Sh D a (𝓞 ℚ) (ha0 a) K) := fixSh D a (𝓞 ℚ) K hKe
    -- `Φ : Γ \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, `Γ = Spin_M(ℚ) ∩ K`
    let Φ := spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR hKc
    -- the identity component `j₁ = G(ℚ)₊ · 1 · K`
    let j₁ : CompIndex D a (𝓞 ℚ) (ha0 a) K := DoubleCoset.mk (GPlusQf D a (𝓞 ℚ) (ha0 a)) K 1
    -- Proposition 1.2
    ((∀ o ∈ O', o ∈ CliffordAlgebra.even (formMtilde D a)) ∧
      (∀ o ∈ O', adEC D (ha0 a).ne' o ∈ O') ∧
      K = KN D a (𝓞 ℚ) (cliffLat D c hc a' a ha') N ∧
      IsOpen (K : Set (GAf D a (𝓞 ℚ))) ∧ IsCompact (K : Set (GAf D a (𝓞 ℚ))) ∧
      (∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K) ∧
      IsPinkNeat K ∧ IsNeatLevel ℂ K) ∧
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
    -- Theorem 1.1(4)
    ((∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
          (_hγ : (T.rohlfs hKe).IsCocycle γ), ((T.rohlfs hKe).twistedFixed γ).Nonempty →
        ∃ e' : Mtilde D, 0 < formMtilde D a e' ∧
          (∀ x : DPlus D a, x ∈ (T.rohlfs hKe).twistedFixed γ ↔
            ContainsVector (realFormMtilde D a) (x : RealDomain D a) (MtildeToReal D e')) ∧
          Nonempty ((T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D)) ∧
      (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (γ : gammaG D a (𝓞 ℚ) K g)
          (hγ : (T.rohlfs hKe).IsCocycle γ) (z : Fix),
        (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈ fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) →
          ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe T (Quotient.mk _ ⟨γ, hγ⟩) : Set Fix) =
            connectedComponent z) ∧
      (∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
          TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
        ∃ (h : MeetsFix D a (𝓞 ℚ) K hKe j₁) (cl : ((T j₁ h).rohlfs hKe).H1),
          fixPiece D a (𝓞 ℚ) K hKe (T j₁ h) cl = Set.range Φ)) := by
  intro O' K hKe hKc Fix Φ j₁
  have hprop := prop_KN_neat_pink D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN
  obtain ⟨-, -, hEq, hKo, -, -, hpink, -⟩ := id hprop
  obtain ⟨h2, h3, h33, h4⟩ :=
    gt_short_thm_main_general D c hc a' a ha' K hKo hKc (Or.inl hpink) hKe
  exact ⟨hprop, h2, h3, h33, h4 (cliffLatOrderBasis D c hc a' a ha') hN hEq.le⟩

end RealLocus.FinalTheorem

end

#print axioms RealLocus.FinalTheorem.gt_short_thm_main_general
#print axioms RealLocus.FinalTheorem.gt_short_thm_main
