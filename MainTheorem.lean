import ShimuraComplex
import DomainComplex
import HyperboloidTopology
import Rohlfs
import GSpinNorm
import Mathlib.GroupTheory.ArchimedeanDensely
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NeatLevel
import Mathlib.Analysis.Complex.Polynomial.Basic
import LevelN
import Similarity

/-!
# Theorem 1.1 (2), (3) and Lemma 3.3 of `gt-short.tex`

`latex/real-locus/gt-short.tex`, Lemma 3.3 (`lem:neat`), Theorem 1.1 (`thm:main`) items
(2) (`item:m-component`) and (3) (`item:m-decomposition`), and the §5 proof ("The components").
Setting: `G = GSpin(M̃_a)` (`a > 0`, `[Fact (0 < a)]`), `𝒟` the oriented positive planes,
`G(𝔸_f)` over a Dedekind domain `R` with fraction field `ℚ` (`R = ℤ` or `𝓞 ℚ`), and an
arbitrary subgroup `K ≤ G(𝔸_f)`. Hypotheses on `K`, as needed:

* `hneat : IsNeatLevel ℂ K` (Tau Ceti: every `G(ℚ) ∩ gKg⁻¹` is neat in Borel's sense; Pink §0.6
  neatness, used in gt-short, implies it, not conversely);
* `hKe : ∀ k ∈ K, e k e⁻¹ ∈ K` (`eKe⁻¹ = K`, as `Ad(e)` is an involution);
* `hKo : IsOpen K` (compactness of `K` is never used);
* `hP : ProperlyDiscontinuousLevel D a R K`: every `G(ℚ) ∩ gKg⁻¹` acts properly
  discontinuously on `𝒟`. Kept as an explicit hypothesis in this file; it is **proved** for
  compact `K` (no box) in ProperDiscontinuity.lean
  (`RealLocus.ProperDiscontinuity.properlyDiscontinuousLevel`), which imports this file, so the
  `hP`-free statements are assembled there or downstream.

## Statements vs gt-short

| gt-short | Lean |
|---|---|
| Lemma 3.3, `Δ` torsion free | `levelGroup_eq_one_of_isOfFinOrder` (neatness only) |
| Lemma 3.3, `δ ∈ Δ` fixing a point of `𝒟` is `1` | `levelGroup_eq_one_of_smul_eq` |
| Lemma 3.3, `Stab_{Γ_K}(ℋ_e) = {γ : eγe⁻¹ = γ}` | `smul_hyperbolicLocus_iff` |
| Lemma 3.3, `… = Γ = Spin_M(ℚ) ∩ K` | `GammaSpin_le` (⊇); `eq_GammaSpin` (=, given `Ns(K) ∩ ℚ_{>0} = 1`); `eq_GammaSpin_of_isCompact` (= for compact `K`) |
| `Ns(K) ∩ ℚ_{>0} = {1}` for compact `K` | `Ns_eq_one_of_isCompact` (`R` with units `±1`: `int_hR`, `ringOfIntegers_hR`) |
| §5 normalisation `q_j`, `z_j = 1` | `TwistDatum`, `exists_twistDatum`, `exists_twistDatum_of_meetsFix` |
| §5 `σ_j(γx) = θ_j(γ)σ_j(x)`, `σ[x,g_j] = [σ_j x, g_j]` | `TwistDatum.rohlfs`, `TwistDatum.sigmaSh_chart` |
| Thm 1.1(3) union | `fixSh_eq_iUnion` |
| Thm 1.1(3) disjoint | `pairwise_disjoint_fixPiece` |
| Thm 1.1(3) open and closed | `isClopen_fixPiece` |
| Thm 1.1(3) piece `= Γ_{j,γ}\𝒟_j^{(γ)}` | `isEmbedding_chart_pieceMap`, `range_chart_pieceMap` |
| Thm 1.1(3) finitely many `j` | `finite_meetsFix` (given finite class set), `finite_meetsFix_of_integralModel` (B2) |
| Thm 1.1(3) finite `H¹` | `H1Finite.finite_h1_gammaG` (box B1, Borel–Serre, approved 2026-12-21; H1Finite.lean, not imported here) |
| Thm 1.1(2) | `main_component_spin` (compact open `K`, `Γ = Spin_M(ℚ) ∩ K`: embedding of `Γ\ℋ_M`, `[w] ↦ [x_w, 1]`, onto a connected component of `Fix(σ)`); `main_component` (same with `Γ' = Stab_{Γ_K}(ℋ_e)`, any open `K`) |
| `Γ` acts on `ℋ_M` by `Ad(γ)|_{M_ℝ}` | `rhoSheet` (into HyperboloidTopology's `sheetOrthogonalGroup`), `gammaSpin_smul_val`, `gammaE_smul_val`; `x_{Ad(γ)w} = γ x_w`: `planeOfHyperboloid_rhoSheet_smul` |
| `ℋ_M ≅ ℋ_e` | `hypHomeomorph`, `planeOfHyperboloid_injective` |
| Thm 1.1(4), `𝒟_j^{(γ)} = {x ∈ 𝒟⁺ : e' ∈ x}`, `e'` rational, `Q̃(e') > 0` | `twistedFixed_eq_containsVector` (for `K ⊆ K_{𝒪'}(N)`, `N ≥ 3`) |
| Thm 1.1(4), `𝒟_j^{(γ)} ≅ ℍ^{n+1}` | `twistedFixed_hyperbolic` (homeomorphic to `ℋ_M`), `isConnected_twistedFixed` |
| Thm 1.1(4), pieces are the connected components | `fixPiece_eq_connectedComponent` |
| Thm 1.1(4) `p`-adic step | `exists_eq_smul_of_commute` (`dim ker(s+1) ≤ 1`), `eq_zero_of_anticomm` |
| Thm 1.1(2)–(4) + Prop. 1.2 for `K = K_{C(L)}(N)`, `R = 𝓞 ℚ` | `thm_main_KN` (with `hP` as hypothesis; B2 enters in the finiteness of components); `hP`-free, with B1, and for general `K`: FinalTheorem.lean |

Here `Γ' = GammaE` is Rohlfs' twisted centraliser of `1` for `(θ, σ) = (Ad e, σ_𝒟)`; by
`mem_twistedCentralizer_one_iff` and `smul_hyperbolicLocus_iff` it is
`{γ ∈ Γ_K : eγe⁻¹ = γ} = Stab_{Γ_K}(ℋ_e)`, and it contains `Γ = Spin_M(ℚ) ∩ K` with equality
for compact `K` (`eq_GammaSpin_of_isCompact`). Both act on `ℋ_M` through `Ad(γ)` restricted to
`M_ℝ = e^⊥` (`rhoSheet`), and `x_{Ad(γ)w} = γ x_w` (`planeOfHyperboloid_smul`).

## Remaining

* Proper discontinuity (`hP`) is proved in ProperDiscontinuity.lean (imports this file).
* Finiteness of `H¹(θ_j, Γ_j)` is box B1 (approved), via H1Finite.lean (not imported here);
  everything is assembled, conditional on B1 and B2 only, in FinalTheorem.lean.
* The real-analytic upgrade of (2) (needs DomainComplex's complex structure on `Sh`).
* Theorem 1.1(4) is proved for orders `𝒪'` of `C(M̃)` with a `ℤ`-basis (`OrderBasis`), in
  particular `C(L)`; the manuscript's `e`-stable order of `C⁺(M̃)` would need the passage to
  `𝒪' + 𝒪'e` (LevelN.lean's remaining gap).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-21 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open TauCeti.AdelicPoints IsDedekindDomain

set_option linter.unusedSectionVars false

noncomputable section

namespace RealLocus.MainTheorem

open RealLocus.ShimuraComplex RealLocus.Concrete RealLocus.GSpinScheme RealLocus.Rohlfs
open OrientedPositivePlanes

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

/-- `0 < a`, from the `Fact` instance. -/
theorem ha0 : 0 < a := Fact.out

/-! ### The action of `G(ℚ)` on `𝒟` -/

/-- `G(ℚ)` acts on `𝒟` through `Ad` (`ShimuraComplex.ratIso`). -/
instance instMulActionG : MulAction (G D a) (RealDomain D a) :=
  MulAction.compHom _ (ratIso D a (ha0 a).ne')

theorem smul_def (γ : G D a) (x : RealDomain D a) : γ • x = ratIso D a (ha0 a).ne' γ • x := rfl

theorem continuous_smul_G (γ : G D a) : Continuous fun x : RealDomain D a => γ • x :=
  continuous_smul_const _ (ratIso D a (ha0 a).ne' γ)

/-- `σ_𝒟(γ x) = (e γ e⁻¹) σ_𝒟(x)`. -/
theorem sigmaD_smul (γ : G D a) (x : RealDomain D a) :
    sigmaD D a (γ • x) = conjEG D (ha0 a).ne' γ • sigmaD D a x :=
  sigmaD_ratIso_smul D a _ γ x

theorem smul_mem_domainPlus_iff (γ : G D a) {x : RealDomain D a} (hx : x ∈ domainPlus D a) :
    γ • x ∈ domainPlus D a ↔ γ ∈ GPlusQ D a (ha0 a).ne' :=
  ratIso_smul_mem_domainPlus_iff D a (ha0 a) γ hx

/-- `Ad(e)` preserves `G(ℚ)₊`. -/
theorem conjEG_mem_GPlusQ_iff (γ : G D a) :
    conjEG D (ha0 a).ne' γ ∈ GPlusQ D a (ha0 a).ne' ↔ γ ∈ GPlusQ D a (ha0 a).ne' := by
  have hx0 := domainBasepoint_mem D a (ha0 a)
  have hs : sigmaD D a (domainBasepoint D a (ha0 a)) ∈ domainPlus D a :=
    (sigmaD_mem_domainPlus_iff D a _).mpr hx0
  rw [← smul_mem_domainPlus_iff D a _ hs, ← sigmaD_smul, sigmaD_mem_domainPlus_iff,
    smul_mem_domainPlus_iff D a _ hx0]

/-! ### The arithmetic groups `Δ_g = G(ℚ) ∩ g K g⁻¹` -/

variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (K : Subgroup (GAf D a R))

/-- `Δ_g = G(ℚ) ∩ g K g⁻¹`. -/
def levelGroup (g : GAf D a R) : Subgroup (G D a) :=
  K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp (diagQ D a R))

theorem mem_levelGroup_iff (g : GAf D a R) (γ : G D a) :
    γ ∈ levelGroup D a R K g ↔ g⁻¹ * diagQ D a R γ * g ∈ K := by
  simp [levelGroup]

/-- `Δ_g` is Tau Ceti's `levelArithmetic g K`, transported along `G(ℚ) ≃ Hom(𝒪(G), ℚ)`. -/
theorem mem_levelGroup_iff_levelArithmetic (g : GAf D a R) (γ : G D a) :
    γ ∈ levelGroup D a R K g ↔
      (gspinHopfRationalPointsMulEquiv D a).symm γ ∈ levelArithmetic g K := by
  rw [mem_levelGroup_iff, mem_levelArithmetic_iff, ← diagQ_apply]

/-- `Γ_g = G(ℚ)₊ ∩ g K g⁻¹`. For `g = g_j` this is `ShimuraComplex.Gamma j`. -/
def gammaG (g : GAf D a R) : Subgroup (G D a) :=
  GPlusQ D a (ha0 a).ne' ⊓ levelGroup D a R K g

theorem mem_gammaG_iff (g : GAf D a R) (γ : G D a) :
    γ ∈ gammaG D a R K g ↔ γ ∈ GPlusQ D a (ha0 a).ne' ∧ γ ∈ levelGroup D a R K g := Iff.rfl

theorem gammaG_compRep (j : CompIndex D a R (ha0 a) K) :
    gammaG D a R K (compRep D a R (ha0 a) K j) = Gamma D a R (ha0 a) K j := rfl

/-! ### Lemma 3.3 (`lem:neat`), first part: torsion freeness -/

/-- **Lemma 3.3, torsion freeness.** For a neat level `K` (Tau Ceti `IsNeatLevel`, eigenvalues in
`ℂ`), every `Δ_g = G(ℚ) ∩ g K g⁻¹` is torsion free. -/
theorem levelGroup_eq_one_of_isOfFinOrder (hneat : IsNeatLevel ℂ K) (g : GAf D a R)
    {γ : G D a} (hγ : γ ∈ levelGroup D a R K g) (hfin : IsOfFinOrder γ) : γ = 1 := by
  have h := hneat.eq_one_of_isOfFinOrder (x := g)
    ((mem_levelGroup_iff_levelArithmetic D a R K g γ).mp hγ)
    ((gspinHopfRationalPointsMulEquiv D a).symm.toMonoidHom.isOfFinOrder hfin)
  simpa using congrArg (gspinHopfRationalPointsMulEquiv D a) h

/-! ### Proper discontinuity (proved for compact `K` in ProperDiscontinuity.lean; no box) -/

/-- **Proper discontinuity of the arithmetic groups of `K` on `𝒟`.** For every `g ∈ G(𝔸_f)` and
compact `C, L ⊆ 𝒟`, only finitely many `γ ∈ Δ_g = G(ℚ) ∩ g K g⁻¹` have `γ C ∩ L ≠ ∅`.

This is a genuine property of the level `K`; for compact open `K` it is the classical fact that
arithmetic subgroups of `G(ℚ)` act properly discontinuously on the symmetric domain (A. Borel,
*Introduction aux groupes arithmétiques*, Hermann 1969: arithmetic subgroups are discrete in
`G(ℝ)`; with `G(ℝ)` acting properly on `𝒟` modulo the centre and `Z(ℚ) ∩ gKg⁻¹` finite; compare
J. S. Milne, *Introduction to Shimura varieties*, §3 and the proof of Lemma 5.13). It is an
explicit hypothesis in this file only for import reasons: it is **proved**, without a box, for
every compact `K` in ProperDiscontinuity.lean
(`RealLocus.ProperDiscontinuity.properlyDiscontinuousLevel`), which imports this file. -/
def ProperlyDiscontinuousLevel : Prop :=
  ∀ g : GAf D a R, ∀ C L : Set (RealDomain D a), IsCompact C → IsCompact L →
    {γ : G D a | γ ∈ levelGroup D a R K g ∧ ((γ • ·) '' C ∩ L).Nonempty}.Finite

/-- **Lemma 3.3, trivial stabilisers.** For a neat `K` whose arithmetic groups act properly
discontinuously, an element of `Δ_g` fixing a point of `𝒟` is trivial. -/
theorem levelGroup_eq_one_of_smul_eq (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a R K) (g : GAf D a R) {γ : G D a}
    (hγ : γ ∈ levelGroup D a R K g) {x : RealDomain D a} (hx : γ • x = x) : γ = 1 := by
  refine levelGroup_eq_one_of_isOfFinOrder D a R K hneat g hγ ?_
  rw [← finite_powers]
  refine (hP g {x} {x} isCompact_singleton isCompact_singleton).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨(levelGroup D a R K g).pow_mem hγ n, x, ⟨x, rfl, ?_⟩, rfl⟩
  show γ ^ n • x = x
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, hx, ih]

/-! ### `Γ_g` acting on `𝒟⁺` -/

instance instMulActionGammaG (g : GAf D a R) : MulAction (gammaG D a R K g) (DPlus D a) where
  toSMul := ⟨fun γ x => ⟨(γ : G D a) • (x : RealDomain D a),
    (smul_mem_domainPlus_iff D a (γ : G D a) x.2).mpr ((mem_gammaG_iff D a R K g _).mp γ.2).1⟩⟩
  one_smul x := Subtype.ext (one_smul (G D a) (x : RealDomain D a))
  mul_smul γ δ x := Subtype.ext (mul_smul (γ : G D a) (δ : G D a) (x : RealDomain D a))

theorem coe_smul_gammaG (g : GAf D a R) (γ : gammaG D a R K g) (x : DPlus D a) :
    ((γ • x : DPlus D a) : RealDomain D a) = (γ : G D a) • (x : RealDomain D a) := rfl

instance (g : GAf D a R) : ContinuousConstSMul (gammaG D a R K g) (DPlus D a) :=
  ⟨fun γ => ((continuous_smul_G D a (γ : G D a)).comp continuous_subtypeVal).subtype_mk _⟩

/-- **Lemma 3.3, freeness on `𝒟⁺`.** -/
theorem gammaG_free (hneat : IsNeatLevel ℂ K) (hP : ProperlyDiscontinuousLevel D a R K)
    (g : GAf D a R) (γ : gammaG D a R K g) (x : DPlus D a) (h : γ • x = x) : γ = 1 :=
  Subtype.ext (levelGroup_eq_one_of_smul_eq D a R K hneat hP g
    ((mem_gammaG_iff D a R K g _).mp γ.2).2 (congrArg Subtype.val h))

theorem properlyDiscontinuousSMul_gammaG (hP : ProperlyDiscontinuousLevel D a R K)
    (g : GAf D a R) : ProperlyDiscontinuousSMul (gammaG D a R K g) (DPlus D a) := by
  refine ⟨fun {C L} hC hL => ?_⟩
  have hfin := hP g _ _ (hC.image continuous_subtypeVal) (hL.image continuous_subtypeVal)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨_, ⟨x, hx, rfl⟩, hxL⟩
  exact ⟨((mem_gammaG_iff D a R K g _).mp γ.2).2, (γ : G D a) • (x : RealDomain D a),
    ⟨x, ⟨x, hx, rfl⟩, rfl⟩, ⟨_, hxL, rfl⟩⟩

/-! ### The charts `Γ_g \ 𝒟⁺ → Sh_K(ℂ)` -/

/-- The quotient `Γ_g \ 𝒟⁺`. -/
abbrev QuotG (g : GAf D a R) : Type := MulAction.orbitRel.Quotient (gammaG D a R K g) (DPlus D a)

/-- **The chart** `Γ_g \ 𝒟⁺ → Sh_K(ℂ)`, `[x] ↦ [x, g]`. -/
def chart (g : GAf D a R) : QuotG D a R K g → Sh D a R (ha0 a) K :=
  Quotient.lift (fun x : DPlus D a => Sh.mk D a R (ha0 a) K x g) (by
    rintro _ y ⟨γ, rfl⟩
    show Sh.mk D a R (ha0 a) K ((γ : G D a) • (y : RealDomain D a)) g =
      Sh.mk D a R (ha0 a) K y g
    rw [Sh.mk_eq_mk_iff]
    refine ⟨(γ : G D a)⁻¹, g⁻¹ * diagQ D a R γ * g,
      (mem_levelGroup_iff D a R K g _).mp ((mem_gammaG_iff D a R K g _).mp γ.2).2, ?_, ?_⟩
    · rw [map_inv, smul_def, inv_smul_smul]
    · rw [map_inv]; group)

theorem chart_mk (g : GAf D a R) (x : DPlus D a) :
    chart D a R K g (Quotient.mk _ x) = Sh.mk D a R (ha0 a) K x g := rfl

theorem continuous_chart (g : GAf D a R) : Continuous (chart D a R K g) :=
  Continuous.quotient_lift ((continuous_Sh_mk D a R (ha0 a) K).comp
    (continuous_subtypeVal.prodMk continuous_const)) _

theorem chart_injective (g : GAf D a R) : Function.Injective (chart D a R K g) := by
  rintro ⟨x⟩ ⟨y⟩ h
  have h' : Sh.mk D a R (ha0 a) K x g = Sh.mk D a R (ha0 a) K y g := h
  obtain ⟨γ, k, hk, h1, h2⟩ := (Sh.mk_eq_mk_iff D a R (ha0 a) K).mp h'
  have hγ : γ ∈ GPlusQ D a (ha0 a).ne' :=
    (ratIso_smul_mem_domainPlus_iff D a (ha0 a) γ x.2).mp (h1 ▸ y.2)
  have h3 : diagQ D a R γ * g = g * k⁻¹ := by rw [eq_mul_inv_iff_mul_eq, ← h2]
  have hγ' : γ ∈ levelGroup D a R K g := by
    rw [mem_levelGroup_iff, mul_assoc, h3, inv_mul_cancel_left]
    exact K.inv_mem hk
  have hrel : y ∈ MulAction.orbit (gammaG D a R K g) x := ⟨⟨γ, ⟨hγ, hγ'⟩⟩, Subtype.ext h1.symm⟩
  exact (@Quotient.sound _ (MulAction.orbitRel _ _) y x hrel).symm

theorem isOpenMap_chart (hKo : IsOpen (K : Set (GAf D a R))) (g : GAf D a R) :
    IsOpenMap (chart D a R K g) := by
  intro U hU
  have hW : IsOpen (Quotient.mk _ ⁻¹' U : Set (DPlus D a)) := hU.preimage continuous_quotient_mk'
  refine (isQuotientMap_quotient_mk' (s := shSetoid D a R (ha0 a) K)).isOpen_preimage.mp ?_
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x, h⟩ ⟨q, hqU, hpq⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  have hpq' : Sh.mk D a R (ha0 a) K y g = Sh.mk D a R (ha0 a) K x h := hpq
  obtain ⟨γ, k, hk, h1, h2⟩ := (Sh.mk_eq_mk_iff D a R (ha0 a) K).mp hpq'
  set W : Set (DPlus D a) := Quotient.mk _ ⁻¹' U with hWdef
  have hVo : IsOpen ((↑) '' W : Set (RealDomain D a)) :=
    (isOpen_domainPlus D a).isOpenMap_subtypeVal W hW
  refine ⟨{p' | γ⁻¹ • p'.1 ∈ ((↑) '' W : Set (RealDomain D a))} ∩ {p' | h⁻¹ * p'.2 ∈ K}, ?_,
    ?_, ?_⟩
  · rintro ⟨x', h'⟩ ⟨⟨w, hw, hwx⟩, hh'⟩
    refine ⟨Quotient.mk _ w, hw, ?_⟩
    show Sh.mk D a R (ha0 a) K w g = Sh.mk D a R (ha0 a) K x' h'
    rw [Sh.mk_eq_mk_iff]
    refine ⟨γ, k * (h⁻¹ * h'), K.mul_mem hk hh', ?_, ?_⟩
    · rw [hwx]
      show x' = γ • γ⁻¹ • x'
      rw [smul_inv_smul]
    · rw [← mul_assoc, ← h2]
      group
  · exact (hVo.preimage ((continuous_smul_G D a γ⁻¹).comp continuous_fst)).inter
      (hKo.preimage (continuous_const.mul continuous_snd))
  · refine ⟨⟨y, hqU, ?_⟩, ?_⟩
    · show (y : RealDomain D a) = γ⁻¹ • x
      rw [h1, smul_def D a γ⁻¹, map_inv, inv_smul_smul]
    · show h⁻¹ * h ∈ K
      rw [inv_mul_cancel]
      exact K.one_mem

theorem isOpenEmbedding_chart (hKo : IsOpen (K : Set (GAf D a R))) (g : GAf D a R) :
    Topology.IsOpenEmbedding (chart D a R K g) :=
  .of_continuous_injective_isOpenMap (continuous_chart D a R K g) (chart_injective D a R K g)
    (isOpenMap_chart D a R K hKo g)

theorem chart_compRep_mk (j : CompIndex D a R (ha0 a) K) (x : DPlus D a) :
    chart D a R K (compRep D a R (ha0 a) K j) (Quotient.mk _ x) =
      compMap D a R (ha0 a) K ⟨j, Quotient.mk'' x⟩ := rfl

/-- Every point of `Sh_K(ℂ)` lies in the chart of some component. -/
theorem exists_chart_compRep_eq (z : Sh D a R (ha0 a) K) :
    ∃ j x, chart D a R K (compRep D a R (ha0 a) K j) (Quotient.mk _ x) = z := by
  obtain ⟨⟨j, q⟩, hq⟩ := compMap_surjective D a R (ha0 a) K z
  induction q using Quotient.inductionOn with
  | h x => exact ⟨j, x, hq⟩

/-- Charts of distinct components have disjoint images. -/
theorem disjoint_range_chart_compRep {j j' : CompIndex D a R (ha0 a) K} (h : j ≠ j') :
    Disjoint (Set.range (chart D a R K (compRep D a R (ha0 a) K j)))
      (Set.range (chart D a R K (compRep D a R (ha0 a) K j'))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
  induction p using Quotient.inductionOn with
  | h x =>
  induction p' using Quotient.inductionOn with
  | h x' =>
  rw [chart_compRep_mk, chart_compRep_mk] at hp'
  exact h (congrArg Sigma.fst (compMap_injective D a R (ha0 a) K hp')).symm

/-- The chart of any `g` has the same image as the chart of its component. -/
theorem range_chart_eq (g : GAf D a R) :
    Set.range (chart D a R K g) = Set.range (chart D a R K
      (compRep D a R (ha0 a) K (DoubleCoset.mk (GPlusQf D a R (ha0 a)) K g))) := by
  obtain ⟨h, hh, k, hk, hout⟩ := DoubleCoset.mk_out_eq_mul (GPlusQf D a R (ha0 a)) K g
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hh
  have hrep : compRep D a R (ha0 a) K (DoubleCoset.mk (GPlusQf D a R (ha0 a)) K g) =
      diagQ D a R γ * g * k := hout
  rw [hrep]
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    induction p using Quotient.inductionOn with
    | h x =>
    refine ⟨Quotient.mk _ ⟨γ • (x : RealDomain D a),
      (smul_mem_domainPlus_iff D a γ x.2).mpr hγ⟩, ?_⟩
    show Sh.mk D a R (ha0 a) K (γ • (x : RealDomain D a)) (diagQ D a R γ * g * k) =
      Sh.mk D a R (ha0 a) K x g
    rw [eq_comm, Sh.mk_eq_mk_iff]
    exact ⟨γ, k, hk, rfl, rfl⟩
  · rintro ⟨p, rfl⟩
    induction p using Quotient.inductionOn with
    | h x =>
    refine ⟨Quotient.mk _ ⟨γ⁻¹ • (x : RealDomain D a),
      (smul_mem_domainPlus_iff D a γ⁻¹ x.2).mpr (inv_mem hγ)⟩, ?_⟩
    show Sh.mk D a R (ha0 a) K (γ⁻¹ • (x : RealDomain D a)) g =
      Sh.mk D a R (ha0 a) K x (diagQ D a R γ * g * k)
    rw [Sh.mk_eq_mk_iff]
    refine ⟨γ, k, hk, ?_, rfl⟩
    show (x : RealDomain D a) = γ • γ⁻¹ • (x : RealDomain D a)
    rw [smul_inv_smul]

/-- The image of every chart is open and closed in `Sh_K(ℂ)` (for open `K`). -/
theorem isClopen_range_chart (hKo : IsOpen (K : Set (GAf D a R))) (g : GAf D a R) :
    IsClopen (Set.range (chart D a R K g)) := by
  rw [range_chart_eq]
  set j := DoubleCoset.mk (GPlusQf D a R (ha0 a)) K g
  refine ⟨?_, (isOpenEmbedding_chart D a R K hKo _).isOpen_range⟩
  have hc : (Set.range (chart D a R K (compRep D a R (ha0 a) K j)))ᶜ =
      ⋃ (j' : CompIndex D a R (ha0 a) K) (_ : j' ≠ j),
        Set.range (chart D a R K (compRep D a R (ha0 a) K j')) := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
    constructor
    · intro hz
      obtain ⟨j', x, rfl⟩ := exists_chart_compRep_eq D a R K z
      refine ⟨j', fun h => hz ?_, ⟨_, rfl⟩⟩
      subst h
      exact ⟨_, rfl⟩
    · rintro ⟨j', hj', hz⟩ hz'
      exact Set.disjoint_left.mp (disjoint_range_chart_compRep D a R K hj') hz hz'
  rw [← isOpen_compl_iff, hc]
  exact isOpen_iUnion fun j' => isOpen_iUnion fun _ =>
    (isOpenEmbedding_chart D a R K hKo _).isOpen_range

/-! ### Normalised twist data (`gt-short` §5, "The components") -/

/-- A **normalised twist datum** for the component of `g`: `q ∈ G(ℚ)₊`, `k ∈ K` with
`e g e⁻¹ = q g k`, normalised so that `σ_g(x) = q⁻¹ r_e x̄` is an involution, i.e.
`(e q e⁻¹) q = 1` (`gt-short` §5: `z_j = 1`). -/
structure TwistDatum (g : GAf D a R) where
  /-- `q_j`. -/
  q : G D a
  q_mem : q ∈ GPlusQ D a (ha0 a).ne'
  /-- `k_j`. -/
  k : GAf D a R
  k_mem : k ∈ K
  adE_eq : adEAdelic D a R (ha0 a).ne' g = diagQ D a R q * g * k
  cocycle : conjEG D (ha0 a).ne' q * q = 1

variable {D a R K}

namespace TwistDatum

variable {g : GAf D a R} (T : TwistDatum D a R K g)
  (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K)

theorem conjEG_q : conjEG D (ha0 a).ne' T.q = T.q⁻¹ := eq_inv_of_mul_eq_one_left T.cocycle

include hKe in
theorem theta_mem (γ : gammaG D a R K g) :
    T.q⁻¹ * conjEG D (ha0 a).ne' γ * T.q ∈ gammaG D a R K g := by
  obtain ⟨hγ1, hγ2⟩ := (mem_gammaG_iff D a R K g _).mp γ.2
  refine (mem_gammaG_iff D a R K g _).mpr ⟨?_, ?_⟩
  · exact mul_mem (mul_mem (inv_mem T.q_mem) ((conjEG_mem_GPlusQ_iff D a _).mpr hγ1)) T.q_mem
  · rw [mem_levelGroup_iff] at hγ2 ⊢
    have e1 : diagQ D a R T.q = adEAdelic D a R (ha0 a).ne' g * T.k⁻¹ * g⁻¹ := by
      rw [T.adE_eq]; group
    have e2 : g⁻¹ * diagQ D a R (T.q⁻¹ * conjEG D (ha0 a).ne' γ * T.q) * g =
        T.k * adEAdelic D a R (ha0 a).ne' (g⁻¹ * diagQ D a R γ * g) * T.k⁻¹ := by
      rw [map_mul, map_mul, map_inv, ← adEAdelic_diagQ, e1, map_mul, map_mul, map_inv]
      group
    rw [e2]
    exact K.mul_mem (K.mul_mem T.k_mem (hKe _ hγ2)) (K.inv_mem T.k_mem)

include hKe in
/-- `θ_g(γ) = q⁻¹ (e γ e⁻¹) q` on `Γ_g`. -/
def theta : gammaG D a R K g →* gammaG D a R K g where
  toFun γ := ⟨T.q⁻¹ * conjEG D (ha0 a).ne' γ * T.q, T.theta_mem hKe γ⟩
  map_one' := Subtype.ext (by simp)
  map_mul' γ δ := Subtype.ext (by
    show T.q⁻¹ * conjEG D (ha0 a).ne' ((γ * δ : gammaG D a R K g) : G D a) * T.q =
      (T.q⁻¹ * conjEG D (ha0 a).ne' γ * T.q) * (T.q⁻¹ * conjEG D (ha0 a).ne' δ * T.q)
    rw [Subgroup.coe_mul, map_mul]
    group)

theorem coe_theta (γ : gammaG D a R K g) :
    ((T.theta hKe γ : gammaG D a R K g) : G D a) = T.q⁻¹ * conjEG D (ha0 a).ne' γ * T.q := rfl

theorem theta_theta (γ : gammaG D a R K g) : T.theta hKe (T.theta hKe γ) = γ := by
  apply Subtype.ext
  rw [coe_theta, coe_theta, map_mul, map_mul, map_inv, conjEG_conjEG, T.conjEG_q]
  group

/-- `σ_g(x) = q⁻¹ r_e x̄` on `𝒟⁺`. -/
def tau (x : DPlus D a) : DPlus D a :=
  ⟨T.q⁻¹ • sigmaD D a x, (smul_mem_domainPlus_iff D a _
    ((sigmaD_mem_domainPlus_iff D a _).mpr x.2)).mpr (inv_mem T.q_mem)⟩

theorem coe_tau (x : DPlus D a) : (T.tau x : RealDomain D a) = T.q⁻¹ • sigmaD D a x := rfl

theorem tau_tau (x : DPlus D a) : T.tau (T.tau x) = x := by
  apply Subtype.ext
  rw [coe_tau, coe_tau, sigmaD_smul, sigmaD_sigmaD, smul_smul, map_inv, T.conjEG_q, inv_inv,
    inv_mul_cancel, one_smul]

theorem tau_smul (δ : gammaG D a R K g) (x : DPlus D a) :
    T.tau (δ • x) = T.theta hKe δ • T.tau x := by
  apply Subtype.ext
  rw [coe_smul_gammaG, coe_tau, coe_tau, coe_smul_gammaG, coe_theta, sigmaD_smul, smul_smul,
    smul_smul]
  congr 1
  group

theorem continuous_tau : Continuous T.tau :=
  ((continuous_smul_G D a _).comp ((continuous_sigmaD D a).comp continuous_subtypeVal)).subtype_mk _

include hKe in
/-- The data of Rohlfs' lemma for `(𝒟⁺, Γ_g, θ_g, σ_g)`. -/
def rohlfs : RohlfsData (gammaG D a R K g) (DPlus D a) where
  θ := T.theta hKe
  θ_θ := T.theta_theta hKe
  τ := T.tau
  τ_τ := T.tau_tau
  τ_smul := T.tau_smul hKe

/-- `σ[x, g] = [σ_g x, g]` on the chart of `g`. -/
theorem sigmaSh_chart (p : QuotG D a R K g) :
    sigmaSh D a R (ha0 a) K hKe (chart D a R K g p) =
      chart D a R K g ((T.rohlfs hKe).tauBar p) := by
  induction p using Quotient.inductionOn with
  | h x =>
  show sigmaSh D a R (ha0 a) K hKe (Sh.mk D a R (ha0 a) K x g) =
    Sh.mk D a R (ha0 a) K (T.q⁻¹ • sigmaD D a x) g
  rw [sigmaSh_mk, Sh.mk_eq_mk_iff]
  refine ⟨T.q⁻¹, T.k⁻¹, K.inv_mem T.k_mem, rfl, ?_⟩
  rw [T.adE_eq, map_inv]
  group

theorem sigmaSh_chart_eq_iff (p : QuotG D a R K g) :
    sigmaSh D a R (ha0 a) K hKe (chart D a R K g p) = chart D a R K g p ↔
      (T.rohlfs hKe).tauBar p = p := by
  rw [T.sigmaSh_chart hKe, (chart_injective D a R K g).eq_iff]

end TwistDatum

variable (D a R K)

/-- **Existence of a normalised twist datum** (`gt-short` §5): if the chart of `g` meets
`Fix(σ)`, at `[x, g]`, there is a normalised `(q, k)` with `σ_g(x) = x`. Uses Lemma 3.3. -/
theorem exists_twistDatum (hneat : IsNeatLevel ℂ K) (hP : ProperlyDiscontinuousLevel D a R K)
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K) (g : GAf D a R) (x : DPlus D a)
    (hx : sigmaSh D a R (ha0 a) K hKe (Sh.mk D a R (ha0 a) K x g) =
      Sh.mk D a R (ha0 a) K x g) :
    ∃ T : TwistDatum D a R K g, T.tau x = x := by
  rw [sigmaSh_mk, Sh.mk_eq_mk_iff] at hx
  obtain ⟨γ, k, hk, h1, h2⟩ := hx
  have hσx : sigmaD D a x ∈ domainPlus D a := (sigmaD_mem_domainPlus_iff D a _).mpr x.2
  have hγ : γ ∈ GPlusQ D a (ha0 a).ne' := (smul_mem_domainPlus_iff D a γ hσx).mp (h1 ▸ x.2)
  -- `x = γ σ x`, so `σ x = (e γ e⁻¹) x` and `γ (e γ e⁻¹)` fixes `x`
  have hfix : (γ * conjEG D (ha0 a).ne' γ) • (x : RealDomain D a) = x := by
    have h3 : sigmaD D a x = conjEG D (ha0 a).ne' γ • (x : RealDomain D a) := by
      conv_lhs => rw [show (x : RealDomain D a) = γ • sigmaD D a x from h1]
      rw [sigmaD_smul, sigmaD_sigmaD]
    rw [mul_smul, ← h3]
    exact h1.symm
  have h4 : adEAdelic D a R (ha0 a).ne' g =
      diagQ D a R (conjEG D (ha0 a).ne' γ) * g * adEAdelic D a R (ha0 a).ne' k := by
    conv_lhs => rw [h2]
    rw [map_mul, map_mul, adEAdelic_adEAdelic, adEAdelic_diagQ]
  have h5 : g = diagQ D a R γ * diagQ D a R (conjEG D (ha0 a).ne' γ) * g *
      (adEAdelic D a R (ha0 a).ne' k * k) := by
    conv_lhs => rw [h2, h4]
    group
  have hmem : γ * conjEG D (ha0 a).ne' γ ∈ levelGroup D a R K g := by
    rw [mem_levelGroup_iff, map_mul]
    have h6 : diagQ D a R γ * diagQ D a R (conjEG D (ha0 a).ne' γ) * g =
        g * (adEAdelic D a R (ha0 a).ne' k * k)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← h5]
    rw [mul_assoc, h6, inv_mul_cancel_left]
    exact K.inv_mem (K.mul_mem (hKe k hk) hk)
  have hone := levelGroup_eq_one_of_smul_eq D a R K hneat hP g hmem hfix
  refine ⟨⟨γ⁻¹, inv_mem hγ, k⁻¹, K.inv_mem hk, ?_, ?_⟩, ?_⟩
  · rw [map_inv]
    conv_rhs => rw [h2]
    group
  · rw [map_inv, ← mul_inv_rev, hone, inv_one]
  · apply Subtype.ext
    show γ⁻¹⁻¹ • sigmaD D a x = x
    rw [inv_inv]
    exact h1.symm

/-! ### Topology of `𝒟` (from DomainComplex.lean's tube-domain chart) -/

instance instT2SpaceRealDomain : T2Space (RealDomain D a) :=
  (isOpenEmbedding_domainChart D a).isEmbedding.t2Space

instance instLocallyCompactSpaceRealDomain : LocallyCompactSpace (RealDomain D a) :=
  (isOpenEmbedding_domainChart D a).locallyCompactSpace

instance instLocallyCompactSpaceDPlus : LocallyCompactSpace (DPlus D a) :=
  (isOpen_domainPlus D a).locallyCompactSpace

/-! ### The fixed locus and its pieces -/

variable (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K)

include hKe in
/-- The fixed locus `Sh_K(ℂ)^σ` (`= Sh̃_{K,F}(ℝ)` once part (1) is available). -/
def fixSh : Set (Sh D a R (ha0 a) K) := {z | sigmaSh D a R (ha0 a) K hKe z = z}

/-- The piece `Γ_{g,γ} \ 𝒟_g^{(γ)}` of `Fix(σ)` attached to a class `c ∈ H¹(θ_g, Γ_g)`: the image
in `Sh_K(ℂ)` of `{x ∈ 𝒟⁺ : σ_g x = γ x}`, `γ ∈ c`. -/
def fixPiece {g : GAf D a R} (T : TwistDatum D a R K g) (c : (T.rohlfs hKe).H1) :
    Set (Sh D a R (ha0 a) K) :=
  chart D a R K g '' (T.rohlfs hKe).classPiece c

variable {D a R K}

theorem chart_mem_fixSh_iff {g : GAf D a R} (T : TwistDatum D a R K g) (p : QuotG D a R K g) :
    chart D a R K g p ∈ fixSh D a R K hKe ↔ (T.rohlfs hKe).tauBar p = p :=
  T.sigmaSh_chart_eq_iff hKe p

theorem fixedPoints_tauBar_eq {g : GAf D a R} (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a R K) (T : TwistDatum D a R K g) :
    Function.fixedPoints (T.rohlfs hKe).tauBar = ⋃ c, (T.rohlfs hKe).classPiece c :=
  (T.rohlfs hKe).fixedPoints_tauBar_eq_iUnion (gammaG_free D a R K hneat hP g)

theorem fixPiece_subset_fixSh {g : GAf D a R} (T : TwistDatum D a R K g)
    (c : (T.rohlfs hKe).H1) : fixPiece D a R K hKe T c ⊆ fixSh D a R K hKe := by
  rintro _ ⟨p, hp, rfl⟩
  rw [chart_mem_fixSh_iff hKe T]
  induction c using Quotient.inductionOn with
  | h γ => exact (T.rohlfs hKe).piece_subset_fixedPoints γ.1 hp

theorem fixPiece_subset_range {g : GAf D a R} (T : TwistDatum D a R K g)
    (c : (T.rohlfs hKe).H1) : fixPiece D a R K hKe T c ⊆ Set.range (chart D a R K g) :=
  Set.image_subset_range _ _

/-- Pieces of distinct classes of the same chart are disjoint. -/
theorem disjoint_fixPiece {g : GAf D a R} (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a R K) (T : TwistDatum D a R K g)
    {c c' : (T.rohlfs hKe).H1} (h : c ≠ c') :
    Disjoint (fixPiece D a R K hKe T c) (fixPiece D a R K hKe T c') :=
  (Set.disjoint_image_iff (chart_injective D a R K g)).mpr
    ((T.rohlfs hKe).classPiece_pairwise_disjoint (gammaG_free D a R K hneat hP g) h)

/-- Each piece is open in `Fix(σ)`. -/
theorem isOpen_fixPiece {g : GAf D a R} (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a R K) (hKo : IsOpen (K : Set (GAf D a R)))
    (T : TwistDatum D a R K g) (c : (T.rohlfs hKe).H1) :
    IsOpen ((↑) ⁻¹' fixPiece D a R K hKe T c : Set (fixSh D a R K hKe)) := by
  induction c using Quotient.inductionOn with
  | h γ =>
  have := properlyDiscontinuousSMul_gammaG D a R K hP g
  have hop := ((T.rohlfs hKe).isClopen_piece (gammaG_free D a R K hneat hP g) T.continuous_tau γ.1).isOpen
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp hop
  have hpiece : fixPiece D a R K hKe T (Quotient.mk _ γ) = chart D a R K g '' (T.rohlfs hKe).piece γ.1 := rfl
  have key : ((↑) ⁻¹' fixPiece D a R K hKe T (Quotient.mk _ γ) : Set (fixSh D a R K hKe)) =
      (↑) ⁻¹' (chart D a R K g '' O) := by
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, hpiece]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpf : p ∈ Function.fixedPoints (T.rohlfs hKe).tauBar := (T.rohlfs hKe).piece_subset_fixedPoints γ.1 hp
      have : (⟨p, hpf⟩ : Function.fixedPoints (T.rohlfs hKe).tauBar) ∈ (↑) ⁻¹' O := by
        rw [hOeq]; exact hp
      exact ⟨p, this, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hpf : p ∈ Function.fixedPoints (T.rohlfs hKe).tauBar := (chart_mem_fixSh_iff hKe T p).mp hz
      have : (⟨p, hpf⟩ : Function.fixedPoints (T.rohlfs hKe).tauBar) ∈ (↑) ⁻¹' (T.rohlfs hKe).piece γ.1 := by
        rw [← hOeq]; exact hp
      exact ⟨p, this, rfl⟩
  rw [key]
  exact (isOpenMap_chart D a R K hKo g O hO).preimage continuous_subtypeVal

/-- **Each piece is open and closed in `Fix(σ)`** (`gt-short` Theorem 1.1(3), Lemma 4.1(3)). -/
theorem isClopen_fixPiece {g : GAf D a R} (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a R K) (hKo : IsOpen (K : Set (GAf D a R)))
    (T : TwistDatum D a R K g) (c : (T.rohlfs hKe).H1) :
    IsClopen ((↑) ⁻¹' fixPiece D a R K hKe T c : Set (fixSh D a R K hKe)) := by
  refine ⟨?_, isOpen_fixPiece hKe hneat hP hKo T c⟩
  have hc : ((↑) ⁻¹' fixPiece D a R K hKe T c : Set (fixSh D a R K hKe))ᶜ =
      (↑) ⁻¹' (Set.range (chart D a R K g))ᶜ ∪
        ⋃ (c' : (T.rohlfs hKe).H1) (_ : c' ≠ c), (↑) ⁻¹' fixPiece D a R K hKe T c' := by
    ext ⟨z, hz⟩
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · intro hzc
      by_cases hr : z ∈ Set.range (chart D a R K g)
      · obtain ⟨p, rfl⟩ := hr
        have hpf : p ∈ Function.fixedPoints (T.rohlfs hKe).tauBar :=
          (chart_mem_fixSh_iff hKe T p).mp hz
        rw [fixedPoints_tauBar_eq hKe hneat hP T, Set.mem_iUnion] at hpf
        obtain ⟨c', hc'⟩ := hpf
        refine Or.inr ⟨c', fun h => hzc ?_, p, hc', rfl⟩
        subst h
        exact ⟨p, hc', rfl⟩
      · exact Or.inl hr
    · rintro (hr | ⟨c', hc', hz'⟩) hzc
      · exact hr (fixPiece_subset_range hKe T c hzc)
      · exact Set.disjoint_left.mp (disjoint_fixPiece hKe hneat hP T hc') hz' hzc
  rw [← isOpen_compl_iff, hc]
  exact ((isClopen_range_chart D a R K hKo g).isClosed.isOpen_compl.preimage
    continuous_subtypeVal).union
    (isOpen_iUnion fun c' => isOpen_iUnion fun _ => isOpen_fixPiece hKe hneat hP hKo T c')

/-- **Each piece is `Γ_{g,γ} \ 𝒟_g^{(γ)}`**: `Δ_γ \ X^{(γ)} → Sh_K(ℂ)`, `[x] ↦ [x, g]`, is a
topological embedding with image the piece of `γ` (`gt-short` Theorem 1.1(3), Lemma 4.1(3)). -/
theorem isEmbedding_chart_pieceMap {g : GAf D a R} (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a R K) (hKo : IsOpen (K : Set (GAf D a R)))
    (T : TwistDatum D a R K g) (γ : gammaG D a R K g) :
    Topology.IsEmbedding (fun p => chart D a R K g ((T.rohlfs hKe).pieceMap γ p)) := by
  have := properlyDiscontinuousSMul_gammaG D a R K hP g
  exact (isOpenEmbedding_chart D a R K hKo g).isEmbedding.comp
    ((T.rohlfs hKe).pieceMap_isEmbedding (gammaG_free D a R K hneat hP g) T.continuous_tau γ)

theorem range_chart_pieceMap {g : GAf D a R} (T : TwistDatum D a R K g) (γ : gammaG D a R K g)
    (hγ : (T.rohlfs hKe).IsCocycle γ) :
    Set.range (fun p => chart D a R K g ((T.rohlfs hKe).pieceMap γ p)) =
      fixPiece D a R K hKe T (Quotient.mk _ ⟨γ, hγ⟩) := by
  rw [Set.range_comp' (chart D a R K g), RohlfsData.range_pieceMap]
  rfl

/-! ### Theorem 1.1(3): the decomposition of `Fix(σ)` -/

include hKe in
variable (D a R K) in
/-- The component `Γ_j \ 𝒟⁺` (chart of `g_j`) meets `Fix(σ)`. -/
def MeetsFix (j : CompIndex D a R (ha0 a) K) : Prop :=
  ∃ x : DPlus D a, Sh.mk D a R (ha0 a) K x (compRep D a R (ha0 a) K j) ∈ fixSh D a R K hKe

/-- Every component meeting `Fix(σ)` has a normalised twist datum (`gt-short` §5). -/
theorem exists_twistDatum_of_meetsFix (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a R K) {j : CompIndex D a R (ha0 a) K}
    (hj : MeetsFix D a R K hKe j) : Nonempty (TwistDatum D a R K (compRep D a R (ha0 a) K j)) := by
  obtain ⟨x, hx⟩ := hj
  obtain ⟨T, -⟩ := exists_twistDatum D a R K hneat hP hKe _ x hx
  exact ⟨T⟩

/-- **Theorem 1.1(3), covering.** For any choice of normalised twist data `T j` on the
components meeting `Fix(σ)`, `Fix(σ)` is the union over those components `j` and over
`H¹(θ_j, Γ_j)` of the pieces `Γ_{j,γ} \ 𝒟_j^{(γ)}`. -/
theorem fixSh_eq_iUnion (hneat : IsNeatLevel ℂ K) (hP : ProperlyDiscontinuousLevel D a R K)
    (T : ∀ j, MeetsFix D a R K hKe j → TwistDatum D a R K (compRep D a R (ha0 a) K j)) :
    fixSh D a R K hKe =
      ⋃ (j : CompIndex D a R (ha0 a) K) (h : MeetsFix D a R K hKe j),
        ⋃ c : ((T j h).rohlfs hKe).H1, fixPiece D a R K hKe (T j h) c := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨j, x, rfl⟩ := exists_chart_compRep_eq D a R K z
    have hj : MeetsFix D a R K hKe j := ⟨x, hz⟩
    have hpf := (chart_mem_fixSh_iff hKe (T j hj) _).mp hz
    have hpf' : Quotient.mk _ x ∈ Function.fixedPoints ((T j hj).rohlfs hKe).tauBar := hpf
    rw [fixedPoints_tauBar_eq hKe hneat hP (T j hj), Set.mem_iUnion] at hpf'
    obtain ⟨c, hc⟩ := hpf'
    exact Set.mem_iUnion₂.mpr ⟨j, hj, Set.mem_iUnion.mpr ⟨c, _, hc, rfl⟩⟩
  · refine Set.iUnion₂_subset fun j h => Set.iUnion_subset fun c => ?_
    exact fixPiece_subset_fixSh hKe (T j h) c

/-- **Theorem 1.1(3), disjointness.** The pieces are pairwise disjoint. -/
theorem pairwise_disjoint_fixPiece (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a R K)
    (T : ∀ j, MeetsFix D a R K hKe j → TwistDatum D a R K (compRep D a R (ha0 a) K j)) :
    Pairwise fun s s' : (Σ j : {j // MeetsFix D a R K hKe j}, ((T j.1 j.2).rohlfs hKe).H1) =>
      Disjoint (fixPiece D a R K hKe (T s.1.1 s.1.2) s.2)
        (fixPiece D a R K hKe (T s'.1.1 s'.1.2) s'.2) := by
  rintro ⟨⟨j, hj⟩, c⟩ ⟨⟨j', hj'⟩, c'⟩ hne
  by_cases hjj : j = j'
  · subst hjj
    have hc : c ≠ c' := fun h => hne (by subst h; rfl)
    exact disjoint_fixPiece hKe hneat hP (T j hj) hc
  · exact (disjoint_range_chart_compRep D a R K hjj).mono (fixPiece_subset_range hKe _ _)
      (fixPiece_subset_range hKe _ _)

/-- **Theorem 1.1(3), finiteness of the components** from finiteness of
`G(ℚ) \ G(𝔸_f) / K` (Milne 5.13 + `[G(ℚ):G(ℚ)₊] ≤ 2`). Finiteness of each `H¹(θ_j, Γ_j)`
is box B1 (Borel–Serre, approved 2026-12-21), proved as `H1Finite.finite_h1_gammaG` for
compact open `K` and assembled in FinalTheorem.lean. -/
theorem finite_meetsFix
    (hfin : Finite (DoubleCoset.Quotient
      ((finiteDiagonal R ℚ (gspinHopf D a)).range : Set (GAf D a R)) (K : Set (GAf D a R)))) :
    Finite {j // MeetsFix D a R K hKe j} :=
  haveI := finite_compIndex_of_finite D a R (ha0 a) K hfin
  Subtype.finite

open NumberField in
/-- **Theorem 1.1(3), finiteness of the components, over `𝓞 ℚ`**, for open `K`, given an
integral model of `G` over `𝓞 ℚ` (box B2 via `ShimuraComplex.finite_compIndex`). -/
theorem finite_meetsFix_of_integralModel {K : Subgroup (GAf D a (𝓞 ℚ))}
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K)
    (M : TauCeti.IntegralModel.SIntegerModel (𝓞 ℚ) ℚ (gspinHopf D a) ∅)
    (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ)))) : Finite {j // MeetsFix D a (𝓞 ℚ) K hKe j} :=
  haveI := finite_compIndex D a (ha0 a) K M hKo
  Subtype.finite

/-! ### Theorem 1.1(2): the distinguished component -/

variable (D a R K) in
/-- The trivial datum for `g = 1`: `q = 1`, `k = 1` (`σ_1 = σ_𝒟`, `θ_1 = Ad(e)`). -/
def trivialDatum : TwistDatum D a R K 1 where
  q := 1
  q_mem := one_mem _
  k := 1
  k_mem := K.one_mem
  adE_eq := by simp
  cocycle := by simp

theorem trivialDatum_isCocycle_one :
    ((trivialDatum D a R K).rohlfs hKe).IsCocycle 1 := by
  simp [RohlfsData.IsCocycle]

/-- `Γ_K = G(ℚ)₊ ∩ K` and the twisted centraliser of `1` is `{γ ∈ Γ_K : e γ e⁻¹ = γ}`. -/
theorem mem_twistedCentralizer_one_iff (δ : gammaG D a R K 1) :
    δ ∈ ((trivialDatum D a R K).rohlfs hKe).twistedCentralizer 1 ↔
      conjEG D (ha0 a).ne' δ = δ := by
  rw [RohlfsData.mem_twistedCentralizer_iff, mul_one, one_mul, Subtype.ext_iff]
  show (1 : G D a)⁻¹ * conjEG D (ha0 a).ne' δ * 1 = δ ↔ _
  simp

/-- `X^{(1)} = ℋ_e`: for the trivial datum, `{x ∈ 𝒟⁺ : σ_𝒟 x = x}` is the hyperbolic locus. -/
theorem mem_twistedFixed_one_iff (x : DPlus D a) :
    x ∈ ((trivialDatum D a R K).rohlfs hKe).twistedFixed 1 ↔
      (x : RealDomain D a) ∈ hyperbolicLocus D a (ha0 a) := by
  rw [← fix_sigmaD_inter_domainPlus D a (ha0 a)]
  show (trivialDatum D a R K).tau x = 1 • x ↔ _
  rw [one_smul, Subtype.ext_iff, TwistDatum.coe_tau]
  show (1 : G D a)⁻¹ • sigmaD D a x = x ↔ _
  simp [x.2]

theorem continuous_hyperboloidFrame :
    Continuous (hyperboloidFrame D a (ha0 a)) := by
  unfold hyperboloidFrame hyperboloidVector
  exact Continuous.subtype_mk (continuous_const.prodMk
    ((continuous_upperHyperboloid_val D).prodMk continuous_const)) _

theorem continuous_planeOfHyperboloid :
    Continuous (planeOfHyperboloid D a (ha0 a)) :=
  continuous_quotient_mk'.comp continuous_hyperboloidFrame

variable (D a R K) in
/-- **The map of Theorem 1.1(2)**, on `Γ' \ ℋ_e` with `Γ' = Stab_{Γ_K}(ℋ_e)`
(`= {γ ∈ Γ_K : e γ e⁻¹ = γ}`, `mem_twistedCentralizer_one_iff`, `smul_hyperbolicLocus_iff`):
`[x] ↦ [x, 1]`. -/
def componentMap :
    MulAction.orbitRel.Quotient (((trivialDatum D a R K).rohlfs hKe).twistedCentralizer 1)
      (((trivialDatum D a R K).rohlfs hKe).twistedFixed 1) → Sh D a R (ha0 a) K :=
  fun p => chart D a R K 1 (((trivialDatum D a R K).rohlfs hKe).pieceMap 1 p)

/-- **Theorem 1.1(2), embedding.** -/
theorem isEmbedding_componentMap (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a R K) (hKo : IsOpen (K : Set (GAf D a R))) :
    Topology.IsEmbedding (componentMap D a R K hKe) :=
  isEmbedding_chart_pieceMap hKe hneat hP hKo _ 1

/-- **Theorem 1.1(2), image**: `{[x_w, 1] : w ∈ ℋ_M}`. -/
theorem range_componentMap :
    Set.range (componentMap D a R K hKe) =
      Set.range fun w : UpperHyperboloid D => Sh.mk D a R (ha0 a) K (planeOfHyperboloid D a (ha0 a) w) 1 := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    induction p using Quotient.inductionOn with
    | h x =>
    obtain ⟨w, hw⟩ := (mem_twistedFixed_one_iff hKe x.1).mp x.2
    refine ⟨w, ?_⟩
    show Sh.mk D a R (ha0 a) K (planeOfHyperboloid D a (ha0 a) w) 1 = _
    rw [hw]
    rfl
  · rintro ⟨w, rfl⟩
    have hx : planeOfHyperboloid D a (ha0 a) w ∈ domainPlus D a :=
      planeOfHyperboloid_mem_domainPlus D a (ha0 a) w
    exact ⟨Quotient.mk _ ⟨⟨_, hx⟩, (mem_twistedFixed_one_iff hKe ⟨_, hx⟩).mpr ⟨w, rfl⟩⟩, rfl⟩

theorem range_componentMap_eq_fixPiece :
    Set.range (componentMap D a R K hKe) =
      fixPiece D a R K hKe (trivialDatum D a R K) (Quotient.mk _ ⟨1, trivialDatum_isCocycle_one hKe⟩) :=
  range_chart_pieceMap hKe _ 1 _

theorem isConnected_range_componentMap :
    IsConnected (Set.range (componentMap D a R K hKe)) := by
  rw [range_componentMap]
  exact isConnected_range ((continuous_Sh_mk D a R (ha0 a) K).comp
    ((continuous_planeOfHyperboloid (D := D) (a := a)).prodMk continuous_const))

theorem range_componentMap_subset_fixSh :
    Set.range (componentMap D a R K hKe) ⊆ fixSh D a R K hKe := by
  rw [range_componentMap_eq_fixPiece]
  exact fixPiece_subset_fixSh hKe _ _

/-- **Theorem 1.1(2), component.** The image of `Γ' \ ℋ_e → Sh_K(ℂ)` is a connected component
of `Fix(σ)`. -/
theorem preimage_range_componentMap_eq_connectedComponent (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a R K) (hKo : IsOpen (K : Set (GAf D a R)))
    (z : fixSh D a R K hKe) (hz : (z : Sh D a R (ha0 a) K) ∈ Set.range (componentMap D a R K hKe)) :
    ((↑) ⁻¹' Set.range (componentMap D a R K hKe) : Set (fixSh D a R K hKe)) =
      connectedComponent z := by
  have hcl : IsClopen ((↑) ⁻¹' Set.range (componentMap D a R K hKe) : Set (fixSh D a R K hKe)) := by
    rw [range_componentMap_eq_fixPiece]
    exact isClopen_fixPiece hKe hneat hP hKo _ _
  have hconn : IsPreconnected
      ((↑) ⁻¹' Set.range (componentMap D a R K hKe) : Set (fixSh D a R K hKe)) := by
    have h := (isConnected_range_componentMap hKe).isPreconnected
    have hsub := range_componentMap_subset_fixSh hKe
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Set.image_preimage_eq_inter_range,
      Subtype.range_val, Set.inter_eq_left.mpr hsub]
    exact h
  exact Set.Subset.antisymm (hconn.subset_connectedComponent hz) (hcl.connectedComponent_subset hz)

/-! ### Lemma 3.3: the stabiliser of `ℋ_e` -/

include hKe in
/-- **Lemma 3.3, `Stab_{Γ_K}(ℋ_e) = {γ ∈ Γ_K : e γ e⁻¹ = γ}`.** -/
theorem smul_hyperbolicLocus_iff (hneat : IsNeatLevel ℂ K) (hP : ProperlyDiscontinuousLevel D a R K)
    {γ : G D a} (hγ : γ ∈ gammaG D a R K 1) :
    (γ • ·) '' hyperbolicLocus D a (ha0 a) = hyperbolicLocus D a (ha0 a) ↔
      conjEG D (ha0 a).ne' γ = γ := by
  obtain ⟨hγ1, hγ2⟩ := (mem_gammaG_iff D a R K 1 γ).mp hγ
  have hK1 : diagQ D a R γ ∈ K := by simpa [mem_levelGroup_iff] using hγ2
  have hfix : ∀ {δ : G D a} {x : RealDomain D a}, x ∈ hyperbolicLocus D a (ha0 a) →
      δ ∈ GPlusQ D a (ha0 a).ne' → conjEG D (ha0 a).ne' δ = δ →
      δ • x ∈ hyperbolicLocus D a (ha0 a) := by
    intro δ x hx hδ hcδ
    rw [← fix_sigmaD_inter_domainPlus D a (ha0 a)] at hx ⊢
    refine ⟨?_, (smul_mem_domainPlus_iff D a δ hx.2).mpr hδ⟩
    have hx1 : sigmaD D a x = x := hx.1
    show sigmaD D a (δ • x) = δ • x
    rw [sigmaD_smul, hcδ, hx1]
  constructor
  · intro h
    set x₀ := planeOfHyperboloid D a (ha0 a) (hyperboloidBasepoint D)
    have hx₀ : x₀ ∈ hyperbolicLocus D a (ha0 a) := ⟨_, rfl⟩
    have hγx : γ • x₀ ∈ hyperbolicLocus D a (ha0 a) := h ▸ ⟨x₀, hx₀, rfl⟩
    rw [← fix_sigmaD_inter_domainPlus D a (ha0 a)] at hx₀ hγx
    have e0 : sigmaD D a x₀ = x₀ := hx₀.1
    have e1 : sigmaD D a (γ • x₀) = γ • x₀ := hγx.1
    have h0 : conjEG D (ha0 a).ne' γ • x₀ = γ • x₀ := by
      have := sigmaD_smul D a γ x₀
      rw [e1, e0] at this
      exact this.symm
    have h1 : (γ⁻¹ * conjEG D (ha0 a).ne' γ) • x₀ = x₀ := by
      rw [mul_smul, h0, inv_smul_smul]
    have hmem : γ⁻¹ * conjEG D (ha0 a).ne' γ ∈ levelGroup D a R K 1 := by
      rw [mem_levelGroup_iff, inv_one, one_mul, mul_one, map_mul, map_inv, ← adEAdelic_diagQ]
      exact K.mul_mem (K.inv_mem hK1) (hKe _ hK1)
    have := levelGroup_eq_one_of_smul_eq D a R K hneat hP 1 hmem h1
    rw [inv_mul_eq_one] at this
    exact this.symm
  · intro hc
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hfix hx hγ1 hc
    · intro x hx
      refine ⟨γ⁻¹ • x, hfix hx (inv_mem hγ1) (by rw [map_inv, hc]), smul_inv_smul γ x⟩

/-! ### `ℋ_M ≅ ℋ_e`: the inverse of `w ↦ x_w` -/

variable (D a) in
/-- For a frame `(u, v)` of an oriented plane containing `e`, the `M`-component
`u_e v - v_e u` (`u_e` the `e`-coordinate); it is unchanged up to the positive factor
`det` under change of oriented frame. -/
def frameW (p : RealMtilde D × RealMtilde D) : RealM D := p.1.2 • p.2.1 - p.2.2 • p.1.1

variable (D a) in
/-- The normalised vector `w = (Q w₁)^{-1/2} w₁`, `w₁ = frameW p`. -/
def frameHyp (p : RealMtilde D × RealMtilde D) : RealM D :=
  (Real.sqrt (realFormM D (frameW D p)))⁻¹ • frameW D p

theorem frameW_of_frameRel {p q : RealMtilde D × RealMtilde D} (h : FrameRel p q) :
    ∃ d : ℝ, 0 < d ∧ frameW D q = d • frameW D p := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := h
  refine ⟨α * δ - β * γ, hdet, ?_⟩
  simp only [frameW, h1, h2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  module

theorem frameHyp_of_frameRel {p q : RealMtilde D × RealMtilde D} (h : FrameRel p q) :
    frameHyp D q = frameHyp D p := by
  obtain ⟨d, hd, hw⟩ := frameW_of_frameRel h
  simp only [frameHyp, hw, QuadraticMap.map_smul, smul_eq_mul, smul_smul]
  rw [Real.sqrt_mul (mul_self_nonneg d), Real.sqrt_mul_self hd.le, mul_inv, mul_comm d⁻¹,
    mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]

theorem posW_of_frameRel {p q : RealMtilde D × RealMtilde D} (h : FrameRel p q) :
    0 < realFormM D (frameW D p) ↔ 0 < realFormM D (frameW D q) := by
  obtain ⟨d, hd, hw⟩ := frameW_of_frameRel h
  rw [hw, QuadraticMap.map_smul, smul_eq_mul]
  exact ⟨fun h => mul_pos (mul_pos hd hd) h, fun h => pos_of_mul_pos_right h (mul_self_nonneg d)⟩

variable (D a) in
/-- `x ↦ w` with `x = x_w`, on all of `𝒟` (meaningful on `ℋ_e`). -/
def hypOfPlane : RealDomain D a → RealM D :=
  Quotient.lift (fun p => frameHyp D p.1) fun _ _ h => (frameHyp_of_frameRel h).symm

variable (D a) in
/-- The open set of planes where `frameW` is positive. -/
def posWSet : Set (RealDomain D a) :=
  {x | Quotient.lift (fun p => 0 < realFormM D (frameW D p.1))
    (fun _ _ h => propext (posW_of_frameRel h)) x}

theorem continuous_realFormM : Continuous (realFormM D) := by
  have h : (realFormM D : RealM D → ℝ) = fun m => m.1.1 * m.1.2 - realVectorNorm D m.2 :=
    funext (realFormM_apply D)
  rw [h]
  exact (by fun_prop : Continuous fun m : RealM D => m.1.1 * m.1.2).sub
    ((continuous_realVectorNorm D).comp continuous_snd)

theorem isOpen_posWSet : IsOpen (posWSet D a) := by
  rw [← (isQuotientMap_quotient_mk' (s := frameSetoid (realFormMtilde D a))).isOpen_preimage]
  have hc : Continuous fun p : PositiveFrame (realFormMtilde D a) => frameW D p.1 := by
    unfold frameW
    fun_prop
  show IsOpen {p : PositiveFrame (realFormMtilde D a) | 0 < realFormM D (frameW D p.1)}
  exact isOpen_lt continuous_const (continuous_realFormM.comp hc)

theorem continuousOn_hypOfPlane : ContinuousOn (hypOfPlane D a) (posWSet D a) := by
  rw [(isQuotientMap_quotient_mk' (s := frameSetoid (realFormMtilde D a))).continuousOn_isOpen_iff
    isOpen_posWSet]
  have hc : Continuous fun p : PositiveFrame (realFormMtilde D a) => frameW D p.1 := by
    unfold frameW
    fun_prop
  have hq : Continuous fun p : PositiveFrame (realFormMtilde D a) => realFormM D (frameW D p.1) :=
    continuous_realFormM.comp hc
  intro p hp
  have hp' : 0 < realFormM D (frameW D p.1) := hp
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (fun p : PositiveFrame (realFormMtilde D a) =>
    (Real.sqrt (realFormM D (frameW D p.1)))⁻¹ • frameW D p.1) p
  exact ((Real.continuous_sqrt.comp hq).continuousAt.inv₀ (Real.sqrt_pos.mpr hp').ne').smul
    hc.continuousAt

theorem frameW_hyperboloidFrame (w : UpperHyperboloid D) :
    frameW D (hyperboloidFrame D a (ha0 a) w).1 = w.1 := by
  simp [frameW, hyperboloidFrame, hyperboloidVector, realE]

theorem hypOfPlane_planeOfHyperboloid (w : UpperHyperboloid D) :
    hypOfPlane D a (planeOfHyperboloid D a (ha0 a) w) = w.1 := by
  show frameHyp D (hyperboloidFrame D a (ha0 a) w).1 = w.1
  rw [frameHyp, frameW_hyperboloidFrame, w.2.1, Real.sqrt_one, inv_one, one_smul]

theorem planeOfHyperboloid_mem_posWSet (w : UpperHyperboloid D) :
    planeOfHyperboloid D a (ha0 a) w ∈ posWSet D a := by
  show 0 < realFormM D (frameW D (hyperboloidFrame D a (ha0 a) w).1)
  rw [frameW_hyperboloidFrame, w.2.1]
  exact one_pos

/-- `w ↦ x_w` is injective. -/
theorem planeOfHyperboloid_injective :
    Function.Injective (planeOfHyperboloid D a (ha0 a)) := fun w w' h => by
  have := congrArg (hypOfPlane D a) h
  rw [hypOfPlane_planeOfHyperboloid, hypOfPlane_planeOfHyperboloid] at this
  exact Subtype.ext this

/-! ### Theorem 1.1(2) on `Γ' \ ℋ_M` -/

variable (D a R K) in
/-- `X^{(1)} = {x ∈ 𝒟⁺ : σ_𝒟 x = x}` (`= ℋ_e`, `mem_twistedFixed_one_iff`). -/
abbrev Xe : Type := ((trivialDatum D a R K).rohlfs hKe).twistedFixed 1

variable (D a R K) in
/-- `Γ' = {γ ∈ Γ_K : e γ e⁻¹ = γ}` (`mem_twistedCentralizer_one_iff`). -/
abbrev GammaE : Type := ((trivialDatum D a R K).rohlfs hKe).twistedCentralizer 1

variable (D a R K) in
/-- `w ↦ x_w` as a map `ℋ_M → X^{(1)}`. -/
def toXe (w : UpperHyperboloid D) : Xe D a R K hKe :=
  ⟨⟨planeOfHyperboloid D a (ha0 a) w, planeOfHyperboloid_mem_domainPlus D a (ha0 a) w⟩,
    (mem_twistedFixed_one_iff hKe _).mpr ⟨w, rfl⟩⟩

theorem exists_toXe_eq (x : Xe D a R K hKe) : ∃ w, toXe D a R K hKe w = x := by
  obtain ⟨w, hw⟩ := (mem_twistedFixed_one_iff hKe x.1).mp x.2
  exact ⟨w, Subtype.ext (Subtype.ext hw)⟩

theorem hypOfPlane_mem (x : Xe D a R K hKe) :
    realFormM D (hypOfPlane D a ((x : DPlus D a) : RealDomain D a)) = 1 ∧
      0 < (hypOfPlane D a ((x : DPlus D a) : RealDomain D a)).1.1 +
        (hypOfPlane D a ((x : DPlus D a) : RealDomain D a)).1.2 := by
  obtain ⟨w, rfl⟩ := exists_toXe_eq hKe x
  show realFormM D (hypOfPlane D a (planeOfHyperboloid D a (ha0 a) w)) = 1 ∧
    0 < (hypOfPlane D a (planeOfHyperboloid D a (ha0 a) w)).1.1 +
      (hypOfPlane D a (planeOfHyperboloid D a (ha0 a) w)).1.2
  rw [hypOfPlane_planeOfHyperboloid]
  exact w.2

variable (D a R K) in
/-- **`ℋ_M ≅ ℋ_e`**: `w ↦ x_w` is a homeomorphism onto `X^{(1)} = ℋ_e`. -/
def hypHomeomorph : UpperHyperboloid D ≃ₜ Xe D a R K hKe where
  toFun := toXe D a R K hKe
  invFun x := ⟨hypOfPlane D a ((x : DPlus D a) : RealDomain D a), hypOfPlane_mem hKe x⟩
  left_inv w := Subtype.ext (hypOfPlane_planeOfHyperboloid w)
  right_inv x := by
    obtain ⟨w, rfl⟩ := exists_toXe_eq hKe x
    exact congrArg (toXe D a R K hKe) (Subtype.ext (hypOfPlane_planeOfHyperboloid w))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_planeOfHyperboloid
  continuous_invFun := by
    have h : Continuous fun x : Xe D a R K hKe => hypOfPlane D a ((x : DPlus D a) : RealDomain D a) := by
      refine continuousOn_hypOfPlane.comp_continuous
        (continuous_subtypeVal.comp continuous_subtypeVal) fun x => ?_
      obtain ⟨w, rfl⟩ := exists_toXe_eq hKe x
      exact planeOfHyperboloid_mem_posWSet w
    exact Continuous.subtype_mk h _

/-! ### The honest action of `Γ'` on `ℋ_M`: `Ad(γ)` restricted to `M_ℝ = e^⊥`

For `γ ∈ G(ℚ)` with `e γ e⁻¹ = γ`, `Ad(γ)` on `M̃_ℝ` fixes `e` (`adR_realE`, from
`γ e = e γ` in the Clifford algebra) and commutes with `r_e` (`ratIso_conjEG`), so it preserves
`M_ℝ = e^⊥` (`adR_inl`); its restriction `adM γ` is an isometry of `(M_ℝ, Q)`
(`adM_form`), and for `γ ∈ G(ℚ)₊` it maps the sheet `ℋ_M` into itself (`adM_time_pos`, since
`γ` preserves `𝒟⁺`). This gives `rhoSheet : G(ℚ)₊^e →* sheetOrthogonalGroup` (HyperboloidTopology's
sheet-preserving orthogonal group), and `Γ'` acts on `ℋ_M` through it. Equivariance
`x_{Ad(γ) w} = γ x_w` is then a theorem (`planeOfHyperboloid_rhoSheet_smul`). -/

variable (D a) in
/-- `G(ℚ)₊^e = {γ ∈ G(ℚ)₊ : e γ e⁻¹ = γ}`. -/
def GPlusE : Subgroup (G D a) :=
  MonoidHom.eqLocus (conjEG D (ha0 a).ne') (MonoidHom.id _) ⊓ GPlusQ D a (ha0 a).ne'

theorem mem_GPlusE_iff (γ : G D a) :
    γ ∈ GPlusE D a ↔ conjEG D (ha0 a).ne' γ = γ ∧ γ ∈ GPlusQ D a (ha0 a).ne' := Iff.rfl

/-- `Ad(γ)` on `M̃_ℝ`, i.e. the isometry `ratIso γ`. -/
def adR (γ : G D a) : RealMtilde D ≃ₗ[ℝ] RealMtilde D :=
  ((ratIso D a (ha0 a).ne' γ : isometryGroup (realFormMtilde D a)) :
    RealMtilde D ≃ₗ[ℝ] RealMtilde D)

theorem adR_mul (γ δ : G D a) (v : RealMtilde D) : adR (γ * δ) v = adR γ (adR δ v) := by
  unfold adR
  rw [map_mul]
  rfl

theorem adR_one (v : RealMtilde D) : adR (1 : G D a) v = v := by
  unfold adR
  rw [map_one]
  rfl

/-- For `e γ e⁻¹ = γ`: `Ad(γ) e = e`. -/
theorem adR_realE {γ : G D a} (hγ : conjEG D (ha0 a).ne' γ = γ) : adR γ (realE D) = realE D := by
  have h := coe_toReal_conjEG D a (ha0 a).ne' γ
  rw [hγ] at h
  set u : (CliffordAlgebra (realFormMtilde D a))ˣ :=
    ((toReal D a (ha0 a).ne' γ : RealG D a) : (CliffordAlgebra (realFormMtilde D a))ˣ) with hu
  have hc : u * eUR D (ha0 a).ne' = eUR D (ha0 a).ne' * u := by
    calc u * eUR D (ha0 a).ne'
        = eUR D (ha0 a).ne' * u * (eUR D (ha0 a).ne')⁻¹ * eUR D (ha0 a).ne' := by rw [← h]
      _ = eUR D (ha0 a).ne' * u := by rw [inv_mul_cancel_right]
  have key : u * eUR D (ha0 a).ne' * u⁻¹ = eUR D (ha0 a).ne' := by
    rw [hc, mul_inv_cancel_right]
  apply CliffordAlgebra.ι_injective (realFormMtilde D a)
  simp only [adR, ratIso, MonoidHom.comp_apply, adIso_apply]
  rw [ι_vectorAdjointLinear]
  show (u : CliffordAlgebra (realFormMtilde D a)) *
      CliffordAlgebra.ι (realFormMtilde D a) (realE D) *
        ((u⁻¹ : (CliffordAlgebra (realFormMtilde D a))ˣ) : CliffordAlgebra (realFormMtilde D a)) =
      CliffordAlgebra.ι (realFormMtilde D a) (realE D)
  have he : CliffordAlgebra.ι (realFormMtilde D a) (realE D) =
      ((eUR D (ha0 a).ne' : (CliffordAlgebra (realFormMtilde D a))ˣ) :
        CliffordAlgebra (realFormMtilde D a)) := rfl
  rw [he, ← Units.val_mul, ← Units.val_mul, key]

/-- For `e γ e⁻¹ = γ`: `Ad(γ) = r_e Ad(γ) r_e`. -/
theorem adR_eq_conj {γ : G D a} (hγ : conjEG D (ha0 a).ne' γ = γ) (v : RealMtilde D) :
    adR γ v = realReflectE D (adR γ (realReflectE D v)) := by
  have h0 : ratIso D a (ha0 a).ne' γ =
      reflectionE D a * ratIso D a (ha0 a).ne' γ * reflectionE D a := by
    conv_lhs => rw [← hγ]
    exact ratIso_conjEG D a (ha0 a).ne' γ
  exact congrArg (fun g : isometryGroup (realFormMtilde D a) =>
    (g : RealMtilde D ≃ₗ[ℝ] RealMtilde D) v) h0

/-- For `e γ e⁻¹ = γ`, `Ad(γ)` preserves `M_ℝ = e^⊥`. -/
theorem adR_snd {γ : G D a} (hγ : conjEG D (ha0 a).ne' γ = γ) (m : RealM D) :
    (adR γ (m, 0)).2 = 0 := by
  have h := congrArg Prod.snd (adR_eq_conj hγ (m, 0))
  rw [realReflectE_of_snd (D := D) (v := ((m, 0) : RealMtilde D)) rfl, realReflectE_apply] at h
  simp only at h
  linarith

/-- `Ad(γ)` restricted to `M_ℝ`. -/
def adM (γ : G D a) : RealM D →ₗ[ℝ] RealM D :=
  LinearMap.fst ℝ (RealM D) ℝ ∘ₗ (adR γ).toLinearMap ∘ₗ LinearMap.inl ℝ (RealM D) ℝ

theorem adM_apply (γ : G D a) (m : RealM D) : adM γ m = (adR γ (m, 0)).1 := rfl

theorem adR_inl {γ : G D a} (hγ : conjEG D (ha0 a).ne' γ = γ) (m : RealM D) :
    adR γ (m, 0) = (adM γ m, 0) :=
  Prod.ext rfl (adR_snd hγ m)

theorem adM_mul (γ : G D a) {δ : G D a} (hδ : conjEG D (ha0 a).ne' δ = δ) (m : RealM D) :
    adM (γ * δ) m = adM γ (adM δ m) := by
  rw [adM_apply, adM_apply, adR_mul, adR_inl hδ m]

theorem adM_one (m : RealM D) : adM (1 : G D a) m = m := by
  rw [adM_apply, adR_one]

/-- `Ad(γ)|_{M_ℝ}` is an isometry of `(M_ℝ, Q)`. -/
theorem adM_form {γ : G D a} (hγ : conjEG D (ha0 a).ne' γ = γ) (m : RealM D) :
    realFormM D (adM γ m) = realFormM D m := by
  have h : realFormMtilde D a (adR γ (m, 0)) = realFormMtilde D a (m, 0) :=
    (mem_isometryGroup (realFormMtilde D a)).mp (ratIso D a (ha0 a).ne' γ).2 (m, 0)
  rw [adR_inl hγ, realFormMtilde_apply, realFormMtilde_apply] at h
  simpa using h

/-- For `γ ∈ G(ℚ)₊^e`, `Ad(γ)|_{M_ℝ}` maps the sheet `ℋ_M` into itself: `γ x_w ∈ 𝒟⁺` is the
plane of the frame `(e, Ad(γ) w)`, whose orientation sign is the time coordinate of
`Ad(γ) w`. -/
theorem adM_time_pos {γ : G D a} (hγ : γ ∈ GPlusE D a) {w : RealM D} (hw : realFormM D w = 1)
    (ht : 0 < w.1.1 + w.1.2) : 0 < (adM γ w).1.1 + (adM γ w).1.2 := by
  obtain ⟨hc, hp⟩ := (mem_GPlusE_iff γ).mp hγ
  have hx := planeOfHyperboloid_mem_domainPlus D a (ha0 a) ⟨w, hw, ht⟩
  have hγx := (smul_mem_domainPlus_iff D a γ hx).mpr hp
  have h : 0 < planeDet D (adR γ (realE D), adR γ (w, 0)) := hγx
  rw [adR_realE hc, adR_inl hc] at h
  simpa [planeDet, realE] using h

variable (D a) in
/-- `γ ↦ Ad(γ)|_{M_ℝ}` on `G(ℚ)₊^e`, as linear automorphisms of `M_ℝ`. -/
def adMEquivHom : GPlusE D a →* (RealM D ≃ₗ[ℝ] RealM D) where
  toFun γ := LinearEquiv.ofLinear (adM (γ : G D a)) (adM ((γ⁻¹ : GPlusE D a) : G D a))
    (LinearMap.ext fun m => by
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        ← adM_mul _ ((mem_GPlusE_iff _).mp (γ⁻¹).2).1, ← Subgroup.coe_mul, mul_inv_cancel,
        Subgroup.coe_one, adM_one])
    (LinearMap.ext fun m => by
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        ← adM_mul _ ((mem_GPlusE_iff _).mp γ.2).1, ← Subgroup.coe_mul, inv_mul_cancel,
        Subgroup.coe_one, adM_one])
  map_one' := by
    refine LinearEquiv.ext fun m => ?_
    show adM ((1 : GPlusE D a) : G D a) m = m
    rw [Subgroup.coe_one]
    exact adM_one m
  map_mul' γ δ := by
    refine LinearEquiv.ext fun m => ?_
    show adM ((γ * δ : GPlusE D a) : G D a) m = adM (γ : G D a) (adM (δ : G D a) m)
    rw [Subgroup.coe_mul]
    exact adM_mul _ ((mem_GPlusE_iff _).mp δ.2).1 m

variable (D a) in
/-- **`Ad : G(ℚ)₊^e → O(M_ℝ)⁺`**: `γ ↦ Ad(γ)|_{M_ℝ}` lands in HyperboloidTopology's
sheet-preserving orthogonal group of `(M_ℝ, Q)`. -/
def rhoSheet : GPlusE D a →* sheetOrthogonalGroup D :=
  (adMEquivHom D a).codRestrict (sheetOrthogonalGroup D) fun γ =>
    ⟨fun m => adM_form ((mem_GPlusE_iff _).mp γ.2).1 m,
      fun _ hw ht => adM_time_pos γ.2 hw ht⟩

theorem rhoSheet_smul_val (γ : GPlusE D a) (w : UpperHyperboloid D) :
    (rhoSheet D a γ • w).1 = adM (γ : G D a) w.1 := rfl

/-- **`x_{Ad(γ) w} = γ x_w`** for `γ ∈ G(ℚ)₊^e`. -/
theorem planeOfHyperboloid_rhoSheet_smul (γ : GPlusE D a) (w : UpperHyperboloid D) :
    planeOfHyperboloid D a (ha0 a) (rhoSheet D a γ • w) =
      (γ : G D a) • planeOfHyperboloid D a (ha0 a) w := by
  have hc := ((mem_GPlusE_iff _).mp γ.2).1
  show Quotient.mk'' (hyperboloidFrame D a (ha0 a) (rhoSheet D a γ • w)) =
    Quotient.mk'' (mapFrame _ (ratIso D a (ha0 a).ne' (γ : G D a))
      (hyperboloidFrame D a (ha0 a) w))
  congr 1
  apply Subtype.ext
  show (realE D, (adM (γ : G D a) w.1, (0 : ℝ))) = (adR (γ : G D a) (realE D), adR (γ : G D a) (w.1, 0))
  rw [adR_realE hc, adR_inl hc]

variable (D a R K) in
/-- `Γ' → G(ℚ)₊^e`. -/
def gammaEToGPlusE : GammaE D a R K hKe →* GPlusE D a where
  toFun δ := ⟨((δ : gammaG D a R K 1) : G D a),
    (mem_GPlusE_iff _).mpr ⟨(mem_twistedCentralizer_one_iff hKe δ.1).mp δ.2,
      ((mem_gammaG_iff D a R K 1 _).mp δ.1.2).1⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **`Γ'` acts on `ℋ_M` through `Ad`**: `γ • w = Ad(γ) w`, via `rhoSheet`. -/
instance instMulActionGammaEHyp : MulAction (GammaE D a R K hKe) (UpperHyperboloid D) :=
  MulAction.compHom _ ((rhoSheet D a).comp (gammaEToGPlusE D a R K hKe))

/-- The action of `Γ'` on `ℋ_M` is `Ad(γ)` on `M_ℝ`. -/
theorem gammaE_smul_val (γ : GammaE D a R K hKe) (w : UpperHyperboloid D) :
    (γ • w).1 = adM ((γ : gammaG D a R K 1) : G D a) w.1 := rfl

/-- `w ↦ x_w` is `Γ'`-equivariant: `x_{Ad(γ) w} = γ x_w`. -/
theorem hypHomeomorph_smul (γ : GammaE D a R K hKe) (w : UpperHyperboloid D) :
    hypHomeomorph D a R K hKe (γ • w) = γ • hypHomeomorph D a R K hKe w :=
  Subtype.ext (Subtype.ext
    (planeOfHyperboloid_rhoSheet_smul (gammaEToGPlusE D a R K hKe γ) w))

/-- `x_{γ w} = γ x_w` in `𝒟`. -/
theorem planeOfHyperboloid_smul (γ : GammaE D a R K hKe) (w : UpperHyperboloid D) :
    planeOfHyperboloid D a (ha0 a) (γ • w) =
      ((γ : gammaG D a R K 1) : G D a) • planeOfHyperboloid D a (ha0 a) w :=
  congrArg (fun x : Xe D a R K hKe => ((x : DPlus D a) : RealDomain D a))
    (hypHomeomorph_smul hKe γ w)

variable (D a R K) in
/-- `Γ' \ ℋ_M ≃ₜ Γ' \ ℋ_e`. -/
def quotHypHomeomorph :
    MulAction.orbitRel.Quotient (GammaE D a R K hKe) (UpperHyperboloid D) ≃ₜ
      MulAction.orbitRel.Quotient (GammaE D a R K hKe) (Xe D a R K hKe) where
  toFun := Quotient.map' (hypHomeomorph D a R K hKe) (by
    rintro _ w ⟨γ, rfl⟩
    exact ⟨γ, (hypHomeomorph_smul hKe γ w).symm⟩)
  invFun := Quotient.map' (hypHomeomorph D a R K hKe).symm (by
    rintro _ x ⟨γ, rfl⟩
    refine ⟨γ, ?_⟩
    apply (hypHomeomorph D a R K hKe).injective
    rw [hypHomeomorph_smul, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h w => exact congrArg (Quotient.mk _) ((hypHomeomorph D a R K hKe).symm_apply_apply w)
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) ((hypHomeomorph D a R K hKe).apply_symm_apply x)
  continuous_toFun := Continuous.quotient_map' (hypHomeomorph D a R K hKe).continuous _
  continuous_invFun := Continuous.quotient_map' (hypHomeomorph D a R K hKe).symm.continuous _

variable (D a R K) in
/-- **The map of Theorem 1.1(2)**: `Γ' \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`. -/
def hyperbolicComponentMap :
    MulAction.orbitRel.Quotient (GammaE D a R K hKe) (UpperHyperboloid D) → Sh D a R (ha0 a) K :=
  componentMap D a R K hKe ∘ quotHypHomeomorph D a R K hKe

theorem hyperbolicComponentMap_mk (w : UpperHyperboloid D) :
    hyperbolicComponentMap D a R K hKe (Quotient.mk _ w) =
      Sh.mk D a R (ha0 a) K (planeOfHyperboloid D a (ha0 a) w) 1 := rfl

theorem range_hyperbolicComponentMap :
    Set.range (hyperbolicComponentMap D a R K hKe) = Set.range (componentMap D a R K hKe) := by
  rw [hyperbolicComponentMap, Set.range_comp, (quotHypHomeomorph D a R K hKe).range_coe,
    Set.image_univ]

/-- **Theorem 1.1(2).** For neat `K` with `e K e⁻¹ ⊆ K`, open, whose arithmetic groups act
properly discontinuously on `𝒟` (`ProperlyDiscontinuousLevel`, proved for compact `K` in ProperDiscontinuity.lean): the map
`Γ' \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, with `Γ' = Stab_{Γ_K}(ℋ_e) = {γ ∈ Γ_K : eγe⁻¹ = γ}`,
is a homeomorphism onto a connected component of `Sh_K(ℂ)^σ`: it is a topological embedding,
its image lies in `Fix(σ)`, and the image is the connected component in `Fix(σ)` of each of
its points. (Real-analytic upgrade pending the complex structure.) -/
theorem main_component (hneat : IsNeatLevel ℂ K) (hP : ProperlyDiscontinuousLevel D a R K)
    (hKo : IsOpen (K : Set (GAf D a R))) :
    Topology.IsEmbedding (hyperbolicComponentMap D a R K hKe) ∧
      Set.range (hyperbolicComponentMap D a R K hKe) ⊆ fixSh D a R K hKe ∧
      ∀ z : fixSh D a R K hKe, (z : Sh D a R (ha0 a) K) ∈
          Set.range (hyperbolicComponentMap D a R K hKe) →
        ((↑) ⁻¹' Set.range (hyperbolicComponentMap D a R K hKe) : Set (fixSh D a R K hKe)) =
          connectedComponent z := by
  rw [range_hyperbolicComponentMap]
  refine ⟨(isEmbedding_componentMap hKe hneat hP hKo).comp
    (quotHypHomeomorph D a R K hKe).isEmbedding, range_componentMap_subset_fixSh hKe,
    fun z hz => preimage_range_componentMap_eq_connectedComponent hKe hneat hP hKo z hz⟩

/-! ### Lemma 3.3: `{γ ∈ Γ_K : e γ e⁻¹ = γ} = Spin_M(ℚ) ∩ K` -/

variable (D a R K) in
/-- `Γ = Spin_M(ℚ) ∩ K`: rational points `γ` of `G` with `e γ e⁻¹ = γ` (i.e. `γ ∈ GSpin(M)(ℚ)`,
`Concrete.G_fixed_eq_map_GSpin`), spinor norm `1` (computed in `G(ℝ)`, `ℚ → ℝ` injective), and
`γ ∈ K`. -/
def GammaSpin : Subgroup (G D a) :=
  MonoidHom.eqLocus (conjEG D (ha0 a).ne') (MonoidHom.id _) ⊓
    ((Ns (ha0 a).ne').comp (toReal D a (ha0 a).ne')).ker ⊓ levelGroup D a R K 1

theorem mem_GammaSpin_iff (γ : G D a) :
    γ ∈ GammaSpin D a R K ↔ conjEG D (ha0 a).ne' γ = γ ∧
      Ns (ha0 a).ne' (toReal D a (ha0 a).ne' γ) = 1 ∧ diagQ D a R γ ∈ K := by
  rw [GammaSpin, Subgroup.mem_inf, Subgroup.mem_inf, MonoidHom.mem_ker, mem_levelGroup_iff,
    inv_one, one_mul, mul_one, and_assoc]
  exact Iff.rfl

/-- `Γ ⊆ {γ ∈ Γ_K : e γ e⁻¹ = γ}`. -/
theorem GammaSpin_le (γ : G D a) (hγ : γ ∈ GammaSpin D a R K) :
    γ ∈ gammaG D a R K 1 ∧ conjEG D (ha0 a).ne' γ = γ := by
  obtain ⟨h1, h2, h3⟩ := (mem_GammaSpin_iff γ).mp hγ
  refine ⟨(mem_gammaG_iff D a R K 1 γ).mpr ⟨?_, by simpa [mem_levelGroup_iff] using h3⟩, h1⟩
  rw [mem_GPlusQ_iff, h2, Units.val_one]
  exact one_pos

/-- **Lemma 3.3, `Stab_{Γ_K}(ℋ_e) = Γ`**, given `Ns(K) ∩ ℚ_{>0} = {1}` on the rational points of
`K` (`hNs`; it holds for compact `K`: `Ns_eq_one_of_isCompact`, `eq_GammaSpin_of_isCompact`). -/
theorem eq_GammaSpin (hNs : ∀ γ : G D a, diagQ D a R γ ∈ K →
      0 < (Ns (ha0 a).ne' (toReal D a (ha0 a).ne' γ) : ℝ) →
      Ns (ha0 a).ne' (toReal D a (ha0 a).ne' γ) = 1)
    (γ : G D a) :
    (γ ∈ gammaG D a R K 1 ∧ conjEG D (ha0 a).ne' γ = γ) ↔ γ ∈ GammaSpin D a R K := by
  refine ⟨fun ⟨hγ, hc⟩ => ?_, GammaSpin_le γ⟩
  obtain ⟨h1, h2⟩ := (mem_gammaG_iff D a R K 1 γ).mp hγ
  have hK : diagQ D a R γ ∈ K := by simpa [mem_levelGroup_iff] using h2
  exact (mem_GammaSpin_iff γ).mpr ⟨hc, hNs γ hK h1, hK⟩

/-! ### `Ns(K) ∩ ℚ_{>0} = {1}` for compact `K`

`Ns` is a character of the group scheme (GSpinNorm.lean's `spinorNormHopf`), so `g ↦ g(Ns^*T)`
is a continuous function on `G(𝔸_f)` (`nsLocal`, at a place `v`), equal on `G(ℚ)` to the
rational spinor norm (`nsRat`, `nsRat_cast`: it is the real `Ns` of the base change). If
`γ ∈ G(ℚ)` with `γ ∈ K` had `Ns(γ) = r ∈ ℚ_{>0} \ {1}`, some place `v` has `|r|_v ≠ 1` (as `R`
has no units other than `±1`, hypothesis `hR`), and the compact set `Ns_v(K)` would contain
all `r^n`, `n ∈ ℤ`: impossible (`false_of_isCompact_zpow`, covering `ℚ_v` by the increasing open
sets `{x : |s^n x|_v ≤ 1}`, `|s|_v < 1`). -/

/-- The reversal commutes with `C(M̃_a) → C(M̃_a ⊗ ℝ)`. -/
theorem cliffToReal_reverse (x : CliffordAlgebra (formMtilde D a)) :
    cliffToReal D a (CliffordAlgebra.reverse x) = CliffordAlgebra.reverse (cliffToReal D a x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [CliffordAlgebra.reverse.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℚ ℝ (CliffordAlgebra (realFormMtilde D a)),
      CliffordAlgebra.reverse.commutes]
  | ι v => rw [CliffordAlgebra.reverse_ι, cliffToReal_ι, CliffordAlgebra.reverse_ι]
  | mul x y hx hy =>
    rw [CliffordAlgebra.reverse.map_mul, map_mul, map_mul, hx, hy, CliffordAlgebra.reverse.map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

open scoped TensorProduct

local instance instInvertibleTwoRat : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

variable (D a) in
/-- `Ns^*(T) ∈ 𝒪(G)`: the pull-back of the coordinate `T` of `𝔾_m` along the spinor-norm
character `Ns : G → 𝔾_m`. -/
def nsCoord : gspinHopf D a :=
  (GSpinNorm.spinorNormHopf (formMtilde_nondegenerate D (ha0 a).ne')).hom
    (LaurentPolynomial.T 1 : LaurentPolynomial ℚ)

/-- On `A`-points, `x(Ns^*T) = Ns(x)`. -/
theorem ofConv_nsCoord (A : CommAlgCat.{0} ℚ) (x : WithConv (gspinHopf D a →ₐ[ℚ] A)) :
    x.ofConv (nsCoord D a) = (GSpinNorm.spinorNorm A (formMtilde_nondegenerate D (ha0 a).ne')
      (pointsMulEquiv (formMtilde D a) A x) : A) := by
  have h2 : x.ofConv (nsCoord D a) = (BialgHom.mapDomain
      (GSpinNorm.spinorNormHopf (formMtilde_nondegenerate D (ha0 a).ne')).hom x).ofConv
        (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) := rfl
  rw [h2, GSpinNorm.mapDomain_spinorNormHopf]
  simp

/-- `lid : ℚ ⊗ C ≅ C` intertwines the reversals. -/
theorem lid_revT (z : ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) :
    Algebra.TensorProduct.lid ℚ (CliffordAlgebra (formMtilde D a))
        (GSpinNorm.revT (formMtilde D a) ℚ z) =
      CliffordAlgebra.reverse (Algebra.TensorProduct.lid ℚ (CliffordAlgebra (formMtilde D a)) z) := by
  induction z with
  | tmul r c => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Over `ℚ`, the spinor norm of GSpinNorm.lean is `γ γ^*` in `C(M̃_a)`. -/
theorem algebraMap_spinorNorm_rat (g : pointsGroup (formMtilde D a) ℚ) :
    algebraMap ℚ (CliffordAlgebra (formMtilde D a))
        (GSpinNorm.spinorNorm ℚ (formMtilde_nondegenerate D (ha0 a).ne') g : ℚ) =
      (((pointsGroupSelfMulEquiv (formMtilde D a) g : RealLocus.GSpin (formMtilde D a)) :
          (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) *
        CliffordAlgebra.reverse (((pointsGroupSelfMulEquiv (formMtilde D a) g :
          RealLocus.GSpin (formMtilde D a)) : (CliffordAlgebra (formMtilde D a))ˣ) :
            CliffordAlgebra (formMtilde D a)) := by
  have hcoe : (((pointsGroupSelfMulEquiv (formMtilde D a) g : RealLocus.GSpin (formMtilde D a)) :
      (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) = Algebra.TensorProduct.lid ℚ (CliffordAlgebra (formMtilde D a))
        ((g : (ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) : ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) :=
    rfl
  rw [hcoe, ← lid_revT, ← map_mul,
    ← GSpinNorm.algebraMap_spinorNorm (formMtilde_nondegenerate D (ha0 a).ne') g,
    GSpinNorm.algebraMap_tensor_apply, Algebra.TensorProduct.lid_tmul,
    Algebra.algebraMap_eq_smul_one]

variable (D a) in
/-- The rational spinor norm `Ns(γ) = γ(Ns^*T) ∈ ℚ` of `γ ∈ G(ℚ)`. -/
def nsRat (γ : G D a) : ℚ := ((gspinHopfRationalPointsMulEquiv D a).symm γ).ofConv (nsCoord D a)

/-- **`Ns(γ) ∈ ℚ` is the real spinor norm of `γ ⊗ 1 ∈ G(ℝ)`.** -/
theorem nsRat_cast (γ : G D a) :
    ((nsRat D a γ : ℚ) : ℝ) = (Ns (ha0 a).ne' (toReal D a (ha0 a).ne' γ) : ℝ) := by
  obtain ⟨y, rfl⟩ := (gspinHopfRationalPointsMulEquiv D a).surjective γ
  have hval : nsRat D a (gspinHopfRationalPointsMulEquiv D a y) =
      (GSpinNorm.spinorNorm ℚ (formMtilde_nondegenerate D (ha0 a).ne')
        (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℚ) y) : ℚ) := by
    rw [nsRat, MulEquiv.symm_apply_apply]
    exact ofConv_nsCoord (CommAlgCat.of ℚ ℚ) y
  have h2 : algebraMap ℚ (CliffordAlgebra (formMtilde D a))
        (nsRat D a (gspinHopfRationalPointsMulEquiv D a y)) =
      (((gspinHopfRationalPointsMulEquiv D a y : G D a) : (CliffordAlgebra (formMtilde D a))ˣ) :
          CliffordAlgebra (formMtilde D a)) *
        CliffordAlgebra.reverse (((gspinHopfRationalPointsMulEquiv D a y : G D a) :
          (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) := by
    rw [hval]
    exact algebraMap_spinorNorm_rat (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℚ) y)
  apply CliffordAlgebra.algebraMap_injective (realFormMtilde D a)
  rw [← Ns_spec (ha0 a).ne' (toReal D a (ha0 a).ne' (gspinHopfRationalPointsMulEquiv D a y)),
    Grading.Ns, coe_toReal, ← cliffToReal_reverse, ← map_mul, ← h2, AlgHom.commutes,
    IsScalarTower.algebraMap_apply ℚ ℝ (CliffordAlgebra (realFormMtilde D a)),
    eq_ratCast (algebraMap ℚ ℝ)]

theorem nsRat_zpow (γ : G D a) (n : ℤ) : nsRat D a (γ ^ n) = nsRat D a γ ^ n := by
  apply Rat.cast_injective (α := ℝ)
  rw [nsRat_cast, map_zpow, map_zpow, Units.val_zpow_eq_zpow_val, Rat.cast_zpow, nsRat_cast]

variable (D a R) in
/-- `Ns` at a finite place `v`: `g ↦ g(Ns^*T)_v ∈ ℚ_v`, continuous on `G(𝔸_f)`. -/
def nsLocal (v : HeightOneSpectrum R) (g : GAf D a R) : v.adicCompletion ℚ :=
  (g.ofConv (nsCoord D a) : FiniteAdeleRing R ℚ) v

theorem continuous_nsLocal (v : HeightOneSpectrum R) : Continuous (nsLocal D a R v) := by
  have h1 : Continuous fun x : FiniteAdeleRing R ℚ => x v := RestrictedProduct.continuous_eval v
  have h2 : Continuous fun g : GAf D a R => g.ofConv (nsCoord D a) :=
    TauCeti.PointTopology.continuous_eval_ofConv _
  exact h1.comp h2

theorem nsLocal_diagQ (v : HeightOneSpectrum R) (γ : G D a) :
    nsLocal D a R v (diagQ D a R γ) = algebraMap ℚ (FiniteAdeleRing R ℚ) (nsRat D a γ) v := rfl

/-- A compact subset of `ℚ_v` cannot contain all powers `s^n`, `n ∈ ℤ`, of an `s ∈ ℚ^×` with
`|s|_v < 1`. -/
theorem false_of_isCompact_zpow (v : HeightOneSpectrum R) {C : Set (v.adicCompletion ℚ)}
    (hC : IsCompact C) {s : ℚ} (hs0 : s ≠ 0) (hs : v.valuation ℚ s < 1)
    (hpow : ∀ n : ℤ, algebraMap ℚ (FiniteAdeleRing R ℚ) (s ^ n) v ∈ C) : False := by
  have hval : ∀ q : ℚ, Valued.v (algebraMap ℚ (FiniteAdeleRing R ℚ) q v) = v.valuation ℚ q :=
    fun q => IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := v) q
  have hS : Valued.v (algebraMap ℚ (FiniteAdeleRing R ℚ) s v) < 1 := by rw [hval]; exact hs
  let U : ℕ → Set (v.adicCompletion ℚ) := fun n =>
    {x | Valued.v (algebraMap ℚ (FiniteAdeleRing R ℚ) s v ^ n * x) ≤ 1}
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    have := (Valued.isOpen_integer (v.adicCompletion ℚ)).preimage
      (continuous_const.mul continuous_id :
        Continuous fun x : v.adicCompletion ℚ => algebraMap ℚ (FiniteAdeleRing R ℚ) s v ^ n * x)
    convert this using 1
    ext x
    simp only [U, Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, Valuation.mem_integer_iff,
      Pi.mul_apply]
  have hmono : Monotone U := by
    refine monotone_nat_of_le_succ fun n x hx => ?_
    have hx' : Valued.v (algebraMap ℚ (FiniteAdeleRing R ℚ) s v ^ n * x) ≤ 1 := hx
    show Valued.v (algebraMap ℚ (FiniteAdeleRing R ℚ) s v ^ (n + 1) * x) ≤ 1
    rw [pow_succ', mul_assoc, Valuation.map_mul]
    exact mul_le_one' hS.le hx'
  have hcover : C ⊆ ⋃ n, U n := by
    intro x _
    rcases eq_or_ne (Valued.v x) 0 with h0 | h0
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      show Valued.v (algebraMap ℚ (FiniteAdeleRing R ℚ) s v ^ 0 * x) ≤ 1
      rw [Valuation.map_mul, h0, mul_zero]
      exact zero_le_one
    · obtain ⟨n, hn⟩ := exists_pow_lt₀ hS (Units.mk0 (Valued.v x) h0)⁻¹
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      show Valued.v (algebraMap ℚ (FiniteAdeleRing R ℚ) s v ^ n * x) ≤ 1
      calc Valued.v (algebraMap ℚ (FiniteAdeleRing R ℚ) s v ^ n * x)
          = Valued.v (algebraMap ℚ (FiniteAdeleRing R ℚ) s v) ^ n * Valued.v x := by
            rw [Valuation.map_mul, Valuation.map_pow]
        _ ≤ (((Units.mk0 (Valued.v x) h0)⁻¹ : (WithZero (Multiplicative ℤ))ˣ) :
              WithZero (Multiplicative ℤ)) * Valued.v x := by have := hn.le; gcongr
        _ = 1 := by rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ h0]
  obtain ⟨N, hN⟩ := hC.elim_directed_cover U hUo hcover hmono.directed_le
  have hx : Valued.v (algebraMap ℚ (FiniteAdeleRing R ℚ) s v ^ N *
      algebraMap ℚ (FiniteAdeleRing R ℚ) (s ^ (-((N : ℤ) + 1))) v) ≤ 1 :=
    hN (hpow (-((N : ℤ) + 1)))
  have hid : s ^ N * s ^ (-((N : ℤ) + 1)) = s⁻¹ := by
    rw [← zpow_natCast, ← zpow_add₀ hs0, show (N : ℤ) + -((N : ℤ) + 1) = -1 by ring, zpow_neg_one]
  rw [Valuation.map_mul, Valuation.map_pow, hval, hval, ← map_pow, ← map_mul, hid] at hx
  have h1 : v.valuation ℚ s * v.valuation ℚ s⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
  have : (1 : WithZero (Multiplicative ℤ)) < 1 :=
    calc (1 : WithZero (Multiplicative ℤ)) = v.valuation ℚ s * v.valuation ℚ s⁻¹ := h1.symm
      _ ≤ v.valuation ℚ s * 1 := by gcongr
      _ = v.valuation ℚ s := mul_one _
      _ < 1 := hs
  exact lt_irrefl _ this

/-- **`Ns(K) ∩ ℚ_{>0} = {1}` for compact `K`** (on the rational points of `K`), when `R` has
no units other than `±1` (`hR`: every element of `R` is a rational integer; true for `ℤ`,
`int_hR`, and `𝓞 ℚ`, `ringOfIntegers_hR`). -/
theorem Ns_eq_one_of_isCompact (hR : ∀ r : R, ∃ n : ℤ, algebraMap R ℚ r = n)
    (hKc : IsCompact (K : Set (GAf D a R))) (γ : G D a) (hγK : diagQ D a R γ ∈ K)
    (hpos : 0 < (Ns (ha0 a).ne' (toReal D a (ha0 a).ne' γ) : ℝ)) :
    Ns (ha0 a).ne' (toReal D a (ha0 a).ne' γ) = 1 := by
  have hr := nsRat_cast γ
  have hrpos : 0 < nsRat D a γ := by
    have h := hpos
    rw [← hr] at h
    exact_mod_cast h
  suffices h : nsRat D a γ = 1 by
    apply Units.ext
    rw [← hr, h, Rat.cast_one, Units.val_one]
  by_contra hne
  set r := nsRat D a γ with hrdef
  have hrne : r ≠ 0 := hrpos.ne'
  -- some place `v` has `|r|_v ≠ 1`
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum R, v.valuation ℚ r ≠ 1 := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := R) (K := ℚ) r fun v => (h v).le
    obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := R) (K := ℚ) r⁻¹ fun v => by rw [map_inv₀, h v, inv_one]
    obtain ⟨m, hm⟩ := hR x
    obtain ⟨k, hk⟩ := hR y
    have h1 : ((m * k : ℤ) : ℚ) = 1 := by
      rw [Int.cast_mul, ← hm, ← hk, hx, hy, mul_inv_cancel₀ hrne]
    have h3 := Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : m * k = 1)
    have hrm : r = m := by rw [← hx, hm]
    rcases h3 with h3 | h3
    · exact hne (by rw [hrm, h3, Int.cast_one])
    · have : r = -1 := by rw [hrm, h3, Int.cast_neg, Int.cast_one]
      linarith
  have hvr0 : v.valuation ℚ r ≠ 0 := (Valuation.ne_zero_iff _).mpr hrne
  -- `s = r` or `s = r⁻¹` has `|s|_v < 1`
  obtain ⟨s, hs0, hs1, hsK⟩ : ∃ s : ℚ, s ≠ 0 ∧ v.valuation ℚ s < 1 ∧
      ∀ n : ℤ, ∃ δ : G D a, diagQ D a R δ ∈ K ∧ nsRat D a δ = s ^ n := by
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨r, hrne, h, fun n => ⟨γ ^ n, by rw [map_zpow]; exact K.zpow_mem hγK n,
        nsRat_zpow γ n⟩⟩
    · refine ⟨r⁻¹, inv_ne_zero hrne, ?_, fun n => ⟨γ ^ (-n), ?_, ?_⟩⟩
      · rw [map_inv₀]
        refine lt_of_not_ge fun hc => ?_
        have : v.valuation ℚ r ≤ 1 :=
          calc v.valuation ℚ r = v.valuation ℚ r * 1 := (mul_one _).symm
            _ ≤ v.valuation ℚ r * (v.valuation ℚ r)⁻¹ := by gcongr
            _ = 1 := mul_inv_cancel₀ hvr0
        exact (not_lt.mpr this) h
      · rw [map_zpow]; exact K.zpow_mem hγK _
      · rw [nsRat_zpow, inv_zpow']
  refine false_of_isCompact_zpow v (hKc.image (continuous_nsLocal (D := D) (a := a) v)) hs0 hs1 fun n => ?_
  obtain ⟨δ, hδK, hδ⟩ := hsK n
  exact ⟨_, hδK, by rw [nsLocal_diagQ, hδ]⟩

/-- `ℤ` satisfies the hypothesis `hR`. -/
theorem int_hR : ∀ r : ℤ, ∃ n : ℤ, algebraMap ℤ ℚ r = n := fun r => ⟨r, eq_intCast _ r⟩

open NumberField in
/-- `𝓞 ℚ` satisfies the hypothesis `hR`. -/
theorem ringOfIntegers_hR : ∀ r : 𝓞 ℚ, ∃ n : ℤ, algebraMap (𝓞 ℚ) ℚ r = n := fun r =>
  ⟨Rat.ringOfIntegersEquiv r, by
    have h := eq_intCast ((algebraMap (𝓞 ℚ) ℚ).comp Rat.ringOfIntegersEquiv.symm.toRingHom)
      (Rat.ringOfIntegersEquiv r)
    simp at h ⊢⟩

/-- **Lemma 3.3, `Stab_{Γ_K}(ℋ_e) = Γ = Spin_M(ℚ) ∩ K`, for compact `K`.** -/
theorem eq_GammaSpin_of_isCompact (hR : ∀ r : R, ∃ n : ℤ, algebraMap R ℚ r = n)
    (hKc : IsCompact (K : Set (GAf D a R))) (γ : G D a) :
    (γ ∈ gammaG D a R K 1 ∧ conjEG D (ha0 a).ne' γ = γ) ↔ γ ∈ GammaSpin D a R K :=
  eq_GammaSpin (fun δ hδK hpos => Ns_eq_one_of_isCompact hR hKc δ hδK hpos) γ

/-! ### Theorem 1.1(2) with `Γ = Spin_M(ℚ) ∩ K` -/

variable (D a R K) in
/-- `Γ = Spin_M(ℚ) ∩ K → G(ℚ)₊^e`. -/
def gammaSpinToGPlusE : GammaSpin D a R K →* GPlusE D a where
  toFun γ := ⟨γ, (mem_GPlusE_iff _).mpr ⟨((mem_GammaSpin_iff (γ : G D a)).mp γ.2).1,
    ((mem_gammaG_iff D a R K 1 _).mp (GammaSpin_le (γ : G D a) γ.2).1).1⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **`Γ = Spin_M(ℚ) ∩ K` acts on `ℋ_M` through `Ad`** (`rhoSheet`). -/
instance instMulActionGammaSpinHyp : MulAction (GammaSpin D a R K) (UpperHyperboloid D) :=
  MulAction.compHom _ ((rhoSheet D a).comp (gammaSpinToGPlusE D a R K))

theorem gammaSpin_smul_val (γ : GammaSpin D a R K) (w : UpperHyperboloid D) :
    (γ • w).1 = adM (γ : G D a) w.1 := rfl

variable (D a R K) in
/-- If `Γ' = Γ` as subsets of `G(ℚ)`, then `Γ \ ℋ_M ≃ₜ Γ' \ ℋ_M` (both act through `Ad`). -/
def quotSpinHomeomorph (hEq : ∀ γ : G D a,
      (γ ∈ gammaG D a R K 1 ∧ conjEG D (ha0 a).ne' γ = γ) ↔ γ ∈ GammaSpin D a R K) :
    MulAction.orbitRel.Quotient (GammaSpin D a R K) (UpperHyperboloid D) ≃ₜ
      MulAction.orbitRel.Quotient (GammaE D a R K hKe) (UpperHyperboloid D) where
  toFun := Quotient.map' id (by
    rintro _ w ⟨γ, rfl⟩
    obtain ⟨h1, h2⟩ := (hEq γ).mpr γ.2
    exact ⟨⟨⟨γ, h1⟩, (mem_twistedCentralizer_one_iff hKe ⟨γ, h1⟩).mpr h2⟩, Subtype.ext rfl⟩)
  invFun := Quotient.map' id (by
    rintro _ w ⟨δ, rfl⟩
    exact ⟨⟨((δ : gammaG D a R K 1) : G D a),
      (hEq _).mp ⟨δ.1.2, (mem_twistedCentralizer_one_iff hKe δ.1).mp δ.2⟩⟩, Subtype.ext rfl⟩)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h w => rfl
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h w => rfl
  continuous_toFun := Continuous.quotient_map' continuous_id _
  continuous_invFun := Continuous.quotient_map' continuous_id _

variable (D a R K) in
/-- **The map of Theorem 1.1(2)** with `Γ = Spin_M(ℚ) ∩ K`: `Γ \ ℋ_M → Sh_K(ℂ)`,
`[w] ↦ [x_w, 1]`, for compact `K`. -/
def spinComponentMap (hR : ∀ r : R, ∃ n : ℤ, algebraMap R ℚ r = n)
    (hKc : IsCompact (K : Set (GAf D a R))) :
    MulAction.orbitRel.Quotient (GammaSpin D a R K) (UpperHyperboloid D) → Sh D a R (ha0 a) K :=
  hyperbolicComponentMap D a R K hKe ∘
    quotSpinHomeomorph D a R K hKe (eq_GammaSpin_of_isCompact hR hKc)

theorem spinComponentMap_mk (hR : ∀ r : R, ∃ n : ℤ, algebraMap R ℚ r = n)
    (hKc : IsCompact (K : Set (GAf D a R))) (w : UpperHyperboloid D) :
    spinComponentMap D a R K hKe hR hKc (Quotient.mk _ w) =
      Sh.mk D a R (ha0 a) K (planeOfHyperboloid D a (ha0 a) w) 1 := rfl

/-- **Theorem 1.1(2)** (`gt-short`, `item:m-component`), for compact open neat `K` with
`e K e⁻¹ ⊆ K` whose arithmetic groups act properly discontinuously (`hP`, discharged by
ProperDiscontinuity.lean): with `Γ = Spin_M(ℚ) ∩ K` acting on `ℋ_M` through `Ad`
(`gammaSpin_smul_val`), the map `Γ \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, is a topological
embedding onto a connected component of `Sh_K(ℂ)^σ`: its image lies in `Fix(σ)` and is the
connected component in `Fix(σ)` of each of its points. -/
theorem main_component_spin (hR : ∀ r : R, ∃ n : ℤ, algebraMap R ℚ r = n)
    (hneat : IsNeatLevel ℂ K) (hP : ProperlyDiscontinuousLevel D a R K)
    (hKo : IsOpen (K : Set (GAf D a R))) (hKc : IsCompact (K : Set (GAf D a R))) :
    Topology.IsEmbedding (spinComponentMap D a R K hKe hR hKc) ∧
      Set.range (spinComponentMap D a R K hKe hR hKc) ⊆ fixSh D a R K hKe ∧
      ∀ z : fixSh D a R K hKe, (z : Sh D a R (ha0 a) K) ∈
          Set.range (spinComponentMap D a R K hKe hR hKc) →
        ((↑) ⁻¹' Set.range (spinComponentMap D a R K hKe hR hKc) : Set (fixSh D a R K hKe)) =
          connectedComponent z := by
  have hr : Set.range (spinComponentMap D a R K hKe hR hKc) =
      Set.range (hyperbolicComponentMap D a R K hKe) := by
    rw [spinComponentMap, Set.range_comp, Homeomorph.range_coe, Set.image_univ]
  obtain ⟨h1, h2, h3⟩ := main_component hKe hneat hP hKo
  rw [hr]
  exact ⟨h1.comp (quotSpinHomeomorph D a R K hKe (eq_GammaSpin_of_isCompact hR hKc)).isEmbedding,
    h2, h3⟩


end RealLocus.MainTheorem


/-! ## Theorem 1.1(4) and the instantiation at `K = K_{C(L)}(N)`

`gt-short` §5, proof of `item:m-hyperbolic`. For a cocycle `γ` with `𝒟_g^{(γ)} ≠ ∅`, put
`s = Ad(qγ)⁻¹ r_e` (`twistS`, over `ℚ`: `twistSQ`). Then

* `s² = 1` from the cocycle condition (`twistS_twistS`);
* real condition: a plane `x` with `s x̄ = x` contains a positive `u` with `s u = -u`
  (`exists_pos_neg_of_smul_conj`);
* `p`-adic condition: at the place `v` over a prime `p ∣ N` with `(p, v_p N) ≠ (2, 1)`,
  `Ad(g_v)⁻¹ s Ad(g_v) = -Ad(k' e)` with `k' ∈ K ⊆ K(N)`; an element of `K_v ⊗ C(M̃)`
  anticommuting with `e` and commuting with `k' e` vanishes (`eq_zero_of_anticomm`, scaling to a
  primitive vector of `K_v ⊗ 𝒪'`: `2 X = -N (Y X + X Y)` with `X` primitive forces `N ∣ 2` in
  `𝒪_v`). With the `e`-coordinate trick this gives `dim_ℚ ker(s + 1) ≤ 1`
  (`exists_eq_smul_of_commute`; descent from `K_v` to `ℚ` by `exists_eq_smul_of_tmul_eq`);
* so `s = r_{e'}` on `M̃_ℝ` for a rational `e'` with `Q̃(e') > 0`, and
  `𝒟_g^{(γ)} = {x ∈ 𝒟⁺ : e' ∈ x}` (`twistedFixed_eq_containsVector`, via the generic
  `smul_conj_eq_self_iff_of_refl`);
* a reflection carries `e'` to a multiple of `e` (`exists_isometry_smul_eq`), so
  `{x ∈ 𝒟⁺ : e' ∈ x} ≅ ℋ_e ≅ ℋ_M` (`nonempty_homeomorph_containsVector`,
  `twistedFixed_hyperbolic`), which is connected; with `isClopen_fixPiece` each piece is a
  connected component of `Fix(σ)` (`fixPiece_eq_connectedComponent`).

The manuscript's `p`-adic step works with `L' = (𝒪' + 𝒪'e) ∩ M̃`; here the order `𝒪'` is any
order of `C(M̃)` with a `ℤ`-basis (`OrderBasis`), and the primitive-vector argument is run in the
whole of `K_v ⊗ 𝒪'`, which avoids the lattice `L'`.
-/

namespace RealLocus.MainTheorem

open CliffordAlgebra
open scoped TensorProduct
open RealLocus.ShimuraComplex RealLocus.Concrete RealLocus.GSpinScheme RealLocus.LevelN
  HeightOneSpectrum RealLocus.Rohlfs OrientedPositivePlanes

section PAdic

attribute [-instance] DivisionRing.toRatAlgebra

variable {D : Datum} {a : ℚ} {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ]
  [IsFractionRing R ℚ] {O : Subring (CliffordAlgebra (formMtilde D a))}
  {ιB : Type} [Fintype ιB] [DecidableEq ιB]

variable (R) in
/-- `𝔸_f → K_v`. -/
def projV (v : HeightOneSpectrum R) : FiniteAdeleRing R ℚ →ₐ[ℚ] v.adicCompletion ℚ :=
  (FiniteAdeleRing.proj ℚ v).toAlgHom

theorem projV_apply (v : HeightOneSpectrum R) (x : FiniteAdeleRing R ℚ) : projV R v x = x v := by
  simp [projV, FiniteAdeleRing.proj_apply]

theorem entryV_mem (hb : OrderBasis D a O ιB) (v : HeightOneSpectrum R) {z : AfC D a R}
    (hz : z ∈ hatO D a R O) (i j : ιB) :
    (hb.basis.baseChange (v.adicCompletion ℚ)).repr
        (tmap (formMtilde D a) (projV R v) z *
          ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] hb.basis j)) i ∈ v.adicCompletionIntegers ℚ ∧
    (hb.basis.baseChange (v.adicCompletion ℚ)).repr
        (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] hb.basis j) *
          tmap (formMtilde D a) (projV R v) z) i ∈ v.adicCompletionIntegers ℚ := by
  refine hatO_induction (P := fun z =>
    (hb.basis.baseChange (v.adicCompletion ℚ)).repr
        (tmap (formMtilde D a) (projV R v) z *
          ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] hb.basis j)) i ∈ v.adicCompletionIntegers ℚ ∧
    (hb.basis.baseChange (v.adicCompletion ℚ)).repr
        (((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] hb.basis j) *
          tmap (formMtilde D a) (projV R v) z) i ∈ v.adicCompletionIntegers ℚ) ?_ ?_ ?_ hz
  · simp only [map_zero, zero_mul, mul_zero, zero_apply]
    exact ⟨zero_mem _, zero_mem _⟩
  · intro x hx o ho
    obtain ⟨n, hn⟩ := hb.repr_int (o * hb.basis j) (O.mul_mem ho (hb.basis_mem j)) i
    obtain ⟨n', hn'⟩ := hb.repr_int (hb.basis j * o) (O.mul_mem (hb.basis_mem j) ho) i
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul, AlgHom.id_apply, hn,
      hn', projV_apply, Algebra.smul_def, Algebra.smul_def, map_intCast, map_intCast]
    exact ⟨mul_mem (intCast_mem _ n) (hx v), mul_mem (intCast_mem _ n') (hx v)⟩
  · rintro z w ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [map_add, add_mul, mul_add, map_add, map_add, add_apply, add_apply]
    exact ⟨add_mem h1 h3, add_mem h2 h4⟩

/-- Integral coordinates at `v` in the base-changed basis. -/
def IsIntV (hb : OrderBasis D a O ιB) (v : HeightOneSpectrum R)
    (X : v.adicCompletion ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a)) : Prop :=
  ∀ i, (hb.basis.baseChange (v.adicCompletion ℚ)).repr X i ∈ v.adicCompletionIntegers ℚ

theorem isIntV_mul (hb : OrderBasis D a O ιB) (v : HeightOneSpectrum R) {z : AfC D a R}
    (hz : z ∈ hatO D a R O) {X : v.adicCompletion ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a)}
    (hX : IsIntV hb v X) :
    IsIntV hb v (tmap (formMtilde D a) (projV R v) z * X) ∧
      IsIntV hb v (X * tmap (formMtilde D a) (projV R v) z) := by
  set bF := hb.basis.baseChange (v.adicCompletion ℚ)
  have hXe : X = ∑ j, bF.repr X j • ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] hb.basis j) := by
    conv_lhs => rw [← bF.sum_repr X]
    simp [bF, Module.Basis.baseChange_apply]
  constructor <;> intro i <;> rw [hXe]
  · rw [Finset.mul_sum, map_sum, sum_apply]
    refine sum_mem fun j _ => ?_
    rw [mul_smul_comm, map_smul, smul_apply, smul_eq_mul]
    exact mul_mem (hX j) (entryV_mem hb v hz i j).1
  · rw [Finset.sum_mul, map_sum, sum_apply]
    refine sum_mem fun j _ => ?_
    rw [smul_mul_assoc, map_smul, smul_apply, smul_eq_mul]
    exact mul_mem (hX j) (entryV_mem hb v hz i j).2

theorem exists_primitiveV (hb : OrderBasis D a O ιB) (v : HeightOneSpectrum R)
    {X : v.adicCompletion ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a)} (hX : X ≠ 0) :
    ∃ c : v.adicCompletion ℚ, IsIntV hb v (c • X) ∧
      ∃ i, (hb.basis.baseChange (v.adicCompletion ℚ)).repr (c • X) i = 1 := by
  set bF := hb.basis.baseChange (v.adicCompletion ℚ)
  have hne : ∃ i, bF.repr X i ≠ 0 := by
    by_contra h
    push Not at h
    apply hX
    have : bF.repr X = 0 := Finsupp.ext h
    simpa using congrArg bF.repr.symm this
  obtain ⟨i1, hi1⟩ := hne
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ
    (fun i => Valued.v (bF.repr X i)) ⟨i1, Finset.mem_univ _⟩
  have hx0 : bF.repr X i0 ≠ 0 := by
    intro h0
    have := hi0 i1 (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hi1 ((Valued.v).zero_iff.mp (le_antisymm this zero_le))
  refine ⟨(bF.repr X i0)⁻¹, fun i => ?_, i0, ?_⟩
  · rw [map_smul, smul_apply, smul_eq_mul, mem_adicCompletionIntegers, map_mul,
      map_inv₀]
    exact (inv_mul_le_one₀ ((Valued.v).pos_iff.mpr hx0)).mpr (hi0 i (Finset.mem_univ _))
  · rw [map_smul, smul_apply, smul_eq_mul, inv_mul_cancel₀ hx0]

theorem two_ne_natCast_mul [IsIntegralClosure R ℤ ℚ] (v : HeightOneSpectrum R) {N : ℕ}
    (hpN : Rat.HeightOneSpectrum.natGenerator v ∣ N)
    (hp2 : Rat.HeightOneSpectrum.natGenerator v ^ 2 ∣
      N ^ (Rat.HeightOneSpectrum.natGenerator v - 1))
    (z : v.adicCompletionIntegers ℚ) : (2 : v.adicCompletionIntegers ℚ) ≠ N * z := by
  intro h
  set p := Rat.HeightOneSpectrum.natGenerator v with hpdef
  have h20 : (2 : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have := congrArg (fun x : v.adicCompletionIntegers ℚ => (x : v.adicCompletion ℚ)) h0
    simp only [ZeroMemClass.coe_zero] at this
    norm_num at this
  by_cases hp : p = 2
  · rw [hp] at hp2
    obtain ⟨m, hm⟩ := hp2
    simp only [Nat.add_one_sub_one, pow_one] at hm
    rw [hm] at h
    push_cast at h
    have h' : (2 : v.adicCompletionIntegers ℚ) * (2 * m * z) = 2 * 1 := by
      rw [mul_one]; nth_rewrite 3 [h]; ring
    have h3 : (2 : v.adicCompletionIntegers ℚ) * (m * z) = 1 := by
      rw [← mul_assoc]; exact mul_left_cancel₀ h20 h'
    have hu : IsUnit (2 : v.adicCompletionIntegers ℚ) := IsUnit.of_mul_eq_one _ h3
    exact natGenerator_not_isUnit v (by rw [← hpdef, hp]; exact_mod_cast hu)
  · obtain ⟨m, hm⟩ := hpN
    rw [hm] at h
    push_cast at h
    have hu : IsUnit ((2 : ℕ) : v.adicCompletionIntegers ℚ) :=
      isUnit_natCast_of_prime_ne v Nat.prime_two (Ne.symm hp)
    rw [Nat.cast_ofNat, h, mul_assoc] at hu
    exact natGenerator_not_isUnit v (isUnit_of_mul_isUnit_left hu)


abbrev LocA (v : HeightOneSpectrum R) : Type :=
  v.adicCompletion ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a)

theorem eq_zero_of_anticomm [IsIntegralClosure R ℤ ℚ] (hb : OrderBasis D a O ιB)
    (v : HeightOneSpectrum R) {N : ℕ} (hpN : Rat.HeightOneSpectrum.natGenerator v ∣ N)
    (hp2 : Rat.HeightOneSpectrum.natGenerator v ^ 2 ∣
      N ^ (Rat.HeightOneSpectrum.natGenerator v - 1))
    {y : AfC D a R} (hy : y ∈ hatO D a R O) {X : LocA (D := D) (a := a) v}
    (hX : (1 + (N : LocA (D := D) (a := a) v) * tmap (formMtilde D a) (projV R v) y) * X =
      -(X * (1 + (N : LocA (D := D) (a := a) v) * tmap (formMtilde D a) (projV R v) y))) :
    X = 0 := by
  by_contra hX0
  obtain ⟨c, hint, i, hi⟩ := exists_primitiveV hb v hX0
  set Y := tmap (formMtilde D a) (projV R v) y
  set X' := c • X with hX'def
  have hX' : (1 + (N : LocA (D := D) (a := a) v) * Y) * X' =
      -(X' * (1 + (N : LocA (D := D) (a := a) v) * Y)) := by
    rw [hX'def, mul_smul_comm, smul_mul_assoc, hX, smul_neg]
  have hc : X' * ((N : LocA (D := D) (a := a) v) * Y) = (N : LocA (D := D) (a := a) v) * (X' * Y) := by
    rw [← mul_assoc, ← (Nat.cast_commute N X').eq, mul_assoc]
  rw [add_mul, one_mul, mul_add, mul_one, hc, mul_assoc] at hX'
  have key : X' + X' = -((N : LocA (D := D) (a := a) v) * (Y * X' + X' * Y)) := by
    calc X' + X' = (X' + (N : LocA (D := D) (a := a) v) * (Y * X')) + X' -
          (N : LocA (D := D) (a := a) v) * (Y * X') := by abel
      _ = -(X' + (N : LocA (D := D) (a := a) v) * (X' * Y)) + X' -
          (N : LocA (D := D) (a := a) v) * (Y * X') := by rw [hX']
      _ = _ := by rw [mul_add]; abel
  have hint2 := isIntV_mul hb v hy hint
  have hw : (hb.basis.baseChange (v.adicCompletion ℚ)).repr (Y * X' + X' * Y) i ∈
      v.adicCompletionIntegers ℚ := by
    rw [map_add, add_apply]
    exact add_mem (hint2.1 i) (hint2.2 i)
  have key2 := congrArg (fun Z => (hb.basis.baseChange (v.adicCompletion ℚ)).repr Z i) key
  simp only [← nsmul_eq_mul, map_add, map_neg, map_nsmul, add_apply, neg_apply,
    smul_apply, hi] at key2
  rw [nsmul_eq_mul] at key2
  apply two_ne_natCast_mul v hpN hp2 ⟨_, neg_mem hw⟩
  apply Subtype.ext
  push_cast
  rw [map_add, add_apply, mul_neg, ← key2]
  norm_num
  rfl

/-- `1 ⊗ c = 0` forces `c = 0`. -/
theorem eq_zero_of_one_tmul_eq_zero {F : Type*} [Field F] [Algebra ℚ F]
    {c : CliffordAlgebra (formMtilde D a)} (h : (1 : F) ⊗ₜ[ℚ] c = 0) : c = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ c]
  intro φ
  have := congrArg ((TensorProduct.rid ℚ F).toLinearMap ∘ₗ φ.lTensor F) h
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, map_zero] at this
  rwa [smul_eq_zero, or_iff_left one_ne_zero] at this

local instance instInvertibleTwoRatPF : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

/-- Descent: `1 ⊗ ι w₂ = λ (1 ⊗ ι w₁)` with `w₁ ≠ 0` forces `w₂ ∈ ℚ w₁`. -/
theorem exists_eq_smul_of_tmul_eq {F : Type*} [Field F] [Algebra ℚ F] {w1 w2 : Mtilde D}
    (hw1 : w1 ≠ 0) {lam : F}
    (h : (1 : F) ⊗ₜ[ℚ] ι (formMtilde D a) w2 = lam • ((1 : F) ⊗ₜ[ℚ] ι (formMtilde D a) w1)) :
    ∃ r : ℚ, w2 = r • w1 := by
  have hι1 : ι (formMtilde D a) w1 ≠ 0 := fun h0 =>
    hw1 (ι_injective (formMtilde D a) (h0.trans (map_zero _).symm))
  obtain ⟨φ0, hφ0⟩ := Module.Projective.exists_dual_eq_one ℚ hι1
  have hΦ : ∀ φ : Module.Dual ℚ (CliffordAlgebra (formMtilde D a)),
      φ (ι (formMtilde D a) w2) • (1 : F) = φ (ι (formMtilde D a) w1) • lam := by
    intro φ
    have := congrArg ((TensorProduct.rid ℚ F).toLinearMap ∘ₗ φ.lTensor F) h
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at this
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul] using this
  set r := φ0 (ι (formMtilde D a) w2)
  have hlam : lam = r • (1 : F) := by
    have := hΦ φ0
    rw [hφ0, one_smul] at this
    exact this.symm
  refine ⟨r, ?_⟩
  rw [← sub_eq_zero]
  apply ι_injective (formMtilde D a)
  rw [map_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro φ
  have h1 := hΦ φ
  rw [hlam, smul_smul, ← sub_eq_zero, ← sub_smul,
    smul_eq_zero, or_iff_left one_ne_zero] at h1
  rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, mul_comm]
  exact h1

/-- For `Y ∈ F ⊗ ι(M̃)`, `e Y + Y e` is a scalar. -/
theorem exists_anticomm_scalar {F : Type} [Field F] [Algebra ℚ F]
    {Y : F ⊗[ℚ] CliffordAlgebra (formMtilde D a)}
    (hY : Y ∈ tensorVectors (formMtilde D a) F) :
    ∃ c : F, (1 ⊗ₜ[ℚ] ι (formMtilde D a) (e D)) * Y + Y * (1 ⊗ₜ[ℚ] ι (formMtilde D a) (e D)) =
      algebraMap F _ c := by
  obtain ⟨t, rfl⟩ := hY
  induction t with
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨c₁, hc₁⟩ := h₁
    obtain ⟨c₂, hc₂⟩ := h₂
    refine ⟨c₁ + c₂, ?_⟩
    rw [map_add, mul_add, add_mul, map_add, ← hc₁, ← hc₂]
    abel
  | tmul f m =>
    obtain ⟨m, hm⟩ := m
    obtain ⟨u, rfl⟩ := hm
    refine ⟨QuadraticMap.polar (formMtilde D a) (e D) u • f, ?_⟩
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [← TensorProduct.tmul_add, ι_mul_ι_add_swap, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.algebraMap_self, RingHom.id_apply]


end PAdic

section GlobalLocal

attribute [-instance] DivisionRing.toRatAlgebra

variable {D : Datum} {a : ℚ} [Fact (0 < a)] {R : Type} [CommRing R] [IsDedekindDomain R]
  [Algebra R ℚ] [IsFractionRing R ℚ] {K : Subgroup (GAf D a R)}

theorem toUnits_diagQ_coe (δ : G D a) :
    ((toUnits D a R (diagQ D a R δ) : (AfC D a R)ˣ) : AfC D a R) =
      (1 : FiniteAdeleRing R ℚ) ⊗ₜ[ℚ] ((δ : (CliffordAlgebra (formMtilde D a))ˣ) :
        CliffordAlgebra (formMtilde D a)) := by
  obtain ⟨y, rfl⟩ := (gspinHopfRationalPointsMulEquiv D a).surjective δ
  rw [← finiteDiagonal_eq_diagQ, finiteDiagonal_def]
  have h := map_pointsMulEquiv (Q := formMtilde D a)
    (CommAlgCat.ofHom (Algebra.ofId ℚ (FiniteAdeleRing R ℚ)) :
      CommAlgCat.of ℚ ℚ ⟶ CommAlgCat.of ℚ (FiniteAdeleRing R ℚ)) y
  simp only [CommAlgCat.hom_ofHom] at h
  change ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ))
    (AlgHom.mapValue (Algebra.ofId ℚ _) y) : (AfC D a R)ˣ) : AfC D a R) = _
  rw [← h, coe_pointsMap]
  set z := ((pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ ℚ) y :
    (ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a))ˣ) : ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a))
  have hz : z = (1 : ℚ) ⊗ₜ[ℚ] (Algebra.TensorProduct.lid ℚ _ z) := by
    conv_lhs => rw [← (Algebra.TensorProduct.lid ℚ (CliffordAlgebra (formMtilde D a))).symm_apply_apply z]
    rfl
  rw [hz, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  rfl

variable (D a R) in
/-- `e` as a unit of `𝔸_f ⊗ C(M̃)`. -/
def eAf : (AfC D a R)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight :
    CliffordAlgebra (formMtilde D a) →ₐ[ℚ] AfC D a R) : CliffordAlgebra (formMtilde D a) →* AfC D a R)
    (eUQ D (ha0 a).ne')

theorem adEAf_eq_conj (z : AfC D a R) :
    adEAf D R (ha0 a).ne' z =
      (eAf D a R : AfC D a R) * z * ((eAf D a R)⁻¹ : (AfC D a R)ˣ) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, mul_add, add_mul]
  | tmul x o =>
    rw [adEAf_tmul, eAf, Units.coe_map, Units.coe_map_inv]
    simp only [MonoidHom.coe_ofClass, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl

theorem toUnits_adEAdelic_conj (g : GAf D a R) :
    toUnits D a R (adEAdelic D a R (ha0 a).ne' g) =
      eAf D a R * toUnits D a R g * (eAf D a R)⁻¹ := by
  apply Units.ext
  rw [toUnits_adEAdelic, Units.coe_map, Units.val_mul, Units.val_mul]
  exact adEAf_eq_conj _

theorem key_units {g : GAf D a R} (T : TwistDatum D a R K g) (γ : G D a) :
    (toUnits D a R g)⁻¹ * (toUnits D a R (diagQ D a R (γ⁻¹ * T.q⁻¹)) * eAf D a R) *
        toUnits D a R g =
      toUnits D a R (g⁻¹ * (diagQ D a R γ)⁻¹ * g * T.k) * eAf D a R := by
  have h1 := congrArg (toUnits D a R) T.adE_eq
  rw [toUnits_adEAdelic_conj, map_mul, map_mul] at h1
  have hEG : eAf D a R * (toUnits D a R g) = toUnits D a R (diagQ D a R T.q) * (toUnits D a R g) * toUnits D a R T.k * eAf D a R := by
    rw [← h1]; group
  simp only [map_mul, map_inv]
  calc (toUnits D a R g)⁻¹ * ((toUnits D a R (diagQ D a R γ))⁻¹ * (toUnits D a R (diagQ D a R T.q))⁻¹ * eAf D a R) * (toUnits D a R g)
      = (toUnits D a R g)⁻¹ * (toUnits D a R (diagQ D a R γ))⁻¹ * (toUnits D a R (diagQ D a R T.q))⁻¹ *
          (eAf D a R * (toUnits D a R g)) := by group
    _ = _ := by rw [hEG]; group

theorem commute_units_conj {A : Type*} [Ring A] (P : Aˣ) {H L : A} (h : Commute H L) :
    Commute ((P⁻¹ : Aˣ) * H * P) ((P⁻¹ : Aˣ) * L * P) := by
  unfold Commute SemiconjBy
  simp only [mul_assoc, Units.mul_inv_cancel_left]
  rw [← mul_assoc H, h.eq, mul_assoc]

/-- **The `p`-adic condition** (proof of Theorem 1.1(4)): for `K ⊆ K_{𝒪'}(N)`, `N ≥ 3`,
`s = Ad(q γ)⁻¹ r_e` has `ker(s + 1)` of dimension `≤ 1`, in the Clifford form: the vectors
commuting with `γ⁻¹ q⁻¹ e` form a line. -/
theorem exists_eq_smul_of_commute [IsIntegralClosure R ℤ ℚ]
    {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB] [DecidableEq ιB]
    (hb : OrderBasis D a O ιB) {N : ℕ} (hN : 3 ≤ N) (hKN : K ≤ KN D a R O N)
    {g : GAf D a R} (T : TwistDatum D a R K g) {γ : G D a} (hγ : γ ∈ levelGroup D a R K g)
    {w1 w2 : Mtilde D} (hw1 : w1 ≠ 0)
    (h1 : Commute ((((γ⁻¹ * T.q⁻¹ : G D a) : (CliffordAlgebra (formMtilde D a))ˣ) :
        CliffordAlgebra (formMtilde D a)) * ι (formMtilde D a) (e D)) (ι (formMtilde D a) w1))
    (h2 : Commute ((((γ⁻¹ * T.q⁻¹ : G D a) : (CliffordAlgebra (formMtilde D a))ˣ) :
        CliffordAlgebra (formMtilde D a)) * ι (formMtilde D a) (e D)) (ι (formMtilde D a) w2)) :
    ∃ r : ℚ, w2 = r • w1 := by
  obtain ⟨p, hp, hpN, hp2⟩ := exists_good_prime hN
  set v : HeightOneSpectrum R := (Rat.HeightOneSpectrum.primesEquiv (R := R)).symm ⟨p, hp⟩
  have hv : Rat.HeightOneSpectrum.natGenerator v = p :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := R)).apply_symm_apply ⟨p, hp⟩)
  set k' := g⁻¹ * (diagQ D a R γ)⁻¹ * g * T.k with hk'def
  have hk' : k' ∈ K := by
    rw [mem_levelGroup_iff] at hγ
    have : k' = (g⁻¹ * diagQ D a R γ * g)⁻¹ * T.k := by rw [hk'def]; group
    rw [this]
    exact K.mul_mem (K.inv_mem hγ) T.k_mem
  obtain ⟨-, -, y, hy, hky⟩ := hKN hk'
  let A := v.adicCompletion ℚ ⊗[ℚ] CliffordAlgebra (formMtilde D a)
  let φ : AfC D a R →* A := (tmap (formMtilde D a) (projV R v) : AfC D a R →* A)
  have hU' : (Units.map φ (toUnits D a R g))⁻¹ *
      Units.map φ (toUnits D a R (diagQ D a R (γ⁻¹ * T.q⁻¹)) * eAf D a R) *
        Units.map φ (toUnits D a R g) =
      Units.map φ (toUnits D a R k') * Units.map φ (eAf D a R) := by
    rw [← map_inv, ← map_mul, ← map_mul, key_units, map_mul]
  have hH : ((Units.map φ (toUnits D a R (diagQ D a R (γ⁻¹ * T.q⁻¹)) * eAf D a R) : Aˣ) : A) =
      (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((((γ⁻¹ * T.q⁻¹ : G D a) :
        (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) *
          ι (formMtilde D a) (e D)) := by
    rw [Units.coe_map, Units.val_mul, map_mul, toUnits_diagQ_coe, eAf, Units.coe_map]
    simp only [φ, MonoidHom.coe_ofClass, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rfl
  set P : Aˣ := Units.map φ (toUnits D a R g)
  set E : Aˣ := Units.map φ (eAf D a R)
  set Kp : Aˣ := Units.map φ (toUnits D a R k')
  have hKp : (Kp : A) = 1 + (N : A) * tmap (formMtilde D a) (projV R v) y := by
    have : ((toUnits D a R k' : (AfC D a R)ˣ) : AfC D a R) = 1 + N * y := by
      rw [← hky]; abel
    rw [Units.coe_map, this]
    simp [φ, map_add, map_mul, map_natCast]
  have hE : (E : A) = (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ι (formMtilde D a) (e D) := by
    simp only [E, eAf, Units.coe_map, φ, MonoidHom.coe_ofClass,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one,
      AlgHom.id_apply]
    rfl
  set H : A := (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ((((γ⁻¹ * T.q⁻¹ : G D a) :
      (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) *
        ι (formMtilde D a) (e D))
  have hU : ((P⁻¹ : Aˣ) : A) * H * P = Kp * E := by
    have := congrArg Units.val hU'
    rw [Units.val_mul, Units.val_mul, hH, Units.val_mul] at this
    exact this
  -- the local key: nothing anticommuting with `e` commutes with `k' e`
  have local_key : ∀ X : A, Commute ((Kp : A) * E) X → (E : A) * X + X * E = 0 → X = 0 := by
    intro X hc hs
    have hEX : (E : A) * X = -(X * E) := eq_neg_of_add_eq_zero_left hs
    have h3 : -((Kp : A) * X) * E = (X * Kp) * E := by
      have := hc.eq
      rw [mul_assoc, hEX, mul_neg, ← mul_assoc, ← mul_assoc] at this
      rw [neg_mul, this]
    have h4 : (Kp : A) * X = -(X * Kp) := by
      have := congrArg (· * ((E⁻¹ : Aˣ) : A)) h3
      simp only [mul_assoc, Units.mul_inv, mul_one] at this
      rw [← this, neg_neg]
    rw [hKp] at h4
    exact eq_zero_of_anticomm hb v (hv ▸ hpN) (hv ▸ hp2) hy h4
  have hPpts : P ∈ pointsGroup (formMtilde D a) (v.adicCompletion ℚ) :=
    tmap_mem_pointsGroup (projV R v)
      (pointsMulEquiv (formMtilde D a) (CommAlgCat.of ℚ (FiniteAdeleRing R ℚ)) g).2
  let L : Mtilde D → A := fun w => (1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] ι (formMtilde D a) w
  let X : Mtilde D → A := fun w => ((P⁻¹ : Aˣ) : A) * L w * P
  have hXvec : ∀ w, X w ∈ tensorVectors (formMtilde D a) (v.adicCompletion ℚ) := fun w =>
    hPpts.2.2.2 _ (one_tmul_ι_mem_tensorVectors w)
  have hXcomm : ∀ w, Commute ((((γ⁻¹ * T.q⁻¹ : G D a) : (CliffordAlgebra (formMtilde D a))ˣ) :
        CliffordAlgebra (formMtilde D a)) * ι (formMtilde D a) (e D)) (ι (formMtilde D a) w) →
      Commute ((Kp : A) * E) (X w) := by
    intro w hw
    rw [← hU]
    refine commute_units_conj P ?_
    show Commute H (L w)
    unfold Commute SemiconjBy
    simp only [H, L]
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hw.eq]
  have hback : ∀ w, (P : A) * X w * ((P⁻¹ : Aˣ) : A) = L w := fun w => by
    simp only [X, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
  obtain ⟨c1, hc1⟩ := exists_anticomm_scalar (hXvec w1)
  obtain ⟨c2, hc2⟩ := exists_anticomm_scalar (hXvec w2)
  rw [← hE] at hc1 hc2
  by_cases h0 : c1 = 0
  · exfalso
    rw [h0, map_zero] at hc1
    have hX1 := local_key _ (hXcomm w1 h1) hc1
    have hL := hback w1
    rw [hX1, mul_zero, zero_mul] at hL
    exact hw1 (ι_injective (formMtilde D a)
      ((eq_zero_of_one_tmul_eq_zero hL.symm).trans (map_zero _).symm))
  · set Z : A := c2 • X w1 - c1 • X w2
    have hZc : Commute ((Kp : A) * E) Z :=
      ((hXcomm w1 h1).smul_right c2).sub_right ((hXcomm w2 h2).smul_right c1)
    have hZs : (E : A) * Z + Z * E = 0 := by
      simp only [Z, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      rw [show c2 • ((E : A) * X w1) - c1 • ((E : A) * X w2) + (c2 • (X w1 * E) - c1 • (X w2 * E))
        = c2 • ((E : A) * X w1 + X w1 * E) - c1 • ((E : A) * X w2 + X w2 * E) by
          simp only [smul_add]; abel, hc1, hc2, Algebra.smul_def, Algebra.smul_def, ← map_mul,
        ← map_mul, mul_comm, sub_self]
    have hZ := local_key Z hZc hZs
    have hL : c2 • L w1 = c1 • L w2 := by
      have := congrArg (fun W => (P : A) * W * ((P⁻¹ : Aˣ) : A)) hZ
      simp only [Z, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hback, mul_zero,
        zero_mul] at this
      exact (sub_eq_zero.mp this)
    refine exists_eq_smul_of_tmul_eq (a := a) hw1 (lam := c1⁻¹ * c2) ?_
    show L w2 = _
    rw [mul_smul, hL, smul_smul, inv_mul_cancel₀ h0, one_smul]

end GlobalLocal


/-! ### Generic real lemmas: planes fixed by `S ∘ conj` -/

section GenericFix

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}

open OrientedPositivePlanes

theorem pos_of_mem_span_positiveFrame {p : V × V} (hp : IsPositiveFrame Q p) {u : V}
    {s t : ℝ} (hst : u = s • p.1 + t • p.2) (hu : u ≠ 0) : 0 < Q u := by
  have hne : s ≠ 0 ∨ t ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hu
    rw [hst, hc.1, hc.2]
    simp
  rw [hst]
  exact hp s t hne

/-- If `S` is a "reflection in `u`" (`S y ∈ y + ℝ u`, `S u = -u`), then `S x̄ = x` iff the
plane `x` contains `u` (generalising `sigmaD_eq_self_iff`). -/
theorem smul_conj_eq_self_iff_of_refl (S : isometryGroup Q) {u : V} (hu : u ≠ 0)
    (hS : ∀ y, ∃ c : ℝ, (S : V ≃ₗ[ℝ] V) y = y - c • u) (hSu : (S : V ≃ₗ[ℝ] V) u = -u)
    (x : OrientedPositivePlanes Q) : S • conj Q x = x ↔ ContainsVector Q x u := by
  induction x using Quotient.inductionOn' with
  | h p =>
  obtain ⟨⟨p1, p2⟩, hp⟩ := p
  constructor
  · intro h
    change Quotient.mk'' (mapFrame Q S (conjFrame Q ⟨(p1, p2), hp⟩)) =
      Quotient.mk'' ⟨(p1, p2), hp⟩ at h
    have hrel : FrameRel (p1, p2) ((S : V ≃ₗ[ℝ] V) p1, (S : V ≃ₗ[ℝ] V) (-p2)) :=
      FrameRel.symm (Quotient.exact' h)
    obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := hrel
    dsimp only at h1 h2
    rw [map_neg] at h2
    obtain ⟨c1, hc1⟩ := hS p1
    obtain ⟨c2, hc2⟩ := hS p2
    show InSpan (p1, p2) u
    by_cases h1c : c1 = 0
    · by_cases h2c : c2 = 0
      · exfalso
        rw [hc1, h1c, zero_smul, sub_zero] at h1
        rw [hc2, h2c, zero_smul, sub_zero] at h2
        exact hp.not_frameRel_conj ⟨α, β, γ, δ, hdet, h1, h2⟩
      · rw [hc2] at h2
        have key : c2 • u = γ • p1 + (1 + δ) • p2 := by
          calc c2 • u = -(p2 - c2 • u) + p2 := by abel
            _ = _ := by rw [h2]; module
        refine ⟨c2⁻¹ * γ, c2⁻¹ * (1 + δ), ?_⟩
        calc u = c2⁻¹ • (c2 • u) := by rw [smul_smul, inv_mul_cancel₀ h2c, one_smul]
          _ = _ := by rw [key]; dsimp only; module
    · rw [hc1] at h1
      have key : c1 • u = (1 - α) • p1 - β • p2 := by
        calc c1 • u = p1 - (p1 - c1 • u) := by abel
          _ = _ := by rw [h1]; module
      refine ⟨c1⁻¹ * (1 - α), -(c1⁻¹ * β), ?_⟩
      calc u = c1⁻¹ • (c1 • u) := by rw [smul_smul, inv_mul_cancel₀ h1c, one_smul]
        _ = _ := by rw [key]; dsimp only; module
  · rintro ⟨s, t, hst⟩
    have hne : s ≠ 0 ∨ t ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hu
      rw [hst, hc.1, hc.2]
      simp
    have hrel : FrameRel (p1, p2) (u, (-t) • p1 + s • p2) := by
      refine ⟨s, t, -t, s, ?_, hst, rfl⟩
      have : s * s - t * -t = s ^ 2 + t ^ 2 := by ring
      rw [this]
      rcases hne with h | h
      · linarith [sq_pos_of_ne_zero h, sq_nonneg t]
      · linarith [sq_pos_of_ne_zero h, sq_nonneg s]
    have hq : IsPositiveFrame Q (u, (-t) • p1 + s • p2) := hp.of_frameRel hrel
    have hx : (Quotient.mk'' ⟨(p1, p2), hp⟩ : OrientedPositivePlanes Q) =
        Quotient.mk'' ⟨(u, (-t) • p1 + s • p2), hq⟩ := Quotient.sound' hrel
    rw [hx]
    obtain ⟨c, hc⟩ := hS ((-t) • p1 + s • p2)
    apply Quotient.sound'
    refine ⟨-1, 0, -c, -1, by norm_num, ?_, ?_⟩
    · show u = (-1 : ℝ) • (S : V ≃ₗ[ℝ] V) u + (0 : ℝ) • (S : V ≃ₗ[ℝ] V) (-((-t) • p1 + s • p2))
      rw [hSu]
      module
    · show (-t) • p1 + s • p2 = (-c) • (S : V ≃ₗ[ℝ] V) u +
        (-1 : ℝ) • (S : V ≃ₗ[ℝ] V) (-((-t) • p1 + s • p2))
      rw [hSu, map_neg, hc]
      module

/-- **The real condition** (proof of Theorem 1.1(4)): if `S` is an isometric involution and
`S x̄ = x`, then `x` contains a positive vector `u` with `S u = -u`. -/
theorem exists_pos_neg_of_smul_conj (S : isometryGroup Q)
    (hS2 : ∀ y, (S : V ≃ₗ[ℝ] V) ((S : V ≃ₗ[ℝ] V) y) = y)
    (x : OrientedPositivePlanes Q) (hx : S • conj Q x = x) :
    ∃ u, ContainsVector Q x u ∧ 0 < Q u ∧ (S : V ≃ₗ[ℝ] V) u = -u := by
  induction x using Quotient.inductionOn with
  | h p =>
  obtain ⟨⟨p1, p2⟩, hp⟩ := p
  change Quotient.mk'' (mapFrame Q S (conjFrame Q ⟨(p1, p2), hp⟩)) =
    Quotient.mk'' ⟨(p1, p2), hp⟩ at hx
  have hrel : FrameRel (p1, p2) ((S : V ≃ₗ[ℝ] V) p1, (S : V ≃ₗ[ℝ] V) (-p2)) :=
    FrameRel.symm (Quotient.exact' hx)
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := hrel
  dsimp only at h1 h2
  rw [map_neg] at h2
  have hneg : ∀ y, (S : V ≃ₗ[ℝ] V) (y - (S : V ≃ₗ[ℝ] V) y) = -(y - (S : V ≃ₗ[ℝ] V) y) := by
    intro y
    rw [map_sub, hS2]
    abel
  by_cases hu1 : p1 - (S : V ≃ₗ[ℝ] V) p1 = 0
  · by_cases hu2 : p2 - (S : V ≃ₗ[ℝ] V) p2 = 0
    · exfalso
      rw [← sub_eq_zero.mp hu1] at h1
      rw [← sub_eq_zero.mp hu2] at h2
      exact hp.not_frameRel_conj ⟨α, β, γ, δ, hdet, h1, h2⟩
    · have hsp : p2 - (S : V ≃ₗ[ℝ] V) p2 = γ • p1 + (1 + δ) • p2 := by
        calc p2 - (S : V ≃ₗ[ℝ] V) p2 = -(S : V ≃ₗ[ℝ] V) p2 + p2 := by abel
          _ = _ := by rw [h2]; module
      exact ⟨_, ⟨γ, 1 + δ, hsp⟩, pos_of_mem_span_positiveFrame hp hsp hu2, hneg p2⟩
  · have hsp : p1 - (S : V ≃ₗ[ℝ] V) p1 = (1 - α) • p1 + (-β) • p2 := by
      rw [h1]; module
    exact ⟨_, ⟨1 - α, -β, hsp⟩, pos_of_mem_span_positiveFrame hp hsp hu1, hneg p1⟩

/-- An isometry carries a positive vector to a nonzero multiple of any other positive vector
(a single reflection, in `t E - e₀` or `t E + e₀`, `t² Q E = Q e₀`). -/
theorem exists_isometry_smul_eq {E e0 : V} (hE : 0 < Q E) (he : 0 < Q e0) :
    ∃ ρ : isometryGroup Q, ∃ c : ℝ, c ≠ 0 ∧ (ρ : V ≃ₗ[ℝ] V) E = c • e0 := by
  set t := Real.sqrt (Q e0 / Q E) with htdef
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos he hE)
  have htsq : t * t = Q e0 / Q E := Real.mul_self_sqrt (div_pos he hE).le
  set u := t • E with hudef
  have hu : Q u = Q e0 := by
    rw [hudef, QuadraticMap.map_smul, smul_eq_mul, htsq]
    field_simp
  have hEu : E = t⁻¹ • u := by rw [hudef, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hsub : Q (u - e0) = Q u + Q e0 - QuadraticMap.polar Q u e0 := by
    have h := QuadraticMap.polar_neg_right (Q := Q) u e0
    simp only [QuadraticMap.polar, QuadraticMap.map_neg, ← sub_eq_add_neg] at h
    unfold QuadraticMap.polar
    linarith
  have hadd : Q (u + e0) = Q u + Q e0 + QuadraticMap.polar Q u e0 := by
    simp only [QuadraticMap.polar]; ring
  have hself : QuadraticMap.polar Q u u = 2 * Q u := by
    rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hz : Q (u - e0) = 0
  · have hp : QuadraticMap.polar Q u e0 = 2 * Q e0 := by linarith
    have hz' : Q (u + e0) ≠ 0 := by rw [hadd, hu, hp]; linarith
    refine ⟨reflIso Q (u + e0), -t⁻¹, neg_ne_zero.mpr (inv_ne_zero ht.ne'), ?_⟩
    have hpol : QuadraticMap.polar Q (u + e0) u = Q (u + e0) := by
      rw [QuadraticMap.polar_add_left, hself, QuadraticMap.polar_comm, hadd, hu]; ring
    rw [hEu, map_smul, reflIso_apply Q hz', hpol, inv_mul_cancel₀ hz', one_smul]
    module
  · refine ⟨reflIso Q (u - e0), t⁻¹, inv_ne_zero ht.ne', ?_⟩
    have hpol : QuadraticMap.polar Q (u - e0) u = Q (u - e0) := by
      rw [QuadraticMap.polar_sub_left, hself, QuadraticMap.polar_comm, hsub, hu]; ring
    rw [hEu, map_smul, reflIso_apply Q hz, hpol, inv_mul_cancel₀ hz, one_smul]
    module

theorem containsVector_smul_iff (g : isometryGroup Q) (x : OrientedPositivePlanes Q) (w : V) :
    ContainsVector Q (g • x) ((g : V ≃ₗ[ℝ] V) w) ↔ ContainsVector Q x w := by
  induction x using Quotient.inductionOn with
  | h p =>
  show InSpan ((g : V ≃ₗ[ℝ] V) p.1.1, (g : V ≃ₗ[ℝ] V) p.1.2) ((g : V ≃ₗ[ℝ] V) w) ↔
    InSpan p.1 w
  constructor
  · rintro ⟨s, t, hst⟩
    refine ⟨s, t, (g : V ≃ₗ[ℝ] V).injective ?_⟩
    rw [hst, map_add, map_smul, map_smul]
  · rintro ⟨s, t, hst⟩
    exact ⟨s, t, by rw [hst, map_add, map_smul, map_smul]⟩

theorem containsVector_smul_vec_iff (x : OrientedPositivePlanes Q) {c : ℝ} (hc : c ≠ 0)
    (w : V) : ContainsVector Q x (c • w) ↔ ContainsVector Q x w := by
  induction x using Quotient.inductionOn with
  | h p =>
  show InSpan p.1 (c • w) ↔ InSpan p.1 w
  constructor
  · rintro ⟨s, t, hst⟩
    refine ⟨c⁻¹ * s, c⁻¹ * t, ?_⟩
    calc w = c⁻¹ • (c • w) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = _ := by rw [hst]; module
  · rintro ⟨s, t, hst⟩
    exact ⟨c * s, c * t, by rw [hst]; module⟩

end GenericFix


/-! ### Theorem 1.1(4): the twisted fixed sets are `{x ∈ 𝒟⁺ : e' ∈ x}` -/

section PartFour

variable {D : Datum} {a : ℚ} [Fact (0 < a)] {R : Type} [CommRing R] [IsDedekindDomain R]
  [Algebra R ℚ] [IsFractionRing R ℚ] {K : Subgroup (GAf D a R)}

local instance instInvertibleTwoRatPF4 : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

/-- `Ad(γ ⊗ 1)` on `M̃_ℝ` extends `Ad(γ)` on `M̃`. -/
theorem ratIso_coe_rat (γ : G D a) (w : Mtilde D) :
    ((ratIso D a (ha0 a).ne' γ : isometryGroup (realFormMtilde D a)) :
        RealMtilde D ≃ₗ[ℝ] RealMtilde D) (MtildeToReal D w) =
      MtildeToReal D (vectorAdjointLinear (formMtilde D a) γ w) := by
  rw [ratIso, MonoidHom.comp_apply, adIso_apply]
  have h : ι (realFormMtilde D a)
      (vectorAdjointLinear (realFormMtilde D a) (toReal D a (ha0 a).ne' γ) (MtildeToReal D w)) =
      ι (realFormMtilde D a) (MtildeToReal D (vectorAdjointLinear (formMtilde D a) γ w)) := by
    rw [ι_vectorAdjointLinear, ← cliffToReal_ι D a w,
      ← cliffToReal_ι D a (vectorAdjointLinear (formMtilde D a) γ w), ι_vectorAdjointLinear]
    simp only [cliffordAdjoint, map_mul]
    rfl
  simpa using congrArg (ιInv (realFormMtilde D a)) h

theorem MtildeToReal_inj {v w : Mtilde D} (h : MtildeToReal D v = MtildeToReal D w) : v = w := by
  obtain ⟨⟨⟨y, z⟩, ⟨x0, xs⟩⟩, t⟩ := v
  obtain ⟨⟨⟨y', z'⟩, ⟨x0', xs'⟩⟩, t'⟩ := w
  simp only [MtildeToReal, MToReal, vectorCoordsToReal, Prod.mk.injEq, Rat.cast_inj,
    funext_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
  simp only [h1, h2, h3, h5, Prod.mk.injEq, true_and, and_true]
  funext i
  exact h4 i

theorem MtildeToReal_sub' (v w : Mtilde D) :
    MtildeToReal D (v - w) = MtildeToReal D v - MtildeToReal D w :=
  (MtildeToRealHom D).map_sub v w

theorem MtildeToReal_neg' (v : Mtilde D) : MtildeToReal D (-v) = -MtildeToReal D v :=
  (MtildeToRealHom D).map_neg v

variable (a) in
/-- `s = Ad(h) ∘ r_e` on `M̃` (rational). -/
def twistSQ (h : G D a) : Mtilde D →ₗ[ℚ] Mtilde D :=
  vectorAdjointLinear (formMtilde D a) h ∘ₗ (reflectE D : Mtilde D →ₗ[ℚ] Mtilde D)

/-- `s = Ad(h) ∘ r_e` on `M̃_ℝ`, so that `s x̄ = h σ_𝒟(x)`. -/
def twistS (h : G D a) : isometryGroup (realFormMtilde D a) :=
  ratIso D a (ha0 a).ne' h * reflectionE D a

theorem twistS_rat (h : G D a) (w : Mtilde D) :
    ((twistS h : isometryGroup (realFormMtilde D a)) : RealMtilde D ≃ₗ[ℝ] RealMtilde D)
      (MtildeToReal D w) = MtildeToReal D (twistSQ a h w) := by
  show ((ratIso D a (ha0 a).ne' h : isometryGroup (realFormMtilde D a)) :
    RealMtilde D ≃ₗ[ℝ] RealMtilde D) (realReflectE D (MtildeToReal D w)) = _
  rw [realReflectE_rat, ratIso_coe_rat]
  rfl

theorem twistS_twistS (h : G D a) (hh : h * conjEG D (ha0 a).ne' h = 1) (y : RealMtilde D) :
    ((twistS h : isometryGroup (realFormMtilde D a)) : RealMtilde D ≃ₗ[ℝ] RealMtilde D)
      (((twistS h : isometryGroup (realFormMtilde D a)) : RealMtilde D ≃ₗ[ℝ] RealMtilde D) y) =
        y := by
  have h2 : twistS h * twistS h = 1 := by
    unfold twistS
    calc ratIso D a (ha0 a).ne' h * reflectionE D a * (ratIso D a (ha0 a).ne' h * reflectionE D a)
        = ratIso D a (ha0 a).ne' h *
            (reflectionE D a * ratIso D a (ha0 a).ne' h * reflectionE D a) := by
          simp only [mul_assoc]
      _ = 1 := by rw [← ratIso_conjEG, ← map_mul, hh, map_one]
  exact congrArg (fun s : isometryGroup (realFormMtilde D a) =>
    (s : RealMtilde D ≃ₗ[ℝ] RealMtilde D) y) h2

/-- `s w = -w` iff `w` commutes with `h e` in `C(M̃)` (one direction). -/
theorem commute_of_twistSQ (h : G D a) {w : Mtilde D} (hw : twistSQ a h w = -w) :
    Commute (((h : (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) *
      ι (formMtilde D a) (e D)) (ι (formMtilde D a) w) := by
  set U : (CliffordAlgebra (formMtilde D a))ˣ :=
    (h : (CliffordAlgebra (formMtilde D a))ˣ) * eUQ D (ha0 a).ne'
  have hU : (U : CliffordAlgebra (formMtilde D a)) =
      ((h : (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) *
        ι (formMtilde D a) (e D) := rfl
  have h1 : ι (formMtilde D a) (twistSQ a h w) =
      ((h : (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) *
        ι (formMtilde D a) (reflectE D w) *
          (((h : (CliffordAlgebra (formMtilde D a))ˣ)⁻¹ : (CliffordAlgebra (formMtilde D a))ˣ) :
            CliffordAlgebra (formMtilde D a)) :=
    ι_vectorAdjointLinear _ h _
  have h2 : ((eUQ D (ha0 a).ne' : (CliffordAlgebra (formMtilde D a))ˣ) :
        CliffordAlgebra (formMtilde D a)) * ι (formMtilde D a) w *
        (((eUQ D (ha0 a).ne')⁻¹ : (CliffordAlgebra (formMtilde D a))ˣ) :
          CliffordAlgebra (formMtilde D a)) = -ι (formMtilde D a) (reflectE D w) := by
    have := adE_ι_eq_neg_reflectE D (ha0 a).ne' w
    rw [map_neg] at this
    exact this
  rw [hw, map_neg] at h1
  have key : (U : CliffordAlgebra (formMtilde D a)) * ι (formMtilde D a) w *
      ((U⁻¹ : (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) =
        ι (formMtilde D a) w := by
    simp only [U, mul_inv_rev, Units.val_mul]
    calc _ = ((h : (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) *
          (((eUQ D (ha0 a).ne' : (CliffordAlgebra (formMtilde D a))ˣ) :
            CliffordAlgebra (formMtilde D a)) * ι (formMtilde D a) w *
          (((eUQ D (ha0 a).ne')⁻¹ : (CliffordAlgebra (formMtilde D a))ˣ) :
            CliffordAlgebra (formMtilde D a))) *
          (((h : (CliffordAlgebra (formMtilde D a))ˣ)⁻¹ : (CliffordAlgebra (formMtilde D a))ˣ) :
            CliffordAlgebra (formMtilde D a)) := by simp only [mul_assoc]
      _ = _ := by rw [h2, mul_neg, neg_mul, ← h1, neg_neg]
  unfold Commute SemiconjBy
  rw [← hU]
  calc (U : CliffordAlgebra (formMtilde D a)) * ι (formMtilde D a) w =
      (U : CliffordAlgebra (formMtilde D a)) * ι (formMtilde D a) w *
        ((U⁻¹ : (CliffordAlgebra (formMtilde D a))ˣ) : CliffordAlgebra (formMtilde D a)) * U := by
        simp only [mul_assoc, Units.inv_mul, mul_one]
    _ = _ := by rw [key]

/-- **Theorem 1.1(4), the classification of `𝒟_j^{(γ)}`.** For `K ⊆ K_{𝒪'}(N)` (`𝒪'` an order
with a `ℤ`-basis), `N ≥ 3`, a normalised twist datum `(q, k)` of the component of `g` and a
cocycle `γ` with `𝒟_g^{(γ)} ≠ ∅`, there is a rational `e' ∈ M̃` with `Q̃(e') > 0` such that
`𝒟_g^{(γ)} = {x ∈ 𝒟⁺ : e' ∈ x}`. Proof of gt-short: `s = Ad(qγ)⁻¹ r_e` is an involution
(cocycle condition, `twistS_twistS`); the real condition gives a positive `u` with `s u = -u`
(`exists_pos_neg_of_smul_conj`); the `p`-adic condition gives `dim ker(s + 1) ≤ 1`
(`exists_eq_smul_of_commute`); so `s = r_{e'}` and `smul_conj_eq_self_iff_of_refl`. -/
theorem twistedFixed_eq_containsVector [IsIntegralClosure R ℤ ℚ]
    {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB] [DecidableEq ιB]
    (hb : OrderBasis D a O ιB) {N : ℕ} (hN : 3 ≤ N) (hKN : K ≤ KN D a R O N)
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K) {g : GAf D a R}
    (T : TwistDatum D a R K g) (γ : gammaG D a R K g) (hγ : (T.rohlfs hKe).IsCocycle γ)
    (hne : ((T.rohlfs hKe).twistedFixed γ).Nonempty) :
    ∃ e' : Mtilde D, 0 < formMtilde D a e' ∧ ∀ x : DPlus D a,
      x ∈ (T.rohlfs hKe).twistedFixed γ ↔
        ContainsVector (realFormMtilde D a) (x : RealDomain D a) (MtildeToReal D e') := by
  set h : G D a := (γ : G D a)⁻¹ * T.q⁻¹ with hdef
  -- the cocycle condition makes `s` an involution
  have hc : (γ : G D a) * (T.q⁻¹ * conjEG D (ha0 a).ne' γ * T.q) = 1 := by
    have := congrArg Subtype.val hγ
    simpa [RohlfsData.IsCocycle, TwistDatum.rohlfs, TwistDatum.coe_theta] using this
  have e1 : conjEG D (ha0 a).ne' γ = T.q * (γ : G D a)⁻¹ * T.q⁻¹ := by
    calc conjEG D (ha0 a).ne' γ = T.q * (T.q⁻¹ * conjEG D (ha0 a).ne' γ * T.q) * T.q⁻¹ := by
          group
      _ = _ := by rw [eq_inv_of_mul_eq_one_right hc]
  have hh : h * conjEG D (ha0 a).ne' h = 1 := by
    rw [hdef, map_mul, map_inv, map_inv, e1, T.conjEG_q]
    group
  set S := twistS h with hSdef
  have hS2 := twistS_twistS h hh
  -- membership in `𝒟_g^{(γ)}` is `s x̄ = x`
  have hmem : ∀ x : DPlus D a, x ∈ (T.rohlfs hKe).twistedFixed γ ↔
      S • conj (realFormMtilde D a) (x : RealDomain D a) = x := by
    intro x
    change T.tau x = γ • x ↔ _
    rw [Subtype.ext_iff, TwistDatum.coe_tau, coe_smul_gammaG, ← inv_smul_eq_iff, ← mul_smul,
      smul_def, sigmaD, smul_smul]
    exact Iff.rfl
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨u, -, hupos, hSu⟩ := exists_pos_neg_of_smul_conj S hS2 _ ((hmem x0).mp hx0)
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, QuadraticMap.map_zero] at hupos; exact lt_irrefl _ hupos
  -- coordinates
  have hB : ∀ k, (S : RealMtilde D ≃ₗ[ℝ] RealMtilde D) (realBasis D k) =
      MtildeToReal D (twistSQ a h (ratBasis D k)) := fun k => by
    rw [← MtildeToReal_ratBasis, twistS_rat]
  have hdiff : ∀ y, y - (S : RealMtilde D ≃ₗ[ℝ] RealMtilde D) y = ∑ k, (realBasis D).repr y k •
      MtildeToReal D (ratBasis D k - twistSQ a h (ratBasis D k)) := by
    intro y
    conv_lhs => rw [← (realBasis D).sum_repr y]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hB, ← smul_sub, MtildeToReal_sub', MtildeToReal_ratBasis]
  have hsq : ∀ w, twistSQ a h (twistSQ a h w) = w := fun w =>
    MtildeToReal_inj (by rw [← twistS_rat, ← twistS_rat, hS2])
  have hker : ∀ k, twistSQ a h (ratBasis D k - twistSQ a h (ratBasis D k)) =
      -(ratBasis D k - twistSQ a h (ratBasis D k)) := fun k => by
    rw [map_sub, hsq, neg_sub]
  -- a nonzero rational vector of `ker(s + 1)`
  obtain ⟨k0, hk0⟩ : ∃ k, ratBasis D k - twistSQ a h (ratBasis D k) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hdiff u
    simp only [hall, show MtildeToReal D 0 = 0 from (MtildeToRealHom D).map_zero, smul_zero,
      Finset.sum_const_zero] at h0
    rw [hSu, sub_neg_eq_add] at h0
    apply hu0
    have : u + u = 0 := by rw [h0]
    simpa [← two_smul ℝ u] using this
  set e' := ratBasis D k0 - twistSQ a h (ratBasis D k0)
  -- the `p`-adic condition: `ker(s + 1) = ℚ e'`
  have hγlev : (γ : G D a) ∈ levelGroup D a R K g := γ.2.2
  have hr : ∀ k, ∃ r : ℚ, ratBasis D k - twistSQ a h (ratBasis D k) = r • e' := fun k =>
    exists_eq_smul_of_commute hb hN hKN T hγlev hk0 (commute_of_twistSQ h (hker k0))
      (commute_of_twistSQ h (hker k))
  choose r hr using hr
  set E := MtildeToReal D e'
  have hline : ∀ y, y - (S : RealMtilde D ≃ₗ[ℝ] RealMtilde D) y =
      (∑ k, (realBasis D).repr y k * (r k : ℝ)) • E := by
    intro y
    rw [hdiff, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hr, MtildeToReal_smul, smul_smul]
  have hSE : (S : RealMtilde D ≃ₗ[ℝ] RealMtilde D) E = -E := by
    rw [twistS_rat, hker, MtildeToReal_neg']
  have hE0 : E ≠ 0 := fun h0 => hk0 (MtildeToReal_inj (h0.trans
    (MtildeToRealHom D).map_zero.symm))
  have hS : ∀ y, ∃ c : ℝ, (S : RealMtilde D ≃ₗ[ℝ] RealMtilde D) y = y - c • E := fun y =>
    ⟨_, by rw [← hline y]; abel⟩
  -- positivity of `Q̃(e')`
  have hpos : 0 < formMtilde D a e' := by
    obtain ⟨c, hc⟩ : ∃ c : ℝ, u + u = c • E := ⟨_, by rw [← hline u, hSu, sub_neg_eq_add]⟩
    have hq := congrArg (realFormMtilde D a) hc
    rw [QuadraticMap.map_smul, smul_eq_mul, realFormMtilde_rat] at hq
    have h4 : realFormMtilde D a (u + u) = 4 * realFormMtilde D a u := by
      rw [← two_smul ℝ u, QuadraticMap.map_smul, smul_eq_mul]; ring
    rw [h4] at hq
    have : (0 : ℝ) < c * c * (formMtilde D a e' : ℝ) := by rw [← hq]; positivity
    exact_mod_cast pos_of_mul_pos_right this (mul_self_nonneg c)
  refine ⟨e', hpos, fun x => ?_⟩
  rw [hmem]
  exact smul_conj_eq_self_iff_of_refl S hE0 hS hSE _

/-! ### `{x ∈ 𝒟⁺ : E ∈ x} ≅ ℋ_M` for a positive `E` -/

/-- An isometry `ρ` with `ρ E ∈ ℝ^× e`, corrected by `x ↦ x̄` if it swaps `𝒟^±`: a
homeomorphism of `𝒟` preserving `𝒟⁺` and carrying "contains `E`" to "contains `e`". -/
theorem exists_homeomorph_containsVector (E : RealMtilde D) (hE : 0 < realFormMtilde D a E) :
    ∃ ψ : RealDomain D a ≃ₜ RealDomain D a, (∀ x, ψ x ∈ domainPlus D a ↔ x ∈ domainPlus D a) ∧
      ∀ x, ContainsVector _ (ψ x) (realE D) ↔ ContainsVector _ x E := by
  have he : 0 < realFormMtilde D a (realE D) := by
    rw [realFormMtilde_e]; exact_mod_cast ha0 a
  obtain ⟨ρ, c, hc, hρ⟩ := exists_isometry_smul_eq hE he
  let Hρ : RealDomain D a ≃ₜ RealDomain D a :=
    { toFun := (ρ • ·), invFun := (ρ⁻¹ • ·), left_inv := inv_smul_smul ρ,
      right_inv := smul_inv_smul ρ, continuous_toFun := continuous_smul_const _ ρ,
      continuous_invFun := continuous_smul_const _ ρ⁻¹ }
  have hcont : ∀ x, ContainsVector _ (ρ • x) (realE D) ↔ ContainsVector _ x E := fun x => by
    rw [← containsVector_smul_vec_iff _ hc, ← hρ, containsVector_smul_iff]
  have hminus : ∀ x, x ∉ domainPlus D a ↔ x ∈ domainMinus D a := fun x => by
    rw [← compl_domainPlus]; rfl
  rcases mapsTo_domainPlus_or_domainMinus D a (ha0 a) ρ with hp | hm
  · refine ⟨Hρ, fun x => ⟨fun h => ?_, hp x⟩, hcont⟩
    by_contra hx
    have h1 := hp _ ((conj_mem_domainPlus_iff D a x).mpr ((hminus x).mp hx))
    rw [← conj_smul, conj_mem_domainPlus_iff] at h1
    exact (hminus _).mpr h1 h
  · let Hc : RealDomain D a ≃ₜ RealDomain D a :=
      { toFun := conj _, invFun := conj _, left_inv := conj_conj _, right_inv := conj_conj _,
        continuous_toFun := continuous_conj _, continuous_invFun := continuous_conj _ }
    refine ⟨Hρ.trans Hc, fun x => ?_, fun x => ?_⟩
    · show conj _ (ρ • x) ∈ domainPlus D a ↔ x ∈ domainPlus D a
      rw [conj_mem_domainPlus_iff]
      refine ⟨fun h => ?_, hm x⟩
      by_contra hx
      have h1 := hm _ ((conj_mem_domainPlus_iff D a x).mpr ((hminus x).mp hx))
      rw [← conj_smul, conj_mem_domainMinus_iff] at h1
      exact Set.disjoint_left.mp (disjoint_domainPlus_domainMinus D a) h1 h
    · show ContainsVector _ (conj _ (ρ • x)) (realE D) ↔ _
      rw [containsVector_conj, hcont]

theorem mem_hyperbolicLocus_iff_contains (x : RealDomain D a) :
    x ∈ hyperbolicLocus D a (ha0 a) ↔
      x ∈ domainPlus D a ∧ ContainsVector _ x (realE D) := by
  rw [← fix_sigmaD_inter_domainPlus D a (ha0 a), ← sigmaD_eq_self_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- `ℋ_M ≅ ℋ_e = {x ∈ 𝒟⁺ : e ∈ x}`, `w ↦ x_w`. -/
def hypLocusHomeomorph :
    UpperHyperboloid D ≃ₜ {x : RealDomain D a // x ∈ domainPlus D a ∧
      ContainsVector _ x (realE D)} where
  toFun w := ⟨planeOfHyperboloid D a (ha0 a) w,
    (mem_hyperbolicLocus_iff_contains _).mp ⟨w, rfl⟩⟩
  invFun x := ⟨hypOfPlane D a x.1, by
    obtain ⟨w, hw⟩ := (mem_hyperbolicLocus_iff_contains x.1).mpr x.2
    rw [← hw, hypOfPlane_planeOfHyperboloid]
    exact w.2⟩
  left_inv w := Subtype.ext (hypOfPlane_planeOfHyperboloid w)
  right_inv x := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨w, rfl⟩ := (mem_hyperbolicLocus_iff_contains x).mpr hx
    apply Subtype.ext
    show planeOfHyperboloid D a (ha0 a) ⟨hypOfPlane D a (planeOfHyperboloid D a (ha0 a) w), _⟩ =
      planeOfHyperboloid D a (ha0 a) w
    congr 1
    exact Subtype.ext (hypOfPlane_planeOfHyperboloid w)
  continuous_toFun := continuous_planeOfHyperboloid.subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuousOn_hypOfPlane.comp_continuous continuous_subtypeVal fun x => ?_
    obtain ⟨w, hw⟩ := (mem_hyperbolicLocus_iff_contains x.1).mpr x.2
    rw [← hw]
    exact planeOfHyperboloid_mem_posWSet w

/-- **`{x ∈ 𝒟⁺ : E ∈ x} ≅ ℋ_M`** (a copy of `ℍ^{n+1}`) for every `E` with `Q̃(E) > 0`. -/
theorem nonempty_homeomorph_containsVector (E : RealMtilde D)
    (hE : 0 < realFormMtilde D a E) :
    Nonempty ({x : RealDomain D a // x ∈ domainPlus D a ∧ ContainsVector _ x E} ≃ₜ
      UpperHyperboloid D) := by
  obtain ⟨ψ, h1, h2⟩ := exists_homeomorph_containsVector E hE
  exact ⟨(ψ.subtype fun x => by rw [h1, h2]).trans (hypLocusHomeomorph (D := D) (a := a)).symm⟩

/-- **Theorem 1.1(4), shape of the pieces**: each nonempty `𝒟_g^{(γ)}` is
`{x ∈ 𝒟⁺ : e' ∈ x}` for a rational `e'` with `Q̃(e') > 0`, and is homeomorphic to `ℋ_M`
(the hyperboloid model of `ℍ^{n+1}`). -/
theorem twistedFixed_hyperbolic [IsIntegralClosure R ℤ ℚ]
    {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB] [DecidableEq ιB]
    (hb : OrderBasis D a O ιB) {N : ℕ} (hN : 3 ≤ N) (hKN : K ≤ KN D a R O N)
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K) {g : GAf D a R}
    (T : TwistDatum D a R K g) (γ : gammaG D a R K g) (hγ : (T.rohlfs hKe).IsCocycle γ)
    (hne : ((T.rohlfs hKe).twistedFixed γ).Nonempty) :
    ∃ e' : Mtilde D, 0 < formMtilde D a e' ∧
      (∀ x : DPlus D a, x ∈ (T.rohlfs hKe).twistedFixed γ ↔
        ContainsVector (realFormMtilde D a) (x : RealDomain D a) (MtildeToReal D e')) ∧
      Nonempty ((T.rohlfs hKe).twistedFixed γ ≃ₜ UpperHyperboloid D) := by
  obtain ⟨e', hpos, hiff⟩ := twistedFixed_eq_containsVector hb hN hKN hKe T γ hγ hne
  refine ⟨e', hpos, hiff, ?_⟩
  have hE : 0 < realFormMtilde D a (MtildeToReal D e') := by
    rw [realFormMtilde_rat]; exact_mod_cast hpos
  obtain ⟨H⟩ := nonempty_homeomorph_containsVector (a := a) _ hE
  let F : (T.rohlfs hKe).twistedFixed γ ≃ₜ
      {x : RealDomain D a // x ∈ domainPlus D a ∧ ContainsVector _ x (MtildeToReal D e')} :=
    { toFun := fun y => ⟨y.1.1, y.1.2, (hiff y.1).mp y.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, (hiff _).mpr z.2.2⟩
      left_inv := fun y => rfl
      right_inv := fun z => rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  exact ⟨F.trans H⟩

theorem isConnected_twistedFixed [IsIntegralClosure R ℤ ℚ]
    {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB] [DecidableEq ιB]
    (hb : OrderBasis D a O ιB) {N : ℕ} (hN : 3 ≤ N) (hKN : K ≤ KN D a R O N)
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K) {g : GAf D a R}
    (T : TwistDatum D a R K g) (γ : gammaG D a R K g) (hγ : (T.rohlfs hKe).IsCocycle γ)
    (hne : ((T.rohlfs hKe).twistedFixed γ).Nonempty) :
    IsConnected ((T.rohlfs hKe).twistedFixed γ) := by
  obtain ⟨-, -, -, ⟨H⟩⟩ := twistedFixed_hyperbolic hb hN hKN hKe T γ hγ hne
  have : ((T.rohlfs hKe).twistedFixed γ) = Set.range fun w => ((H.symm w : _) : DPlus D a) := by
    ext x
    exact ⟨fun hx => ⟨H ⟨x, hx⟩, by simp⟩, by rintro ⟨w, rfl⟩; exact (H.symm w).2⟩
  rw [this]
  exact isConnected_range (continuous_subtypeVal.comp H.symm.continuous)

/-- **Theorem 1.1(4), components**: for `K ⊆ K_{𝒪'}(N)`, `N ≥ 3`, each piece
`Γ_{j,γ} \ 𝒟_j^{(γ)}` of Theorem 1.1(3) is a connected component of `Fix(σ)`. -/
theorem fixPiece_eq_connectedComponent [IsIntegralClosure R ℤ ℚ]
    {O : Subring (CliffordAlgebra (formMtilde D a))} {ιB : Type} [Fintype ιB] [DecidableEq ιB]
    (hb : OrderBasis D a O ιB) {N : ℕ} (hN : 3 ≤ N) (hKN : K ≤ KN D a R O N)
    (hKe : ∀ k ∈ K, adEAdelic D a R (ha0 a).ne' k ∈ K) (hneat : IsNeatLevel ℂ K)
    (hP : ProperlyDiscontinuousLevel D a R K) (hKo : IsOpen (K : Set (GAf D a R)))
    {g : GAf D a R} (T : TwistDatum D a R K g) (γ : gammaG D a R K g)
    (hγ : (T.rohlfs hKe).IsCocycle γ) (z : fixSh D a R K hKe)
    (hz : (z : Sh D a R (ha0 a) K) ∈ fixPiece D a R K hKe T (Quotient.mk _ ⟨γ, hγ⟩)) :
    ((↑) ⁻¹' fixPiece D a R K hKe T (Quotient.mk _ ⟨γ, hγ⟩) : Set (fixSh D a R K hKe)) =
      connectedComponent z := by
  have hpiece : fixPiece D a R K hKe T (Quotient.mk _ ⟨γ, hγ⟩) =
      (fun x => chart D a R K g (Quotient.mk _ x)) '' (T.rohlfs hKe).twistedFixed γ := by
    change chart D a R K g '' (T.rohlfs hKe).piece γ = _
    rw [RohlfsData.piece, Set.image_image]
  have hne : ((T.rohlfs hKe).twistedFixed γ).Nonempty := by
    rw [hpiece] at hz
    obtain ⟨x, hx, -⟩ := hz
    exact ⟨x, hx⟩
  have hconn : IsConnected (fixPiece D a R K hKe T (Quotient.mk _ ⟨γ, hγ⟩)) := by
    rw [hpiece]
    exact (isConnected_twistedFixed hb hN hKN hKe T γ hγ hne).image _
      ((continuous_chart D a R K g).comp continuous_quotient_mk').continuousOn
  have hcl := isClopen_fixPiece hKe hneat hP hKo T (Quotient.mk _ ⟨γ, hγ⟩)
  have hpre : IsPreconnected
      ((↑) ⁻¹' fixPiece D a R K hKe T (Quotient.mk _ ⟨γ, hγ⟩) : Set (fixSh D a R K hKe)) := by
    have hsub := fixPiece_subset_fixSh hKe T (Quotient.mk _ ⟨γ, hγ⟩)
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Set.image_preimage_eq_inter_range,
      Subtype.range_val, Set.inter_eq_left.mpr hsub]
    exact hconn.isPreconnected
  exact Set.Subset.antisymm (hpre.subset_connectedComponent hz) (hcl.connectedComponent_subset hz)

end PartFour

/-! ### The instantiated theorem for `K = K_{C(L)}(N)` -/

section KNInstance

open NumberField

variable (D : Datum) (c : Fin D.rank → ℤ) (hc : ∀ i, (c i : ℚ) = D.coefficient i) (a' : ℤ)
  (a : ℚ) [Fact (0 < a)] (ha' : (a' : ℚ) = a) {N : ℕ}

/-- `e K(N) e⁻¹ ⊆ K(N)` (Prop. 1.2, `prop_KN_neat`), as a named term. -/
theorem KN_adE_mem (hN : 3 ≤ N) :
    ∀ k ∈ KN D a (𝓞 ℚ) (cliffLat D c hc a' a ha') N,
      adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ KN D a (𝓞 ℚ) (cliffLat D c hc a' a ha') N :=
  (prop_KN_neat D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.2.1

/-- **Theorem 1.1 (2), (3), (4) for `K = K_{𝒪'}(N)`, `𝒪' = C(L)`, `N ≥ 3`** (`gt-short`,
`thm:main` with `prop:KN-neat`), over `R = 𝓞 ℚ`, for the coordinate lattice `L` of `M̃_a`
(integer `dᵢ = cᵢ`, `a = a' ∈ ℤ_{>0}`). Neatness, openness, compactness and `e`-stability of
`K` are discharged by `prop_KN_neat`. The only remaining hypothesis is `hP` (proper
discontinuity of the arithmetic groups, proved in ProperDiscontinuity.lean, which imports this
file). Black box B2 (Borel's finiteness of `G(ℚ) \ G(𝔸_f) / K`) enters only in (3c), through
`finite_meetsFix_of_integralModel`. Finiteness of `H¹` (B1, `H1Finite.finite_h1_gammaG`) and the
discharge of `hP` are added in FinalTheorem.lean (`gt_short_thm_main`).

* (Prop. 1.2) `K` is open, compact, `e`-stable and neat;
* (2) `Γ \ ℋ_M → Sh_K(ℂ)`, `[w] ↦ [x_w, 1]`, `Γ = Spin_M(ℚ) ∩ K`, is an embedding onto a
  connected component of `Fix(σ)`;
* (3a) for every choice `T` of normalised twist data, `Fix(σ)` is the union of the pieces, and
  (3b) they are pairwise disjoint, each (3d) open and closed in `Fix(σ)`; (3c) finitely many
  components `j` meet `Fix(σ)` [B2];
* (4a) each nonempty `𝒟_j^{(γ)}` is `{x ∈ 𝒟⁺ : e' ∈ x}` for a rational `e'` with
  `Q̃(e') > 0`, and is homeomorphic to `ℋ_M ≅ ℍ^{n+1}`; (4b) each piece is a connected
  component of `Fix(σ)`. -/
theorem thm_main_KN (hN : 3 ≤ N)
    (hP : ProperlyDiscontinuousLevel D a (𝓞 ℚ) (KN D a (𝓞 ℚ) (cliffLat D c hc a' a ha') N)) :
    let K := KN D a (𝓞 ℚ) (cliffLat D c hc a' a ha') N
    let hKe := KN_adE_mem D c hc a' a ha' hN
    -- Proposition 1.2
    (IsOpen (K : Set (GAf D a (𝓞 ℚ))) ∧ IsCompact (K : Set (GAf D a (𝓞 ℚ))) ∧
      IsNeatLevel ℂ K) ∧
    -- (2)
    (Topology.IsEmbedding (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR
        (prop_KN_neat D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.1) ∧
      Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR
        (prop_KN_neat D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.1) ⊆ fixSh D a (𝓞 ℚ) K hKe ∧
      ∀ z : fixSh D a (𝓞 ℚ) K hKe, (z : Sh D a (𝓞 ℚ) (ha0 a) K) ∈
          Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR
            (prop_KN_neat D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.1) →
        ((↑) ⁻¹' Set.range (spinComponentMap D a (𝓞 ℚ) K hKe ringOfIntegers_hR
            (prop_KN_neat D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN).2.1) :
              Set (fixSh D a (𝓞 ℚ) K hKe)) = connectedComponent z) ∧
    -- (3)
    (∀ T : ∀ j, MeetsFix D a (𝓞 ℚ) K hKe j →
        TwistDatum D a (𝓞 ℚ) K (compRep D a (𝓞 ℚ) (ha0 a) K j),
      fixSh D a (𝓞 ℚ) K hKe =
          ⋃ (j : CompIndex D a (𝓞 ℚ) (ha0 a) K) (h : MeetsFix D a (𝓞 ℚ) K hKe j),
            ⋃ c : ((T j h).rohlfs hKe).H1, fixPiece D a (𝓞 ℚ) K hKe (T j h) c ∧
        Pairwise fun s s' : (Σ j : {j // MeetsFix D a (𝓞 ℚ) K hKe j},
            ((T j.1 j.2).rohlfs hKe).H1) =>
          Disjoint (fixPiece D a (𝓞 ℚ) K hKe (T s.1.1 s.1.2) s.2)
            (fixPiece D a (𝓞 ℚ) K hKe (T s'.1.1 s'.1.2) s'.2)) ∧
    Finite {j // MeetsFix D a (𝓞 ℚ) K hKe j} ∧
    (∀ (g : GAf D a (𝓞 ℚ)) (T : TwistDatum D a (𝓞 ℚ) K g) (cl : (T.rohlfs hKe).H1),
      IsClopen ((↑) ⁻¹' fixPiece D a (𝓞 ℚ) K hKe T cl : Set (fixSh D a (𝓞 ℚ) K hKe))) ∧
    -- (4)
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
          Set (fixSh D a (𝓞 ℚ) K hKe)) = connectedComponent z) := by
  intro K hKe
  obtain ⟨hKo, hKc, -, hneat⟩ := prop_KN_neat D c hc a' a ha' (𝓞 ℚ) (ha0 a).ne' hN
  have hb := cliffLatOrderBasis D c hc a' a ha'
  refine ⟨⟨hKo, hKc, hneat⟩, main_component_spin hKe ringOfIntegers_hR hneat hP hKo hKc,
    fun T => ⟨fixSh_eq_iUnion hKe hneat hP T, pairwise_disjoint_fixPiece hKe hneat hP T⟩,
    finite_meetsFix_of_integralModel hKe (integralModel (𝓞 ℚ) D c hc a' a ha') hKo,
    fun g T cl => isClopen_fixPiece hKe hneat hP hKo T cl,
    fun g T γ hγ hne => twistedFixed_hyperbolic hb hN le_rfl hKe T γ hγ hne,
    fun g T γ hγ z hz => fixPiece_eq_connectedComponent hb hN le_rfl hKe hneat hP hKo T γ hγ z hz⟩

end KNInstance

end RealLocus.MainTheorem

#print axioms RealLocus.MainTheorem.levelGroup_eq_one_of_isOfFinOrder
#print axioms RealLocus.MainTheorem.levelGroup_eq_one_of_smul_eq
#print axioms RealLocus.MainTheorem.smul_hyperbolicLocus_iff
#print axioms RealLocus.MainTheorem.eq_GammaSpin
#print axioms RealLocus.MainTheorem.exists_twistDatum
#print axioms RealLocus.MainTheorem.fixSh_eq_iUnion
#print axioms RealLocus.MainTheorem.pairwise_disjoint_fixPiece
#print axioms RealLocus.MainTheorem.isClopen_fixPiece
#print axioms RealLocus.MainTheorem.isEmbedding_chart_pieceMap
#print axioms RealLocus.MainTheorem.range_chart_pieceMap
#print axioms RealLocus.MainTheorem.finite_meetsFix
#print axioms RealLocus.MainTheorem.finite_meetsFix_of_integralModel
#print axioms RealLocus.MainTheorem.main_component
#print axioms RealLocus.MainTheorem.hypHomeomorph
#print axioms RealLocus.MainTheorem.adR_realE
#print axioms RealLocus.MainTheorem.rhoSheet
#print axioms RealLocus.MainTheorem.planeOfHyperboloid_rhoSheet_smul
#print axioms RealLocus.MainTheorem.hypHomeomorph_smul
#print axioms RealLocus.MainTheorem.nsRat_cast
#print axioms RealLocus.MainTheorem.Ns_eq_one_of_isCompact
#print axioms RealLocus.MainTheorem.ringOfIntegers_hR
#print axioms RealLocus.MainTheorem.eq_GammaSpin_of_isCompact
#print axioms RealLocus.MainTheorem.main_component_spin
#print axioms RealLocus.MainTheorem.eq_zero_of_anticomm
#print axioms RealLocus.MainTheorem.exists_eq_smul_of_commute
#print axioms RealLocus.MainTheorem.twistedFixed_eq_containsVector
#print axioms RealLocus.MainTheorem.twistedFixed_hyperbolic
#print axioms RealLocus.MainTheorem.fixPiece_eq_connectedComponent
#print axioms RealLocus.MainTheorem.thm_main_KN
