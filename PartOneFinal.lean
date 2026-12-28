import ChartHolomorphic
import ModelContinuousProof
import PartOne

/-!
# Theorem 1.1(1) for the GSpin datum, with gaps (C) and (H) closed

`thmMainPartOne` and `thmMainPartOneStatement` are `thmMainPartOne_of` and
`thmMainPartOneStatement_of` with gap (H) supplied by `RealLocus.ChartHol.chartHolomorphic` and
gap (C) by `RealLocus.ModelContinuousProof.modelContinuous`, and the dimension parameter
`hdim : 4 ≤ dim M̃_a` by `four_le_finrank_Mtilde` (`ShimuraDatumDim4.lean`). They hold for every
`Datum` and every rational `a > 0`, with no dimension hypothesis. The primed versions take an
explicit `hdim`.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open NumberField RealLocus.Concrete RealLocus.ShIdentification RealLocus.StatementOne
open RealLocus.ShimuraComplex

namespace RealLocus.PartOne

variable (D : Datum) (a : ℚ) [Fact (0 < a)]

/-- Theorem 1.1(1) for the GSpin datum `gspin D a hdim`, with an explicit `hdim`. -/
theorem thmMainPartOne' (hdim : 4 ≤ Module.finrank ℚ (Mtilde D)) (K : Subgroup (GAf D a (𝓞 ℚ))) (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ))))
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) (hK : LevelN.IsPinkNeat K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (Fact.out : 0 < a).ne' k ∈ K) :
    ThmMainPartOne D a K hKe :=
  thmMainPartOne_of D a hdim K hKo hKc hK hKe (ChartHol.chartHolomorphic D a hdim)
    (ModelContinuousProof.modelContinuous D a hdim K hKo hKc hK
      (ChartHol.chartHolomorphic D a hdim))

/-- **Theorem 1.1(1) for the GSpin datum**, for every `Datum`: no dimension hypothesis. -/
theorem thmMainPartOne (K : Subgroup (GAf D a (𝓞 ℚ))) (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ))))
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) (hK : LevelN.IsPinkNeat K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (Fact.out : 0 < a).ne' k ∈ K) :
    ThmMainPartOne D a K hKe :=
  thmMainPartOne' D a (four_le_finrank_Mtilde D) K hKo hKc hK hKe

/-- **`gt-short` Theorem 1.1(1)** (`ThmMainPartOneStatement`) for every `Datum` and rational
`a > 0`: no dimension hypothesis. -/
theorem thmMainPartOneStatement : ThmMainPartOneStatement D a :=
  fun K hKo hKc hK hKe => thmMainPartOne D a K hKo hKc hK hKe

end RealLocus.PartOne

#print axioms RealLocus.ChartHol.chartHolomorphic
#print axioms RealLocus.PartOne.thmMainPartOne'
#print axioms RealLocus.PartOne.thmMainPartOne
#print axioms RealLocus.PartOne.thmMainPartOneStatement
