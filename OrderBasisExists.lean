import GeneralForm
import Mathlib.Algebra.Module.Lattice.Basic

/-!
# Orders have `ℤ`-bases (divergence D3, the "order" hypothesis)

gt-short.tex §1.1 ("Levels") takes "an order `𝒪' ⊂ C⁺(M̃)`" and does not define the word. We use
the standard definition: an **order** of a finite-dimensional `ℚ`-algebra `A` is a subring of `A`
that is finitely generated as an abelian group and spans `A` over `ℚ` (`IsOrder`). An order of
`C⁺(M̃)` is a subring `𝒪'` of the subalgebra `C⁺(M̃)` with `IsOrder 𝒪'`; inside `C(M̃)` it is
`toCliff 𝒪'`.

`LevelOrder.lean`, `MainTheorem.lean` and `GeneralForm.mainStatement_holds` assume instead a
`ℚ`-basis of `C⁺(M̃)` (`EvenOrderBasis`) or of `C(M̃)` (`LevelN.OrderBasis`) lying in the order, in
which the order has integer coordinates. This file shows that every order has such a basis, so
those results hold for orders as the manuscript states them.

## Proof

Let `M ⊆ V` be a finitely generated subgroup of a `ℚ`-vector space spanning a subspace `S`. As a
`ℤ`-module `M` is torsion free, so it is free with a finite basis `b`
(`Submodule.IsLattice.exists_basis_linearIndependent`); `b` is `ℚ`-linearly independent
(`LinearIndependent.iff_fractionRing`) and spans `span_ℚ M = S`, so it is a `ℚ`-basis of `S`; the
`ℚ`-coordinates of `m ∈ M` are its `ℤ`-coordinates (`exists_basis_of_isAddFG`).

## Results

| gt-short | Lean |
|---|---|
| order of a `ℚ`-algebra `A` | `IsOrder (O : Subring A)` |
| order `𝒪' ⊂ C⁺(M̃)`, viewed in `C(M̃)` | `IsOrder (O : Subring (even Q))`, `toCliff Q O` |
| an order of `C⁺` has a `ℤ`-basis that is a `ℚ`-basis of `C⁺` | `exists_evenOrderBasis` |
| an order of `C(M̃)` has a `ℤ`-basis that is a `ℚ`-basis of `C(M̃)` | `exists_orderBasis` |
| Prop. 1.2 for every `e`-stable order of `C⁺(M̃)` | `prop_KN_neat_isOrder` |
| Thm. 1.1(4) for `K ≤ K_{𝒪'}(N)`, `𝒪'` an `e`-stable order of `C⁺(M̃)` | `part4_isOrder_even` |
| Thm. 1.1(4) for `K ≤ K_{𝒪}(N)`, `𝒪` an order of `C(M̃)` | `part4_isOrder` |

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CliffordAlgebra IsDedekindDomain TauCeti.AdelicPoints NumberField
open RealLocus.Concrete RealLocus.ShimuraComplex RealLocus.LevelN RealLocus.LevelOrder
open RealLocus.GeneralForm RealLocus.MainTheorem RealLocus.GSpinScheme RealLocus.Rohlfs

noncomputable section

namespace RealLocus.OrderBasisExists

/-- An **order** of a `ℚ`-algebra `A`: a subring of `A` that is finitely generated as an abelian
group and spans `A` over `ℚ`. -/
def IsOrder {A : Type*} [Ring A] [Algebra ℚ A] (O : Subring A) : Prop :=
  IsAddFG O.toAddSubgroup ∧ Submodule.span ℚ (O : Set A) = ⊤

/-! ### A finitely generated subgroup of a `ℚ`-vector space has a `ℤ`-basis that is a `ℚ`-basis
of its span -/

section Lattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A finitely generated subgroup `M` of a `ℚ`-vector space `V`, contained in and spanning the
subspace `S`, has a `ℤ`-basis that is a `ℚ`-basis of `S`: a `ℚ`-basis `B` of `S` with `Bᵢ ∈ M`, in
which every `m ∈ M` has integer coordinates. -/
theorem exists_basis_of_isAddFG (S : Submodule ℚ V) (M : AddSubgroup V) [IsAddFG M]
    (hMS : ∀ m ∈ M, m ∈ S) (hspan : Submodule.span ℚ (M : Set V) = S) :
    ∃ (n : ℕ) (B : Module.Basis (Fin n) ℚ S), (∀ i, (B i : V) ∈ M) ∧
      ∀ m (hm : m ∈ M) i, ∃ k : ℤ, B.repr ⟨m, hMS m hm⟩ i = k := by
  have hfg : M.toIntSubmodule.FG := (AddSubgroup.fg_toIntSubmodule_iff M).mpr inferInstance
  have : Submodule.IsLattice ℚ M.toIntSubmodule := Submodule.IsLattice.of_fg ℚ hfg
  obtain ⟨b, hb⟩ := Submodule.IsLattice.exists_basis_linearIndependent ℚ M.toIntSubmodule
  -- every `m ∈ M` is the combination of the `bᵢ` with its integer coordinates
  have hsum : ∀ m (hm : m ∈ M),
      m = ∑ i, ((b.repr ⟨m, hm⟩ i : ℤ) : ℚ) • ((b i : M.toIntSubmodule) : V) := by
    intro m hm
    have h := congrArg Subtype.val (b.sum_repr ⟨m, hm⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    simp only [Int.cast_smul_eq_zsmul]
    exact h.symm
  let v : Fin (Module.finrank ℤ M.toIntSubmodule) → S := fun i => ⟨(b i : V), hMS _ (b i).2⟩
  have hli : LinearIndependent ℚ v := LinearIndependent.of_comp S.subtype hb
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ Submodule.span ℚ (Set.range fun i => ((b i : M.toIntSubmodule) : V)) := by
      rw [← hspan] at hx
      refine (Submodule.span_le.mpr ?_) hx
      intro m hm
      rw [hsum m hm]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hr : (Set.range fun i => ((b i : M.toIntSubmodule) : V)) = S.subtype '' Set.range v := by
      rw [← Set.range_comp]; rfl
    rw [hr, Submodule.span_image, Submodule.mem_map] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    have hyx' : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact hyx' ▸ hy
  let B := Module.Basis.mk hli hsp
  refine ⟨_, B, fun i => ?_, fun m hm i => ⟨b.repr ⟨m, hm⟩ i, ?_⟩⟩
  · rw [Module.Basis.mk_apply]; exact (b i).2
  · have h : (⟨m, hMS m hm⟩ : S) = ∑ j, ((b.repr ⟨m, hm⟩ j : ℤ) : ℚ) • B j := by
      ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, B, Module.Basis.mk_apply, v]
      exact hsum m hm
    rw [h, B.repr_sum_self]

end Lattice

/-! ### Orders of `C⁺(V)` and of `C(M̃)` -/

section Even

variable {W : Type} [AddCommGroup W] [Module ℚ W] (Q : QuadraticForm ℚ W)

/-- A subring of `C⁺(V)`, viewed as a subring of `C(V)`. -/
abbrev toCliff (O : Subring (CliffordAlgebra.even Q)) : Subring (CliffordAlgebra Q) :=
  O.map (CliffordAlgebra.even Q).val.toRingHom

variable {Q}

/-- An order of `C⁺(V)`, viewed in `C(V)`, is contained in `C⁺(V)`. -/
theorem toCliff_le_even {O : Subring (CliffordAlgebra.even Q)} :
    ∀ o ∈ toCliff Q O, o ∈ evenOdd Q 0 := by
  rintro o ⟨y, -, rfl⟩
  rw [← CliffordAlgebra.even_toSubmodule]
  exact y.2

/-- An order of `C⁺(V)`, viewed in `C(V)`, spans `C⁺(V)` over `ℚ`. -/
theorem span_toCliff {O : Subring (CliffordAlgebra.even Q)} (hO : IsOrder O) :
    Submodule.span ℚ (toCliff Q O : Set (CliffordAlgebra Q)) = evenOdd Q 0 := by
  have hset : (toCliff Q O : Set (CliffordAlgebra Q)) =
      (CliffordAlgebra.even Q).val.toLinearMap '' (O : Set (CliffordAlgebra.even Q)) := rfl
  rw [hset, Submodule.span_image, hO.2, Submodule.map_top, ← CliffordAlgebra.even_toSubmodule]
  ext x
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

/-- **Every order `𝒪'` of `C⁺(V)` has a `ℤ`-basis that is a `ℚ`-basis of `C⁺(V)`**: there is an
`EvenOrderBasis` for `𝒪' ⊆ C(V)`. -/
theorem exists_evenOrderBasis {O : Subring (CliffordAlgebra.even Q)} (hO : IsOrder O) :
    ∃ n : ℕ, Nonempty (EvenOrderBasis Q (toCliff Q O) (Fin n)) := by
  have : IsAddFG O.toAddSubgroup := hO.1
  have hM : (toCliff Q O).toAddSubgroup =
      O.toAddSubgroup.map (CliffordAlgebra.even Q).val.toRingHom.toAddMonoidHom := rfl
  have : IsAddFG (toCliff Q O).toAddSubgroup := by rw [hM]; infer_instance
  obtain ⟨n, B, hBmem, hrepr⟩ := exists_basis_of_isAddFG (evenOdd Q 0)
    (toCliff Q O).toAddSubgroup toCliff_le_even (span_toCliff hO)
  exact ⟨n, ⟨⟨B, toCliff_le_even, hBmem, fun o ho i => hrepr o ho i⟩⟩⟩

end Even

/-- **Every order `𝒪` of `C(M̃)` has a `ℤ`-basis that is a `ℚ`-basis of `C(M̃)`**: there is an
`OrderBasis` for `𝒪`. -/
theorem exists_orderBasis {D : Datum} {a : ℚ} {O : Subring (CliffordAlgebra (formMtilde D a))}
    (hO : IsOrder O) : ∃ n : ℕ, Nonempty (OrderBasis D a O (Fin n)) := by
  have : IsAddFG O.toAddSubgroup := hO.1
  obtain ⟨n, B, hBmem, hrepr⟩ := exists_basis_of_isAddFG ⊤ O.toAddSubgroup
    (fun _ _ => Submodule.mem_top) hO.2
  refine ⟨n, ⟨⟨B.map Submodule.topEquiv, fun i => ?_, fun o ho i => ?_⟩⟩⟩
  · rw [Module.Basis.map_apply]; exact hBmem i
  · rw [Module.Basis.map_repr]
    exact hrepr o ho i

/-! ### Proposition 1.2 and Theorem 1.1(4) for orders -/

section Corollaries

variable {D : Datum} {a : ℚ}

/-- **Proposition 1.2** (gt-short.tex, `prop:KN-neat`) for every `e`-stable order `𝒪'` of
`C⁺(M̃)` (`IsOrder`), `N ≥ 3`, over `R = ℤ` or `𝓞 ℚ`: `K_{𝒪'}(N) = K_{𝒪' + 𝒪'ε}(N)`, and
`K_{𝒪'}(N)` is open, compact, `e K e⁻¹ = K`, neat in Pink's sense (§0.6), hence also
`IsNeatLevel ℂ`. This is `LevelOrder.prop_KN_neat_evenOrder` with the order hypothesis in place
of the basis (`exists_evenOrderBasis`). -/
theorem prop_KN_neat_isOrder {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ]
    [IsFractionRing R ℚ] [IsIntegralClosure R ℤ ℚ] (ha : a ≠ 0)
    {O : Subring (CliffordAlgebra.even (formMtilde D a))} (hO : IsOrder O)
    (hOe : ∀ o ∈ toCliff _ O, adEC D ha o ∈ toCliff _ O) {N : ℕ} (hN : 3 ≤ N) :
    KN D a R (toCliff _ O) N = KN D a R (orderE D ha (toCliff _ O) hOe) N ∧
    IsOpen (KN D a R (toCliff _ O) N : Set (GAf D a R)) ∧
    IsCompact (KN D a R (toCliff _ O) N : Set (GAf D a R)) ∧
    (∀ k ∈ KN D a R (toCliff _ O) N, adEAdelic D a R ha k ∈ KN D a R (toCliff _ O) N) ∧
    (KN D a R (toCliff _ O) N).map (adEAdelic D a R ha) = KN D a R (toCliff _ O) N ∧
    IsPinkNeat (KN D a R (toCliff _ O) N) ∧ IsNeatLevel ℂ (KN D a R (toCliff _ O) N) := by
  obtain ⟨n, ⟨hb⟩⟩ := exists_evenOrderBasis hO
  exact (prop_KN_neat_evenOrder ha hb hOe hN).2

variable (D a) [Fact (0 < a)]

/-- **Theorem 1.1(4)** (gt-short.tex) for a compact open neat `e`-stable level `K ≤ K_{𝒪'}(N)`,
`𝒪'` an `e`-stable order of `C⁺(M̃)` (`IsOrder`), `N ≥ 3`: the conclusion `Part4Conclusion` of
`GeneralForm.mainStatement_holds`, for every `Datum` and rational `a > 0`. Black boxes: B1, B2
(through `mainStatement_holds`). -/
theorem part4_isOrder_even (K : Subgroup (GAf D a (𝓞 ℚ))) (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ))))
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) (hneat : IsPinkNeat K ∨ IsNeatLevel ℂ K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K)
    {O : Subring (CliffordAlgebra.even (formMtilde D a))} (hO : IsOrder O)
    (hOe : ∀ o ∈ toCliff _ O, adEC D (ha0 a).ne' o ∈ toCliff _ O) {N : ℕ} (hN : 3 ≤ N)
    (hKN : K ≤ KN D a (𝓞 ℚ) (toCliff _ O) N) : Part4Conclusion D a K hKe hKc := by
  obtain ⟨n, ⟨hb⟩⟩ := exists_evenOrderBasis hO
  exact (mainStatement_holds D a K hKo hKc hneat hKe).2.2.2.2 hb hOe hN hKN

/-- **Theorem 1.1(4)** (gt-short.tex) for a compact open neat `e`-stable level `K ≤ K_𝒪(N)`, `𝒪`
an order of `C(M̃)` (`IsOrder`), `N ≥ 3`. Black boxes: B1, B2 (through `mainStatement_holds`). -/
theorem part4_isOrder (K : Subgroup (GAf D a (𝓞 ℚ))) (hKo : IsOpen (K : Set (GAf D a (𝓞 ℚ))))
    (hKc : IsCompact (K : Set (GAf D a (𝓞 ℚ)))) (hneat : IsPinkNeat K ∨ IsNeatLevel ℂ K)
    (hKe : ∀ k ∈ K, adEAdelic D a (𝓞 ℚ) (ha0 a).ne' k ∈ K)
    {O : Subring (CliffordAlgebra (formMtilde D a))} (hO : IsOrder O) {N : ℕ} (hN : 3 ≤ N)
    (hKN : K ≤ KN D a (𝓞 ℚ) O N) : Part4Conclusion D a K hKe hKc := by
  obtain ⟨n, ⟨hb⟩⟩ := exists_orderBasis hO
  exact (mainStatement_holds D a K hKo hKc hneat hKe).2.2.2.1 hb hN hKN

end Corollaries

end RealLocus.OrderBasisExists

end

#print axioms RealLocus.OrderBasisExists.exists_basis_of_isAddFG
#print axioms RealLocus.OrderBasisExists.exists_evenOrderBasis
#print axioms RealLocus.OrderBasisExists.exists_orderBasis
#print axioms RealLocus.OrderBasisExists.prop_KN_neat_isOrder
#print axioms RealLocus.OrderBasisExists.part4_isOrder_even
#print axioms RealLocus.OrderBasisExists.part4_isOrder
