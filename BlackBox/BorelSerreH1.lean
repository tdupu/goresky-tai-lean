import BlackBox.Defs.Arithmetic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# Black box: finiteness of nonabelian `H¹` of arithmetic groups (Borel–Serre 1964, Prop. 3.8(ii))

* Status: theorem
* Source: A. Borel, J.-P. Serre, *Théorèmes de finitude en cohomologie galoisienne*,
  Comment. Math. Helv. 39 (1964), §3, Prop. 3.8(ii), p. 136: for a finite group `g` and a
  `g`-group `Γ` of arithmetic type (§3.4, p. 135: an embedding `Γ → G_ℚ` into a linear
  algebraic `ℚ`-group `G` on which `g` acts by `ℚ`-automorphisms, compatibly, with image of
  arithmetic type in `G_ℚ` in the sense of §3.1, p. 134), `H¹(g, Γ)` is finite. Cocycles and
  cohomology are those of §1 (`a_{st} = a_s · s(a_t)`, `a'_s = b⁻¹ a_s s(b)`), which are Tau
  Ceti's `NonabelianH1` conventions. Same definition of arithmetic subgroup:
  Platonov–Rapinchuk, *Algebraic groups and number theory* (1994), §4.1, p. 171. Checked
  2026-12-21 (Collège de France PDF text of pp. 134–136; PR djvu text of p. 171).
* Divergence (form only, approved by Taylor 2026-12-21):
  - *Adelic form of "arithmetic".* The source calls `Γ ⊆ G_ℚ` arithmetic if it is commensurable
    with `G_ℤ(r) = r⁻¹(GL_n(ℤ))` for a `ℚ`-embedding `r : G ↪ GL_n`; the box uses
    `TauCeti.AdelicPoints.IsArithmetic`: commensurable with `G(ℚ) ∩ U` for a compact open
    `U ≤ G(𝔸_f)`. These agree: for an embedding `r`, `U_r = r⁻¹(GL_n(ℤ̂))` is compact open with
    `G(ℚ) ∩ U_r = G_ℤ(r)`, and two compact open levels give commensurable groups (Tau Ceti
    `commensurable_levelArithmetic`). The comparison is argued, not formalized (no library has
    matrix realisations of `Spec H`).
  - *Data instead of an embedding.* §3.4 allows an abstract `g`-group with an embedding `f`;
    the box takes `Γ ≤ G(ℚ)` directly (take `Γ := f(Γ)`; no loss).
  - *Linear algebraic group.* `G = Spec H` with `H` a finite type commutative Hopf `ℚ`-algebra;
    reduced by Cartier, so a linear algebraic group in the sense of the source.
  - *Finite `g`.* §3.4 allows profinite `g`; Prop. 3.8 assumes `g` finite, as the box does
    (with the discrete topology every cocycle is continuous).
  - The `g`-group structure on `Γ` is any `MulDistribMulAction` agreeing (`hρ`) with Tau Ceti's
    `pointsAction ρ ℚ`, the action of `g` on `G(ℚ)` through `ρ : g →* Aut H`.
* Searched, not found: Mathlib 3b556f8; Tau Ceti upstream 59c6e45
  (`AdelicPoints/LevelArithmetic`, `GroupTheory/Commensurable`,
  `CommHopfAlgCat/{Action,InnerConjugation}`, `ContCohomology/Nonabelian/*`: vocabulary present,
  no arithmetic-subgroup predicate, no finiteness theorem for `H¹`); AxiomMath Stacks
  `NonabelianGaloisCohomology` (central simple algebras only); CliffAuto `IsSSArithmetic`
  (non-Hopf precedent, no finiteness); Formal Papers unsearched (not available); 2026-12-21.
* To fill: reduction theory (Siegel sets, Borel–Harish-Chandra) → finitely many conjugacy
  classes of finite subgroups of an arithmetic group (Platonov–Rapinchuk Thm. 4.3; Borel–Serre
  Prop. 3.3(ii)) → `Γ ⋊ g` is arithmetic in `G ⋊ g` (Borel–Serre Prop. 3.8(i)) → 3.8(ii)
  (cocycles ↔ splittings `g → Γ ⋊ g`, finitely many up to conjugacy). Tau Ceti roadmap item:
  finiteness of nonabelian `H¹` of arithmetic groups.
* Replacement: prove in place under these pins, or import an upstream proof and repoint
  `H1Finite.lean`, then delete this file (keep `BlackBox/Defs/Arithmetic.lean`).
-/

namespace TauCeti.AdelicPoints

universe u w

/-- **Borel–Serre 1964, Prop. 3.8(ii)** (p. 136). A finite group `g` acting on a linear
algebraic group `G = Spec H` over `ℚ` by `ℚ`-automorphisms (`ρ : g →* Aut H`), and an arithmetic
subgroup `Γ ≤ G(ℚ)` stable under `g`, with the induced `g`-group structure: `H¹(g, Γ)` is
finite. -/
theorem finite_nonabelianH1_of_isArithmetic {H : CommHopfAlgCat.{u} ℚ}
    [Algebra.FiniteType ℚ H] {g : Type w} [Group g] [Finite g] [TopologicalSpace g]
    [DiscreteTopology g] (ρ : g →* CategoryTheory.Aut H)
    {Γ : Subgroup (WithConv (H →ₐ[ℚ] ℚ))}
    (hΓ : IsArithmetic Γ) [MulDistribMulAction g Γ]
    (hρ : ∀ (s : g) (γ : Γ), ((s • γ : Γ) : WithConv (H →ₐ[ℚ] ℚ)) =
      TauCeti.CommHopfAlgCat.pointsAction ρ ℚ s γ) :
    Finite (TauCeti.NonabelianH1 g Γ) := by
  sorry

end TauCeti.AdelicPoints
