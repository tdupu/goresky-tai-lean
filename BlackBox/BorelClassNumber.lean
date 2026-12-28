import Mathlib.GroupTheory.DoubleCoset
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel

/-!
# Black box: finiteness of the class number (Borel 1963, Theorem 5.1)

* Status: theorem
* Source: A. Borel, *Some finiteness properties of adele groups over number fields*,
  Publ. Math. IHÉS 16 (1963), Theorem 5.1, p. 22: the number `c(G)` of double cosets
  `G_k · x · G_{A,∞}` in `G_A` is finite, for a linear algebraic group `G` over a number field
  `k` with a matrix realisation and `G_{A,∞} = G_∞ × ∏_v G_{o_v}`. Same statement:
  V. Platonov, A. Rapinchuk, *Algebraic groups and number theory* (1994), §5.1, Theorem 5.1,
  p. 251: "cl(G) is always finite", where `cl(G)` is the number of double cosets of `G_A`
  modulo the integral adeles `G_A(∞) = G_∞ × ∏_{v ∈ V_f} G_{O_v}` and the principal adeles
  `G_K` (definitions pp. 249–251). Checked 2026-12-21 (PR wording re-read from the djvu text
  of pp. 249–251; Borel pinpoint as verified in `BLACKBOXES.md`, 2026-12-21).
* Divergence (form only, approved by Taylor 2026-12-21):
  - The source counts double cosets in the full adele group `G_A` modulo `G_∞ × ∏_v G_{o_v}`;
    the box counts double cosets in the finite adelic points `G(𝔸_{K,f})` modulo
    `∏_v G(𝒪_v)`. These counts agree since `G_A = G_∞ × G_{A_f}` and `G_∞` lies in the
    right-hand group (Tau Ceti `AdelicPoints.prodContinuousMulEquiv`).
  - The source takes `G_{o_v} = G ∩ GL_n(o_v)` for a matrix realisation `G ⊆ GL_n`; the box takes
    the integral points `𝓗(𝒪_v)` of an integral model `𝓗` of `G` over `𝒪_K` (Tau Ceti
    `IntegralModel.SIntegerModel` with `S = ∅`). The box quantifies over *every* such model, so
    the reduction to the source runs as follows: fix a matrix realisation `G ⊆ GL_n`; then
    `U_r = ∏_v G ∩ GL_n(o_v)` and `U_𝓗 = ∏_v 𝓗(𝒪_v)` are both compact open subgroups of
    `G(𝔸_{K,f})` (for `U_𝓗`: `mem_localPoints_iff`, `ClassNumber.lean`), hence commensurable,
    and finiteness of `G(K) \ G(𝔸_{K,f}) / U` passes between commensurable compact open `U` by
    the finite-index argument of `ClassNumber.lean`. Argued, not formalized.
  - A finite type commutative Hopf algebra over a field of characteristic zero is reduced
    (Cartier), so `Spec H` is a linear algebraic group in the sense of the source.
  - The version for an arbitrary open subgroup is NOT in the box; it is proved in
    `ClassNumber.lean` (`finite_doubleCoset_range_finiteDiagonal_of_isOpen`).
* Searched, not found: Tau Ceti upstream 59c6e45 (`AdelicPoints/*`, `GroupTheory/DoubleCoset/*`:
  only the abstract finite-index `finite_doubleCosetQuotient`), Mathlib 3b556f8, TauCetiRoadmap
  `IntegralLattices` (future work), AxiomMath Stacks `Adeles/GeneralLinear` (function fields
  only); 2026-12-21.
* To fill: reduction theory for adele groups (Borel 1963 §§4–5; PR §§5.2–5.3): Siegel sets for
  `GL_n` over `ℚ`, restriction of scalars, reduction to connected reductive groups over `ℚ`
  (PR Props. 5.4–5.5), then the Borel–Harish-Chandra finiteness of `G_A / G_K G_A(∞)`.
  Tau Ceti roadmap item: class-number finiteness of adelic points.
* Replacement: prove in place under these pins, or import an upstream proof and repoint
  `ClassNumber.lean`, then delete this file.
-/

open NumberField IsDedekindDomain

namespace TauCeti.IntegralModel.SIntegerModel

open TauCeti.AdelicPoints

universe u

/-- **Finiteness of the class number** (Borel 1963, Thm. 5.1, p. 22; Platonov–Rapinchuk,
Thm. 5.1, p. 251). Let `G = Spec H` be an affine group over a number field `K` with an integral
model `𝓗` over `𝒪_K`. Then `G(K) \ G(𝔸_{K,f}) / ∏_v 𝓗(𝒪_v)` is finite. -/
theorem finite_doubleCoset_range_finiteDiagonal {K : Type u} [Field K] [NumberField K]
    {H : Type u} [CommRing H] [HopfAlgebra K H] (M : SIntegerModel (𝓞 K) K H ∅) :
    Finite (DoubleCoset.Quotient ((finiteDiagonal (𝓞 K) K H).range : Set _)
      (((⨅ v, (M.localPoints v (Set.notMem_empty v)).comap (finiteLocalProjection (𝓞 K) K H v)) :
        Subgroup (FiniteAdelicPoints (𝓞 K) K H)) : Set (FiniteAdelicPoints (𝓞 K) K H))) := by
  sorry

end TauCeti.IntegralModel.SIntegerModel
