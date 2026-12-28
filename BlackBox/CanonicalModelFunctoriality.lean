import BlackBox.Defs.AnalyticModel
import BlackBox.Defs.PinkNeat
import BlackBox.Defs.ComplexPoints

/-!
# Black box: functoriality of canonical models (Deligne 1971, Cor. 5.4)

* Status: theorem
* Source: P. Deligne, *Travaux de Shimura*, Sém. Bourbaki 389 (1971), LNM 244, Cor. 5.4,
  p. 155: a morphism `u : (G¹,h¹) → (G²,h²)` of data with (weakly) canonical models over
  `E ⊇ E(Gⁱ,hⁱ)` induces a morphism defined over `E`; the level form (`v(K¹) ⊂ K²` gives
  `_{K¹}M → _{K²}M` over `E`) is proved inside the proof, p. 156. Modern convention and
  uniqueness: J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector
  bundles* (1990), Ch. II, Prop. 5.2, p. 339; also Deligne, *Variétés de Shimura* (1979), 2.2.6,
  and Milne, *Introduction to Shimura varieties* (2017), Remark 13.8, p. 119. Checked
  2026-12-22 (numdam PDF of Deligne 1971; see `BLACKBOXES.md`, "## P4b"). Approved by Taylor
  2026-12-22 (P4b′).
* Divergence (approved by Taylor 2026-12-22):
  - (a) *Single level.* One compact open `K` with `α(K) ⊆ K` (the level form in the proof of
    5.4); a level-`K` canonical model is `M/K` by SVI Thm 13.7(a).
  - (b) *Model predicate as in B3′* (`BlackBox/CanonicalModelExists.lean`): `f` smooth and
    quasi-projective, `IsAnalyticModel` and `IsCanonicalModel`.
  - (c) *`K` Pink-neat*, as in B3′.
  - (d) *Endomorphisms only.* `α : D ⟶ D` instead of any `u : D → D′`; this avoids
    base-changing the target model (`E(D′) ⊆ E(D)` is not in the library). A weakening.
  - (e) *Conventions.* Milne's (62) through `IsCanonicalModel`; the modern-convention sources
    are Milne 1990 II.5.2 and SVI 13.8 (Deligne 1971's sign convention differs, but the argument
    only compares the reciprocity laws of the two data).
  - (f) *`∃!`.* Uniqueness as stated in Milne 1990 II.5.2.
  - The adelic map `a ↦ a ∘ α.comap` is written inline (Tau Ceti has no `Hom.finAdelicMap`).
* Searched, not found: Tau Ceti 59c6e45 (no morphism of Shimura varieties, no map on
  `FinAdelicPoints`), Mathlib 3b556f8, TauCetiRoadmap (§8.5 `datum_map_defined_over_compositum`
  is a target, not a proof); 2026-12-22.
* To fill: everything B3′ needs, plus Deligne 1971 §5 (uniqueness of canonical models: Key Lemma
  5.1 via Hilbert irreducibility, real approximation for Hecke-orbit density, Borel
  algebraicity). Roadmap §8.5, §§4.8–4.12. Tau Ceti request: `PureDatum.Hom.finAdelicMap` and
  `ShPoints.map`.
* Replacement: prove in place under these pins, or import an upstream proof and repoint the
  consumers of `existsUnique_endomorphism_canonicalModel`, then delete this file (keep
  `BlackBox/Defs`).
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry RealLocus.LevelN RealLocus.StatementOne

namespace TauCeti.Shimura.PureDatum

/-- **Deligne 1971, Cor. 5.4** (p. 155; level form in its proof, p. 156; Milne 1990, II Prop. 5.2,
p. 339; Deligne 1979, 2.2.6). For an endomorphism `α` of a pure Shimura datum, a compact open
Pink-neat `K` with `α(K) ⊆ K`, and a smooth quasi-projective canonical model `(X, φ)` over
`E(G,X)` with `IsAnalyticModel`, there is a unique `E(G,X)`-morphism `g : X → X` inducing
`[x, a]_K ↦ [α x, α(a)]_K` on complex points. -/
theorem existsUnique_endomorphism_canonicalModel
    (D : TauCeti.Shimura.PureDatum) (α : D ⟶ D)
    (K : Subgroup D.FinAdelicPoints) (hKo : IsOpen (K : Set D.FinAdelicPoints))
    (hKc : IsCompact (K : Set D.FinAdelicPoints)) (hK : IsPinkNeat K)
    (hαK : ∀ k ∈ K, WithConv.toConv ((WithConv.ofConv k).comp
      (α.comap.hom : D.G.obj.obj →ₐ[ℚ] D.G.obj.obj)) ∈ K)
    {X : Scheme.{0}} (f : X ⟶ Spec (.of D.reflexField))
    (φ : SchemePointTopology.Points (R := ℂ) f ≃ D.ShPoints K)
    (hf : Smooth f) (hX : IsQuasiProjectiveOver f)
    (han : TauCeti.Shimura.IsAnalyticModel D K f φ)
    (hcan : TauCeti.Shimura.IsCanonicalModel D K f φ) :
    ∃! g : X ⟶ X, ∃ hg : g ≫ f = f, ∀ (x : D.Point) (a : D.FinAdelicPoints),
      SchemePointTopology.map g hg (φ.symm (TauCeti.Shimura.PureDatum.ShPoints.mk D x a)) =
        φ.symm (TauCeti.Shimura.PureDatum.ShPoints.mk D (α.mapPoint x)
          (WithConv.toConv ((WithConv.ofConv a).comp
            (α.comap.hom : D.G.obj.obj →ₐ[ℚ] D.G.obj.obj)))) := by
  sorry

end TauCeti.Shimura.PureDatum
