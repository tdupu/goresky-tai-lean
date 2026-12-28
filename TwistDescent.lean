import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
import TauCeti.AlgebraicGeometry.Descent.Open
import Mathlib.CategoryTheory.Extensive

/-!
# The descent datum of a semilinear involution along a split double cover

Let `p : S' ⟶ S` be a morphism and `σ : S' ⟶ S'` an involution over `S` such that
`S' ×_S S'` is the disjoint union of the diagonal and the graph of `σ`: the map
`κ = (Δ, (σ, 𝟙)) : S' ⨿ S' ⟶ S' ×_S S'` is an isomorphism (for `S' = Spec F ⟶ Spec ℚ = S`, `F`
quadratic with Galois involution `σ`, this is `F ⊗_ℚ F ≅ F × F`). For an object `W` over `S'`,
`S' ×_S W` is then `W ⨿ W` (`TwistDescent.splitIso`): the point `(π w, w)` and the point
`(σ (π w), w)`. A `σ`-semilinear involution `g` of `W` (`g ≫ π = π ≫ σ`, `g ≫ g = 𝟙`) defines
the Tau Ceti descent datum `TwistDescent.ofInvolution` whose action is the identity on the first
summand and `g` on the second (Poonen, *Rational points on varieties*, §4.5, for Galois twists;
compare the AxiomStacks file `Descent/Scheme/InvolutionDatum.lean`, whose descent-datum API is
different: this file is a fresh construction in Tau Ceti's action form, sharing only the
splitting lemma `isColimitPullbackCoprod`, ported from there).

For schemes: an open `U` with `g U ⊆ U` is stable (`TwistDescent.isStable_ofInvolution`), and if
`W` is a Noetherian space in which each pair `{x, g x}` lies in an affine open, the datum is
effective (`TwistDescent.exists_baseChange_hom_isIso_ofInvolution`), by Tau Ceti's effective
descent for covers by stable quasi-affine opens.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-22 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human. `isColimitPullbackCoprod` is ported from AxiomStacks
(`StacksFrontier/AlgebraicGeometry/Descent/Scheme/InvolutionDatum.lean`, Tau Ceti contributors).
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace RealLocus.TwistDescent

universe v u

section General

variable {C : Type u} [Category.{v} C]

/-- A morphism `t : T ⟶ A ⨿ B` exhibits `T` as the disjoint union of the pullbacks of the two
summands (coproducts are van Kampen). Ported from AxiomStacks
(`AlgebraicGeometry.isColimitPullbackCoprod`), stated for any finitary extensive category. -/
def isColimitPullbackCoprod [FinitaryExtensive C] [HasPullbacks C] {T A B : C}
    (t : T ⟶ A ⨿ B) :
    IsColimit (BinaryCofan.mk (pullback.fst t (coprod.inl : A ⟶ A ⨿ B))
      (pullback.fst t (coprod.inr : B ⟶ A ⨿ B))) :=
  Classical.choice <| ((BinaryCofan.isVanKampen_iff _).mp
    (FinitaryExtensive.van_kampen' _ (coprodIsCoprod A B))
    (BinaryCofan.mk (pullback.fst t (coprod.inl : A ⟶ A ⨿ B))
      (pullback.fst t (coprod.inr : B ⟶ A ⨿ B)))
    (pullback.snd _ _) (pullback.snd _ _) t pullback.condition.symm
    pullback.condition.symm).mpr
    ⟨IsPullback.of_hasPullback _ _, IsPullback.of_hasPullback _ _⟩

variable [HasPullbacks C] [FinitaryExtensive C] {S S' : C} {p : S' ⟶ S} {σ : S' ⟶ S'}
  (hσp : σ ≫ p = p)

variable (p) in
/-- The map `κ = (Δ, (σ, 𝟙)) : S' ⨿ S' ⟶ S' ×_S S'`. -/
abbrev splitMap : S' ⨿ S' ⟶ pullback p p :=
  coprod.desc (pullback.lift (𝟙 S') (𝟙 S') rfl) (pullback.lift σ (𝟙 S') (by simp [hσp]))

/-- The map `W ⨿ W ⟶ S' ×_S W`, `w ↦ (π w, w)` on the first summand and `w ↦ (σ (π w), w)` on
the second. -/
abbrev splitW (W : Over S') : W.left ⨿ W.left ⟶ pullback p (W.hom ≫ p) :=
  coprod.desc (pullback.lift W.hom (𝟙 _) (by simp))
    (pullback.lift (W.hom ≫ σ) (𝟙 _) (by simp [hσp]))

variable {hσp}

/-- If `κ` is an isomorphism then so is `W ⨿ W ⟶ S' ×_S W`, for every `W` over `S'`: base change
of `κ` along `S' ×_S W ⟶ S' ×_S S'`, using that coproducts are universal. -/
theorem isIso_splitW (hκ : IsIso (splitMap p hσp)) (W : Over S') : IsIso (splitW hσp W) := by
  let G : pullback p (W.hom ≫ p) ⟶ pullback p p :=
    pullback.map p (W.hom ≫ p) p p (𝟙 S') W.hom (𝟙 S) (by simp) (by simp)
  let t : pullback p (W.hom ≫ p) ⟶ S' ⨿ S' := G ≫ inv (splitMap p hσp)
  have hc := isColimitPullbackCoprod t
  have h₁ : pullback.fst t coprod.inl ≫ G =
      pullback.snd t coprod.inl ≫ pullback.lift (𝟙 S') (𝟙 S') rfl := by
    have := pullback.condition (f := t) (g := coprod.inl) =≫ splitMap p hσp
    simpa [t] using this
  have h₂ : pullback.fst t coprod.inr ≫ G =
      pullback.snd t coprod.inr ≫ pullback.lift σ (𝟙 S') (by simp [hσp]) := by
    have := pullback.condition (f := t) (g := coprod.inr) =≫ splitMap p hσp
    simpa [t] using this
  have h₁f := h₁ =≫ pullback.fst _ _
  have h₁s := h₁ =≫ pullback.snd _ _
  have h₂f := h₂ =≫ pullback.fst _ _
  have h₂s := h₂ =≫ pullback.snd _ _
  simp only [Category.assoc, G, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
    pullback.map] at h₁f h₁s h₂f h₂s
  obtain ⟨l, hl₁, hl₂⟩ := BinaryCofan.IsColimit.desc' hc
    (pullback.fst t coprod.inl ≫ pullback.snd _ _ ≫ coprod.inl)
    (pullback.fst t coprod.inr ≫ pullback.snd _ _ ≫ coprod.inr)
  simp only [BinaryCofan.mk_inl, BinaryCofan.mk_inr] at hl₁ hl₂
  refine ⟨⟨l, ?_, ?_⟩⟩
  · ext
    · have hk : pullback.lift W.hom (𝟙 W.left) (by simp) =
          pullback.lift (f := t) (g := coprod.inl) (pullback.lift W.hom (𝟙 W.left) (by simp))
            W.hom (by
              simp only [t, ← Category.assoc]
              rw [IsIso.comp_inv_eq]
              ext <;> simp [G]) ≫ pullback.fst t coprod.inl := by simp
      simp only [splitW, coprod.inl_desc_assoc, Category.comp_id]
      rw [hk, Category.assoc, hl₁]
      simp
    · have hk : pullback.lift (W.hom ≫ σ) (𝟙 W.left) (by simp [hσp]) =
          pullback.lift (f := t) (g := coprod.inr)
            (pullback.lift (W.hom ≫ σ) (𝟙 W.left) (by simp [hσp]))
            W.hom (by
              simp only [t, ← Category.assoc]
              rw [IsIso.comp_inv_eq]
              ext <;> simp [G]) ≫ pullback.fst t coprod.inr := by simp
      simp only [splitW, coprod.inr_desc_assoc, Category.comp_id]
      rw [hk, Category.assoc, hl₂]
      simp
  · refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
    · simp only [BinaryCofan.mk_inl, reassoc_of% hl₁, coprod.inl_desc]
      ext <;> simp [h₁f, h₁s]
    · simp only [BinaryCofan.mk_inr, reassoc_of% hl₂, coprod.inr_desc]
      ext <;> simp [h₂f, reassoc_of% h₂s]

variable (hκ : IsIso (splitMap p hσp))

/-- `S' ×_S W ≅ W ⨿ W`. -/
def splitIso (W : Over S') : W.left ⨿ W.left ≅ pullback p (W.hom ≫ p) :=
  @asIso _ _ _ _ (splitW hσp W) (isIso_splitW hκ W)

@[reassoc (attr := simp)]
theorem inl_splitIso_hom (W : Over S') :
    coprod.inl ≫ (splitIso hκ W).hom = pullback.lift W.hom (𝟙 _) (by simp) :=
  coprod.inl_desc _ _

@[reassoc (attr := simp)]
theorem inr_splitIso_hom (W : Over S') :
    coprod.inr ≫ (splitIso hκ W).hom = pullback.lift (W.hom ≫ σ) (𝟙 _) (by simp [hσp]) :=
  coprod.inr_desc _ _

variable {W : Over S'} (g : W.left ⟶ W.left) (hg : g ≫ W.hom = W.hom ≫ σ)

/-- The action `S' ×_S W ⟶ W`: identity on the diagonal summand, `g` on the other. -/
def act : pullback p (W.hom ≫ p) ⟶ W.left :=
  (splitIso hκ W).inv ≫ coprod.desc (𝟙 _) g

/-- On points `(π w, w)` the action is trivial. -/
theorem comp_act_of_eq {T : C} (m : T ⟶ pullback p (W.hom ≫ p))
    (h : m ≫ pullback.fst _ _ = m ≫ pullback.snd _ _ ≫ W.hom) :
    m ≫ act hκ g = m ≫ pullback.snd _ _ := by
  have : m = (m ≫ pullback.snd _ _) ≫ coprod.inl ≫ (splitIso hκ W).hom := by
    apply pullback.hom_ext <;> simp [h]
  nth_rewrite 1 [this]
  simp only [act, Category.assoc, Iso.hom_inv_id_assoc, coprod.inl_desc, Category.comp_id]

/-- On points `(σ (π w), w)` the action is `g`. -/
theorem comp_act_of_eq_σ {T : C} (m : T ⟶ pullback p (W.hom ≫ p))
    (h : m ≫ pullback.fst _ _ = m ≫ pullback.snd _ _ ≫ W.hom ≫ σ) :
    m ≫ act hκ g = m ≫ pullback.snd _ _ ≫ g := by
  have : m = (m ≫ pullback.snd _ _) ≫ coprod.inr ≫ (splitIso hκ W).hom := by
    apply pullback.hom_ext <;> simp [h]
  nth_rewrite 1 [this]
  simp only [act, Category.assoc, Iso.hom_inv_id_assoc, coprod.inr_desc]

@[reassoc (attr := simp)]
theorem lift_act : pullback.lift W.hom (𝟙 _) (by simp) ≫ act hκ g = 𝟙 _ := by
  rw [comp_act_of_eq] <;> simp

@[reassoc (attr := simp)]
theorem lift_σ_act :
    pullback.lift (W.hom ≫ σ) (𝟙 _) (by simp [hσp]) ≫ act hκ g = g := by
  rw [comp_act_of_eq_σ] <;> simp

include hg in
theorem act_hom : act hκ g ≫ W.hom = pullback.fst p (W.hom ≫ p) := by
  rw [← cancel_epi (splitIso hκ W).hom]
  ext <;> simp [act, hg]

variable (hgg : g ≫ g = 𝟙 _) (hσσ : σ ≫ σ = 𝟙 _)

/-- **The descent datum of a semilinear involution.** -/
def ofInvolution : TauCeti.DescentDatum p W where
  act := act hκ g
  act_hom := act_hom hκ g hg
  lift_act := lift_act hκ g
  act_assoc := by
    let W₂ : Over S' := Over.mk (pullback.fst p (W.hom ≫ p))
    have hW₂ : W₂.hom = pullback.fst p (W.hom ≫ p) := rfl
    refine (cancel_epi (splitIso hκ W₂).hom).1 ?_
    refine coprod.hom_ext ?_ ?_ <;>
      refine (cancel_epi (splitIso hκ W).hom).1 ?_ <;>
      refine coprod.hom_ext ?_ ?_ <;>
      simp only [inl_splitIso_hom_assoc, inr_splitIso_hom_assoc] <;>
      simp only [← Category.assoc]
    · exact (comp_act_of_eq hκ g _ (by simp [W₂])).trans
        (Eq.trans (by simp [W₂]) (comp_act_of_eq hκ g _ (by simp [W₂])).symm)
    · exact (comp_act_of_eq hκ g _ (by simp [W₂, hg])).trans
        (Eq.trans (by simp [W₂]) (comp_act_of_eq_σ hκ g _ (by simp [W₂])).symm)
    · exact (comp_act_of_eq_σ hκ g _ (by simp [W₂])).trans
        (Eq.trans (by simp [W₂]) (comp_act_of_eq_σ hκ g _ (by simp [W₂])).symm)
    · exact (comp_act_of_eq_σ hκ g _ (by simp [W₂, reassoc_of% hg, hσσ])).trans
        (Eq.trans (by simp [W₂, hgg]) (comp_act_of_eq hκ g _ (by simp [W₂, hσσ])).symm)

@[simp]
theorem ofInvolution_act : (ofInvolution hκ g hg hgg hσσ).act = act hκ g := rfl

/-! ### Morphisms of descent data -/

variable (hσp) in
/-- The action of a descent datum on the second summand `(σ (π w), w)`: for `ofInvolution g` this
is `g` (`twistMap_ofInvolution`). -/
def twistMap {W : Over S'} (D : TauCeti.DescentDatum p W) : W.left ⟶ W.left :=
  pullback.lift (W.hom ≫ σ) (𝟙 _) (by simp [hσp]) ≫ D.act

theorem twistMap_ofInvolution :
    twistMap hσp (ofInvolution hκ g hg hgg hσσ) = g :=
  lift_σ_act hκ g

omit [FinitaryExtensive C] in
/-- A morphism of descent data intertwines the twist maps. -/
theorem Hom.twistMap_comm {W₁ W₂ : Over S'} {D₁ : TauCeti.DescentDatum p W₁}
    {D₂ : TauCeti.DescentDatum p W₂} (f : TauCeti.DescentDatum.Hom D₁ D₂) :
    twistMap hσp D₁ ≫ f.hom.left = f.hom.left ≫ twistMap hσp D₂ := by
  rw [twistMap, Category.assoc, ← f.map_act, twistMap, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- A morphism over `S'` intertwining two semilinear involutions is a morphism of their descent
data. -/
def homOfComm {W₁ W₂ : Over S'} {g₁ : W₁.left ⟶ W₁.left} {g₂ : W₂.left ⟶ W₂.left}
    (hg₁ : g₁ ≫ W₁.hom = W₁.hom ≫ σ) (hg₂ : g₂ ≫ W₂.hom = W₂.hom ≫ σ)
    (hgg₁ : g₁ ≫ g₁ = 𝟙 _) (hgg₂ : g₂ ≫ g₂ = 𝟙 _) (φ : W₁ ⟶ W₂)
    (hφ : g₁ ≫ φ.left = φ.left ≫ g₂) :
    TauCeti.DescentDatum.Hom (ofInvolution hκ g₁ hg₁ hgg₁ hσσ)
      (ofInvolution hκ g₂ hg₂ hgg₂ hσσ) where
  hom := φ
  map_act := by
    simp only [ofInvolution_act]
    refine (cancel_epi (splitIso hκ W₁).hom).1 ?_
    refine coprod.hom_ext ?_ ?_ <;>
      simp only [inl_splitIso_hom_assoc, inr_splitIso_hom_assoc, lift_act_assoc,
        lift_σ_act_assoc] <;>
      simp only [← Category.assoc]
    · rw [comp_act_of_eq hκ g₂ _ (by simp)]
      simp
    · rw [comp_act_of_eq_σ hκ g₂ _ (by simp), hφ]
      simp

end General

section Scheme

open AlgebraicGeometry

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {σ : S' ⟶ S'} {hσp : σ ≫ p = p}
  (hκ : IsIso (splitMap p hσp)) {W : Over S'} (g : W.left ⟶ W.left)
  (hg : g ≫ W.hom = W.hom ≫ σ) (hgg : g ≫ g = 𝟙 _) (hσσ : σ ≫ σ = 𝟙 _)

/-- An open `U` with `g U ⊆ U` is stable under the descent datum of `g`. -/
theorem isStable_ofInvolution {U : W.left.Opens} (hU : ∀ x ∈ U, g x ∈ U) :
    (ofInvolution hκ g hg hgg hσσ).IsStable U := by
  refine TauCeti.DescentDatum.isStable_of_forall_mem fun z hz => ?_
  obtain ⟨w, rfl⟩ : ∃ w, (splitIso hκ W).hom w = z :=
    ⟨(splitIso hκ W).inv z, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; simp⟩
  have hw : w ∈ Set.range (coprod.inl : W.left ⟶ W.left ⨿ W.left) ∪
      Set.range (coprod.inr : W.left ⟶ W.left ⨿ W.left) := by
    rw [(isCompl_range_inl_inr W.left W.left).sup_eq_top]
    trivial
  rcases hw with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · have h₁ : (ofInvolution hκ g hg hgg hσσ).act ((splitIso hκ W).hom
        ((coprod.inl : W.left ⟶ W.left ⨿ W.left) y)) = y := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      simp
    have h₂ : pullback.snd p (W.hom ≫ p) ((splitIso hκ W).hom
        ((coprod.inl : W.left ⟶ W.left ⨿ W.left) y)) = y := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      simp
    rw [h₂] at hz
    rwa [h₁]
  · have h₁ : (ofInvolution hκ g hg hgg hσσ).act ((splitIso hκ W).hom
        ((coprod.inr : W.left ⟶ W.left ⨿ W.left) y)) = g y := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      simp
    have h₂ : pullback.snd p (W.hom ≫ p) ((splitIso hκ W).hom
        ((coprod.inr : W.left ⟶ W.left ⨿ W.left) y)) = y := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      simp
    rw [h₂] at hz
    rw [h₁]
    exact hU y hz

/-- **Effectivity.** If `p` is a flat surjection of affine schemes, `W` is a Noetherian space and
every pair `{x, g x}` lies in an affine open, the descent datum of `g` is effective: the opens
`V ∩ g⁻¹ V` are stable and quasi-affine and cover `W`. -/
theorem exists_baseChange_hom_isIso_ofInvolution [IsAffine S] [IsAffine S'] [Flat p]
    [Surjective p] [TopologicalSpace.NoetherianSpace W.left]
    (hV : ∀ x : W.left, ∃ V : W.left.Opens, IsAffineOpen V ∧ x ∈ V ∧ g x ∈ V) :
    ∃ (Y : Over S) (f : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange p Y)
      (ofInvolution hκ g hg hgg hσσ)), IsIso f.hom := by
  choose V hVa hxV hgxV using hV
  let U : W.left → W.left.Opens := fun x => V x ⊓ g ⁻¹ᵁ V x
  have hgg' : ∀ y, g (g y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, hgg]; simp
  have hU : ⨆ x, U x = ⊤ :=
    top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x, hgxV x⟩
  have hs : ∀ x, (ofInvolution hκ g hg hgg hσσ).IsStable (U x) := fun x =>
    isStable_ofInvolution hκ g hg hgg hσσ fun y hy =>
      ⟨hy.2, show g (g y) ∈ V x from (hgg' y).symm ▸ hy.1⟩
  have : ∀ x, (U x).toScheme.IsQuasiAffine := fun x => by
    have : IsAffine (V x) := hVa x
    have : CompactSpace (U x).toScheme :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
    exact Scheme.IsQuasiAffine.of_isImmersion (W.left.homOfLE (inf_le_left : U x ≤ V x))
  exact TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine _ U hU hs

end Scheme

end RealLocus.TwistDescent
