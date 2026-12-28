import BlackBox.Defs.HolomorphicDatum

/-!
# Frames and Hodge filtrations transported by points (gap (H), generic layer)

Generic comodule lemmas for `ChartHolomorphic.lean`. Let `H` be a real Hopf algebra and `V` a
comodule over `H`.

* `exists_frame_of_map`: if `F z = F₀.map ρ(c z)` near `w` for a family `c` of complex points of
  `H` whose values `z ↦ c z f` lie in a subalgebra `S` of `P → ℂ` (analytic, resp. continuous at
  `w`), then `F` has a frame with coordinates in `S`. Specialisations
  `hasAnalyticFrameAt_of_map`, `hasContinuousFrameAt_of_map`.

For a pure Shimura datum `D`, a real representation `V` of `G_ℝ` and points `x, y ∈ X`, write
`h_x : H → ℂ[ℤ²]` for the universal point `h_x ∘ (z₁, z₂)` (`univPt`).

* `hodgeComponentAt_eq_map`: if `h_y g = g h_x` in `G(ℂ[ℤ²])` for `g ∈ G(ℂ)`, then
  `V^{p,q}_y = ρ(g) V^{p,q}_x`.
* `hodgeFiltration_eq_map`: if `h_y g = g A h_x` with `A` a point with values in the subalgebra
  `negSubalg` of `ℂ[ℤ²]` spanned by the monomials `X^m` with `m.1 ≤ 0`, then `F^p_y = ρ(g) F^p_x`.
  This is the "unipotent part preserves the filtration" step, proved by comparing coefficients
  in `ℂ[ℤ²] ⊗ V` (`mem_hodgeFiltration_of_good`).

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. The Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open CategoryTheory TensorProduct Filter Topology TauCeti TauCeti.Shimura WithConv

noncomputable section

namespace RealLocus.ChartHol

/-! ### Subalgebras of germs -/

section Germs

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- Functions analytic at `w`. -/
def analyticSubalg (w : P) : Subalgebra ℂ (P → ℂ) where
  carrier := {f | AnalyticAt ℂ f w}
  mul_mem' ha hb := ha.mul hb
  add_mem' ha hb := ha.add hb
  algebraMap_mem' c := analyticAt_const

/-- Functions continuous at `w`. -/
def continuousSubalg (w : P) : Subalgebra ℂ (P → ℂ) where
  carrier := {f | ContinuousAt f w}
  mul_mem' ha hb := ha.mul hb
  add_mem' ha hb := ha.add hb
  algebraMap_mem' c := continuousAt_const

end Germs

/-! ### Frames -/

section Frames

variable {H : Type*} [CommRing H] [HopfAlgebra ℝ H]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [Comodule ℝ H V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

theorem endOfPoint_mem_subalgebra (S : Subalgebra ℂ (P → ℂ)) (c : P → WithConv (H →ₐ[ℝ] ℂ))
    (hc : ∀ f : H, (fun z => (c z).ofConv f) ∈ S) (ℓ : Module.Dual ℂ (ℂ ⊗[ℝ] V))
    (x : ℂ ⊗[ℝ] V) :
    (fun z => ℓ (Comodule.endOfPoint V (c z).ofConv x)) ∈ S := by
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact S.zero_mem
  | add x y hx hy =>
    simp only [map_add]
    exact S.add_mem hx hy
  | tmul α v =>
    simp only [Comodule.endOfPoint_tmul]
    suffices h : ∀ y : V ⊗[ℝ] H, (fun z => ℓ (α • TensorProduct.comm ℝ V ℂ
        (LinearMap.lTensor V (c z).ofConv.toLinearMap y))) ∈ S from h _
    intro y
    induction y using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero, smul_zero]
      exact S.zero_mem
    | add y₁ y₂ h₁ h₂ =>
      simp only [map_add, smul_add]
      exact S.add_mem h₁ h₂
    | tmul v' f =>
      have e : (fun z => ℓ (α • TensorProduct.comm ℝ V ℂ
          (LinearMap.lTensor V (c z).ofConv.toLinearMap (v' ⊗ₜ f)))) =
          algebraMap ℂ (P → ℂ) α * (fun z => (c z).ofConv f) *
            algebraMap ℂ (P → ℂ) (ℓ (1 ⊗ₜ v')) := by
        funext z
        simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.comm_tmul,
          Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        rw [TensorProduct.smul_tmul', show α • (c z).ofConv f = (α * (c z).ofConv f) • (1 : ℂ) by
          simp, ← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
      rw [e]
      exact S.mul_mem (S.mul_mem (S.algebraMap_mem α) (hc f)) (S.algebraMap_mem _)

theorem endOfPoint_injective (g : WithConv (H →ₐ[ℝ] ℂ)) :
    Function.Injective (Comodule.endOfPoint V g.ofConv) := by
  intro x y hxy
  have h := congrArg (Comodule.endOfPoint V (g⁻¹).ofConv) hxy
  have hinv := LinearMap.congr_fun (Comodule.endOfPoint_inv_comp V g)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hinv
  rwa [hinv, hinv] at h

theorem span_finBasis (F : Submodule ℂ (ℂ ⊗[ℝ] V)) [Module.Finite ℂ F] :
    Submodule.span ℂ (Set.range fun i ↦ (Module.finBasis ℂ F i : ℂ ⊗[ℝ] V)) = F := by
  have h := congrArg (Submodule.map F.subtype) (Module.finBasis ℂ F).span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  exact h

theorem exists_frame_of_map (S : Subalgebra ℂ (P → ℂ)) (c : P → WithConv (H →ₐ[ℝ] ℂ))
    (hc : ∀ f : H, (fun z => (c z).ofConv f) ∈ S) (F₀ : Submodule ℂ (ℂ ⊗[ℝ] V))
    [Module.Finite ℂ F₀] {F : P → Submodule ℂ (ℂ ⊗[ℝ] V)} {w : P}
    (hF : ∀ᶠ z in 𝓝 w, F z = F₀.map (Comodule.endOfPoint V (c z).ofConv)) :
    ∃ (n : ℕ) (s : Fin n → P → ℂ ⊗[ℝ] V),
      (∀ i (ℓ : Module.Dual ℂ (ℂ ⊗[ℝ] V)), (fun z ↦ ℓ (s i z)) ∈ S) ∧
      ∀ᶠ z in 𝓝 w, LinearIndependent ℂ (fun i ↦ s i z) ∧
        Submodule.span ℂ (Set.range fun i ↦ s i z) = F z := by
  refine ⟨_, fun i z => Comodule.endOfPoint V (c z).ofConv (Module.finBasis ℂ F₀ i : _),
    fun i ℓ => endOfPoint_mem_subalgebra S c hc ℓ _, ?_⟩
  filter_upwards [hF] with z hz
  have hli : LinearIndependent ℂ (fun i => (Module.finBasis ℂ F₀ i : ℂ ⊗[ℝ] V)) :=
    (Module.finBasis ℂ F₀).linearIndependent.map' F₀.subtype (by simp)
  refine ⟨hli.map' _ (LinearMap.ker_eq_bot.mpr (endOfPoint_injective (V := V) (c z))), ?_⟩
  rw [hz, Set.range_comp', Submodule.span_image, span_finBasis]

theorem hasAnalyticFrameAt_of_map (c : P → WithConv (H →ₐ[ℝ] ℂ)) {w : P}
    (hc : ∀ f : H, AnalyticAt ℂ (fun z => (c z).ofConv f) w) (F₀ : Submodule ℂ (ℂ ⊗[ℝ] V))
    [Module.Finite ℂ F₀] {F : P → Submodule ℂ (ℂ ⊗[ℝ] V)}
    (hF : ∀ᶠ z in 𝓝 w, F z = F₀.map (Comodule.endOfPoint V (c z).ofConv)) :
    HasAnalyticFrameAt F w :=
  exists_frame_of_map (analyticSubalg w) c hc F₀ hF

theorem hasContinuousFrameAt_of_map (c : P → WithConv (H →ₐ[ℝ] ℂ)) {w : P}
    (hc : ∀ f : H, ContinuousAt (fun z => (c z).ofConv f) w) (F₀ : Submodule ℂ (ℂ ⊗[ℝ] V))
    [Module.Finite ℂ F₀] {F : P → Submodule ℂ (ℂ ⊗[ℝ] V)}
    (hF : ∀ᶠ z in 𝓝 w, F z = F₀.map (Comodule.endOfPoint V (c z).ofConv)) :
    HasContinuousFrameAt F w :=
  exists_frame_of_map (continuousSubalg w) c hc F₀ hF

end Frames

/-! ### Coefficients in `ℂ[ℤ²] ⊗ V` -/

/-- `ℂ[ℤ²]`, the coordinate ring of `𝔾ₘ²`. -/
abbrev E2 : Type := MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ))

/-- The monomial `X^m`. -/
abbrev X2 (m : ℤ × ℤ) : E2 := MonoidAlgebra.single (Multiplicative.ofAdd m) 1

/-- The `m`-th coefficient. -/
def coeffMap (m : ℤ × ℤ) : E2 →ₗ[ℝ] ℂ :=
  ((Finsupp.lapply (Multiplicative.ofAdd m)).comp
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap).restrictScalars ℝ

theorem coeffMap_apply (m : ℤ × ℤ) (e : E2) : coeffMap m e = e.coeff (Multiplicative.ofAdd m) :=
  rfl

theorem single_one_mem_aux (c : ℂ) (m : ℤ × ℤ) (hm : 0 < m.1) :
    (algebraMap ℂ E2 c).coeff (Multiplicative.ofAdd m) = 0 := by
  classical
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, if_neg]
  intro h
  have : (0 : ℤ × ℤ) = m := by simpa using congrArg Multiplicative.toAdd h.symm
  simp [← this] at hm

/-- The subalgebra of `ℂ[ℤ²]` spanned by the monomials `X^m` with `m.1 ≤ 0`. -/
def negSubalg : Subalgebra ℝ E2 where
  carrier := {e | ∀ m : ℤ × ℤ, 0 < m.1 → e.coeff (Multiplicative.ofAdd m) = 0}
  mul_mem' {x y} hx hy m hm := by
    classical
    rw [MonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun m₂ _ => ?_
    dsimp only
    split_ifs with h
    · have h' : (Multiplicative.toAdd m₁).1 + (Multiplicative.toAdd m₂).1 = m.1 := by
        rw [← Prod.fst_add, ← toAdd_mul, h, toAdd_ofAdd]
      rcases lt_or_ge 0 (Multiplicative.toAdd m₁).1 with h₁ | h₁
      · rw [show m₁ = Multiplicative.ofAdd (Multiplicative.toAdd m₁) from rfl, hx _ h₁, zero_mul]
      · have h₂ : 0 < (Multiplicative.toAdd m₂).1 := by omega
        rw [show m₂ = Multiplicative.ofAdd (Multiplicative.toAdd m₂) from rfl, hy _ h₂, mul_zero]
    · rfl
  add_mem' {x y} hx hy m hm := by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hx m hm, hy m hm, add_zero]
  algebraMap_mem' r m hm := single_one_mem_aux (r : ℂ) m hm

section Coeff

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `ℂ ⊗ V → ℂ[ℤ²] ⊗ V`. -/
abbrev rT : ℂ ⊗[ℝ] V →ₗ[ℝ] E2 ⊗[ℝ] V :=
  LinearMap.rTensor V (IsScalarTower.toAlgHom ℝ ℂ E2).toLinearMap

/-- The `m`-th coefficient `ℂ[ℤ²] ⊗ V → ℂ ⊗ V`. -/
abbrev kappa (m : ℤ × ℤ) : E2 ⊗[ℝ] V →ₗ[ℝ] ℂ ⊗[ℝ] V := (coeffMap m).rTensor V

theorem coeff_X2_mul (m m' : ℤ × ℤ) (e : E2) :
    (X2 m' * e).coeff (Multiplicative.ofAdd m) = e.coeff (Multiplicative.ofAdd (m - m')) := by
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]

theorem kappa_X2_smul (m m' : ℤ × ℤ) (y : E2 ⊗[ℝ] V) :
    kappa m (X2 m' • y) = kappa (m - m') y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => rw [smul_add, map_add, map_add, h₁, h₂]
  | tmul e v =>
    rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_eq_mul,
      coeffMap_apply, coeffMap_apply, coeff_X2_mul]

theorem kappa_X2_smul_rT (m m' : ℤ × ℤ) (u : ℂ ⊗[ℝ] V) :
    kappa m (X2 m' • rT u) = if m' = m then u else 0 := by
  rw [kappa_X2_smul]
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]; split_ifs <;> simp
  | tmul α v =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, coeffMap_apply]
    simp only [AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom']
    rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.coeff_single]
    classical
    rw [Finsupp.single_apply]
    by_cases h : m' = m
    · subst h; simp
    · rw [if_neg, if_neg h, TensorProduct.zero_tmul]
      intro h'
      apply h
      have := congrArg Multiplicative.toAdd h'
      simp only [toAdd_one, toAdd_ofAdd] at this
      exact (sub_eq_zero.mp this.symm.symm).symm

/-- `y ∈ ℂ[ℤ²] ⊗ V` has no monomials `X^m` with `k < m.1`. -/
def Good (k : ℤ) (y : E2 ⊗[ℝ] V) : Prop := ∀ m : ℤ × ℤ, k < m.1 → kappa m y = 0

theorem Good.smul_X2 {k : ℤ} {y : E2 ⊗[ℝ] V} (hy : Good k y) (m' : ℤ × ℤ) :
    Good (k + m'.1) (X2 m' • y) := by
  intro m hm
  rw [kappa_X2_smul]
  exact hy _ (by simp only [Prod.fst_sub]; omega)

end Coeff

section Points

variable {H : Type*} [CommRing H] [HopfAlgebra ℝ H]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [Comodule ℝ H V]

theorem mapValue_inv {B : Type*} [CommRing B] [Algebra ℝ B] {C : Type*} [CommRing C]
    [Algebra ℝ C] (φ : B →ₐ[ℝ] C) (g : WithConv (H →ₐ[ℝ] B)) :
    AlgHom.mapValue φ g⁻¹ = (AlgHom.mapValue φ g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])

/-- The inclusion `ℂ → ℂ[ℤ²]`. -/
abbrev iota : ℂ →ₐ[ℝ] E2 := IsScalarTower.toAlgHom ℝ ℂ E2

theorem good_endOfPoint_negSubalg (A : WithConv (H →ₐ[ℝ] negSubalg)) (u : ℂ ⊗[ℝ] V) :
    Good 0 (Comodule.endOfPoint V (negSubalg.val.comp A.ofConv) (rT u)) := by
  intro m hm
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_zero]
  | tmul α v =>
    rw [LinearMap.rTensor_tmul, Comodule.endOfPoint_tmul]
    generalize Comodule.coact (R := ℝ) (C := H) v = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, smul_add, map_add, h₁, h₂, add_zero]
    | tmul v' f =>
      rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.smul_tmul',
        LinearMap.rTensor_tmul, coeffMap_apply, smul_eq_mul]
      simp only [AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', AlgHom.coe_comp,
        Function.comp_apply, Subalgebra.coe_val]
      rw [← Algebra.smul_def, MonoidAlgebra.coeff_smul_apply, (A.ofConv f).2 m hm, smul_zero,
        TensorProduct.zero_tmul]

theorem kappa_endOfPoint_const (g : H →ₐ[ℝ] ℂ) (m : ℤ × ℤ) (y : E2 ⊗[ℝ] V) :
    kappa m (Comodule.endOfPoint V (iota.comp g) y) = Comodule.endOfPoint V g (kappa m y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul e v =>
    rw [Comodule.endOfPoint_tmul, LinearMap.rTensor_tmul, Comodule.endOfPoint_tmul]
    generalize Comodule.coact (R := ℝ) (C := H) v = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
    | tmul v' f =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.smul_tmul',
        LinearMap.rTensor_tmul, coeffMap_apply, smul_eq_mul, AlgHom.toLinearMap_apply,
        AlgHom.coe_comp, Function.comp_apply, IsScalarTower.coe_toAlgHom']
      rw [mul_comm e, ← Algebra.smul_def, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_comm]

theorem Good.endOfPoint_const {k : ℤ} {y : E2 ⊗[ℝ] V} (hy : Good k y) (g : H →ₐ[ℝ] ℂ) :
    Good k (Comodule.endOfPoint V (iota.comp g) y) := by
  intro m hm
  rw [kappa_endOfPoint_const, hy m hm, map_zero]

theorem rT_endOfPoint (g : H →ₐ[ℝ] ℂ) (u : ℂ ⊗[ℝ] V) :
    rT (Comodule.endOfPoint V g u) = Comodule.endOfPoint V (iota.comp g) (rT u) :=
  LinearMap.congr_fun (Comodule.rTensor_comp_endOfPoint V iota g) u

end Points

theorem grp1 {G : Type*} [Group G] {y g x : G} (h : y * g = g * x) : x * g⁻¹ = g⁻¹ * y := by
  have : x = g⁻¹ * (y * g) := by rw [h]; group
  rw [this]; group

theorem grp2 {G : Type*} [Group G] {y g a x : G} (h : y * g = g * a * x) :
    x * g⁻¹ = g⁻¹ * (g * a⁻¹ * g⁻¹) * y := by
  have : x = a⁻¹ * g⁻¹ * (y * g) := by rw [h]; group
  rw [this]; group

/-! ### Hodge components of a pure Shimura datum -/

section Hodge

variable (D : PureDatum) (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
  [Comodule ℝ (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj) V]

local notation "HD" => CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj

/-- The universal point `h_x(z₁, z₂)` of `G` with values in `ℂ[ℤ²]`. -/
abbrev univPt (x : D.Point) : HD →ₐ[ℝ] E2 :=
  DeligneTorus.splittingPoint.ofConv.comp (x.val.hom : HD →ₐ[ℝ] DeligneTorus.S)

variable {D V}

theorem mem_hodgeComponentAt_iff {x : D.Point} {p q : ℤ} {v : ℂ ⊗[ℝ] V} :
    v ∈ D.hodgeComponentAt V x p q ↔
      Comodule.endOfPoint V (univPt D x) (rT v) = X2 (-p, -q) • rT v := by
  unfold PureDatum.hodgeComponentAt
  letI := D.hodgeComodule V x
  rw [DeligneTorus.mem_hodgeComponent_iff]
  rw [show (letI : Comodule ℝ DeligneTorus.S V := D.hodgeComodule V x
      Comodule.endOfPoint V DeligneTorus.splittingPoint.ofConv) =
      Comodule.endOfPoint V (univPt D x) from Comodule.endOfPoint_corestrict _ _]

theorem hodgeComponentAt_le_hodgeFiltration (x : D.Point) {p r : ℤ} (h : p ≤ r) (q : ℤ) :
    D.hodgeComponentAt V x r q ≤ D.hodgeFiltration V x p :=
  le_trans (le_iSup (fun q => D.hodgeComponentAt V x r q) q)
    (le_trans (le_iSup (fun _ : p ≤ r => ⨆ q, D.hodgeComponentAt V x r q) h)
      (le_iSup (fun r => ⨆ (_ : p ≤ r) (q : ℤ), D.hodgeComponentAt V x r q) r))

theorem hodgeFiltration_mono (x : D.Point) {p p' : ℤ} (h : p ≤ p') :
    D.hodgeFiltration V x p' ≤ D.hodgeFiltration V x p :=
  iSup_le fun r => iSup_le fun hr => iSup_le fun q =>
    hodgeComponentAt_le_hodgeFiltration x (h.trans hr) q

/-- **Coefficient criterion for `F^p`.** If `h_y(z) w` has no monomials `X^m` with `-p < m.1`,
then `w ∈ F^p_y`. -/
theorem mem_hodgeFiltration_of_good (y : D.Point) (p : ℤ) (w : ℂ ⊗[ℝ] V)
    (hw : Good (-p) (Comodule.endOfPoint V (univPt D y) (rT w))) :
    w ∈ D.hodgeFiltration V y p := by
  classical
  have htop : w ∈ ⨆ i : ℤ × ℤ, D.hodgeComponentAt V y i.1 i.2 := by
    letI := D.hodgeComodule V y
    have h := (DeligneTorus.isInternal_hodgeComponent V).submodule_iSup_eq_top
    change w ∈ ⨆ i : ℤ × ℤ, DeligneTorus.hodgeComponent V i.1 i.2
    rw [h]
    exact Submodule.mem_top
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ w).mp htop
  have hact : Comodule.endOfPoint V (univPt D y) (rT (f.sum fun _ x => x)) =
      f.sum fun i x => X2 (-i.1, -i.2) • rT x := by
    rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => mem_hodgeComponentAt_iff.mp (hf i)
  have hzero : ∀ i, i.1 < p → f i = 0 := by
    intro i hi
    have h := hw (-i.1, -i.2) (by simp only; omega)
    rw [hact, Finsupp.sum, map_sum] at h
    rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [kappa_X2_smul_rT, if_neg]
        intro h'
        apply hj
        simp only [Prod.mk.injEq, neg_inj] at h'
        exact Prod.ext h'.1 h'.2)
      (fun hi => by simp [Finsupp.notMem_support_iff.mp hi]), kappa_X2_smul_rT, if_pos rfl] at h
    exact h
  rw [Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hpi : p ≤ i.1 := by
    by_contra h
    exact Finsupp.mem_support_iff.mp hi (hzero i (lt_of_not_ge h))
  exact hodgeComponentAt_le_hodgeFiltration y hpi i.2 (hf i)

variable (D V)

theorem map_map_inv (g : WithConv (HD →ₐ[ℝ] ℂ)) (F : Submodule ℂ (ℂ ⊗[ℝ] V)) :
    (F.map (Comodule.endOfPoint V g⁻¹.ofConv)).map (Comodule.endOfPoint V g.ofConv) = F := by
  rw [← Submodule.map_comp, Comodule.endOfPoint_comp_inv, Submodule.map_id]

theorem hodgeComponentAt_map_le {x y : D.Point}
    (g : WithConv (HD →ₐ[ℝ] ℂ))
    (hrel : toConv (univPt D y) * AlgHom.mapValue iota g =
      AlgHom.mapValue iota g * toConv (univPt D x)) (p q : ℤ) :
    (D.hodgeComponentAt V x p q).map (Comodule.endOfPoint V g.ofConv) ≤
      D.hodgeComponentAt V y p q := by
  rintro _ ⟨v, hv, rfl⟩
  have hv := mem_hodgeComponentAt_iff.mp hv
  refine mem_hodgeComponentAt_iff.mpr ?_
  have h := LinearMap.congr_fun (Comodule.endOfPoint_convMul V (toConv (univPt D y))
    (AlgHom.mapValue iota g)) (rT v)
  rw [hrel, Comodule.endOfPoint_convMul] at h
  simp only [LinearMap.comp_apply, ofConv_toConv, AlgHom.mapValue_apply] at h
  rw [rT_endOfPoint, ← h, hv, map_smul]

theorem hodgeComponentAt_eq_map {x y : D.Point}
    (g : WithConv (HD →ₐ[ℝ] ℂ))
    (hrel : toConv (univPt D y) * AlgHom.mapValue iota g =
      AlgHom.mapValue iota g * toConv (univPt D x)) (p q : ℤ) :
    D.hodgeComponentAt V y p q =
      (D.hodgeComponentAt V x p q).map (Comodule.endOfPoint V g.ofConv) := by
  refine le_antisymm ?_ (hodgeComponentAt_map_le D V g hrel p q)
  have hrel' : toConv (univPt D x) * AlgHom.mapValue iota g⁻¹ =
      AlgHom.mapValue iota g⁻¹ * toConv (univPt D y) := by
    rw [mapValue_inv]
    exact grp1 (G := WithConv (HD →ₐ[ℝ] E2)) hrel
  have h := Submodule.map_mono (f := Comodule.endOfPoint V g.ofConv)
    (hodgeComponentAt_map_le D V g⁻¹ hrel' p q)
  rwa [map_map_inv] at h

theorem hodgeFiltration_map_le {x y : D.Point} (g : WithConv (HD →ₐ[ℝ] ℂ))
    (A : WithConv (HD →ₐ[ℝ] negSubalg))
    (hrel : toConv (univPt D y) * AlgHom.mapValue iota g =
      AlgHom.mapValue iota g * AlgHom.mapValue negSubalg.val A * toConv (univPt D x)) (p : ℤ) :
    (D.hodgeFiltration V x p).map (Comodule.endOfPoint V g.ofConv) ≤
      D.hodgeFiltration V y p := by
  simp only [PureDatum.hodgeFiltration, Submodule.map_iSup]
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun q => ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv := mem_hodgeComponentAt_iff.mp hv
  refine hodgeFiltration_mono y hr (mem_hodgeFiltration_of_good y r _ ?_)
  have h := LinearMap.congr_fun (Comodule.endOfPoint_convMul V (toConv (univPt D y))
    (AlgHom.mapValue iota g)) (rT v)
  rw [hrel, Comodule.endOfPoint_convMul, Comodule.endOfPoint_convMul] at h
  simp only [LinearMap.comp_apply, ofConv_toConv, AlgHom.mapValue_apply] at h
  rw [rT_endOfPoint, ← h, hv, map_smul, map_smul]
  have hg := ((good_endOfPoint_negSubalg A v).endOfPoint_const g.ofConv).smul_X2 (-r, -q)
  simpa using hg

theorem hodgeFiltration_eq_map {x y : D.Point} (g : WithConv (HD →ₐ[ℝ] ℂ))
    (A : WithConv (HD →ₐ[ℝ] negSubalg))
    (hrel : toConv (univPt D y) * AlgHom.mapValue iota g =
      AlgHom.mapValue iota g * AlgHom.mapValue negSubalg.val A * toConv (univPt D x)) (p : ℤ) :
    D.hodgeFiltration V y p =
      (D.hodgeFiltration V x p).map (Comodule.endOfPoint V g.ofConv) := by
  refine le_antisymm ?_ (hodgeFiltration_map_le D V g A hrel p)
  let ιT : ℂ →ₐ[ℝ] negSubalg :=
    ((Algebra.ofId ℂ E2).restrictScalars ℝ).codRestrict negSubalg
      (fun c m hm => single_one_mem_aux c m hm)
  have hc : AlgHom.mapValue negSubalg.val (AlgHom.mapValue ιT g) = AlgHom.mapValue iota g :=
    WithConv.ofConv_injective (AlgHom.ext fun _ => rfl)
  set gE := AlgHom.mapValue iota g
  set Ae := AlgHom.mapValue negSubalg.val A
  set A' := AlgHom.mapValue ιT g * A⁻¹ * (AlgHom.mapValue ιT g)⁻¹
  have hrel' : toConv (univPt D x) * AlgHom.mapValue iota g⁻¹ =
      AlgHom.mapValue iota g⁻¹ * AlgHom.mapValue negSubalg.val A' * toConv (univPt D y) := by
    have hA' : AlgHom.mapValue negSubalg.val A' = gE * Ae⁻¹ * gE⁻¹ := by
      simp only [A', map_mul, mapValue_inv, hc]
      rfl
    rw [hA', mapValue_inv]
    exact grp2 (G := WithConv (HD →ₐ[ℝ] E2)) hrel
  have h := Submodule.map_mono (f := Comodule.endOfPoint V g.ofConv)
    (hodgeFiltration_map_le D V g⁻¹ A' hrel' p)
  rwa [map_map_inv] at h

end Hodge

end RealLocus.ChartHol
