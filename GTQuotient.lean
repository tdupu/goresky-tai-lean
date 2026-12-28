import GTAdelic
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.ProperAction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Kernel
import TauCeti.Geometry.Manifold.Quotient.Descent

/-!
# Goresky–Tai: the descended map `Γ_K \ 𝒟⁺ ≅ Γ_N \ 𝔥₂` is a biholomorphism

`latex/real-locus/gt-short.tex`, Theorem 1.4(3). `GTDomain.lean` builds the biholomorphism
`Φ : 𝒟⁺ ≅ 𝔥₂` (`periodBiholomorphPlus`), `κ`-equivariant for `Γ_K = G(ℚ)₊ ∩ K_{𝒪_GT}(N)`
(`GammaKSub`, equal to `GTAdelic.GammaKAdelic`), and the induced homeomorphism
`descentHomeomorph : Γ_K \ 𝒟⁺ ≃ₜ Γ_N \ 𝔥₂`. This file shows that both orbit spaces are complex
manifolds and that the descended map is a biholomorphism.

## The action of `Γ_N` on `𝔥₂`

* **Proper discontinuity** (`properlyDiscontinuousSMul_gammaN`, every `N`): in the symplectic
  coordinates `coord`, the matrix of `X ∈ Γ_N` is a real symplectic matrix (`gammaNToGLSp`), and
  `4 · coordMat X` is an integer matrix (`four_coordMat_int`: `2 coord⁻¹(eⱼ) ∈ L` and
  `2 coord(L) ⊆ ℤ⁴`). So the image of `Γ_N` in `Sp₄(ℝ)` is discrete
  (`discreteTopology_range_gammaNToGLSp`), and Tau Ceti's
  `ProperSMul (Sp₄(ℝ)) 𝔥₂` makes it act properly discontinuously.
* **Freeness** (`isCancelSMul_gammaN`, `N ≥ 3`): a point stabiliser in `Γ_N` is finite by proper
  discontinuity, so an element fixing a point has finite order. In the `ℤ`-basis
  `(1, 0), (θ, 0), (0, 1), (0, θ)` of `L = 𝒪_d²` (`latCoord`) the elements of `Γ_N` are integer
  matrices congruent to `1` modulo `N` (`intGL`, `intGL_map_eq_one`); Minkowski's lemma (Tau Ceti
  `Matrix.GeneralLinearGroup.injective_domRestrict_map_intCast`) shows that such a matrix of
  finite order is `1` (`eq_one_of_isOfFinOrder_of_mem_GammaSp`). This is torsion-freeness of
  `Γ_Sp(N)`, `N ≥ 3`, proved here directly.

`𝒪_GT` is not given a `ℤ`-basis anywhere (it is not an `EvenOrderBasis`), so
`LevelOrder.prop_KN_neat_evenOrder` and `ProperDiscontinuity` are not used; the arguments run on
the `Γ_N` side, where `L = 𝒪_d²` has an explicit `ℤ`-basis.

## The action of `Γ_K` on `𝒟⁺`

Transported through `Φ` and the injective `κ : Γ_K → Γ_N` (`properlyDiscontinuousSMul_gammaK`,
`isCancelSMul_gammaK`); `Γ_K` acts holomorphically (`contMDiffConstSMul_gammaK`, through
Holomorphy.lean's `contMDiff_ratIso_smul`).

## The biholomorphism

With these instances Mathlib's quotient charts make `Γ_K \ 𝒟⁺` and `Γ_N \ 𝔥₂` complex
manifolds (`isManifold_quotK`, `isManifold_quotN`), and Tau Ceti's
`contMDiff_orbitRelQuotientMap` (descent of equivariant holomorphic maps) gives

* `descentBiholomorph : Γ_K \ 𝒟⁺ ≅ Γ_N \ 𝔥₂`, a `Diffeomorph` of class `ω` over `ℂ`, whose
  underlying homeomorphism is `descentHomeomorph` (`toHomeomorph_descentBiholomorph`);
* `thm_gt_quotient`: the bundled statement.

Hypotheses: `d < 0` squarefree (`Fact (Squarefree d)`), `a = N(γ) > 0`, and `N ≥ 3`
(`Fact (3 ≤ N)`; proper discontinuity alone holds for every `N`).

## Not done

The equality `span [Φ(τ); 1] = h(ker P'_ℂ(ℓ_τ))` (GTDomain.lean proves `⊆`) is not formalised.

## AI statement

Written by an AI agent (Claude Opus 5.5, `claude-opus-5-5`, Claude Code) on 2026-12-23 for
Taylor Dupuy. All Lean statements and proofs are AI-generated and checked by the Lean kernel;
they have not been reviewed by a human.
-/

open scoped Manifold ContDiff
open Matrix

noncomputable section

namespace RealLocus.GT

open QuadraticAlgebra RealLocus.Concrete RealLocus.Rohlfs

/-! ### A `ℤ`-basis of `L = 𝒪_d²` -/

section LatticeCoord

variable {d : ℤ}

variable (d) in
/-- Coordinates in the `ℤ`-basis `1, θ` of `𝒪_d` (`θ = (1 + √d)/2` or `√d`). -/
def kdCoord : Kd d ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  if d % 4 = 1 then
    { toFun := fun z => ![z.re - z.im, 2 * z.im]
      invFun := fun v => ⟨v 0 + v 1 / 2, v 1 / 2⟩
      map_add' := fun z w => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c z => by funext i; fin_cases i <;> simp <;> ring
      left_inv := fun z => by ext <;> simp
      right_inv := fun v => by funext i; fin_cases i <;> simp <;> ring }
  else
    { toFun := fun z => ![z.re, z.im]
      invFun := fun v => ⟨v 0, v 1⟩
      map_add' := fun z w => by funext i; fin_cases i <;> simp
      map_smul' := fun c z => by funext i; fin_cases i <;> simp
      left_inv := fun z => by ext <;> simp
      right_inv := fun v => by funext i; fin_cases i <;> simp }

theorem kdCoord_apply (z : Kd d) :
    kdCoord d z = if d % 4 = 1 then ![z.re - z.im, 2 * z.im] else ![z.re, z.im] := by
  unfold kdCoord; split_ifs <;> rfl

theorem kdCoord_symm_apply (v : Fin 2 → ℚ) :
    (kdCoord d).symm v =
      if d % 4 = 1 then (⟨v 0 + v 1 / 2, v 1 / 2⟩ : Kd d) else (⟨v 0, v 1⟩ : Kd d) := by
  unfold kdCoord; split_ifs <;> rfl

/-- The coordinates of an element of `𝒪_d` are integers (`d` squarefree). -/
theorem kdCoord_int (hsf : Squarefree d) {z : Kd d} (hz : z ∈ Od d) (i : Fin 2) :
    ∃ n : ℤ, kdCoord d z i = n := by
  rw [kdCoord_apply]
  split_ifs with h
  · obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := trace_norm_of_mem_Od hz
    obtain ⟨q, hq⟩ := two_im_int hsf hz
    obtain ⟨j, hj⟩ : ∃ j, d = 4 * j + 1 := ⟨d / 4, by omega⟩
    have key : t ^ 2 - d * q ^ 2 = 4 * n := by
      have : ((t : ℚ) ^ 2 - d * (q : ℚ) ^ 2 = 4 * n) := by rw [← ht, ← hq, ← hn]; ring
      exact_mod_cast this
    fin_cases i
    · obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (t - q)
      · refine ⟨k, ?_⟩
        have : (t : ℚ) - q = 2 * k := by exact_mod_cast hk
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linarith
      · exfalso
        have ht' : t = q + 2 * k + 1 := by omega
        subst ht'
        subst hj
        have : 2 * (2 * k * q + 2 * k ^ 2 + 2 * k + q) + 1 = 4 * (n + j * q ^ 2) := by
          linear_combination key
        omega
    · exact ⟨q, by simpa using hq⟩
  · obtain ⟨⟨m, hm⟩, ⟨r, hr⟩⟩ := im_re_int hsf h hz
    fin_cases i
    · exact ⟨r, by simpa using hr⟩
    · exact ⟨m, by simpa using hm⟩

/-- Integer coordinates give an element of `𝒪_d`. -/
theorem kdCoord_symm_mem (v : Fin 2 → ℤ) : (kdCoord d).symm (fun i => (v i : ℚ)) ∈ Od d := by
  rw [kdCoord_symm_apply]
  split_ifs with h
  · obtain ⟨j, hj⟩ : ∃ j, d = 4 * j + 1 := ⟨d / 4, by omega⟩
    refine mem_Od_of_trace_norm ⟨2 * v 0 + v 1, ?_⟩ ⟨v 0 ^ 2 + v 0 * v 1 - j * v 1 ^ 2, ?_⟩
    · dsimp only; push_cast; ring
    · dsimp only; rw [hj]; push_cast; ring
  · refine mem_Od_of_trace_norm ⟨2 * v 0, ?_⟩ ⟨v 0 ^ 2 - d * v 1 ^ 2, ?_⟩
    · dsimp only; push_cast; ring
    · dsimp only; push_cast; ring

variable (d) in
/-- Coordinates on `S₀` in the `ℤ`-basis `(1,0), (θ,0), (0,1), (0,θ)` of `L = 𝒪_d²`. -/
def latCoord : Sd d ≃ₗ[ℚ] (Fin 2 ⊕ Fin 2 → ℚ) where
  toFun s := Sum.elim (kdCoord d s.1) (kdCoord d s.2)
  invFun v := ((kdCoord d).symm (fun i => v (Sum.inl i)), (kdCoord d).symm (fun i => v (Sum.inr i)))
  map_add' s t := by funext i; rcases i with i | i <;> simp
  map_smul' c s := by funext i; rcases i with i | i <;> simp
  left_inv s := by
    refine Prod.ext ?_ ?_
    · show (kdCoord d).symm (kdCoord d s.1) = s.1
      exact (kdCoord d).symm_apply_apply s.1
    · show (kdCoord d).symm (kdCoord d s.2) = s.2
      exact (kdCoord d).symm_apply_apply s.2
  right_inv v := by
    funext i
    rcases i with i | i
    · show kdCoord d ((kdCoord d).symm (fun i => v (Sum.inl i))) i = v (Sum.inl i)
      rw [LinearEquiv.apply_symm_apply]
    · show kdCoord d ((kdCoord d).symm (fun i => v (Sum.inr i))) i = v (Sum.inr i)
      rw [LinearEquiv.apply_symm_apply]

theorem latCoord_int (hsf : Squarefree d) {s : Sd d} (hs : InL d s) (i : Fin 2 ⊕ Fin 2) :
    ∃ n : ℤ, latCoord d s i = n := by
  rcases i with i | i
  · exact kdCoord_int hsf hs.1 i
  · exact kdCoord_int hsf hs.2 i

theorem latCoord_symm_mem (v : Fin 2 ⊕ Fin 2 → ℤ) :
    InL d ((latCoord d).symm (fun i => (v i : ℚ))) :=
  ⟨kdCoord_symm_mem (fun i => v (Sum.inl i)), kdCoord_symm_mem (fun i => v (Sum.inr i))⟩

theorem single_eq_cast (j : Fin 2 ⊕ Fin 2) :
    (Pi.single j (1 : ℚ) : Fin 2 ⊕ Fin 2 → ℚ) = fun k => (((Pi.single j (1 : ℤ) : Fin 2 ⊕ Fin 2 → ℤ) k : ℤ) : ℚ) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

end LatticeCoord

/-! ### Matrices in the `ℤ`-basis of `L` -/

section LatMat

variable {d : ℤ}

variable (d) in
/-- The matrix of an endomorphism of `S₀` in the `ℤ`-basis of `L`. -/
def latMat (X : Module.End ℚ (Sd d)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  LinearMap.toMatrix' ((latCoord d).toLinearMap ∘ₗ X ∘ₗ (latCoord d).symm.toLinearMap)

theorem latMat_mulVec (X : Module.End ℚ (Sd d)) (s : Sd d) :
    latMat d X *ᵥ latCoord d s = latCoord d (X s) := by
  simp [latMat, LinearMap.toMatrix'_mulVec]

theorem latMat_mul (X Y : Module.End ℚ (Sd d)) : latMat d (X * Y) = latMat d X * latMat d Y := by
  rw [latMat, latMat, latMat, ← LinearMap.toMatrix'_mul]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp

variable (d) in
theorem latMat_one : latMat d 1 = 1 := by
  rw [latMat, ← LinearMap.toMatrix'_id]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp

theorem latMat_add (X Y : Module.End ℚ (Sd d)) : latMat d (X + Y) = latMat d X + latMat d Y := by
  rw [latMat, latMat, latMat, ← map_add]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp

theorem latMat_smul (c : ℚ) (X : Module.End ℚ (Sd d)) : latMat d (c • X) = c • latMat d X := by
  rw [latMat, latMat, ← map_smul]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp

theorem latMat_injective : Function.Injective (latMat d) := by
  intro X Y h
  refine LinearMap.ext fun s => (latCoord d).injective ?_
  rw [← latMat_mulVec, ← latMat_mulVec, h]

theorem latMat_apply (X : Module.End ℚ (Sd d)) (i j : Fin 2 ⊕ Fin 2) :
    latMat d X i j = latCoord d (X ((latCoord d).symm (Pi.single j 1))) i := by
  have := congrFun (latMat_mulVec X ((latCoord d).symm (Pi.single j 1))) i
  rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one, Matrix.col_apply] at this
  exact this

/-- An endomorphism preserving `L` has an integer matrix in the basis of `L`. -/
theorem latMat_int (hsf : Squarefree d) {X : Module.End ℚ (Sd d)} (hX : X ∈ Lam d)
    (i j : Fin 2 ⊕ Fin 2) : ∃ n : ℤ, latMat d X i j = n := by
  rw [latMat_apply, single_eq_cast]
  exact latCoord_int hsf (hX _ (latCoord_symm_mem _)) i

/-- The integer matrix with the same entries as an integral rational matrix. -/
def intMat (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  A.map Rat.num

theorem map_intMat {A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ}
    (hA : ∀ i j, ∃ n : ℤ, A i j = n) : (intMat A).map (Int.castRingHom ℚ) = A := by
  ext i j
  obtain ⟨n, hn⟩ := hA i j
  simp [intMat, hn]

theorem intMat_entry {A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ}
    (hA : ∀ i j, ∃ n : ℤ, A i j = n) (i j : Fin 2 ⊕ Fin 2) : ((intMat A i j : ℤ) : ℚ) = A i j :=
  congrFun (congrFun (map_intMat hA) i) j

theorem intMat_mul_eq {A B C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ}
    (hA : ∀ i j, ∃ n : ℤ, A i j = n) (hB : ∀ i j, ∃ n : ℤ, B i j = n)
    (hC : ∀ i j, ∃ n : ℤ, C i j = n) (h : A * B = C) : intMat A * intMat B = intMat C := by
  apply Matrix.map_injective (f := Int.castRingHom ℚ) (RingHom.injective_int _)
  dsimp only
  rw [Matrix.map_mul, map_intMat hA, map_intMat hB, map_intMat hC, h]

theorem one_int : ∀ i j, ∃ n : ℤ, (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) i j = n := by
  intro i j
  by_cases h : i = j
  · subst h; exact ⟨1, by rw [Matrix.one_apply_eq]; simp⟩
  · exact ⟨0, by rw [Matrix.one_apply_ne h]; simp⟩

theorem intMat_one : intMat (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) = 1 := by
  apply Matrix.map_injective (f := Int.castRingHom ℚ) (RingHom.injective_int _)
  dsimp only
  rw [map_intMat one_int, Matrix.map_one _ (map_zero _) (map_one _)]

variable (d) in
/-- The units of `End_ℚ(S₀)` preserving `L` together with their inverses (`GL(L)`). -/
def LamUnits : Subgroup (Module.End ℚ (Sd d))ˣ where
  carrier := {X | (X : Module.End ℚ (Sd d)) ∈ Lam d ∧
    ((X⁻¹ : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d)) ∈ Lam d}
  mul_mem' {X Y} hX hY := by
    refine ⟨fun s hs => hX.1 _ (hY.1 s hs), ?_⟩
    rw [_root_.mul_inv_rev]
    exact fun s hs => hY.2 _ (hX.2 s hs)
  one_mem' := ⟨fun s hs => hs, fun s hs => hs⟩
  inv_mem' {X} hX := ⟨hX.2, by simpa using hX.1⟩

variable (d) in
/-- **`GL(L) → GL₄(ℤ)`**, the matrix in the `ℤ`-basis of `L`. -/
def intGL (hsf : Squarefree d) : LamUnits d →* GL (Fin 2 ⊕ Fin 2) ℤ where
  toFun X :=
    ⟨intMat (latMat d X.1), intMat (latMat d ((X.1⁻¹ : (Module.End ℚ (Sd d))ˣ))),
      by
        rw [intMat_mul_eq (latMat_int hsf X.2.1) (latMat_int hsf X.2.2) one_int
          (by rw [← latMat_mul, Units.mul_inv, latMat_one]), intMat_one],
      by
        rw [intMat_mul_eq (latMat_int hsf X.2.2) (latMat_int hsf X.2.1) one_int
          (by rw [← latMat_mul, Units.inv_mul, latMat_one]), intMat_one]⟩
  map_one' := Units.ext (by
    show intMat (latMat d ((1 : (Module.End ℚ (Sd d))ˣ) : Module.End ℚ (Sd d))) = 1
    rw [Units.val_one, latMat_one, intMat_one])
  map_mul' X Y := Units.ext (by
    show intMat (latMat d (((X * Y : LamUnits d) : (Module.End ℚ (Sd d))ˣ) :
      Module.End ℚ (Sd d))) = intMat (latMat d X.1) * intMat (latMat d Y.1)
    exact (intMat_mul_eq (latMat_int hsf X.2.1) (latMat_int hsf Y.2.1)
      (latMat_int hsf (X * Y).2.1) (latMat_mul _ _).symm).symm)

theorem coe_intGL (hsf : Squarefree d) (X : LamUnits d) :
    ((intGL d hsf X : GL (Fin 2 ⊕ Fin 2) ℤ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) =
      intMat (latMat d X.1) := rfl

/-- **`Γ_Sp(N)` is torsion free for `N ≥ 3`**: an element of finite order preserving `L` and
congruent to `1` modulo `N L` is `1` (Minkowski's lemma, Tau Ceti
`Matrix.GeneralLinearGroup.injective_domRestrict_map_intCast`, in the `ℤ`-basis of `L`). -/
theorem eq_one_of_isOfFinOrder_of_mem_GammaSp (hsf : Squarefree d) {N : ℕ} (hN : 3 ≤ N)
    {X : (Module.End ℚ (Sd d))ˣ} (hX : X ∈ GammaSp d N) (hfin : IsOfFinOrder X) : X = 1 := by
  set Xl : LamUnits d := ⟨X, hX.2.1, hX.2.2.1⟩
  have hfinl : IsOfFinOrder Xl := by
    obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Subtype.ext (by simpa [Xl] using hpow)⟩
  set u := intGL d hsf Xl
  have hu : IsOfFinOrder u := (intGL d hsf).isOfFinOrder hfinl
  have : Finite (Subgroup.zpowers u) := finite_zpowers.2 hu
  have hinj := Matrix.GeneralLinearGroup.injective_domRestrict_map_intCast hN (Subgroup.zpowers u)
  -- `Y = N⁻¹ (X - 1)` preserves `L`
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  set Y : Module.End ℚ (Sd d) := (N : ℚ)⁻¹ • ((X : Module.End ℚ (Sd d)) - 1)
  have hY : Y ∈ Lam d := fun s hs => by
    have := hX.2.2.2 s hs
    simpa [Y] using this
  have hXY : (X : Module.End ℚ (Sd d)) = 1 + (N : ℚ) • Y := by
    simp only [Y, smul_smul, mul_inv_cancel₀ hNQ, one_smul, add_sub_cancel]
  have hlat : latMat d X = 1 + (N : ℚ) • latMat d Y := by
    rw [hXY, latMat_add, latMat_smul, latMat_one]
  have hent : ∀ i j, (u : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) i j =
      (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) i j + N * intMat (latMat d Y) i j := by
    intro i j
    apply Int.cast_injective (α := ℚ)
    rw [coe_intGL, intMat_entry (latMat_int hsf hX.2.1), Int.cast_add, Int.cast_mul,
      intMat_entry (latMat_int hsf hY), hlat]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hred : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) u = 1 := by
    apply Units.ext
    ext i j
    change (Int.castRingHom (ZMod N)) ((u : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) i j) =
      (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod N)) i j
    rw [hent, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hu1 : u = 1 := by
    have h := hinj (a₁ := ⟨u, Subgroup.mem_zpowers u⟩) (a₂ := ⟨1, one_mem _⟩) (by
      simp only [MonoidHom.domRestrict_apply]
      rw [hred, map_one])
    exact congrArg Subtype.val h
  have hm : intMat (latMat d X) = 1 := by
    have := congrArg (fun v : GL (Fin 2 ⊕ Fin 2) ℤ =>
      (v : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)) hu1
    simpa [u, coe_intGL, Xl] using this
  have hlat1 : latMat d X = latMat d 1 := by
    rw [← map_intMat (latMat_int hsf hX.2.1), hm, Matrix.map_one _ (map_zero _) (map_one _),
      latMat_one]
  exact Units.ext (latMat_injective hlat1)

end LatMat

/-! ### `Γ_N` in `Sp₄(ℝ)`: discreteness -/

section Discrete

variable {d : ℤ}

theorem coord_symm_apply' (v : Fin 2 ⊕ Fin 2 → ℚ) :
    (coord d).symm v = (⟨v (Sum.inr 0), v (Sum.inr 1)⟩,
      ⟨v (Sum.inl 1) / gtFactor d, v (Sum.inl 0) / gtFactor d⟩) := rfl

theorem mem_Od_of_int (p q : ℤ) : (⟨(p : ℚ), (q : ℚ)⟩ : Kd d) ∈ Od d :=
  mem_Od_of_trace_norm ⟨2 * p, by dsimp only; push_cast; ring⟩
    ⟨p ^ 2 - d * q ^ 2, by dsimp only; push_cast; ring⟩

/-- `coord⁻¹(2 v) ∈ L` for an integer vector `v`. -/
theorem coord_symm_two_mem (v : Fin 2 ⊕ Fin 2 → ℤ) :
    InL d ((coord d).symm (fun i => 2 * (v i : ℚ))) := by
  rw [coord_symm_apply']
  refine ⟨?_, ?_⟩
  · have := mem_Od_of_int (d := d) (2 * v (Sum.inr 0)) (2 * v (Sum.inr 1))
    push_cast at this
    exact this
  · unfold gtFactor
    split_ifs
    · have := mem_Od_of_int (d := d) (v (Sum.inl 1)) (v (Sum.inl 0))
      convert this using 2 <;> ring
    · have := mem_Od_of_int (d := d) (2 * v (Sum.inl 1)) (2 * v (Sum.inl 0))
      push_cast at this
      convert this using 2 <;> ring

/-- `2 coord(L) ⊆ ℤ⁴` (`d` squarefree). -/
theorem two_coord_int (hsf : Squarefree d) {s : Sd d} (hs : InL d s) (i : Fin 2 ⊕ Fin 2) :
    ∃ n : ℤ, 2 * coord d s i = n := by
  obtain ⟨⟨t1, ht1⟩, -⟩ := trace_norm_of_mem_Od hs.1
  obtain ⟨⟨t2, ht2⟩, -⟩ := trace_norm_of_mem_Od hs.2
  obtain ⟨q1, hq1⟩ := two_im_int hsf hs.1
  obtain ⟨q2, hq2⟩ := two_im_int hsf hs.2
  have hc : ∃ c : ℤ, gtFactor d = c := by
    unfold gtFactor; split_ifs
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  obtain ⟨c, hc⟩ := hc
  rcases i with i | i <;> fin_cases i
  · refine ⟨c * q2, ?_⟩
    show 2 * (gtFactor d * s.2.im) = _
    rw [hc]; push_cast; rw [← hq2]; ring
  · refine ⟨c * t2, ?_⟩
    show 2 * (gtFactor d * s.2.re) = _
    rw [hc]; push_cast; rw [← ht2]; ring
  · exact ⟨t1, ht1⟩
  · exact ⟨q1, hq1⟩

theorem coordMat_apply' (X : Module.End ℚ (Sd d)) (i j : Fin 2 ⊕ Fin 2) :
    coordMat d X i j = coord d (X ((coord d).symm (Pi.single j 1))) i := by
  have := congrFun (coordMat_mulVec d X ((coord d).symm (Pi.single j 1))) i
  rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one, Matrix.col_apply] at this
  exact this

/-- **`4 · coordMat X` is an integer matrix** for `X` preserving `L`. -/
theorem four_coordMat_int (hsf : Squarefree d) {X : Module.End ℚ (Sd d)} (hX : X ∈ Lam d)
    (i j : Fin 2 ⊕ Fin 2) : ∃ n : ℤ, 4 * coordMat d X i j = n := by
  have hw : (fun k => 2 * (((Pi.single j (1 : ℤ) : Fin 2 ⊕ Fin 2 → ℤ) k : ℤ) : ℚ)) =
      (2 : ℚ) • (Pi.single j (1 : ℚ) : Fin 2 ⊕ Fin 2 → ℚ) := by
    rw [single_eq_cast]; rfl
  have h := two_coord_int hsf (hX _ (coord_symm_two_mem (d := d) (Pi.single j 1))) i
  rw [hw, map_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← coordMat_apply'] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [← hn]; ring⟩

variable (hd0 : d ≠ 0)

theorem matR_mem_GLSymplectic (hd0 : d ≠ 0) {N : ℕ} {X : (Module.End ℚ (Sd d))ˣ} (hX : X ∈ GammaSp d N) :
    matR d X ∈ TauCeti.GLSymplectic (Fin 2) ℝ := by
  rw [TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup, SymplecticGroup.mem_iff', coe_matR,
    coordMat_symplectic_real hd0 (ν := 1) (fun s t => by rw [hX.1, one_mul])]
  simp

/-- `Γ_N → Sp₄(ℝ)`: the matrix in symplectic coordinates (`κ` has similitude `1` on `Γ_N`). -/
def gammaNToGLSp (N : ℕ) : GammaNSub d hd0 N →* TauCeti.GLSymplectic (Fin 2) ℝ :=
  ((matR d).comp (GammaNSub d hd0 N).subtype).codRestrict _
    (fun X => matR_mem_GLSymplectic hd0 ((mem_GammaNSub hd0 X.1).1 X.2).1)

theorem coe_gammaNToGLSp {N : ℕ} (X : GammaNSub d hd0 N) :
    (((gammaNToGLSp hd0 N X : TauCeti.GLSymplectic (Fin 2) ℝ) : GL (Fin 2 ⊕ Fin 2) ℝ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = (coordMat d X.1).map (Rat.castHom ℝ) := rfl

theorem gammaNToGLSp_injective (N : ℕ) : Function.Injective (gammaNToGLSp hd0 N) := by
  intro X Y h
  have h1 := congrArg (fun g : TauCeti.GLSymplectic (Fin 2) ℝ =>
    ((g : GL (Fin 2 ⊕ Fin 2) ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) h
  simp only [coe_gammaNToGLSp] at h1
  have h2 : coordMat d X.1 = coordMat d Y.1 :=
    Matrix.map_injective (f := Rat.castHom ℝ) (Rat.castHom ℝ).injective h1
  refine Subtype.ext (Units.ext (LinearMap.ext fun s => (coord d).injective ?_))
  rw [← coordMat_mulVec, ← coordMat_mulVec, h2]

theorem gammaN_smul_eq {N : ℕ} (X : GammaNSub d hd0 N) (Ω : TauCeti.SiegelUpperHalfSpace 2) :
    X • Ω = gammaNToGLSp hd0 N X • Ω :=
  Subtype.ext (by
    rw [coe_gammaN_smul, TauCeti.SiegelUpperHalfSpace.coe_GLSymplectic_smul, coe_matR,
      coe_gammaNToGLSp])

/-- **The image of `Γ_N` in `Sp₄(ℝ)` is discrete**: `4 ×` its matrices are integer matrices. -/
theorem discreteTopology_range_gammaNToGLSp (hsf : Squarefree d) (N : ℕ) :
    DiscreteTopology (gammaNToGLSp hd0 N).range := by
  set T : Set (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
    Set.range (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ => M.map ((↑) : ℤ → ℝ))
  have : DiscreteTopology T := isDiscrete_iff_discreteTopology.mp
    (Real.isClosedEmbedding_intCast.matrix_map (m := Fin 2 ⊕ Fin 2)
      (n := Fin 2 ⊕ Fin 2)).isInducing.isDiscrete_range
  set f : (gammaNToGLSp hd0 N).range → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    fun g => (4 : ℝ) • (((g : TauCeti.GLSymplectic (Fin 2) ℝ) : GL (Fin 2 ⊕ Fin 2) ℝ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
  have hfT : ∀ g, f g ∈ T := by
    rintro ⟨g, X, rfl⟩
    refine ⟨Matrix.of fun i j => (4 * coordMat d X.1 i j).num, ?_⟩
    ext i j
    obtain ⟨n, hn⟩ := four_coordMat_int hsf (((mem_GammaNSub hd0 X.1).1 X.2).1.2.1) i j
    have hR : (4 : ℝ) * ((coordMat d X.1 i j : ℚ) : ℝ) = (n : ℝ) := by exact_mod_cast hn
    simp only [f, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      coe_gammaNToGLSp]
    rw [hn, Rat.num_intCast]
    simpa using hR.symm
  have hcont : Continuous f := by
    simp only [f]
    exact (Units.continuous_val.comp (continuous_subtypeVal.comp continuous_subtypeVal)).const_smul
      (4 : ℝ)
  have hinj : Function.Injective f := by
    intro g h hgh
    have h4 : (((g : TauCeti.GLSymplectic (Fin 2) ℝ) : GL (Fin 2 ⊕ Fin 2) ℝ) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
        (((h : TauCeti.GLSymplectic (Fin 2) ℝ) : GL (Fin 2 ⊕ Fin 2) ℝ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :=
      smul_right_injective _ (by norm_num : (4 : ℝ) ≠ 0) hgh
    exact Subtype.ext (Subtype.ext (Units.ext h4))
  exact DiscreteTopology.of_continuous_injective (f := fun g => (⟨f g, hfT g⟩ : T))
    (hcont.subtype_mk _) (fun g h hgh => hinj (congrArg Subtype.val hgh))

end Discrete

/-! ### `Γ_N` acts freely and properly discontinuously on `𝔥₂` -/

section GammaNAction

variable {d : ℤ} (hd0 : d ≠ 0)

/-- **`Γ_N` acts properly discontinuously on `𝔥₂`** (any `N`). -/
instance properlyDiscontinuousSMul_gammaN [hsf : Fact (Squarefree d)] (N : ℕ) :
    ProperlyDiscontinuousSMul (GammaNSub d hd0 N) (TauCeti.SiegelUpperHalfSpace 2) := by
  have := discreteTopology_range_gammaNToGLSp hd0 hsf.out N
  have h' : ProperlyDiscontinuousSMul (gammaNToGLSp hd0 N).range
    (TauCeti.SiegelUpperHalfSpace 2) := inferInstance
  refine ⟨fun {C L} hC hL => ?_⟩
  refine ((h'.finite_disjoint_inter_image hC hL).preimage
    ((gammaNToGLSp hd0 N).rangeRestrict_injective_iff.2
      (gammaNToGLSp_injective hd0 N)).injOn).subset ?_
  intro X hX
  show (((gammaNToGLSp hd0 N).rangeRestrict X • ·) '' C ∩ L).Nonempty
  have : ((gammaNToGLSp hd0 N).rangeRestrict X • · : TauCeti.SiegelUpperHalfSpace 2 → _) =
      (X • ·) := funext fun Ω => (gammaN_smul_eq hd0 X Ω).symm
  rw [this]
  exact hX

theorem gammaN_eq_one_of_smul_eq [hsf : Fact (Squarefree d)] {N : ℕ} (hN : 3 ≤ N)
    {X : GammaNSub d hd0 N} {Ω : TauCeti.SiegelUpperHalfSpace 2} (h : X • Ω = Ω) : X = 1 := by
  have hfin : IsOfFinOrder X := by
    rw [← finite_powers]
    refine ((properlyDiscontinuousSMul_gammaN hd0 N).finite_disjoint_inter_image
      (isCompact_singleton (x := Ω)) (isCompact_singleton (x := Ω))).subset ?_
    rintro _ ⟨n, rfl⟩
    have hn : X ^ n • Ω = Ω := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_smul, h, ih]
    show ((X ^ n • ·) '' {Ω} ∩ {Ω}).Nonempty
    exact ⟨Ω, ⟨Ω, rfl, hn⟩, rfl⟩
  have h1 := eq_one_of_isOfFinOrder_of_mem_GammaSp hsf.out hN
    ((mem_GammaNSub hd0 X.1).1 X.2).1 ((GammaNSub d hd0 N).subtype.isOfFinOrder hfin)
  exact Subtype.ext h1

/-- **`Γ_N` acts freely on `𝔥₂`** for `N ≥ 3`. -/
instance isCancelSMul_gammaN [Fact (Squarefree d)] (N : ℕ) [hN : Fact (3 ≤ N)] :
    IsCancelSMul (GammaNSub d hd0 N) (TauCeti.SiegelUpperHalfSpace 2) where
  left_cancel' γ x y h := by
    have := congrArg (γ⁻¹ • ·) h
    simpa only [inv_smul_smul] using this
  right_cancel' γ δ x h := by
    have h1 : (δ⁻¹ * γ) • x = x := by rw [mul_smul, h, inv_smul_smul]
    have h2 := gammaN_eq_one_of_smul_eq hd0 hN.out h1
    rw [inv_mul_eq_one] at h2
    exact h2.symm

/-- `Γ_N` acts holomorphically on `𝔥₂` (through `GSp⁺₄(ℝ)`). -/
instance contMDiffConstSMul_gammaN (N : ℕ) :
    ContMDiffConstSMul 𝓘(ℂ, TauCeti.SiegelUpperHalfSpace.Coordinates 2) ω (GammaNSub d hd0 N)
      (TauCeti.SiegelUpperHalfSpace 2) :=
  ⟨fun X => ContMDiffConstSMul.contMDiff_const_smul (gammaNToGSpPos hd0 N X)⟩

instance continuousConstSMul_gammaN (N : ℕ) :
    ContinuousConstSMul (GammaNSub d hd0 N) (TauCeti.SiegelUpperHalfSpace 2) :=
  ⟨fun X => (ContMDiffConstSMul.contMDiff_const_smul (I := 𝓘(ℂ,
    TauCeti.SiegelUpperHalfSpace.Coordinates 2)) (n := ω) X).continuous⟩

/-- **`Γ_N \ 𝔥₂` is a complex manifold** (Mathlib's quotient charts), `N ≥ 3`. -/
theorem isManifold_quotN [Fact (Squarefree d)] (N : ℕ) [Fact (3 ≤ N)] :
    IsManifold 𝓘(ℂ, TauCeti.SiegelUpperHalfSpace.Coordinates 2) ω
      (RohlfsData.Quot' (GammaNSub d hd0 N) (TauCeti.SiegelUpperHalfSpace 2)) :=
  inferInstance

end GammaNAction

/-! ### `Γ_K` acts freely and properly discontinuously on `𝒟⁺` -/

section GammaKAction

variable {d : ℤ} {hd : d < 0} {γ : Kd d} {a : ℚ}

theorem kappaGammaHom_injective (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) :
    Function.Injective (kappaGammaHom (hd := hd) ha ha0 N) :=
  fun g g' h => Subtype.ext ((kappaG ha ha0).injective (Subtype.ext
    (by have h' := congrArg Subtype.val h; exact h')))

/-- **`Γ_K` acts properly discontinuously on `𝒟⁺`**, transported from `Γ_N` on `𝔥₂` through `Φ`
and `κ`. -/
instance properlyDiscontinuousSMul_gammaK [hpos : Fact (0 < a)] [Fact (Squarefree d)]
    (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) :
    ProperlyDiscontinuousSMul (GammaKSub (hd := hd) ha ha0 N) (domainPlusOpens (D0 d hd) a) := by
  refine ⟨fun {C L} hC hL => ?_⟩
  set Φ := periodHomeomorphPlus hd ha hpos.out
  have hfin := (properlyDiscontinuousSMul_gammaN hd.ne N).finite_disjoint_inter_image
    (hC.image Φ.continuous) (hL.image Φ.continuous)
  refine (hfin.preimage (kappaGammaHom_injective ha ha0 N).injOn).subset ?_
  intro g hg
  obtain ⟨_, ⟨x, hx, rfl⟩, hxL⟩ := hg
  show ((kappaGammaHom ha ha0 N g • ·) '' (Φ '' C) ∩ Φ '' L).Nonempty
  refine ⟨Φ (g • x), ⟨Φ x, ⟨x, hx, rfl⟩, ?_⟩, ⟨g • x, hxL, rfl⟩⟩
  exact (periodHomeomorphPlus_smul ha ha0 g x).symm

theorem gammaK_eq_one_of_smul_eq [hpos : Fact (0 < a)] [Fact (Squarefree d)]
    (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) {N : ℕ} (hN : 3 ≤ N)
    {g : GammaKSub (hd := hd) ha ha0 N} {x : domainPlusOpens (D0 d hd) a} (h : g • x = x) :
    g = 1 := by
  have h1 : kappaGammaHom ha ha0 N g • periodHomeomorphPlus hd ha hpos.out x =
      periodHomeomorphPlus hd ha hpos.out x := by
    rw [← periodHomeomorphPlus_smul, h]
  have h2 := gammaN_eq_one_of_smul_eq hd.ne hN h1
  exact kappaGammaHom_injective ha ha0 N (h2.trans (map_one _).symm)

/-- **`Γ_K` acts freely on `𝒟⁺`** for `N ≥ 3`. -/
instance isCancelSMul_gammaK [Fact (0 < a)] [Fact (Squarefree d)]
    (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) [hN : Fact (3 ≤ N)] :
    IsCancelSMul (GammaKSub (hd := hd) ha ha0 N) (domainPlusOpens (D0 d hd) a) where
  left_cancel' g x y h := by
    have := congrArg (g⁻¹ • ·) h
    simpa only [inv_smul_smul] using this
  right_cancel' g g' x h := by
    have h1 : (g'⁻¹ * g) • x = x := by rw [mul_smul, h, inv_smul_smul]
    have h2 := gammaK_eq_one_of_smul_eq ha ha0 hN.out h1
    rw [inv_mul_eq_one] at h2
    exact h2.symm

/-- `Γ_K` acts holomorphically on `𝒟⁺`. -/
instance contMDiffConstSMul_gammaK [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) (N : ℕ) :
    ContMDiffConstSMul 𝓘(ℂ, TubeSpace (D0 d hd)) ω (GammaKSub (hd := hd) ha ha0 N)
      (domainPlusOpens (D0 d hd) a) :=
  ⟨fun g => (RealLocus.contMDiff_subtypeVal_comp_iff (domainPlusOpens (D0 d hd) a) _).mp
    ((contMDiff_ratIso_smul (D0 d hd) a ha0 (g : G (D0 d hd) a)).comp contMDiff_subtypeVal)⟩

instance continuousConstSMul_gammaK [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) (N : ℕ) :
    ContinuousConstSMul (GammaKSub (hd := hd) ha ha0 N) (domainPlusOpens (D0 d hd) a) :=
  ⟨fun g => (ContMDiffConstSMul.contMDiff_const_smul (I := 𝓘(ℂ, TubeSpace (D0 d hd)))
    (n := ω) g).continuous⟩

/-- `𝒟⁺` is Hausdorff (Holomorphy.lean's instance, restated so that instance search finds it for
`D0 d hd`). -/
instance t2Space_domainPlusOpens_D0 [Fact (0 < a)] : T2Space (domainPlusOpens (D0 d hd) a) := by
  have := RealLocus.Concrete.instT2SpaceRealDomain (D0 d hd) a
  infer_instance

/-- `𝒟⁺` is locally compact (Holomorphy.lean's instance, restated for `D0 d hd`). -/
instance locallyCompactSpace_domainPlusOpens_D0 [Fact (0 < a)] :
    LocallyCompactSpace (domainPlusOpens (D0 d hd) a) :=
  RealLocus.Concrete.instLocallyCompactSpaceDomainPlusOpens (D0 d hd) a


/-- **`Γ_K \ 𝒟⁺` is a complex manifold** (Mathlib's quotient charts), `N ≥ 3`. -/
theorem isManifold_quotK [Fact (0 < a)] [Fact (Squarefree d)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) (N : ℕ) [Fact (3 ≤ N)] :
    IsManifold 𝓘(ℂ, TubeSpace (D0 d hd)) ω
      (RohlfsData.Quot' (GammaKSub (hd := hd) ha ha0 N) (domainPlusOpens (D0 d hd) a)) :=
  inferInstance

end GammaKAction

/-! ### The descended biholomorphism -/

section Biholomorph

variable {d : ℤ} {hd : d < 0} {γ : Kd d} {a : ℚ}

/-- `Φ` as an equivariant map `𝒟⁺ →ₑ[κ] 𝔥₂`. -/
def periodMulActionHom [hpos : Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (N : ℕ) :
    domainPlusOpens (D0 d hd) a →ₑ[kappaGammaHom (hd := hd) ha ha0 N]
      TauCeti.SiegelUpperHalfSpace 2 where
  toFun := periodHomeomorphPlus hd ha hpos.out
  map_smul' g x := periodHomeomorphPlus_smul ha ha0 g x

/-- `Φ⁻¹` as an equivariant map `𝔥₂ →ₑ[κ⁻¹] 𝒟⁺`. -/
def periodInvMulActionHom [hpos : Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) :
    TauCeti.SiegelUpperHalfSpace 2 →ₑ[(kappaGamma (hd := hd) ha ha0 hsf hN).symm]
      domainPlusOpens (D0 d hd) a where
  toFun := (periodHomeomorphPlus hd ha hpos.out).symm
  map_smul' X Ω := RohlfsData.symm_smul_of_equivariant (kappaGamma ha ha0 hsf hN)
    (periodHomeomorphPlus hd ha hpos.out) (periodHomeomorphPlus_smul ha ha0) X Ω

theorem coe_descentHomeomorph_eq [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0)
    (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) :
    ⇑(descentHomeomorph (hd := hd) ha ha0 hsf hN) =
      MulActionHom.orbitRelQuotientMap (periodMulActionHom (hd := hd) ha ha0 N) := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

theorem coe_descentHomeomorph_symm_eq [Fact (0 < a)] (ha : a = γ.re ^ 2 - d * γ.im ^ 2)
    (ha0 : a ≠ 0) (hsf : Squarefree d) {N : ℕ} (hN : N ≠ 0) :
    ⇑(descentHomeomorph (hd := hd) ha ha0 hsf hN).symm =
      MulActionHom.orbitRelQuotientMap (periodInvMulActionHom (hd := hd) ha ha0 hsf hN) := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- **Theorem 1.4(3), holomorphic form: `Γ_K \ 𝒟⁺ ≅ Γ_N \ 𝔥₂` is a biholomorphism** of complex
manifolds (`N ≥ 3`, `d < 0` squarefree, `a = N(γ) > 0`). Its underlying homeomorphism is
`descentHomeomorph` (`toHomeomorph_descentBiholomorph`), `[x] ↦ [Φ x]`. -/
def descentBiholomorph [hpos : Fact (0 < a)] [hsf : Fact (Squarefree d)]
    (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) [hN : Fact (3 ≤ N)] :
    Diffeomorph 𝓘(ℂ, TubeSpace (D0 d hd)) 𝓘(ℂ, TauCeti.SiegelUpperHalfSpace.Coordinates 2)
      (RohlfsData.Quot' (GammaKSub (hd := hd) ha ha0 N) (domainPlusOpens (D0 d hd) a))
      (RohlfsData.Quot' (GammaNSub d hd.ne N) (TauCeti.SiegelUpperHalfSpace 2)) ω where
  toEquiv := (descentHomeomorph (hd := hd) ha ha0 hsf.out (by have := hN.out; omega)).toEquiv
  contMDiff_toFun := by
    have h := TauCeti.contMDiff_orbitRelQuotientMap (I := 𝓘(ℂ, TubeSpace (D0 d hd)))
      (I' := 𝓘(ℂ, TauCeti.SiegelUpperHalfSpace.Coordinates 2)) (n := ω) (m := ω) le_rfl
      (φ := periodMulActionHom (hd := hd) ha ha0 N)
      (by
        show ContMDiff _ _ ω (periodHomeomorphPlus hd ha hpos.out)
        rw [← coe_periodBiholomorphPlus]
        exact (periodBiholomorphPlus hd ha hpos.out).contMDiff)
    rw [← coe_descentHomeomorph_eq ha ha0 hsf.out (by have := hN.out; omega)] at h
    exact h
  contMDiff_invFun := by
    have h := TauCeti.contMDiff_orbitRelQuotientMap
      (I := 𝓘(ℂ, TauCeti.SiegelUpperHalfSpace.Coordinates 2))
      (I' := 𝓘(ℂ, TubeSpace (D0 d hd))) (n := ω) (m := ω) le_rfl
      (φ := periodInvMulActionHom (hd := hd) (N := N) ha ha0 hsf.out (by have := hN.out; omega))
      (by
        show ContMDiff _ _ ω (periodHomeomorphPlus hd ha hpos.out).symm
        rw [← coe_periodBiholomorphPlus_symm]
        exact (periodBiholomorphPlus hd ha hpos.out).symm.contMDiff)
    rw [← coe_descentHomeomorph_symm_eq ha ha0 hsf.out (by have := hN.out; omega)] at h
    exact h

theorem toHomeomorph_descentBiholomorph [Fact (0 < a)] [hsf : Fact (Squarefree d)]
    (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) [hN : Fact (3 ≤ N)] :
    (descentBiholomorph (hd := hd) ha ha0 N).toHomeomorph =
      descentHomeomorph (hd := hd) ha ha0 hsf.out (by have := hN.out; omega) :=
  rfl

theorem descentBiholomorph_qmk [hpos : Fact (0 < a)] [Fact (Squarefree d)]
    (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (ha0 : a ≠ 0) (N : ℕ) [Fact (3 ≤ N)]
    (x : domainPlusOpens (D0 d hd) a) :
    descentBiholomorph (hd := hd) ha ha0 N (RohlfsData.qmk (GammaKSub (hd := hd) ha ha0 N) x) =
      RohlfsData.qmk (GammaNSub d hd.ne N) (periodBiholomorphPlus hd ha hpos.out x) :=
  rfl

/-- **Theorem 1.4(3), bundled with the quotient structures.** For `d < 0` squarefree,
`a = N(γ) > 0`, `N ≥ 3` and `Γ_K = G(ℚ)₊ ∩ K_{𝒪_GT}(N)`:

1. `Γ_N` acts freely and properly discontinuously on `𝔥₂`, and `Γ_K` on `𝒟⁺`;
2. `Γ_K = GammaKAdelic` (the adelic description of GTAdelic.lean);
3. the descended map `[x] ↦ [Φ x]` is a biholomorphism `Γ_K \ 𝒟⁺ ≅ Γ_N \ 𝔥₂` of complex
   manifolds whose underlying homeomorphism is `descentHomeomorph`. -/
theorem thm_gt_quotient [hpos : Fact (0 < a)] [hsf : Fact (Squarefree d)]
    (ha : a = γ.re ^ 2 - d * γ.im ^ 2) (N : ℕ) [hN : Fact (3 ≤ N)] :
    ProperlyDiscontinuousSMul (GammaNSub d hd.ne N) (TauCeti.SiegelUpperHalfSpace 2) ∧
    (∀ (X : GammaNSub d hd.ne N) (Ω : TauCeti.SiegelUpperHalfSpace 2), X • Ω = Ω → X = 1) ∧
    ProperlyDiscontinuousSMul (GammaKSub (hd := hd) ha hpos.out.ne' N)
      (domainPlusOpens (D0 d hd) a) ∧
    (∀ (g : GammaKSub (hd := hd) ha hpos.out.ne' N) (x : domainPlusOpens (D0 d hd) a),
      g • x = x → g = 1) ∧
    GammaKSub (hd := hd) ha hpos.out.ne' N =
      GammaKAdelic (NumberField.RingOfIntegers ℚ) ha hpos.out.ne' N ∧
    ∃ F : Diffeomorph 𝓘(ℂ, TubeSpace (D0 d hd)) 𝓘(ℂ, TauCeti.SiegelUpperHalfSpace.Coordinates 2)
        (RohlfsData.Quot' (GammaKSub (hd := hd) ha hpos.out.ne' N) (domainPlusOpens (D0 d hd) a))
        (RohlfsData.Quot' (GammaNSub d hd.ne N) (TauCeti.SiegelUpperHalfSpace 2)) ω,
      F.toHomeomorph = descentHomeomorph ha hpos.out.ne' hsf.out (by have := hN.out; omega) ∧
      ∀ x, F (RohlfsData.qmk _ x) =
        RohlfsData.qmk (GammaNSub d hd.ne N) (periodBiholomorphPlus hd ha hpos.out x) :=
  ⟨inferInstance, fun _ _ h => gammaN_eq_one_of_smul_eq hd.ne hN.out h, inferInstance,
    fun _ _ h => gammaK_eq_one_of_smul_eq ha hpos.out.ne' hN.out h,
    GammaKSub_eq_adelic (NumberField.RingOfIntegers ℚ) ha hpos.out.ne' hsf.out
      (by have := hN.out; omega),
    descentBiholomorph ha hpos.out.ne' N, rfl, fun _ => rfl⟩

end Biholomorph

end RealLocus.GT

end

#print axioms RealLocus.GT.eq_one_of_isOfFinOrder_of_mem_GammaSp
#print axioms RealLocus.GT.discreteTopology_range_gammaNToGLSp
#print axioms RealLocus.GT.properlyDiscontinuousSMul_gammaN
#print axioms RealLocus.GT.gammaN_eq_one_of_smul_eq
#print axioms RealLocus.GT.isCancelSMul_gammaN
#print axioms RealLocus.GT.properlyDiscontinuousSMul_gammaK
#print axioms RealLocus.GT.isCancelSMul_gammaK
#print axioms RealLocus.GT.isManifold_quotN
#print axioms RealLocus.GT.isManifold_quotK
#print axioms RealLocus.GT.descentBiholomorph
#print axioms RealLocus.GT.toHomeomorph_descentBiholomorph
#print axioms RealLocus.GT.thm_gt_quotient
