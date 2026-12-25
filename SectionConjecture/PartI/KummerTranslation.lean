import SectionConjecture.PartI.DeckCentre
import SectionConjecture.PartI.KummerPairsPush
import SectionConjecture.PartI.RetainedComparison

/-!
# Translation on global Kummer pairs

Ingredients of `CoverTower.exists_isGlobalKummerPair_levelDeckV_single` (PartI/KummerDeck.lean;
draft §5, splitglobal.tex l.141–151: "Here we use Shapiro on the geometric group and Kummer theory
on the curve. [...] compatible with the deck action up to inversion"). Let `δ ∈ Gal(Ω/K̄ · F)`
lie over `t ∈ T/p^n`.

* `levelDeckHom_single_eq_smul`: translation by `t` on `ℤ/p^m[T/p^n](1)` is the action of
  `incl d` for any `d ∈ Δ` over `t`.
* `levelShapiro_levelDeckV_single`, `stabValue_levelDeckV_single`: under Shapiro, translation by
  `t` is conjugation by `δ`: `Sh(t v)(σ) = Sh(v)(δ σ δ⁻¹)`.
* `HasShapiroKummer.levelDeckV_single`: if `a` has the Kummer character `ζ_m^{Sh(v)}`, then
  `δ⁻¹ a` has the Kummer character `ζ_m^{Sh(t v)}`.
* `apply_mem_coverGeomField`, `exists_algEquiv_coverGeomField`: `δ` maps `K̄ · F_n` onto itself,
  as the preimage of `Δ_n` is normal in `Gal(Ω/K̄ · F)`.
* `CoverTower.map_abelSum_transport`: if `σ ∈ Gal(Ω/F)` moves the generic point of `C_{n,K̄}` by
  the automorphism `g`, then `σ⁻¹` moves the Abel–Jacobi sums of divisors of degree zero on
  `K̄ · F_n` by `g_*` (Kummer theory on the curve, l.141–151; `DeckCentre.lean`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.ContCohomology TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.AbelianVariety Standard.GeometricTower
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Shapiro

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (n m : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]

omit [CompactSpace D] [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] in
/-- **Translation is the action of `incl Δ`**: for `d ∈ Δ` over `t ∈ T/p^n`, translation by `t`
on `ℤ/p^m[T/p^n](1)` is the action of `incl d`, since `s(incl d) = (d̄, 1)` in `Γ = T ⋊ G` and
the twist `χ` is trivial on `incl Δ`. -/
theorem levelDeckHom_single_eq_smul {t : TLevel D (p ^ n)} {d : D}
    (hd : ((d : TopologicalAbelianization D) : TLevel D (p ^ n)) = t)
    (φ : LevelMod p s χ (gammaLevel ρ (p ^ n)) m) :
    levelDeckHom p s χ n m (MonoidAlgebra.single t 1) φ = OuterPullback.incl ρ d • φ := by
  subst hd
  funext y
  change levelRingAct ρ (ZMod (p ^ m)) (ZMod (p ^ m)) (p ^ n) (MonoidAlgebra.single _ 1)
      (LevelMod.toFun p s χ _ m φ) y = LevelMod.toFun p s χ _ m (OuterPullback.incl ρ d • φ) y
  rw [LevelMod.smul_apply, OuterPullback.proj_incl, map_one, Units.val_one, map_one, one_mul,
    levelRingAct, MonoidAlgebra.lift_single, one_smul, levelTransFun_apply,
    ← QuotientGroup.mk_inv, levelTransAct_mk]
  change _ = LevelMod.toFun p s χ _ m φ ((geomToGamma s d)⁻¹ • y)
  rw [geomToGamma_apply, map_inv]

variable [TotallyDisconnectedSpace (geomKernel ρ)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)))
  (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ gammaLevel ρ (p ^ n))

/-- **Shapiro and translation** (draft §5, splitglobal.tex l.141–143): for `d ∈ Δ` over
`t ∈ T/p^n`, the Shapiro character of `t v` at `u ∈ Δ_n` is that of `v` at
`incl(d) u incl(d)⁻¹`. For a cocycle `c`, both are `(incl(d) c(u))(1)`: by
`levelDeckHom_single_eq_smul`, and by the cocycle identity, as `Δ_n` fixes the origin. -/
theorem levelShapiro_levelDeckV_single {t : TLevel D (p ^ n)} {d : D}
    (hd : ((d : TopologicalAbelianization D) : TLevel D (p ^ n)) = t)
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V)
    (u u' : levelStab s (gammaLevel ρ (p ^ n)))
    (hu : ((u' : geomKernel ρ) : OuterPullback ρ) = OuterPullback.incl ρ d *
      ((u : geomKernel ρ) : OuterPullback ρ) * (OuterPullback.incl ρ d)⁻¹) :
    Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ _ m hρ hχ hq hHG
        (levelDeckV p s χ n m hρ hχ hq (MonoidAlgebra.single t 1) v)) u) =
      Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ _ m hρ hχ hq hHG v) u') := by
  have := LevelMod.continuousSMul p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq
  have := compactSpace_geomKernel ρ
  change H1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ (p ^ n)) m) at v
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    set e : Gamma ρ ⧸ gammaLevel ρ (p ^ n) := ((1 : Gamma ρ) : Gamma ρ ⧸ gammaLevel ρ (p ^ n))
    set x : geomKernel ρ := ⟨OuterPullback.incl ρ d, d, rfl⟩
    set c' : geomKernel ρ → LevelMod p s χ (gammaLevel ρ (p ^ n)) m := c.1
    have hc : ∀ a b, c' (a * b) = a • c' b + c' a := (mem_Z1_iff.mp c.2).2
    -- Elements of `Δ_n` fix the origin of `Γ/gammaLevel ρ (p^n)`.
    have hfix (w : levelStab s (gammaLevel ρ (p ^ n)))
        (φ : LevelMod p s χ (gammaLevel ρ (p ^ n)) m) :
        LevelMod.toFun p s χ _ m ((w : geomKernel ρ) • φ) e = LevelMod.toFun p s χ _ m φ e := by
      obtain ⟨⟨_, d', rfl⟩, hw⟩ := w
      change LevelMod.toFun p s χ _ m (OuterPullback.incl ρ d' • φ) e = _
      rw [LevelMod.smul_apply, OuterPullback.proj_incl, map_one, Units.val_one, map_one, one_mul,
        MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      congr 1
      rw [QuotientGroup.eq, inv_inv, mul_one]
      exact hw
    have h1 : c' 1 = 0 := by
      have h := hc 1 1
      rw [mul_one, one_smul] at h
      exact left_eq_add.mp h
    have h2 : x • c' x⁻¹ = -c' x := by
      have h := hc x x⁻¹
      rw [mul_inv_cancel, h1] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hu' : (u' : geomKernel ρ) = x * u * x⁻¹ := Subtype.ext hu
    have h3 : c' u' = (u' : geomKernel ρ) • -c' x + (x • c' u + c' x) := by
      rw [← h2, ← mul_smul, hu', inv_mul_cancel_right, hc, hc]
    change Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ _ m hρ hχ hq hHG
      (explicitCoeff1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ (p ^ n)) m)
        (levelDeckHom p s χ n m (MonoidAlgebra.single t 1)) continuous_of_discreteTopology
        (c : H1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ (p ^ n)) m)))) u) = _
    rw [explicitCoeff1_mk, levelShapiro_mk, levelShapiro_mk]
    change LevelMod.toFun p s χ _ m (levelDeckHom p s χ n m (MonoidAlgebra.single t 1) (c' u)) e =
      LevelMod.toFun p s χ _ m (c' u') e
    rw [levelDeckHom_single_eq_smul p s χ n m hd, h3]
    change LevelMod.toFun p s χ _ m (x • c' u) e =
      LevelMod.toFun p s χ _ m ((u' : geomKernel ρ) • -c' x) e +
        (LevelMod.toFun p s χ _ m (x • c' u) e + LevelMod.toFun p s χ _ m (c' x) e)
    rw [hfix]
    change _ = -LevelMod.toFun p s χ _ m (c' x) e + _
    abel

end Shapiro

section Conjugation

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} (n : ℕ)

/-- **`Gal(Ω/K̄ · F)` normalises the preimage of `Δ_n`**, as `Δ_n` is normal in `Δ`: it is the
preimage of a subgroup of the abelian group `T`. -/
theorem mul_mul_inv_mem_geomPreimage {δ σ : Gal(Ω F/F)} (hδ : δ ∈ (res K F).ker)
    (hσ : σ ∈ geomPreimage K F p (geomTateLevel K F p n)) :
    δ * σ * δ⁻¹ ∈ geomPreimage K F p (geomTateLevel K F p n) := by
  obtain ⟨hσ₀, hσ₁⟩ := (mem_geomPreimage _).mp hσ
  have hker : δ * σ * δ⁻¹ ∈ (res K F).ker := mul_mem (mul_mem hδ hσ₀) (inv_mem hδ)
  refine (mem_geomPreimage _).mpr ⟨hker, ?_⟩
  have he : (⟨δ * σ * δ⁻¹, hker⟩ : (res K F).ker) = ⟨δ, hδ⟩ * ⟨σ, hσ₀⟩ * ⟨δ, hδ⟩⁻¹ := rfl
  have hN : (geomTateLevel K F p n).Normal := (Subgroup.normal_of_isMulCommutative _).comap _
  rw [he, map_mul, map_mul, map_inv]
  exact hN.conj_mem _ hσ₁ _

/-- `Gal(Ω/K̄ · F)` normalises the preimage of the stabilizer of the level `T/p^n`, which is
`Δ_n` (`geomStab_gammaLevel`). -/
theorem mul_mul_inv_mem_geomPreimage_geomStab {G : Type} [Group G] [TopologicalSpace G]
    {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) {δ σ : Gal(Ω F/F)}
    (hδ : δ ∈ (res K F).ker) (hσ : σ ∈ geomPreimage K F p (geomStab s (gammaLevel ρ (p ^ n)))) :
    δ * σ * δ⁻¹ ∈ geomPreimage K F p (geomStab s (gammaLevel ρ (p ^ n))) := by
  rw [geomStab_gammaLevel] at hσ ⊢
  exact mul_mul_inv_mem_geomPreimage n hδ hσ

end Conjugation

section Kummer

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)
  {n : ℕ} [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
  (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)))

/-- **Translation is conjugation on Shapiro characters**: for `δ ∈ Gal(Ω/K̄ · F)` over
`t ∈ T/p^n` and `σ ∈ Gal(Ω/K̄ · F_n)`, `Sh(t v)(σ) = Sh(v)(δ σ δ⁻¹)`
(`levelShapiro_levelDeckV_single`). -/
theorem stabValue_levelDeckV_single {m : ℕ} {t : TLevel (GeomProP K F p) (p ^ n)}
    {δ : Gal(Ω F/F)} (hδ : δ ∈ (res K F).ker)
    (ht : ((project K F p ⟨δ, hδ⟩ : GeomTate K F p) : TLevel (GeomProP K F p) (p ^ n)) = t)
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V) {σ : Gal(Ω F/F)}
    (hσ : σ ∈ geomPreimage K F p (geomStab s (gammaLevel ρ (p ^ n)))) :
    stabValue s χ hD hρ hχ _ hq (inr_mem_gammaLevel n) m
        (levelDeckV p s χ n m hρ hχ hq (MonoidAlgebra.single t 1) v) σ hσ =
      stabValue s χ hD hρ hχ _ hq (inr_mem_gammaLevel n) m v (δ * σ * δ⁻¹)
        (mul_mul_inv_mem_geomPreimage_geomStab n s hδ hσ) := by
  have := totallyDisconnectedSpace_geomKernel ρ hD
  unfold stabValue
  refine levelShapiro_levelDeckV_single p s χ n m hρ hχ hq (inr_mem_gammaLevel n) ht v _ _ ?_
  change OuterPullback.incl ρ (project K F p ⟨δ * σ * δ⁻¹, _⟩) = _
  rw [show (⟨δ * σ * δ⁻¹, _⟩ : (res K F).ker) =
      ⟨δ, hδ⟩ * ⟨σ, geomPreimage_le_ker_res _ hσ⟩ * ⟨δ, hδ⟩⁻¹ from rfl,
    map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  rfl

/-- **Kummer theory and translation**: for `δ ∈ Gal(Ω/K̄ · F)` over `t ∈ T/p^n`, if `a` has the
Kummer character `ζ_m^{Sh(v)}` on `Gal(Ω/K̄ · F_n)`, then `δ⁻¹ a` has the Kummer character
`ζ_m^{Sh(t v)}`. For a `p^m`-th root `α` of `δ⁻¹ a`, `σ α = δ⁻¹ ((δ σ δ⁻¹) (δ α))`, `δ⁻¹` fixes
the roots of unity, and `Sh(t v)(σ) = Sh(v)(δ σ δ⁻¹)` (`stabValue_levelDeckV_single`); compare
`Standard.KummerFixing.coe_kummerChar_conj`. -/
theorem HasShapiroKummer.levelDeckV_single {m : ℕ} {t : TLevel (GeomProP K F p) (p ^ n)}
    {δ : Gal(Ω F/F)} (hδ : δ ∈ (res K F).ker)
    (ht : ((project K F p ⟨δ, hδ⟩ : GeomTate K F p) : TLevel (GeomProP K F p) (p ^ n)) = t)
    (ζ : ℕ → Ω F) (hζ : ζ m ^ (p ^ m) = 1)
    {v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V} {a : Ω F}
    (ha : HasShapiroKummer s χ hD hρ hχ _ hq (inr_mem_gammaLevel n) ζ m v a) :
    HasShapiroKummer s χ hD hρ hχ _ hq (inr_mem_gammaLevel n) ζ m
      (levelDeckV p s χ n m hρ hχ hq (MonoidAlgebra.single t 1) v) (δ⁻¹ a) := by
  intro α hα σ hσ
  have hinv (z : Ω F) : δ⁻¹ (δ z) = z := by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hβ : (δ α) ^ (p ^ m) = a := by
    rw [← map_pow, hα, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have h1 := ha (δ α) hβ (δ * σ * δ⁻¹) (mul_mul_inv_mem_geomPreimage_geomStab n s hδ hσ)
  have h2 : σ α = δ⁻¹ ((δ * σ * δ⁻¹) (δ α)) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hinv, hinv]
  have hζδ : δ⁻¹ (ζ m) = ζ m :=
    (Standard.mem_ker_res_iff K F δ⁻¹).mp (inv_mem hδ) (ζ m)
      ⟨Polynomial.X ^ (p ^ m) - Polynomial.C 1,
        Polynomial.X_pow_sub_C_ne_zero (pow_pos (Fact.out : p.Prime).pos m) 1, by simp [hζ]⟩
  rw [h2, h1, map_mul, map_pow, hζδ, hinv, stabValue_levelDeckV_single s χ hD hρ hχ hq hδ ht]

end Kummer

section Field

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {p : ℕ} [Fact p.Prime]
  (hF : IsCurveFunctionField K F) {f : GK K F → Pi1 K F} (hcont : Continuous f)
  (hres : ∀ g, pi1Res K F (f g) = g) {n : ℕ}
  (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)

include hF hcont hres hab in
/-- **`Gal(Ω/K̄ · F)` maps `K̄ · F_n` into itself**: `K̄ · F_n` is the fixed field of the preimage
of `Δ_n` (`coverGeomFieldF_eq`, `levelField_geomTateLevel`), which `Gal(Ω/K̄ · F)` normalises
(`mul_mul_inv_mem_geomPreimage`). -/
theorem apply_mem_coverGeomField {δ : Gal(Ω F/F)} (hδ : δ ∈ (res K F).ker) {x : Ω F}
    (hx : x ∈ coverGeomField f p n) : δ x ∈ coverGeomField f p n := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hL (y : Ω F) : y ∈ coverGeomField f p n ↔ y ∈ levelField (geomTateLevel K F p n) := by
    rw [levelField_geomTateLevel p hF f hcont hres n hab, ← coverGeomFieldF_eq]
    rfl
  rw [hL] at hx ⊢
  refine (IntermediateField.mem_fixedField_iff _ _).mpr fun g hg ↦ ?_
  have hg' := mul_mul_inv_mem_geomPreimage n (inv_mem hδ) hg
  rw [inv_inv] at hg'
  have h := (IntermediateField.mem_fixedField_iff _ _).mp hx _ hg'
  calc g (δ x) = δ ((δ⁻¹ * g * δ) x) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply δ, mul_inv_cancel,
          AlgEquiv.one_apply]
    _ = δ x := by rw [h]

include hF hcont hres hab in
/-- **The restriction of `δ ∈ Gal(Ω/K̄ · F)` to `K̄ · F_n`**, a `K̄`-automorphism
(`apply_mem_coverGeomField`). -/
theorem exists_algEquiv_coverGeomField {δ : Gal(Ω F/F)} (hδ : δ ∈ (res K F).ker) :
    ∃ φ : coverGeomField f p n ≃ₐ[Kbar K F] coverGeomField f p n, ∀ z, (φ z : Ω F) = δ z := by
  have hinv (z : Ω F) : δ⁻¹ (δ z) = z := by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hinv' (z : Ω F) : δ (δ⁻¹ z) = z := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  refine ⟨{ toFun := fun z ↦ ⟨δ z, apply_mem_coverGeomField hF hcont hres hab hδ z.2⟩
            invFun := fun z ↦ ⟨δ⁻¹ z, apply_mem_coverGeomField hF hcont hres hab (inv_mem hδ) z.2⟩
            left_inv := fun z ↦ Subtype.ext (hinv z)
            right_inv := fun z ↦ Subtype.ext (hinv' z)
            map_mul' := fun x y ↦ Subtype.ext (map_mul δ (x : Ω F) y)
            map_add' := fun x y ↦ Subtype.ext (map_add δ (x : Ω F) y)
            commutes' := fun c ↦ Subtype.ext ?_ }, fun z ↦ rfl⟩
  change δ (c : Ω F) = (c : Ω F)
  rw [← res_apply_coe, MonoidHom.mem_ker.mp hδ, AlgEquiv.one_apply]

end Field

section Abel

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p) (ι : Kbar K F ≃ₐ[K] k̄ K)
  (hE : ∀ n, IsCurveFunctionField K (coverField f p n))

/-- **Deck transformations move the Abel–Jacobi sums of `K̄ · F_n`** (draft §5, splitglobal.tex
l.141–151: "Kummer theory on the curve", "compatible with the deck action up to inversion"). Let
`σ ∈ Gal(Ω/F)` move the generic point `Spec Ω → C_{n,K̄}` (as in `CoverTower.IsDeckLevel`) by an
automorphism `g` of `C_{n,K̄}`, and let `φ` be the action of `σ⁻¹` on `K̄ · F_n`. Then
`ι(Σ φ D) = g_* ι(Σ D)` for every divisor `D` of `K̄ · F_n` of degree zero, where `g_*` is the
pushforward on `J_n` (`SmoothProjCurve.AbelJacobiSystem.autAction`).

Proof sketch. The generic point identifies `K̄ · F_n` with the function field of `C_{n,K̄}`, and
`σ` with the pullback `g^*` of functions. So `φ = (g⁻¹)^*` maps the local ring of `C_{n,K̄}` at a
point `P` onto that at `g(P)`, and the place `φ R` is centred at `g(P_R)`
(`ConstantExtension.tensorCentre`; R. Hartshorne, *Algebraic geometry*, GTM 52, Springer, 1977,
Chapter I, Corollary 6.12). By the defining property of `g_*`
(`SmoothProjCurve.AbelJacobiSystem.abelJacobi_pushforwardAt`), `AJ(g(P)) = g_*(AJ(P)) + c` with
`c` independent of `P`, and `c` drops out of the sums over divisors of degree zero
(`abelSum_transport_add`).

Proof: from `CoverTower.map_coverAbel_equivOfRingEquiv` and `abelSum_transport_add`. -/
theorem CoverTower.map_abelSum_transport (n : ℕ) {σ : Gal(Ω F/F)}
    {g : Aut ((𝒞.C n).baseChange (k̄ K))}
    (hg : baseChangePoint ((Kbar K F).val.comp ι.symm.toAlgHom)
        (SAV.specMap ((σ.restrictScalars K).toAlgHom) ≫
          SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) =
      baseChangePoint ((Kbar K F).val.comp ι.symm.toAlgHom)
          (SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) ≫ g.hom.left)
    (φ : coverGeomField f p n ≃ₐ[Kbar K F] coverGeomField f p n) (hφ : ∀ z, (φ z : Ω F) = σ⁻¹ z)
    (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) (hD : TauCeti.Divisor.degree D = 0) :
    (ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n)
        (AbelKummer.transport (RingEquiv.refl (Kbar K F)) φ.toRingEquiv (fun c ↦ φ.commutes c)
          D)) =
      AbelianVariety.endPointHom (𝒞.𝒥 n).J (End.toHom ((𝒞.𝒥 n).autAction (k̄ K) (𝒞.c₀ n) g))
        ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D)) := by
  have hL := isFunctionField_coverGeomField (hE n)
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨q, hq⟩ := (𝒞.C n).exists_rationalPointOfSpec_eq (𝒞.c₀ n ≫ g.hom)
  rw [map_abelSum, map_abelSum, abelSum_transport_add (RingEquiv.refl _) φ.toRingEquiv
    (fun c ↦ φ.commutes c) (fun R ↦ R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL)
    (fun R ↦ (ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (coverAbel 𝒞 ι hE n R)) _ _
    (𝒞.map_coverAbel_equivOfRingEquiv ι hE n hg φ hφ hq) D, hD, zero_smul, add_zero]

end Abel

end SectionConjecture
