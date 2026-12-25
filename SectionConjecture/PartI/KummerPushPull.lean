import SectionConjecture.PartI.CoordEndo
import SectionConjecture.PartI.KummerDeck
import SectionConjecture.PartI.KummerPairsPush
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange

/-!
# The push-pull `N_W` on local Kummer pairs

Ingredients of `IsLocalKummerPair.pushPull` (`KummerGraphGeom.lean`; draft §5, splitglobal.tex
l.174–183; splitlocal.tex l.58–70, eq:smallE). There `N_W` is the pushforward from the local level
`H = (p^b L + p^n T) ⋊ G` to `H' = (p^{b-1} W + p^b L + p^n T) ⋊ G` followed by the pullback
(`levelEdgeCoeffsPushPull`), and it acts on the partners of local Kummer pairs as the sum of the
deck transformations `[p^{b-1} w]` of `Z_n`.

* `toFun_cocycle_conj`, `levelShapiro_pushPull` and `stabValue_pushPull`: under Shapiro, `N_W` is
  the sum of the conjugations by representatives `δ` of `Δ_{H'}/Δ_H`,
  `Sh(N_W u)(σ) = Σ_δ Sh(u)(δ⁻¹ σ δ)` (`sum_quotient_levelStabRel`).
* `HasShapiroKummer.prod_conj` and `HasShapiroKummer.pushPull`: so if `a` has the Kummer character
  `ζ^{Sh(u)}`, then `∏_δ δ a` has the Kummer character `ζ^{Sh(N_W u)}`.
* `apply_mem_coverGeomField`, `apply_mem_levelCoverField`: `Gal(Ω/K̄ · F)` preserves `K̄ · F_n` and
  `B_U` for normal `U`, such as `Δ_H` (`geomStab_normal`); `zsmul_divisorRestrict_sum_transport`:
  so the norm equation `p^m N(D) = div a` passes to `(Σ_δ δ D, ∏_δ δ a)`.
* `sum_quotient_levelStabRel_eq_finsum`: under `θ`, `Δ_{H'}/Δ_H` is the image of `p^{b-1} W'` in
  `T_{b,n}` (eq:smallE).
* `AbelianVariety.baseChangePointEquiv_symm_map_pointHom`: an endomorphism and its base change
  agree on points.

Stated with `sorry`:
* `CoverTower.exists_abelSum_transport_eq_endPointHom`: the Abel–Jacobi sum of `δ D` is the
  pushforward of that of `D` along the deck transformation of `δ`, up to a sign.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.ContCohomology
  Standard.GeometricTower Foundations.HochschildSerre
open scoped Semidirect Pointwise

local notation "k̄" => AlgebraicClosure

/-! ### Shapiro and the push-pull -/

section Shapiro

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (s : AbelianSplitting ρ)

omit [IsTopologicalGroup G] in
/-- The images in `Γ` of two elements of `incl Δ` commute: they lie in the commutative `T`
(`geomToGamma_apply`). -/
theorem toGammaHom_mul_comm_of_mem_geomKernel {x y : OuterPullback ρ} (hx : x ∈ geomKernel ρ)
    (hy : y ∈ geomKernel ρ) :
    AbelianSplitting.toGammaHom ρ s x * AbelianSplitting.toGammaHom ρ s y =
      AbelianSplitting.toGammaHom ρ s y * AbelianSplitting.toGammaHom ρ s x := by
  obtain ⟨d, rfl⟩ := hx
  obtain ⟨e, rfl⟩ := hy
  change geomToGamma s d * geomToGamma s e = geomToGamma s e * geomToGamma s d
  rw [geomToGamma_apply, geomToGamma_apply, ← map_mul, ← map_mul, mul_comm]

omit [IsTopologicalGroup G] in
/-- Conjugation by `d ∈ incl Δ` preserves the Shapiro stabilizer `Δ_H`: `s(d⁻¹ σ d) = s(σ)`. -/
theorem conj_mem_levelStab {H : Subgroup (Gamma ρ)} (d : geomKernel ρ) {σ : geomKernel ρ}
    (hσ : σ ∈ levelStab s H) : d⁻¹ * σ * d ∈ levelStab s H := by
  rw [mem_levelStab] at hσ ⊢
  have hc := toGammaHom_mul_comm_of_mem_geomKernel s d.2 σ.2
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv, mul_assoc,
    ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
  exact hσ

variable (p : ℕ) [Fact p.Prime] (χ : G →* ℤ_[p]ˣ) {H : Subgroup (Gamma ρ)} (m : ℕ)

omit [IsTopologicalGroup G] in
/-- `incl Δ` acts on `ℤ/p^m[Γ/H](1)` by translation: the twist `χ` is trivial on it. -/
theorem toFun_smul_of_mem_geomKernel (x : geomKernel ρ) (φ : LevelMod p s χ H m)
    (y : Gamma ρ ⧸ H) :
    LevelMod.toFun p s χ H m (x • φ) y =
      LevelMod.toFun p s χ H m φ ((AbelianSplitting.toGammaHom ρ s x)⁻¹ • y) := by
  change LevelMod.toFun p s χ H m ((x : OuterPullback ρ) • φ) y = _
  rw [LevelMod.smul_apply, proj_eq_one_of_mem_geomKernel, map_one, Units.val_one, map_one,
    one_mul]

omit [IsTopologicalGroup G] in
/-- **A cocycle at a conjugate**: for a cocycle `c` of `incl Δ` with values in `ℤ/p^m[Γ/H](1)`,
`d ∈ incl Δ` and `σ ∈ Δ_H`, `c(d⁻¹ σ d)` at the origin is `c(σ)` at `s(d) H`. The cocycle rule
gives `c(d⁻¹ σ d) = d⁻¹ • (c(σ) + σ • c(d) - c(d))`, and `σ` fixes `s(d) H` since `s(σ) ∈ H`
commutes with `s(d)`. -/
theorem toFun_cocycle_conj (c : Z1 (geomKernel ρ) (LevelMod p s χ H m)) (d : geomKernel ρ)
    {σ : geomKernel ρ} (hσ : σ ∈ levelStab s H) :
    LevelMod.toFun p s χ H m ((c : geomKernel ρ → LevelMod p s χ H m) (d⁻¹ * σ * d))
        ((1 : Gamma ρ) : Gamma ρ ⧸ H) =
      LevelMod.toFun p s χ H m ((c : geomKernel ρ → LevelMod p s χ H m) σ)
        ((AbelianSplitting.toGammaHom ρ s d : Gamma ρ) : Gamma ρ ⧸ H) := by
  have hc : ∀ g h : geomKernel ρ, (c : geomKernel ρ → LevelMod p s χ H m) (g * h) =
      g • (c : geomKernel ρ → LevelMod p s χ H m) h + (c : geomKernel ρ → LevelMod p s χ H m) g :=
    (mem_Z1_iff.mp c.2).2
  have hinv := map_inv_of_mem_Z1 c.2 d⁻¹
  rw [inv_inv] at hinv
  have hcd : (c : geomKernel ρ → LevelMod p s χ H m) d⁻¹ =
      -(d⁻¹ • (c : geomKernel ρ → LevelMod p s χ H m) d) := by
    rw [hinv, neg_neg]
  have hσ' : AbelianSplitting.toGammaHom ρ s (σ : OuterPullback ρ) ∈ H := hσ
  have hcomm := toGammaHom_mul_comm_of_mem_geomKernel s d.2 σ.2
  have hpt : ((AbelianSplitting.toGammaHom ρ s ((d⁻¹ * σ : geomKernel ρ) : OuterPullback ρ))⁻¹ •
      ((1 : Gamma ρ) : Gamma ρ ⧸ H)) =
      ((AbelianSplitting.toGammaHom ρ s d : Gamma ρ) : Gamma ρ ⧸ H) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, inv_inv,
      Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_assoc, ← hcomm, ← mul_assoc,
      inv_mul_cancel, one_mul]
    exact hσ'
  have hpt' : ((AbelianSplitting.toGammaHom ρ s ((d⁻¹ : geomKernel ρ) : OuterPullback ρ))⁻¹ •
      ((1 : Gamma ρ) : Gamma ρ ⧸ H)) =
      ((AbelianSplitting.toGammaHom ρ s d : Gamma ρ) : Gamma ρ ⧸ H) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, Subgroup.coe_inv, map_inv, inv_inv]
  rw [hc, hc, hcd]
  change LevelMod.toFun p s χ H m ((d⁻¹ * σ) • (c : geomKernel ρ → LevelMod p s χ H m) d) _ +
      (LevelMod.toFun p s χ H m (d⁻¹ • (c : geomKernel ρ → LevelMod p s χ H m) σ) _ +
        -LevelMod.toFun p s χ H m (d⁻¹ • (c : geomKernel ρ → LevelMod p s χ H m) d) _) = _
  rw [toFun_smul_of_mem_geomKernel, toFun_smul_of_mem_geomKernel, toFun_smul_of_mem_geomKernel,
    hpt, hpt']
  abel

variable [CompactSpace D] [TotallyDisconnectedSpace (geomKernel ρ)] {H' : Subgroup (Gamma ρ)}
  (h : H ≤ H') [Finite (Gamma ρ ⧸ H)] [Finite (Gamma ρ ⧸ H')] (hρ : Continuous ρ)
  (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))
  (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)

omit [Finite (Gamma ρ ⧸ H')] in
/-- **Shapiro of the push-pull** (draft §5, splitglobal.tex l.176–178, "The coefficient map
`π_{n,*}` corresponds to norm on the geometric middle group by trace in Shapiro"): for `H ≤ H'`,
the Shapiro character of `N v`, for `N` the pushforward to `Γ/H'` followed by the pullback
(`levelEdgeCoeffsPushPull`), is `σ ↦ Σ_x Sh(v)(x⁻¹ σ x)` over representatives `x` of
`Δ_{H'}/Δ_H`. At the origin, `N` sums over the fibre of `Γ/H → Γ/H'`, which is
`{s(x) H}` (`sum_quotient_levelStabRel`), and `c(σ)(s(x) H) = c(x⁻¹ σ x)(H)`
(`toFun_cocycle_conj`). -/
theorem levelShapiro_pushPull [Fintype (levelStab s H' ⧸ levelStabRel (H := H) (H' := H') s)]
    (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) (σ : levelStab s H) :
    Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG
        ((levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).u v)) σ) =
      ∑ x : levelStab s H' ⧸ levelStabRel (H := H) (H' := H') s,
        Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG v)
          ⟨((x.out : levelStab s H') : geomKernel ρ)⁻¹ * (σ : geomKernel ρ) *
            ((x.out : levelStab s H') : geomKernel ρ), conj_mem_levelStab s _ σ.2⟩) := by
  have := LevelMod.continuousSMul p s χ H m hρ hχ hH
  have := compactSpace_geomKernel ρ
  have : (levelStabRel (H := H) (H' := H') s).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  change H1 (geomKernel ρ) (LevelMod p s χ H m) at v
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    classical
    change Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG
      (explicitCoeff1 (geomKernel ρ) (LevelMod p s χ H m)
        (restrictHom (geomKernel ρ) ((levelModPullHom p s χ m h).comp (levelModPushHom p s χ m h)))
        continuous_of_discreteTopology (c : H1 (geomKernel ρ) (LevelMod p s χ H m)))) σ) = _
    rw [explicitCoeff1_mk, levelShapiro_mk]
    change fiberSum p m h (LevelMod.toFun p s χ H m
        ((c : geomKernel ρ → LevelMod p s χ H m) (σ : geomKernel ρ)))
        (Subgroup.quotientMapOfLE h ((1 : Gamma ρ) : Gamma ρ ⧸ H)) = _
    rw [Subgroup.quotientMapOfLE_apply_mk, fiberSum_apply,
      ← sum_quotient_levelStabRel (p := p) (s := s) (m := m) (h := h) (hHG := hHG)]
    refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun x _ ↦ ?_
    rw [levelShapiro_mk, toFun_cocycle_conj s p χ m c _ σ.2]

end Shapiro

/-! ### Conjugation by `Gal(Ω/K̄ · F)` and Kummer characters -/

section Galois

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ}

/-- Conjugation by `δ ∈ Gal(Ω/K̄ · F)` preserves the preimage `Gal(Ω/L_U)` of a normal subgroup
`U` of `Δ`, as `project` is a homomorphism. -/
theorem conj_mem_geomPreimage_of_normal {U : Subgroup (GeomProP K F p)} (hU : U.Normal)
    {δ : Gal(Ω F/F)} (hδ : δ ∈ (res K F).ker) {σ : Gal(Ω F/F)}
    (hσ : σ ∈ geomPreimage K F p U) : δ⁻¹ * σ * δ ∈ geomPreimage K F p U := by
  obtain ⟨hσ₀, hσU⟩ := (mem_geomPreimage U).mp hσ
  refine (mem_geomPreimage U).mpr ⟨mul_mem (mul_mem (inv_mem hδ) hσ₀) hδ, ?_⟩
  have he : (⟨δ⁻¹ * σ * δ, mul_mem (mul_mem (inv_mem hδ) hσ₀) hδ⟩ : (res K F).ker) =
      (⟨δ, hδ⟩ : (res K F).ker)⁻¹ * ⟨σ, hσ₀⟩ * ⟨δ, hδ⟩ := rfl
  rw [he, map_mul, map_mul, map_inv]
  exact hU.conj_mem' _ hσU _

variable {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* ContinuousOut (GeomProP K F p)}
  (s : AbelianSplitting ρ)

/-- **`Δ_H` is normal in `Δ`**: it is the preimage of `H` under `d ↦ s(incl d) = (d̄, 1)`, whose
image `T` is commutative. -/
theorem geomStab_normal (H : Subgroup (Gamma ρ)) : (geomStab s H).Normal := by
  refine ⟨fun d hd e ↦ ?_⟩
  have hd' : geomToGamma s d ∈ H := hd
  have hc := toGammaHom_mul_comm_of_mem_geomKernel s (x := OuterPullback.incl ρ e)
    (y := OuterPullback.incl ρ d) ⟨e, rfl⟩ ⟨d, rfl⟩
  change geomToGamma s (e * d * e⁻¹) ∈ H
  rw [map_mul, map_mul, map_inv]
  change AbelianSplitting.toGammaHom ρ s (OuterPullback.incl ρ e) *
    AbelianSplitting.toGammaHom ρ s (OuterPullback.incl ρ d) *
    (AbelianSplitting.toGammaHom ρ s (OuterPullback.incl ρ e))⁻¹ ∈ H
  rw [hc, mul_inv_cancel_right]
  exact hd'

/-- Conjugation by `δ ∈ Gal(Ω/K̄ · F)` preserves `Gal(Ω/L_{Δ_H})` (`geomStab_normal`). -/
theorem conj_mem_geomPreimage_geomStab {H : Subgroup (Gamma ρ)} {δ : Gal(Ω F/F)}
    (hδ : δ ∈ (res K F).ker) {σ : Gal(Ω F/F)} (hσ : σ ∈ geomPreimage K F p (geomStab s H)) :
    δ⁻¹ * σ * δ ∈ geomPreimage K F p (geomStab s H) :=
  conj_mem_geomPreimage_of_normal (geomStab_normal s H) hδ hσ

variable [CharZero F] [Fact p.Prime] [IsTopologicalGroup G] (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)
  {H : Subgroup (Gamma ρ)} [Finite (Gamma ρ ⧸ H)] (hH : IsOpen (H : Set (Gamma ρ)))
  (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)

/-- **Shapiro of the push-pull, on `Gal(Ω/L_{Δ_H})`** (draft §5, splitglobal.tex l.174–183): if
`δ_x ∈ Gal(Ω/K̄ · F)` lifts the representative `x.out` of each `x ∈ Δ_{H'}/Δ_H`, then
`Sh(N v)(σ) = Σ_x Sh(v)(δ_x⁻¹ σ δ_x)` (`levelShapiro_pushPull`). -/
theorem stabValue_pushPull {H' : Subgroup (Gamma ρ)} (h : H ≤ H')
    [Fintype (levelStab s H' ⧸ levelStabRel (H := H) (H' := H') s)] (m : ℕ)
    (δ : levelStab s H' ⧸ levelStabRel (H := H) (H' := H') s → (res K F).ker)
    (hδ : ∀ x, inclK (project K F p (δ x)) = ((x.out : levelStab s H') : geomKernel ρ))
    (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) {σ : Gal(Ω F/F)}
    (hσ : σ ∈ geomPreimage K F p (geomStab s H)) :
    stabValue s χ hD hρ hχ H hH hHG m ((levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).u v) σ hσ =
      ∑ x, stabValue s χ hD hρ hχ H hH hHG m v ((δ x : Gal(Ω F/F))⁻¹ * σ * δ x)
        (conj_mem_geomPreimage_geomStab s (δ x).2 hσ) := by
  have := totallyDisconnectedSpace_geomKernel ρ hD
  unfold stabValue
  rw [levelShapiro_pushPull s p χ m h hρ hχ hH hHG]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine congrArg (fun u ↦ Multiplicative.toAdd (Additive.toMul
    (levelShapiro p s χ H m hρ hχ hH hHG v) u)) (Subtype.ext ?_)
  have he : (⟨(δ x : Gal(Ω F/F))⁻¹ * σ * δ x,
      geomPreimage_le_ker_res _ (conj_mem_geomPreimage_geomStab s (δ x).2 hσ)⟩ :
        (res K F).ker) = (δ x)⁻¹ * ⟨σ, geomPreimage_le_ker_res _ hσ⟩ * δ x := rfl
  change ((x.out : levelStab s H') : geomKernel ρ)⁻¹ *
      inclK (project K F p ⟨σ, geomPreimage_le_ker_res _ hσ⟩) *
      ((x.out : levelStab s H') : geomKernel ρ) =
    inclK (project K F p ⟨(δ x : Gal(Ω F/F))⁻¹ * σ * δ x,
      geomPreimage_le_ker_res _ (conj_mem_geomPreimage_geomStab s (δ x).2 hσ)⟩)
  rw [he]
  simp only [map_mul, map_inv, hδ]

/-- **Kummer characters of products of conjugates**: if `a ≠ 0` has the Kummer character
`ζ_m^{Sh(u)}` on `Gal(Ω/L_{Δ_H})` (`HasShapiroKummer`), and `Sh(u')(σ) = Σ_i Sh(u)(δ_i⁻¹ σ δ_i)`
for elements `δ_i ∈ Gal(Ω/K̄ · F)`, then `∏_i δ_i a` has the Kummer character `ζ_m^{Sh(u')}`. For
a `p^m`-th root `α` of `a`, `σ (δ_i α) = δ_i (δ_i⁻¹ σ δ_i α)`, and `δ_i` fixes the roots of
unity. -/
theorem HasShapiroKummer.prod_conj {ι : Type*} [Fintype ι] (δ : ι → (res K F).ker)
    (ζ : ℕ → Ω F) {m : ℕ} (hζ : ζ m ^ p ^ m = 1)
    {u u' : (levelEdgeCoeffs p s χ H m hρ hχ hH).V} {a : Ω F} (ha0 : a ≠ 0)
    (ha : HasShapiroKummer s χ hD hρ hχ H hH hHG ζ m u a)
    (hu' : ∀ (σ : Gal(Ω F/F)) (hσ : σ ∈ geomPreimage K F p (geomStab s H)),
      stabValue s χ hD hρ hχ H hH hHG m u' σ hσ =
        ∑ i, stabValue s χ hD hρ hχ H hH hHG m u ((δ i : Gal(Ω F/F))⁻¹ * σ * δ i)
          (conj_mem_geomPreimage_geomStab s (δ i).2 hσ)) :
    HasShapiroKummer s χ hD hρ hχ H hH hHG ζ m u' (∏ i, (δ i : Gal(Ω F/F)) a) := by
  intro β hβ σ hσ
  have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a hp
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact ha0 (by rw [← hα, zero_pow hp.ne'])
  set γ : Ω F := ∏ i, (δ i : Gal(Ω F/F)) α with hγdef
  have hγ0 : γ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (map_ne_zero _).mpr hα0
  have hγ : γ ^ p ^ m = ∏ i, (δ i : Gal(Ω F/F)) a := by
    rw [hγdef, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← map_pow, hα]
  have hξ : (β / γ) ^ p ^ m = 1 := by
    rw [div_pow, hβ, ← hγ, div_self (pow_ne_zero _ hγ0)]
  have hσξ := apply_eq_of_mem_ker_res_of_pow_eq_one (geomPreimage_le_ker_res _ hσ) hp hξ
  have hσγ : σ γ = (∏ i, ζ m ^ (stabValue s χ hD hρ hχ H hH hHG m u
      ((δ i : Gal(Ω F/F))⁻¹ * σ * δ i) (conj_mem_geomPreimage_geomStab s (δ i).2 hσ)).val) * γ := by
    rw [hγdef, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 := ha α hα _ (conj_mem_geomPreimage_geomStab s (δ i).2 hσ)
    have h2 : σ ((δ i : Gal(Ω F/F)) α) =
        (δ i : Gal(Ω F/F)) (((δ i : Gal(Ω F/F))⁻¹ * σ * δ i) α) := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply (δ i : Gal(Ω F/F)),
        mul_inv_cancel, AlgEquiv.one_apply]
    rw [h2, h1, map_mul, map_pow, apply_eq_of_mem_ker_res_of_pow_eq_one (δ i).2 hp hζ]
  have hz : ∀ e : ι → ZMod (p ^ m), ζ m ^ (∑ i, e i).val = ∏ i, ζ m ^ (e i).val := fun e ↦ by
    have h1 := congrArg (fun x : (Ω F)ˣ ↦ (x : Ω F))
      (map_prod (zpowHom (ζ m) hζ) (fun i ↦ Multiplicative.ofAdd (e i)) Finset.univ)
    simp only [← ofAdd_sum, coe_zpowHom, toAdd_ofAdd, Units.coe_prod] at h1
    exact h1
  have hβγ : β = β / γ * γ := (div_mul_cancel₀ β hγ0).symm
  rw [hβγ, map_mul, hσξ, hσγ, hu' σ hσ, hz]
  ring

/-- **`N_W` on Kummer characters** (draft §5, splitglobal.tex l.174–183): if `a ∈ Eˣ` has the
Kummer character `ζ_m^{Sh(u)}`, and `δ_x ∈ Gal(Ω/K̄ · F)` lifts the representative `x.out` of each
`x ∈ Δ_{H'}/Δ_H` and acts on `E` as `τ_x`, then `∏_x δ_x a` has the Kummer character
`ζ_m^{Sh(N u)}` for the push-pull `N` (`stabValue_pushPull`, `HasShapiroKummer.prod_conj`). -/
theorem HasShapiroKummer.pushPull {H' : Subgroup (Gamma ρ)} (h : H ≤ H')
    [Fintype (levelStab s H' ⧸ levelStabRel (H := H) (H' := H') s)]
    (δ : levelStab s H' ⧸ levelStabRel (H := H) (H' := H') s → (res K F).ker)
    (hδ : ∀ x, inclK (project K F p (δ x)) = ((x.out : levelStab s H') : geomKernel ρ))
    (ζ : ℕ → Ω F) {m : ℕ} (hζ : ζ m ^ p ^ m = 1) {E : IntermediateField (Kbar K F) (Ω F)}
    (τ : levelStab s H' ⧸ levelStabRel (H := H) (H' := H') s → E ≃+* E)
    (hτ : ∀ x z, (τ x z : Ω F) = (δ x : Gal(Ω F/F)) z)
    {u : (levelEdgeCoeffs p s χ H m hρ hχ hH).V} {a : Eˣ}
    (ha : HasShapiroKummer s χ hD hρ hχ H hH hHG ζ m u ((a : E) : Ω F)) :
    HasShapiroKummer s χ hD hρ hχ H hH hHG ζ m ((levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).u u)
      (((∏ x, Units.map (τ x : E →* E) a : Eˣ) : E) : Ω F) := by
  have hcoe : (((∏ x, Units.map (τ x : E →* E) a : Eˣ) : E) : Ω F) =
      ∏ x, (δ x : Gal(Ω F/F)) ((a : E) : Ω F) := by
    rw [Units.coe_prod, IntermediateField.coe_prod]
    exact Finset.prod_congr rfl fun x _ ↦ hτ x a
  rw [hcoe]
  exact HasShapiroKummer.prod_conj s χ hD hρ hχ hH hHG δ ζ hζ
    (fun h0 ↦ a.ne_zero (Subtype.ext h0)) ha
    fun σ hσ ↦ stabValue_pushPull s χ hD hρ hχ hH hHG h m δ hδ u hσ

end Galois

/-! ### Fields stable under `Gal(Ω/K̄ · F)` -/

section Field

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ}

/-- `δ ∈ Gal(Ω/K̄ · F)` preserves `L_U` for normal `U`, as conjugation by `δ` preserves
`Gal(Ω/L_U)` (`conj_mem_geomPreimage_of_normal`). -/
theorem apply_mem_levelField_of_normal {U : Subgroup (GeomProP K F p)} (hU : U.Normal)
    {δ : Gal(Ω F/F)} (hδ : δ ∈ (res K F).ker) {x : Ω F} (hx : x ∈ levelField U) :
    δ x ∈ levelField U := by
  refine (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦ ?_
  have h1 := (IntermediateField.mem_fixedField_iff _ _).mp hx _
    (conj_mem_geomPreimage_of_normal hU hδ hσ)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h1
  calc σ (δ x) = δ (δ⁻¹ (σ (δ x))) := by
        rw [← AlgEquiv.mul_apply δ, mul_inv_cancel, AlgEquiv.one_apply]
    _ = δ x := by rw [h1]

/-- `Δ_n` is normal in `Δ`, as the kernel of `Δ → T/p^n`. -/
theorem geomTateLevel_normal (n : ℕ) : (geomTateLevel K F p n).Normal :=
  (Subgroup.normal_of_isMulCommutative _).comap _

variable {f : GK K F → Pi1 K F} {n : ℕ}

/-- **`Gal(Ω/K̄ · F)` preserves `K̄ · F_n`**, the fixed field `L_{Δ_n}` of the normal subgroup
`Δ_n` (`levelField_geomTateLevel`, `coverGeomFieldF_eq`). -/
theorem apply_mem_coverGeomField [CharZero K] [CharZero F] (hF : IsCurveFunctionField K F)
    [Fact p.Prime] (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) {δ : Gal(Ω F/F)}
    (hδ : δ ∈ (res K F).ker) {x : Ω F} (hx : x ∈ coverGeomField f p n) :
    δ x ∈ coverGeomField f p n := by
  have key : ∀ y : Ω F, y ∈ coverGeomField f p n ↔ y ∈ levelField (geomTateLevel K F p n) :=
    fun y ↦ by
      rw [levelField_geomTateLevel p hF f hcont hres n hab, ← coverGeomFieldF_eq,
        mem_coverGeomFieldF]
  rw [key] at hx ⊢
  exact apply_mem_levelField_of_normal (geomTateLevel_normal n) hδ hx

/-- **`Gal(Ω/K̄ · F)` preserves `B_U = L_U ∩ K̄ · F_n`** for normal `U`. -/
theorem apply_mem_levelCoverField [CharZero K] [CharZero F] (hF : IsCurveFunctionField K F)
    [Fact p.Prime] (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    {U : Subgroup (GeomProP K F p)} (hU : U.Normal) {δ : Gal(Ω F/F)} (hδ : δ ∈ (res K F).ker)
    {x : Ω F} (hx : x ∈ levelCoverField f p n U) : δ x ∈ levelCoverField f p n U := by
  obtain ⟨h1, h2⟩ := IntermediateField.mem_inf.mp hx
  exact IntermediateField.mem_inf.mpr ⟨apply_mem_levelField_of_normal (U := U) hU hδ h1,
    apply_mem_coverGeomField hF hcont hres hab hδ h2⟩

/-- The restriction to `E` of an automorphism `δ` of `Ω` such that `δ` and `δ⁻¹` preserve `E`. -/
theorem exists_ringEquiv_of_forall_mem {E : IntermediateField (Kbar K F) (Ω F)}
    {δ : Gal(Ω F/F)} (h : ∀ x ∈ E, δ x ∈ E) (h' : ∀ x ∈ E, δ⁻¹ x ∈ E) :
    ∃ τ : E ≃+* E, ∀ z, (τ z : Ω F) = δ z :=
  ⟨{ toFun := fun z ↦ ⟨δ z, h z z.2⟩
     invFun := fun z ↦ ⟨δ⁻¹ z, h' z z.2⟩
     left_inv := fun z ↦ Subtype.ext (by
       change δ⁻¹ (δ (z : Ω F)) = z
       rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
     right_inv := fun z ↦ Subtype.ext (by
       change δ (δ⁻¹ (z : Ω F)) = z
       rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
     map_mul' := fun z w ↦ Subtype.ext (map_mul δ (z : Ω F) w)
     map_add' := fun z w ↦ Subtype.ext (map_add δ (z : Ω F) w) }, fun _ ↦ rfl⟩

/-- An automorphism `τ` of a field `K̄ ⊆ E ⊆ Ω` that agrees with `δ ∈ Gal(Ω/K̄ · F)` fixes the
constants `K̄`. -/
theorem ringEquiv_algebraMap_of_mem_ker_res {E : IntermediateField (Kbar K F) (Ω F)}
    {δ : Gal(Ω F/F)} (hδ : δ ∈ (res K F).ker) (τ : E ≃+* E) (hτ : ∀ z, (τ z : Ω F) = δ z)
    (c : Kbar K F) :
    τ (algebraMap (Kbar K F) E c) = algebraMap (Kbar K F) E (RingEquiv.refl (Kbar K F) c) := by
  apply Subtype.ext
  rw [hτ]
  change δ (c : Ω F) = c
  rw [← res_apply_coe, MonoidHom.mem_ker.mp hδ]
  rfl

/-- **Restriction of places commutes with transport**: if `τ` on `L` restricts to `τ_B` on
`B ⊆ L`, both fixing the constants, then the place of `B` under `τ P` is `τ_B` of the place
under `P` (`TauCeti.Place.restrict_eq_iff_integers_le`). -/
theorem restrict_equivOfRingEquiv {k B L : Type*} [Field k] [Field B] [Field L] [Algebra k B]
    [Algebra k L] [Algebra B L] [IsScalarTower k B L] [Algebra.IsIntegral B L] (τ : L ≃+* L)
    (τB : B ≃+* B) (hτ : ∀ c, τ (algebraMap k L c) = algebraMap k L (RingEquiv.refl k c))
    (hτB : ∀ c, τB (algebraMap k B c) = algebraMap k B (RingEquiv.refl k c))
    (hcomp : ∀ z, τ (algebraMap B L z) = algebraMap B L (τB z)) (P : TauCeti.Place k L) :
    (TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) τ hτ P).restrict k B =
      TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) τB hτB (P.restrict k B) := by
  rw [TauCeti.Place.restrict_eq_iff_integers_le]
  intro z hz
  rw [TauCeti.Place.mem_integers_iff, TauCeti.Place.valuation_equivOfRingEquiv] at hz ⊢
  have hc : τ.symm (algebraMap B L z) = algebraMap B L (τB.symm z) := by
    apply τ.injective
    rw [hcomp, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rw [hc]
  exact (TauCeti.Place.mem_integers_restrict_iff k B P (τB.symm z)).mp hz

/-- **The norm of divisors commutes with transport** along automorphisms of `K̄ · F_n` and `B_U`
that are compatible and fix the constants (`restrict_equivOfRingEquiv`). -/
theorem divisorRestrict_transport (U : Subgroup (GeomProP K F p))
    (τ : coverGeomField f p n ≃+* coverGeomField f p n)
    (τB : levelCoverField f p n U ≃+* levelCoverField f p n U)
    (hτ : ∀ c, τ (algebraMap (Kbar K F) (coverGeomField f p n) c) =
      algebraMap (Kbar K F) (coverGeomField f p n) (RingEquiv.refl (Kbar K F) c))
    (hτB : ∀ c, τB (algebraMap (Kbar K F) (levelCoverField f p n U) c) =
      algebraMap (Kbar K F) (levelCoverField f p n U) (RingEquiv.refl (Kbar K F) c))
    (hcomp : ∀ z, τ (algebraMap (levelCoverField f p n U) (coverGeomField f p n) z) =
      algebraMap (levelCoverField f p n U) (coverGeomField f p n) (τB z))
    (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) :
    divisorRestrict f p n U (AbelKummer.transport (RingEquiv.refl (Kbar K F)) τ hτ D) =
      AbelKummer.transport (RingEquiv.refl (Kbar K F)) τB hτB (divisorRestrict f p n U D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero, divisorRestrict, Finsupp.mapDomain_zero]
  | add D E hD hE =>
    rw [map_add]
    simp only [divisorRestrict, Finsupp.mapDomain_add] at hD hE ⊢
    rw [hD, hE, map_add]
  | single P m =>
    simp only [divisorRestrict, AbelKummer.transport_single, Finsupp.mapDomain_single]
    rw [restrict_equivOfRingEquiv τ τB hτ hτB hcomp P]

/-- The norm of divisors from `K̄ · F_n` to `B_U` preserves degrees: over the algebraically closed
`K̄` every place has degree one. -/
theorem degree_divisorRestrict [CharZero K] (hE : IsCurveFunctionField K (coverField f p n))
    (U : Subgroup (GeomProP K F p)) (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) :
    TauCeti.Divisor.degree (divisorRestrict f p n U D) = TauCeti.Divisor.degree D := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  rw [TauCeti.Divisor.degree_eq_weilDivisorDegree_of_isAlgClosed
      (isFunctionField_levelCoverField U hE),
    TauCeti.Divisor.degree_eq_weilDivisorDegree_of_isAlgClosed (isFunctionField_coverGeomField hE)]
  simp [WeilDivisor.degree, divisorRestrict, Finsupp.degree_mapDomain]

/-- A divisor `D` of `K̄ · F_n` with `N • N(D)` principal, `N ≠ 0`, has degree zero. -/
theorem degree_eq_zero_of_zsmul_divisorRestrict [CharZero K]
    (hE : IsCurveFunctionField K (coverField f p n)) (U : Subgroup (GeomProP K F p))
    {D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)} {N : ℤ} (hN : N ≠ 0)
    {a : (levelCoverField f p n U)ˣ}
    (h : N • divisorRestrict f p n U D =
      TauCeti.Divisor.principal (isFunctionField_levelCoverField U hE) a) :
    TauCeti.Divisor.degree D = 0 := by
  have h1 := congrArg TauCeti.Divisor.degree h
  rw [map_zsmul, TauCeti.Divisor.degree_principal, degree_divisorRestrict hE, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left hN

/-- **Norms of conjugate divisors**: if `N • N(D) = div a` for the norm `N(·)` to `B_U`
(`divisorRestrict`), and automorphisms `τ_i` of `K̄ · F_n` restrict to `τB_i` on `B_U`, all fixing
the constants, then `N • N(Σ_i τ_i D) = div (∏_i τB_i a)` (`divisorRestrict_transport`,
`AbelKummer.transport_principal`). -/
theorem zsmul_divisorRestrict_sum_transport [CharZero K]
    (hE : IsCurveFunctionField K (coverField f p n)) (U : Subgroup (GeomProP K F p))
    {ι : Type*} (S : Finset ι) (τ : ι → coverGeomField f p n ≃+* coverGeomField f p n)
    (τB : ι → levelCoverField f p n U ≃+* levelCoverField f p n U)
    (hτ : ∀ i c, τ i (algebraMap (Kbar K F) (coverGeomField f p n) c) =
      algebraMap (Kbar K F) (coverGeomField f p n) (RingEquiv.refl (Kbar K F) c))
    (hτB : ∀ i c, τB i (algebraMap (Kbar K F) (levelCoverField f p n U) c) =
      algebraMap (Kbar K F) (levelCoverField f p n U) (RingEquiv.refl (Kbar K F) c))
    (hcomp : ∀ i z, τ i (algebraMap (levelCoverField f p n U) (coverGeomField f p n) z) =
      algebraMap (levelCoverField f p n U) (coverGeomField f p n) (τB i z))
    {D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)} {N : ℤ}
    {a : (levelCoverField f p n U)ˣ}
    (h : N • divisorRestrict f p n U D =
      TauCeti.Divisor.principal (isFunctionField_levelCoverField U hE) a) :
    N • divisorRestrict f p n U
        (∑ i ∈ S, AbelKummer.transport (RingEquiv.refl (Kbar K F)) (τ i) (hτ i) D) =
      TauCeti.Divisor.principal (isFunctionField_levelCoverField U hE)
        (∏ i ∈ S, Units.map (τB i : levelCoverField f p n U →* levelCoverField f p n U) a) := by
  have hsum : divisorRestrict f p n U
      (∑ i ∈ S, AbelKummer.transport (RingEquiv.refl (Kbar K F)) (τ i) (hτ i) D) =
      ∑ i ∈ S, divisorRestrict f p n U
        (AbelKummer.transport (RingEquiv.refl (Kbar K F)) (τ i) (hτ i) D) :=
    Finsupp.mapDomain_finsetSum
  rw [hsum, Finset.smul_sum]
  have hterm : ∀ i, N • divisorRestrict f p n U
      (AbelKummer.transport (RingEquiv.refl (Kbar K F)) (τ i) (hτ i) D) =
      TauCeti.Divisor.principal (isFunctionField_levelCoverField U hE)
        (Units.map (τB i : levelCoverField f p n U →* levelCoverField f p n U) a) := fun i ↦ by
    rw [divisorRestrict_transport U (τ i) (τB i) (hτ i) (hτB i) (hcomp i) D, ← map_zsmul, h,
      AbelKummer.transport_principal]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp only [TauCeti.Divisor.principal, ofMul_prod, map_sum]

end Field

/-! ### Reindexing `Δ_{H'}/Δ_H` by the image of `p^{b-1} W'` -/

section Reindex

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} {G : Type} [Group G]
  [TopologicalSpace G] {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ)

/-- `incl d` lies in `Δ_H` for `H = M ⋊ G` exactly when the image of `d` in `T` lies in `M`, since
`s(incl d) = (d̄, 1)` in `Γ = T ⋊ G`. -/
theorem inclK_mem_levelStab_gammaSubgroup
    {M : Subgroup (TopologicalAbelianization (GeomProP K F p))} (hM : IsImageStable ρ M)
    (d : GeomProP K F p) :
    inclK d ∈ levelStab s (gammaSubgroup ρ M hM) ↔
      (d : TopologicalAbelianization (GeomProP K F p)) ∈ M := by
  rw [mem_levelStab]
  change (toGamma ρ (s.toHom (OuterPullback.incl ρ d))).left ∈ M ↔ _
  rw [toGamma_left, AbelianSplitting.toHom_incl]
  rfl

variable [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

/-- Under an additive isomorphism `Λ : T ≃ M` carrying `L` to `C`, the subgroup
`p^b L + p^n T` (`bnSubgroup`) maps into `N = p^b C + p^n M`. -/
theorem map_mem_of_mem_bnSubgroup (Λ : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ M)
    {L : Subgroup (TopologicalAbelianization (GeomProP K F p))} {C N : Submodule ℤ_[p] M}
    (hLΛ : ∀ t, t ∈ L ↔ Λ (Additive.ofMul t) ∈ C) (b n : ℕ)
    (hN : N = (p : ℤ_[p]) ^ b • C ⊔ (p : ℤ_[p]) ^ n • ⊤)
    {t : TopologicalAbelianization (GeomProP K F p)} (ht : t ∈ bnSubgroup p L b n) :
    Λ (Additive.ofMul t) ∈ N := by
  subst hN
  induction ht using Subgroup.closure_induction with
  | mem t ht =>
    rcases ht with ⟨u, hu, rfl⟩ | ⟨u, -, rfl⟩
    · refine Submodule.mem_sup_left ?_
      rw [ofMul_pow, map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
      exact Submodule.smul_mem_pointwise_smul _ _ _ ((hLΛ u).mp hu)
    · refine Submodule.mem_sup_right ?_
      rw [ofMul_pow, map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  | one => rw [ofMul_one, map_zero]; exact zero_mem _
  | mul x y _ _ hx hy => rw [ofMul_mul, map_add]; exact add_mem hx hy
  | inv x _ hx => rw [ofMul_inv, map_neg]; exact neg_mem hx

/-- Conversely, an element of `T` whose image lies in `N = p^b C + p^n M` lies in `p^b L + p^n T`
(`bnSubgroup`). -/
theorem mem_bnSubgroup_of_map_mem (Λ : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ M)
    {L : Subgroup (TopologicalAbelianization (GeomProP K F p))} {C N : Submodule ℤ_[p] M}
    (hLΛ : ∀ t, t ∈ L ↔ Λ (Additive.ofMul t) ∈ C) (b n : ℕ)
    (hN : N = (p : ℤ_[p]) ^ b • C ⊔ (p : ℤ_[p]) ^ n • ⊤)
    {t : TopologicalAbelianization (GeomProP K F p)} (ht : Λ (Additive.ofMul t) ∈ N) :
    t ∈ bnSubgroup p L b n := by
  subst hN
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp ht
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have hl : Additive.toMul (Λ.symm c) ∈ L :=
    (hLΛ _).mpr (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hc)
  have he : t = Additive.toMul (Λ.symm c) ^ p ^ b * Additive.toMul (Λ.symm w) ^ p ^ n := by
    apply Additive.ofMul.injective
    apply Λ.injective
    rw [ofMul_mul, ofMul_pow, ofMul_pow, ofMul_toMul, ofMul_toMul, map_add, map_nsmul, map_nsmul,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← hyz]
    simp only [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  rw [he]
  exact mul_mem (Subgroup.subset_closure (Or.inl ⟨_, hl, rfl⟩))
    (Subgroup.subset_closure (Or.inr ⟨_, Subgroup.mem_top _, rfl⟩))

/-- Under `Λ : T ≃ M` carrying `L` to `C` and `W` to `W'`, the subgroup
`p^{b-1} W + p^b L + p^n T` (`bnwSubgroup`) maps into `p^{b-1} W' + N`. -/
theorem map_mem_of_mem_bnwSubgroup
    (Λ : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ M)
    {L W : Subgroup (TopologicalAbelianization (GeomProP K F p))} {C W' N : Submodule ℤ_[p] M}
    (hLΛ : ∀ t, t ∈ L ↔ Λ (Additive.ofMul t) ∈ C) (hWΛ : ∀ t, t ∈ W ↔ Λ (Additive.ofMul t) ∈ W')
    (b n : ℕ) (hN : N = (p : ℤ_[p]) ^ b • C ⊔ (p : ℤ_[p]) ^ n • ⊤)
    {t : TopologicalAbelianization (GeomProP K F p)} (ht : t ∈ bnwSubgroup p L W b n) :
    Λ (Additive.ofMul t) ∈ (p : ℤ_[p]) ^ (b - 1) • W' ⊔ N := by
  induction ht using Subgroup.closure_induction with
  | mem t ht =>
    rcases ht with ⟨u, hu, rfl⟩ | ht
    · refine Submodule.mem_sup_left ?_
      rw [ofMul_pow, map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
      exact Submodule.smul_mem_pointwise_smul _ _ _ ((hWΛ u).mp hu)
    · exact Submodule.mem_sup_right
        (map_mem_of_mem_bnSubgroup Λ hLΛ b n hN (Subgroup.subset_closure ht))
  | one => rw [ofMul_one, map_zero]; exact zero_mem _
  | mul x y _ _ hx hy => rw [ofMul_mul, map_add]; exact add_mem hx hy
  | inv x _ hx => rw [ofMul_inv, map_neg]; exact neg_mem hx

/-- **`Δ_{H'}/Δ_H` is the image of `p^{b-1} W'` in `M/N`** (splitlocal.tex l.63–70, eq:smallE),
for `H = (p^b L + p^n T) ⋊ G` and `H' = (p^{b-1} W + p^b L + p^n T) ⋊ G`, under an additive
isomorphism `Λ : T ≃ M` carrying `L` to `C` and `W` to `W'`, with `N = p^b C + p^n M`: if `d x ∈ Δ`
lifts the representative `x.out` of each `x ∈ Δ_{H'}/Δ_H`, then `x ↦ ±Λ(d̄ x) mod N` is a bijection
onto the image of `p^{b-1} W'`, so sums over the two sets agree. -/
theorem sum_quotient_levelStabRel_eq_finsum
    (Λ : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ M)
    {L W : Subgroup (TopologicalAbelianization (GeomProP K F p))} (hL : IsImageStable ρ L)
    (hW : IsImageStable ρ W) {C W' N : Submodule ℤ_[p] M}
    (hLΛ : ∀ t, t ∈ L ↔ Λ (Additive.ofMul t) ∈ C) (hWΛ : ∀ t, t ∈ W ↔ Λ (Additive.ofMul t) ∈ W')
    (b n : ℕ) (hN : N = (p : ℤ_[p]) ^ b • C ⊔ (p : ℤ_[p]) ^ n • ⊤)
    [Fintype (levelStab s (gammaSubgroup ρ (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n)) ⧸ levelStabRel
        (H := gammaSubgroup ρ (bnSubgroup p L b n) (isImageStable_bnSubgroup hL b n)) s)]
    (d : levelStab s (gammaSubgroup ρ (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))
      ⧸ levelStabRel (H := gammaSubgroup ρ (bnSubgroup p L b n) (isImageStable_bnSubgroup hL b n))
        s → GeomProP K F p)
    (hd : ∀ x, inclK (d x) = (x.out : geomKernel ρ)) {R : Type*} [AddCommMonoid R]
    (Φ : M ⧸ N → R) (η : ℤˣ) :
    ∑ x, Φ ((η : ℤ) • N.mkQ (Λ (Additive.ofMul
        (d x : TopologicalAbelianization (GeomProP K F p))))) =
      ∑ᶠ y ∈ (((p : ℤ_[p]) ^ (b - 1) • W').map N.mkQ : Set (M ⧸ N)), Φ y := by
  have hη : ∀ y : M ⧸ N, (η : ℤ) • (η : ℤ) • y = y := fun y ↦ by
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have hS : ∀ v ∈ (p : ℤ_[p]) ^ (b - 1) • W' ⊔ N,
      N.mkQ v ∈ ((p : ℤ_[p]) ^ (b - 1) • W').map N.mkQ := fun v hv ↦ by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, Submodule.mkQ_apply N z, (Submodule.Quotient.mk_eq_zero N).mpr hz, add_zero]
    exact Submodule.mem_map_of_mem hy
  have hsub : ∀ (a₁ a₂ : GeomProP K F p), Λ (Additive.ofMul
      (((a₁⁻¹ * a₂ : GeomProP K F p)) : TopologicalAbelianization (GeomProP K F p))) =
      -(Λ (Additive.ofMul (a₁ : TopologicalAbelianization (GeomProP K F p))) -
        Λ (Additive.ofMul (a₂ : TopologicalAbelianization (GeomProP K F p)))) := fun a₁ a₂ ↦ by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ofMul_mul, ofMul_inv, map_add, map_neg]
    abel
  have hrel : ∀ (x : levelStab s (gammaSubgroup ρ (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n))) (a₁ a₂ : GeomProP K F p),
      ((x : geomKernel ρ) = inclK a₁) → ∀ y : levelStab s (gammaSubgroup ρ (bnwSubgroup p L W b n)
        (isImageStable_bnwSubgroup hL hW b n)), ((y : geomKernel ρ) = inclK a₂) →
      (x⁻¹ * y ∈ levelStabRel (H := gammaSubgroup ρ (bnSubgroup p L b n)
        (isImageStable_bnSubgroup hL b n)) s ↔
        N.mkQ (Λ (Additive.ofMul (a₁ : TopologicalAbelianization (GeomProP K F p)))) =
          N.mkQ (Λ (Additive.ofMul (a₂ : TopologicalAbelianization (GeomProP K F p))))) := by
    intro x a₁ a₂ hx y hy
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, hx, hy, ← map_inv, ← map_mul,
      inclK_mem_levelStab_gammaSubgroup, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    constructor
    · intro h
      have := neg_mem (map_mem_of_mem_bnSubgroup Λ hLΛ b n hN h)
      rwa [hsub, neg_neg] at this
    · intro h
      exact mem_bnSubgroup_of_map_mem Λ hLΛ b n hN (by rw [hsub]; exact neg_mem h)
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_univ]
  refine finsum_mem_eq_of_bijOn _ ⟨fun x _ ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
    fun _ _ ↦ rfl
  · have hx := x.out.2
    rw [← hd x, inclK_mem_levelStab_gammaSubgroup] at hx
    exact zsmul_mem (hS _ (map_mem_of_mem_bnwSubgroup Λ hLΛ hWΛ b n hN hx)) _
  · have h1 := congrArg (fun v ↦ (η : ℤ) • v) hxy
    simp only [hη] at h1
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
    exact (hrel _ _ _ (hd x).symm _ (hd y).symm).mpr h1
  · obtain ⟨v, hv, hve⟩ := Submodule.mem_map.mp
      (zsmul_mem (show y ∈ ((p : ℤ_[p]) ^ (b - 1) • W').map N.mkQ from hy) (η : ℤ))
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    have hwW : Additive.toMul (Λ.symm w) ∈ W :=
      (hWΛ _).mpr (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hw)
    obtain ⟨d₀, hd₀⟩ := QuotientGroup.mk_surjective (Additive.toMul (Λ.symm w) ^ p ^ (b - 1))
    have hmem : inclK d₀ ∈ levelStab s (gammaSubgroup ρ (bnwSubgroup p L W b n)
        (isImageStable_bnwSubgroup hL hW b n)) := by
      rw [inclK_mem_levelStab_gammaSubgroup]
      rw [hd₀]
      exact Subgroup.subset_closure (Or.inl ⟨_, hwW, rfl⟩)
    refine ⟨QuotientGroup.mk ⟨inclK d₀, hmem⟩, Set.mem_univ _, ?_⟩
    have hΛ : Λ (Additive.ofMul (d₀ : TopologicalAbelianization (GeomProP K F p))) =
        (p : ℤ_[p]) ^ (b - 1) • w := by
      rw [hd₀, ofMul_pow, ofMul_toMul, map_nsmul, AddEquiv.apply_symm_apply,
        ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
    have h2 := (hrel _ _ _ (hd (QuotientGroup.mk ⟨inclK d₀, hmem⟩)).symm ⟨inclK d₀, hmem⟩
      rfl).mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' _))
    change (η : ℤ) • N.mkQ (Λ (Additive.ofMul (d (QuotientGroup.mk ⟨inclK d₀, hmem⟩) :
      TopologicalAbelianization (GeomProP K F p)))) = y
    rw [h2, hΛ, hve, hη]

end Reindex

/-! ### Point maps of endomorphisms -/

section Points

variable {k : Type} [Field k] {A : AbelianVariety k}

/-- `pointHom` of a finite sum of endomorphisms is the sum of the point maps
(`AbelianVariety.pointHom_hom_mul`). -/
theorem AbelianVariety.pointHom_toHom_sum (R : Type) [CommRing R] [Algebra k R] {ι : Type*}
    (S : Finset ι) (β : ι → AbelianVariety.End A) :
    AbelianVariety.pointHom (AbelianVariety.End.toHom (∑ i ∈ S, β i)) R =
      ∑ i ∈ S, AbelianVariety.pointHom (AbelianVariety.End.toHom (β i)) R :=
  map_sum (AddMonoidHom.mk' (fun β : AbelianVariety.End A ↦
    AbelianVariety.pointHom (AbelianVariety.End.toHom β) R)
    fun x y ↦ by rw [AbelianVariety.End.toHom_add, AbelianVariety.pointHom_hom_mul]) β S

/-- **An endomorphism and its base change agree on points**: for `j : L → Ω` over `k`, the point
map of `e ∈ End(A)` on `A(L)`, read in `A_Ω(Ω)` along `j`, is that of its base change `e_Ω`
(`AbelianVariety.pointHom_map`, `AbelianVariety.baseChangePointEquiv_pointHom_baseChange`). -/
theorem AbelianVariety.baseChangePointEquiv_symm_map_pointHom {Ω L : Type} [Field Ω]
    [Algebra k Ω] [CommRing L] [Algebra k L] (e : AbelianVariety.End A) (j : L →ₐ[k] Ω)
    (P : (ofTC A).Point L) :
    (AV.baseChangePointEquiv (k := Ω) (ofTC A) Ω).symm
        ((ofTC A).map j (AbelianVariety.pointHom (AbelianVariety.End.toHom e) L P)) =
      AbelianVariety.pointHom (AbelianVariety.End.toHom (AbelianVariety.End.baseChange A Ω e)) Ω
        ((AV.baseChangePointEquiv (k := Ω) (ofTC A) Ω).symm ((ofTC A).map j P)) := by
  rw [← AbelianVariety.pointHom_map (AbelianVariety.End.toHom e) j P,
    AbelianVariety.End.toHom_baseChange]
  apply (AV.baseChangePointEquiv (k := Ω) (ofTC A) Ω).injective
  rw [AddEquiv.apply_symm_apply]
  have h := AbelianVariety.baseChangePointEquiv_pointHom_baseChange (k := Ω)
    (AbelianVariety.End.toHom e)
    ((AV.baseChangePointEquiv (k := Ω) (ofTC A) Ω).symm ((ofTC A).map j P))
  rw [AddEquiv.apply_symm_apply] at h
  exact h.symm

end Points

/-! ### Deck transformations and Abel–Jacobi sums -/

section Deck

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **The Abel–Jacobi sum of a deck-translated divisor is the deck translation of the Abel–Jacobi
sum** (draft §5, splitglobal.tex l.141–151: "Here we use Shapiro on the geometric group and Kummer
theory on the curve. [...] compatible with the deck action up to inversion"). Let `θ_n` be the
action of `Δ/Δ_n` on the generic point of `C_{n,K̄}` (`CoverTower.IsDeckLevel`). There is a sign
`ε = ±1` such that for every `σ ∈ Gal(Ω/K̄ · F)` preserving `K̄ · F_n`, acting there as `τ`, and
every divisor `D` of degree zero of `K̄ · F_n`, `Σ τ D = τ_n(θ_n(σ̄)^ε)_* Σ D` in `J_n(K̄)`, where
`Σ` is the Abel–Jacobi sum (`coverAbel`) and `τ_n(θ_n(σ̄)^ε)` acts on `J_n` by pushforward
(`SmoothProjCurve.AbelJacobiSystem.autAction`).

Why it is true: by `CoverTower.IsDeckLevel`, `σ` acts on `K̄ · F_n`, the function field of
`C_{n,K̄}`, as the pullback of functions along `τ_n(θ_n σ̄)`, so `τ` moves the centres of places by
`τ_n(θ_n σ̄)^{-1}` (`TauCeti.Place.equivOfRingEquiv`). The Abel–Jacobi map carries an automorphism
of `C_{n,K̄}` to its pushforward on `J_n` up to a constant, which cancels on divisors of degree
zero. The sign comes from the conventions alone, so it does not depend on `σ` or `D`.

This needs further decomposition. -/
theorem CoverTower.exists_abelSum_transport_eq_endPointHom (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) {n : ℕ}
    {θ : TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n} (hθ : 𝒞.IsDeckLevel ι n θ) :
    ∃ ε : ℤˣ, ∀ (σ : (res K F).ker) (τ : coverGeomField f p n ≃+* coverGeomField f p n)
      (hτ : ∀ c, τ (algebraMap (Kbar K F) (coverGeomField f p n) c) =
        algebraMap (Kbar K F) (coverGeomField f p n) (RingEquiv.refl (Kbar K F) c)),
      (∀ z, (τ z : Ω F) = (σ : Gal(Ω F/F)) z) →
      ∀ D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n), TauCeti.Divisor.degree D = 0 →
        (ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n)
            (AbelKummer.transport (RingEquiv.refl (Kbar K F)) τ hτ D)) =
          AbelianVariety.endPointHom (𝒞.𝒥 n).J (AbelianVariety.End.toHom
            ((𝒞.𝒥 n).autAction (k̄ K) (𝒞.c₀ n) (𝒞.τ n (θ ((project K F p σ : GeomTate K F p) :
              TLevel (GeomProP K F p) (p ^ n)) ^ (ε : ℤ)))))
            ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D)) := by
  sorry

end Deck

end SectionConjecture
