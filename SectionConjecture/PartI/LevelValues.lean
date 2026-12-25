import SectionConjecture.NumberField.SemilocalPadic
import SectionConjecture.PartI.LevelTuples
import SectionConjecture.PartI.MarkedGraphs
import SectionConjecture.PartI.LocalTower
import SectionConjecture.PartI.PushPoint

/-!
# Values of the level map at the kernel of a residue map

Tools for the theorem **Values** (`MarkDescent.exists_levelMap_eq_image`, draft Theorem 7.5,
layerfinite.tex l.231–232 and l.243–245): the image of the kernel of a `ℚ̄`-algebra map
`ψ : LevelChartRing U s → ℚ̄_ℓ` in `B = (Res_{E/ℚ} F)_{ℚ̄}` is a point of `B(ℚ_ℓ)`.

* `levelMap_ker_eq_image` and `levelPoint_map_eq_toBaseChange`: the image of `ker ψ` is
  `levelPoint` pushed along `ψ`, and this is the base change of a point `Q ∈ B(M)` as soon as the
  coordinates of both agree at every embedding `σ : E → ℚ̄`.
* `MarkedPlace.exists_map_levelCoord_eq_homPoint_reduce`: on the chart of a cover, the residue
  map of a mark after an element `g` over the cover carries the point to the reduction at the mark.
* `MarkedPlace.reduce_eq_reduce`: that reduction depends only on the place (Kummer injectivity).
* `IsIntegralLocalEmbedding.apply_algebraMap_eq`: an integral local embedding is the inclusion
  on `ℚ_ℓ`.
* `exists_levelCoord_map_eq_of_mark`: together, at one coordinate `σ`, `ψ` carries the point over
  the chart to the image of a point over `E ⊗ ℚ_ℓ` whose image at `w` is the local value.
* `exists_point_tensor_padic`: points over the completions of `E` above `ℓ` come from one point
  over `E ⊗ ℚ_ℓ` (layerfinite.tex l.243–244).
-/

noncomputable section

namespace SectionConjecture

open IsDedekindDomain SAV AV Weil CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct
open _root_.ValuationSubring

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

namespace MarkedPlace

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F} {v : SAV.Place K}

/-- Reduction at a mark is equivariant: an element `τ` of the decomposition group of the mark
that acts on the residue values as `g` intertwines the two actions on points. -/
theorem reduce_map_decomposition (Z : MarkedPlace φ f v) (J : SAV.AbVar K)
    {g : AlgebraicClosure v.Completion →ₐ[K] AlgebraicClosure v.Completion}
    (τ : decompositionSubgroup F Z.W) (hτ : ∀ z : Z.W, Z.r (τ • z) = g (Z.r z))
    (x : J.Point (Ω F)) :
    PointKummer.reduce J Z.r (J.map (τ.val.toAlgHom.restrictScalars K) x) =
      J.map g (PointKummer.reduce J Z.r x) := by
  let incl : Z.W →ₐ[K] Ω F := IsScalarTower.toAlgHom K Z.W (Ω F)
  obtain ⟨e, he, hred⟩ : ∃ e : J.Point Z.W ≃+ J.Point (Ω F), (∀ z, e z = J.map incl z) ∧
      ∀ x, PointKummer.reduce J Z.r x = J.map Z.r (e.symm x) := ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let t : Z.W →ₐ[K] Z.W :=
    { MulSemiringAction.toRingHom (decompositionSubgroup F Z.W) Z.W τ with
      commutes' := fun k ↦ by
        apply Subtype.ext
        change τ.val (incl (algebraMap K Z.W k)) = incl (algebraMap K Z.W k)
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K F (Ω F), AlgEquiv.commutes] }
  have ht : (τ.val.toAlgHom.restrictScalars K).comp incl = incl.comp t := AlgHom.ext fun _ ↦ rfl
  have hrt : Z.r.comp t = g.comp Z.r := AlgHom.ext hτ
  obtain ⟨z, rfl⟩ := e.surjective x
  have hz : J.map (τ.val.toAlgHom.restrictScalars K) (e z) = e (J.map t z) := by
    rw [he, he, ← J.map_comp, ht, J.map_comp]
  rw [hz, hred, hred, e.symm_apply_apply, e.symm_apply_apply, ← J.map_comp, hrt, J.map_comp]

/-- Reduction at a mark of a point over the algebraic constants is the comparison
`K̄ ≅ AlgebraicClosure K → K̄_v` fixed by the mark (`MarkedPlace.on_constants`). -/
theorem reduce_map_constants (Z : MarkedPlace φ f v) (J : SAV.AbVar K)
    (t : J.Point (Kbar K F)) :
    PointKummer.reduce J Z.r (J.map (Kbar K F).val t) =
      J.map ((v.lift K).top.comp φ.symm.toAlgHom) t := by
  let incl : Z.W →ₐ[K] Ω F := IsScalarTower.toAlgHom K Z.W (Ω F)
  obtain ⟨e, he, hred⟩ : ∃ e : J.Point Z.W ≃+ J.Point (Ω F), (∀ z, e z = J.map incl z) ∧
      ∀ x, PointKummer.reduce J Z.r x = J.map Z.r (e.symm x) := ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hc : (Kbar K F).val = incl.comp Z.c := AlgHom.ext fun x ↦ (Z.coe_c x).symm
  have hrc : Z.r.comp Z.c = (v.lift K).top.comp φ.symm.toAlgHom := AlgHom.ext fun x ↦ by
    change Z.r (Z.c x) = (v.lift K).top (φ.symm x)
    rw [← Z.on_constants, AlgEquiv.apply_symm_apply]
  rw [hc, J.map_comp, ← he, hred, e.symm_apply_apply, ← J.map_comp, hrc]

/-- **The reduction at a mark depends only on the place** (draft Theorem 7.5, layerfinite.tex
l.243–245; Kummer injectivity as in the proof of `lem:avoid`, cutjoint.tex l.45–46: "The full
local Kummer map is injective over a local field"). Let `a ∈ J(Ω)` be fixed by the preimage of a
subgroup `U ⊆ π₁(X)` containing the values of the section `f`. At two marks `Z, Z'` of `f` at one
finite place `w`, the reductions of `a` agree.

Take `n • b = a`. The inertia kernel fixes `b` (`fixed_division_of_fixed_inertiaKernel`). For
`γ ∈ G_{K_w}` the decomposition elements `τ, τ'` that the marks give both represent `f(γ)`, so
`τ b = τ' b = b + t` with `t` a constant point. The marks agree on constants, so `r(b) - r'(b)`
is fixed by `G_{K_w}`: it is a point of `J(K_w)` whose `n`-th multiple is `r(a) - r'(a)`. A point
of `J(K_w)` divisible by every `n` is zero (`AV.Local.eq_zero_of_forall_nsmul_local`). -/
theorem reduce_eq_reduce {w : HeightOneSpectrum (𝓞 K)}
    (Z Z' : MarkedPlace φ f (SAV.Place.finite w)) (J : SAV.AbVar K) {U : Subgroup (Pi1 K F)}
    (hU : ∀ g, f g ∈ U) {a : J.Point (Ω F)}
    (ha : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → J.map (σ.toAlgHom.restrictScalars K) a = a) :
    PointKummer.reduce J Z.r a = PointKummer.reduce J Z'.r a := by
  let C := (SAV.Place.finite w).Completion
  let R := PointKummer.reduce J Z.r
  let S := PointKummer.reduce J Z'.r
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have hgal (σ τ : Gal(Ω F / F)) (x : J.Point (Ω F)) :
      J.map ((σ * τ).toAlgHom.restrictScalars K) x =
        J.map (σ.toAlgHom.restrictScalars K) (J.map (τ.toAlgHom.restrictScalars K) x) := by
    rw [← J.map_comp]
    rfl
  -- `R a - S a` is the image of an `n`-divisible point of `J(K_w)`, for every `n > 0`.
  have hdiv (n : ℕ) (hn : 0 < n) : ∃ z : J.Point C, J.toGeom C (n • z) = R a - S a := by
    obtain ⟨b, hb⟩ := SAV.PowAPI.surj J (Ω F) hn a
    change n • b = a at hb
    have hbI : ∀ σ ∈ inertiaKernel K F, J.map (σ.toAlgHom.restrictScalars K) b = b :=
      PointKummer.fixed_division_of_fixed_inertiaKernel J hn b (fun τ hτ ↦ by
        rw [hb]
        exact ha τ (by rw [(QuotientGroup.eq_one_iff τ).mpr hτ]; exact one_mem U))
    have hfix (g : SAV.GK C) : J.act g (R b - S b) = R b - S b := by
      obtain ⟨τ, hτ, hτr⟩ := Z.equivariant g
      obtain ⟨τ', hτ', hτr'⟩ := Z'.equivariant g
      have hττ : J.map (τ.val.toAlgHom.restrictScalars K) b =
          J.map (τ'.val.toAlgHom.restrictScalars K) b := by
        have hk : τ'.val⁻¹ * τ.val ∈ inertiaKernel K F :=
          QuotientGroup.eq.mp (hτ'.trans hτ.symm)
        calc J.map (τ.val.toAlgHom.restrictScalars K) b
            = J.map ((τ'.val * (τ'.val⁻¹ * τ.val)).toAlgHom.restrictScalars K) b := by
              rw [mul_inv_cancel_left]
          _ = J.map (τ'.val.toAlgHom.restrictScalars K)
              (J.map ((τ'.val⁻¹ * τ.val).toAlgHom.restrictScalars K) b) := hgal _ _ _
          _ = J.map (τ'.val.toAlgHom.restrictScalars K) b := by rw [hbI _ hk]
      obtain ⟨t, -, ht⟩ := SAV.PowAPI.desc J hn (Kbar K F).val
        (J.map (τ.val.toAlgHom.restrictScalars K) b - b) (by
          rw [smul_sub, ← map_nsmul, hb, ha _ (hτ ▸ hU _), sub_self])
      have h1 : R (J.map (τ.val.toAlgHom.restrictScalars K) b) = J.act g (R b) :=
        Z.reduce_map_decomposition J τ hτr b
      have h2 : S (J.map (τ'.val.toAlgHom.restrictScalars K) b) = J.act g (S b) :=
        Z'.reduce_map_decomposition J τ' hτr' b
      have hc : R (J.map (Kbar K F).val t) = S (J.map (Kbar K F).val t) :=
        (Z.reduce_map_constants J t).trans (Z'.reduce_map_constants J t).symm
      have hτb : J.map (τ.val.toAlgHom.restrictScalars K) b = b + J.map (Kbar K F).val t := by
        rw [ht, add_sub_cancel]
      rw [map_sub, ← h1, ← h2, ← hττ, hτb, map_add, map_add, hc, add_sub_add_right_eq_sub]
    obtain ⟨z, hz⟩ := J.descent _ hfix
    refine ⟨z, ?_⟩
    change J.toGeom C z = R b - S b at hz
    rw [map_nsmul, hz, smul_sub, ← map_nsmul, ← map_nsmul, hb]
  obtain ⟨z, hz⟩ := hdiv 1 Nat.one_pos
  rw [one_nsmul] at hz
  have hz0 : z = 0 := AV.Local.eq_zero_of_forall_nsmul_local z fun n hn ↦ by
    obtain ⟨y, hy⟩ := hdiv n hn
    exact ⟨y, J.map_injective (SAV.toClosure K C) (hy.trans hz.symm)⟩
  apply sub_eq_zero.mp
  rw [← hz, hz0, map_zero]

open PartI in
/-- **The point over the chart of a cover, at a mark.** Let `P ∈ B(Ω_U^c)` be a point over the
chart of the cover of `U` whose value over `Ω` is the image under `h : A → B` of a point `a'`,
and let `g ∈ Gal(Ω/F)` fix `a'` and carry the chart into the valuation ring of a mark `Z`. Then
the residue map of `Z` after `g` is an `E`-algebra map `r` on the chart, and it carries `P` to the
image under `h` of the reduction of `a'` at `Z`. Both points of `B` over the valuation ring of
`Z` have the same image over `Ω` (`valuativeLift_unique`). -/
theorem exists_map_levelCoord_eq_homPoint_reduce {E : IntermediateField ℚ K}
    (Z : MarkedPlace φ f v) {A B : AbVar E} (h : A.sch ⟶ B.sch) [IsMonHom h]
    {U : Subgroup (Pi1 K F)} {c : Bool} (P : B.Point (LevelCoord K F E U c))
    (a' : (A.baseChange K).Point (Ω F))
    (hP : B.map (levelCoordVal U c) P = homPoint h _ (baseChangePointEquiv A (Ω F) a'))
    (g : Gal(Ω F / F))
    (hg : A.map (galAlgHomE g) (baseChangePointEquiv A (Ω F) a') = baseChangePointEquiv A (Ω F) a')
    (hgW : ∀ x : levelChart K F U c, g x ∈ Z.W) :
    ∃ r : LevelCoord K F E U c →ₐ[E] AlgebraicClosure v.Completion,
      (∀ x : levelChart K F U c, r x = Z.r ⟨g x, hgW x⟩) ∧
      B.map r P = homPoint h _ (baseChangePointEquiv A _
        (PointKummer.reduce (A.baseChange K) Z.r a')) := by
  have : IsScalarTower E Z.W (Ω F) := IsScalarTower.of_algebraMap_eq fun e ↦ by
    rw [IsScalarTower.algebraMap_apply E K (Ω F), IsScalarTower.algebraMap_apply K Z.W (Ω F)]
    rfl
  let inclK : Z.W →ₐ[K] Ω F := IsScalarTower.toAlgHom K Z.W (Ω F)
  let inclE : Z.W →ₐ[E] Ω F := IsScalarTower.toAlgHom E Z.W (Ω F)
  obtain ⟨e, he, hred⟩ : ∃ e : (A.baseChange K).Point Z.W ≃+ (A.baseChange K).Point (Ω F),
      (∀ z, e z = (A.baseChange K).map inclK z) ∧
      ∀ x, PointKummer.reduce (A.baseChange K) Z.r x = (A.baseChange K).map Z.r (e.symm x) :=
    ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  -- `g` maps the chart of the cover into the valuation ring of the mark.
  let gc : LevelCoord K F E U c →ₐ[E] Z.W :=
    { toFun := fun x ↦ ⟨g (levelCoordVal U c x), hgW x⟩
      map_one' := Subtype.ext <| by
        change g (levelCoordVal U c 1) = 1
        rw [map_one, map_one]
      map_mul' := fun x y ↦ Subtype.ext <| by
        change g (levelCoordVal U c (x * y)) = g (levelCoordVal U c x) * g (levelCoordVal U c y)
        rw [map_mul, map_mul]
      map_zero' := Subtype.ext <| by
        change g (levelCoordVal U c 0) = 0
        rw [map_zero, map_zero]
      map_add' := fun x y ↦ Subtype.ext <| by
        change g (levelCoordVal U c (x + y)) = g (levelCoordVal U c x) + g (levelCoordVal U c y)
        rw [map_add, map_add]
      commutes' := fun a ↦ Subtype.ext <| by
        change g (levelCoordVal U c (algebraMap E _ a)) = ((algebraMap E Z.W a : Z.W) : Ω F)
        rw [AlgHom.commutes]
        change g (algebraMap E (Ω F) a) = algebraMap Z.W (Ω F) (algebraMap E Z.W a)
        rw [← IsScalarTower.algebraMap_apply E Z.W (Ω F)]
        exact (galAlgHomE g).commutes a }
  refine ⟨(Z.r.restrictScalars E).comp gc, fun _ ↦ rfl, ?_⟩
  have hgc : inclE.comp gc = (galAlgHomE g).comp (levelCoordVal U c) := AlgHom.ext fun _ ↦ rfl
  have hincl : inclE = inclK.restrictScalars E := AlgHom.ext fun _ ↦ rfl
  -- The two points of `B` over the valuation ring agree over `Ω`, hence agree.
  have hW : B.map gc P = homPoint h _ (baseChangePointEquiv A Z.W (e.symm a')) := by
    have h1 : B.map inclE (B.map gc P) = homPoint h _ (baseChangePointEquiv A (Ω F) a') := by
      rw [← B.map_comp, hgc, B.map_comp, hP, ← homPoint_map, hg]
    have h2 : B.map inclE (homPoint h _ (baseChangePointEquiv A Z.W (e.symm a'))) =
        homPoint h _ (baseChangePointEquiv A (Ω F) a') := by
      rw [← homPoint_map, hincl, ← baseChangePointEquiv_map, ← he, e.apply_symm_apply]
    apply Additive.toMul.injective
    exact valuativeLift_unique Z.W (congrArg Additive.toMul (h1.trans h2.symm))
  rw [B.map_comp, hW, ← homPoint_map, ← baseChangePointEquiv_map, hred]

end MarkedPlace

namespace PartI

open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar integers mem_integers)

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable {E : IntermediateField ℚ K}

section IntegralLocalEmbedding

variable {w : HeightOneSpectrum (𝓞 K)} {ℓ : ℕ} [Fact ℓ.Prime]
  {β : AlgebraicClosure (SAV.Place.finite w).Completion →+* PadicAlgCl ℓ}

/-- An integral local embedding maps the integers of the completion into the integers. -/
theorem IsIntegralLocalEmbedding.norm_le_one (hβ : IsIntegralLocalEmbedding w β)
    {x : (SAV.Place.finite w).Completion} (hx : ‖x‖ ≤ 1) :
    ‖β (algebraMap _ (AlgebraicClosure (SAV.Place.finite w).Completion) x)‖ ≤ 1 := by
  have hx' : ∀ y : w.adicCompletion K, ‖y‖ ≤ 1 → y ∈ w.adicCompletionIntegers K := fun y hy ↦ by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact Valued.toNormedField.norm_le_one_iff.mp hy
  exact mem_integers.mp (hβ x (hx' x hx))

/-- An integral local embedding at `w` into `ℚ̄_ℓ` forces `w ∣ ℓ`. -/
theorem IsIntegralLocalEmbedding.norm_natCast_lt_one (hβ : IsIntegralLocalEmbedding w β) :
    ‖(ℓ : (SAV.Place.finite w).Completion)‖ < 1 := by
  by_contra h
  have h1 : ‖(ℓ : (SAV.Place.finite w).Completion)‖ = 1 :=
    le_antisymm (IsUltrametricDist.norm_natCast_le_one _ _) (not_lt.mp h)
  have := hβ.norm_le_one (x := (ℓ : (SAV.Place.finite w).Completion)⁻¹) (by
    rw [norm_inv, h1, inv_one])
  rw [map_inv₀, map_inv₀, map_natCast, map_natCast, norm_inv] at this
  have hp : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 :=
    OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one ℓ (PadicAlgCl ℓ)
  have hp0 : 0 < ‖(ℓ : PadicAlgCl ℓ)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  exact absurd this (not_le.mpr (one_lt_inv₀ hp0 |>.mpr hp))

/-- An integral local embedding is continuous on the completion: it maps `ℓ^n` times the
integers into `ℓ^n` times the integers of `ℚ̄_ℓ`. -/
theorem IsIntegralLocalEmbedding.continuous (hβ : IsIntegralLocalEmbedding w β) :
    Continuous fun x : (SAV.Place.finite w).Completion ↦
      β (algebraMap _ (AlgebraicClosure (SAV.Place.finite w).Completion) x) := by
  let h : (SAV.Place.finite w).Completion →+* PadicAlgCl ℓ :=
    β.comp (algebraMap _ (AlgebraicClosure (SAV.Place.finite w).Completion))
  change Continuous h
  refine continuous_of_continuousAt_zero h.toAddMonoidHom ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hp : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 :=
    OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one ℓ (PadicAlgCl ℓ)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp
  have hℓ0 : (ℓ : (SAV.Place.finite w).Completion) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  refine ⟨‖(ℓ : (SAV.Place.finite w).Completion)‖ ^ n,
    pow_pos (norm_pos_iff.mpr hℓ0) n, fun x hx ↦ ?_⟩
  rw [dist_zero_right] at hx
  rw [map_zero, dist_zero_right]
  have hy : ‖x / (ℓ : (SAV.Place.finite w).Completion) ^ n‖ ≤ 1 := by
    rw [norm_div, norm_pow]
    exact (div_le_one (pow_pos (norm_pos_iff.mpr hℓ0) n)).mpr hx.le
  have hx' : x = (ℓ : (SAV.Place.finite w).Completion) ^ n *
      (x / (ℓ : (SAV.Place.finite w).Completion) ^ n) := by
    rw [mul_div_cancel₀ _ (pow_ne_zero n hℓ0)]
  change ‖h x‖ < ε
  rw [hx', map_mul, map_pow, map_natCast, norm_mul, norm_pow]
  calc ‖(ℓ : PadicAlgCl ℓ)‖ ^ n * ‖h (x / (ℓ : (SAV.Place.finite w).Completion) ^ n)‖
      ≤ ‖(ℓ : PadicAlgCl ℓ)‖ ^ n * 1 :=
        mul_le_mul_of_nonneg_left (hβ.norm_le_one hy) (pow_nonneg (norm_nonneg _) n)
    _ < ε := by rwa [mul_one]

/-- On `ℚ_ℓ`, an integral local embedding is the inclusion `ℚ_ℓ ⊆ ℚ̄_ℓ`, for every continuous
`ℚ_ℓ → K_w`: both are continuous and agree on the dense subfield `ℚ`. -/
theorem IsIntegralLocalEmbedding.apply_algebraMap_eq (hβ : IsIntegralLocalEmbedding w β)
    (ι : ℚ_[ℓ] →+* (SAV.Place.finite w).Completion) (hι : Continuous ι) (x : ℚ_[ℓ]) :
    β (algebraMap _ (AlgebraicClosure (SAV.Place.finite w).Completion) (ι x)) =
      algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) x := by
  have h := (Padic.denseRange_ratCast ℓ).equalizer (hβ.continuous.comp hι)
    (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) (funext fun q ↦ by simp)
  exact congrFun h x

end IntegralLocalEmbedding

section LevelPoint

variable (j : AlgebraicClosure ℚ →+* Kbar K F)

/-- The map of points `B_ℚ̄(R) → ∏_σ F(Twist σ R)` used to define `levelPoint`, natural in the
`ℚ̄`-algebra `R`. -/
theorem levelSplit_map {Fb : AbVar E} (W : Restriction ℚ E Fb) {R L : Type} [CommRing R]
    [Algebra ℚ R] [Algebra (AlgebraicClosure ℚ) R] [IsScalarTower ℚ (AlgebraicClosure ℚ) R]
    [CommRing L] [Algebra ℚ L] [Algebra (AlgebraicClosure ℚ) L]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) L] (ψ : R →ₐ[AlgebraicClosure ℚ] L)
    (x : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point R) (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) :
    piRingPointEquiv Fb (fun σ : E →ₐ[ℚ] AlgebraicClosure ℚ ↦ Twist σ L)
        (Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) L)
          (W.pointEquiv L (baseChangePointEquiv W.abVar L
            ((W.abVar.baseChange (AlgebraicClosure ℚ)).map ψ x)))) σ =
      Fb.map (twistMap σ ψ)
        (piRingPointEquiv Fb (fun σ : E →ₐ[ℚ] AlgebraicClosure ℚ ↦ Twist σ R)
          (Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) R)
            (W.pointEquiv R (baseChangePointEquiv W.abVar R x))) σ) := by
  rw [baseChangePointEquiv_map, Restriction.pointEquiv_map]
  have h1 : Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) L)
      (Fb.map (Algebra.TensorProduct.map (AlgHom.id E E) (ψ.restrictScalars ℚ))
        (W.pointEquiv R (baseChangePointEquiv W.abVar R x))) =
      Fb.map (piMap (K := E) (fun σ => Twist σ R) (fun σ => twistMap σ ψ))
        (Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) R)
          (W.pointEquiv R (baseChangePointEquiv W.abVar R x))) := by
    change Fb.map _ (Fb.map _ _) = Fb.map _ (Fb.map _ _)
    rw [← Fb.map_comp, ← Fb.map_comp]
    refine congrArg (fun f => Fb.map f _) ?_
    apply AlgHom.ext
    intro t
    exact splitHom_map ψ t
  rw [h1, piRingPointEquiv_map]

open Classical in
/-- Pushed forward along a `ℚ̄`-algebra map `ψ : LevelChartRing U s → L` to a field, the point
`levelPoint` of `B = (Res_{E/ℚ} F)_{ℚ̄}` is the base change of a point `Q ∈ B(M)` pushed along
`κ : M → L` as soon as the coordinates agree: at every `σ : E → ℚ̄`, `ψ` on the chart of the
coordinate `ι = j ∘ σ` carries `P (s ι)` to the image of `Q` under `E ⊗ M → L`,
`e ⊗ m ↦ σ(e) κ(m)` (through `B(M) = F(E ⊗_ℚ M)` and `E ⊗_ℚ L = ∏_σ L`). -/
theorem levelPoint_map_eq_toBaseChange (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool)
    {Fb : AbVar E} (W : Restriction ℚ E Fb) (P : ∀ b : Bool, Fb.Point (LevelCoord K F E U b))
    {L : Type} [Field L] [Algebra ℚ L] [Algebra (AlgebraicClosure ℚ) L]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) L] (ψ : LevelChartRing K F E U s →+* L)
    (hψ : ∀ c, ψ (algebraMap (Kbar K F) _ (j c)) = algebraMap (AlgebraicClosure ℚ) L c)
    {M : Type} [CommRing M] [Algebra ℚ M] (κ : M →ₐ[ℚ] L) (Q : W.abVar.Point M)
    (h : ∀ σ : E →ₐ[ℚ] AlgebraicClosure ℚ,
      ∃ κσ : LevelCoord K F E U (s (coordOf j σ)) →ₐ[E] Twist σ L,
        (∀ x, (κσ x : L) = ψ (PiTensorProduct.singleAlgHom (R := Kbar K F)
          (A := fun ι : Coord K F E ↦ LevelRing K F E U (s ι) ι) (coordOf j σ) x)) ∧
        Fb.map κσ (P (s (coordOf j σ))) =
          Fb.map (Algebra.TensorProduct.lift (Algebra.ofId E (Twist σ L))
            ((toTwist σ L).comp κ) fun _ _ ↦ .all _ _) (W.pointEquiv M Q)) :
    letI := levelAlgebra (E := E) j U s
    (W.abVar.baseChange (AlgebraicClosure ℚ)).map
        ({ ψ with commutes' := hψ } : LevelChartRing K F E U s →ₐ[AlgebraicClosure ℚ] L)
        (levelPoint j U s W P) =
      toBaseChange (k := AlgebraicClosure ℚ) W.abVar (W.abVar.map κ Q) := by
  let := levelAlgebra (E := E) j U s
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) (LevelChartRing K F E U s) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let ψ' : LevelChartRing K F E U s →ₐ[AlgebraicClosure ℚ] L := { ψ with commutes' := hψ }
  let Φ (R : Type) [CommRing R] [Algebra ℚ R] [Algebra (AlgebraicClosure ℚ) R]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) R] :=
    ((baseChangePointEquiv (k := AlgebraicClosure ℚ) W.abVar R).trans <| (W.pointEquiv R).trans <|
      (Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) R)).trans <|
        piRingPointEquiv Fb fun σ : E →ₐ[ℚ] AlgebraicClosure ℚ ↦ Twist σ R)
  apply (Φ L).injective
  funext σ
  obtain ⟨κσ, hκσ, hσ⟩ := h σ
  have hlp : levelPoint j U s W P = (Φ (LevelChartRing K F E U s)).symm
      fun σ ↦ Fb.map (levelCoordIncl j U s σ) (P (s (coordOf j σ))) := rfl
  have hL : Φ L ((W.abVar.baseChange (AlgebraicClosure ℚ)).map ψ' (levelPoint j U s W P)) σ =
      Fb.map (twistMap σ ψ') (Φ (LevelChartRing K F E U s) (levelPoint j U s W P) σ) :=
    levelSplit_map W ψ' _ σ
  change Φ L ((W.abVar.baseChange (AlgebraicClosure ℚ)).map ψ' (levelPoint j U s W P)) σ = _
  rw [hL, hlp, AddEquiv.apply_symm_apply, ← Fb.map_comp]
  have hk : (twistMap σ ψ').comp (levelCoordIncl j U s σ) = κσ :=
    AlgHom.ext fun x ↦ (hκσ x).symm
  rw [hk, hσ]
  change _ = piRingPointEquiv Fb (fun σ : E →ₐ[ℚ] AlgebraicClosure ℚ ↦ Twist σ L)
    (Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) L)
      (W.pointEquiv L (baseChangePointEquiv W.abVar L
        (toBaseChange (k := AlgebraicClosure ℚ) W.abVar (W.abVar.map κ Q))))) σ
  rw [baseChangePointEquiv_toBaseChange, Restriction.pointEquiv_map, piRingPointEquiv_apply]
  change _ = Fb.map _ (Fb.map _ (Fb.map _ _))
  rw [← Fb.map_comp, ← Fb.map_comp]
  refine congrArg (fun u ↦ Fb.map u (W.pointEquiv M Q)) ?_
  apply Algebra.TensorProduct.ext'
  intro e m
  change _ = splitHom (k := ℚ) (Ω := AlgebraicClosure ℚ) L (e ⊗ₜ[ℚ] κ m) σ
  rw [splitHom_tmul]
  rfl

/-- The map of the cover space to `B` at the kernel of a `ℚ̄`-algebra map `ψ` to a field is the
image of `levelPoint` pushed forward along `ψ`. -/
theorem levelMap_ker_eq_image (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) {Fb : AbVar E}
    (W : Restriction ℚ E Fb) (P : ∀ b : Bool, Fb.Point (LevelCoord K F E U b))
    {L : Type} [Field L] [Algebra (AlgebraicClosure ℚ) L] (ψ : LevelChartRing K F E U s →+* L)
    (hψ : ∀ c, ψ (algebraMap (Kbar K F) _ (j c)) = algebraMap (AlgebraicClosure ℚ) L c) :
    letI := levelAlgebra (E := E) j U s
    levelMap j U s W P ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩ =
      AV.image ((W.abVar.baseChange (AlgebraicClosure ℚ)).map
        ({ ψ with commutes' := hψ } : LevelChartRing K F E U s →ₐ[AlgebraicClosure ℚ] L)
        (levelPoint j U s W P)) := by
  let := levelAlgebra (E := E) j U s
  let ψ' : LevelChartRing K F E U s →ₐ[AlgebraicClosure ℚ] L := { ψ with commutes' := hψ }
  have h1 : AV.image ((W.abVar.baseChange (AlgebraicClosure ℚ)).map ψ' (levelPoint j U s W P)) =
      (Additive.toMul (levelPoint j U s W P)).left
        ((SAV.specMap ψ').left (default : PrimeSpectrum L)) := rfl
  rw [h1, specMap_left]
  unfold levelMap
  congr 1
  apply PrimeSpectrum.ext
  change RingHom.ker ψ = Ideal.comap ψ (default : PrimeSpectrum L).asIdeal
  rw [show (default : PrimeSpectrum L) = ⟨⊥, Ideal.isPrime_bot⟩ from Subsingleton.elim _ _]
  rfl

open Classical in
/-- **One coordinate of the value at the kernel of a residue map** (draft Theorem 7.5,
layerfinite.tex l.231–232 and l.243–245). Let `ψ : LevelChartRing U s → ℚ̄_ℓ` be `ℚ̄`-linear
through `j` and, on the chart of the coordinate `ι = j ∘ σ`, the residue map `β ∘ r` of a mark
`Z` at `w` after an element `g` that fixes the generic value `a'` (with `IsIntegralLocalEmbedding`
for `β`). Suppose the reduction of `a'` at `Z` is the local value `y ∈ A(K_w)`, and `y` is the
image of `Q ∈ A(E ⊗ ℚ_ℓ)` under `e ⊗ x ↦ e · ι(x)`. Then on that chart `ψ` is an `E`-algebra map
to the twist by `σ` carrying `P` to the image of `h(Q)` under `e ⊗ x ↦ σ(e) x`.

On `E`, `β` is `σ` followed by `ℚ̄ → ℚ̄_ℓ` (the `E`-linearity of the chart inclusion and `hψ`);
on `ℚ_ℓ` it is the inclusion, as it is continuous on `K_w`
(`IsIntegralLocalEmbedding.apply_algebraMap_eq`). -/
theorem exists_levelCoord_map_eq_of_mark (j : AlgebraicClosure ℚ →+* Kbar K F)
    (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) (σ : E →ₐ[ℚ] AlgebraicClosure ℚ)
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (PadicAlgCl ℓ)]
    (ψ : LevelChartRing K F E U s →+* PadicAlgCl ℓ)
    (hψ : ∀ c, ψ (algebraMap (Kbar K F) _ (j c)) = algebraMap (AlgebraicClosure ℚ) _ c)
    {A B : AbVar E} (h : A.sch ⟶ B.sch) [IsMonHom h]
    (P : B.Point (LevelCoord K F E U (s (coordOf j σ)))) (a' : (A.baseChange K).Point (Ω F))
    (hP : B.map (levelCoordVal U _) P = homPoint h _ (baseChangePointEquiv A (Ω F) a'))
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {w : HeightOneSpectrum (𝓞 K)} (Z : MarkedPlace φ f (SAV.Place.finite w))
    (g : Gal(Ω F / F))
    (hg : A.map (galAlgHomE g) (baseChangePointEquiv A (Ω F) a') = baseChangePointEquiv A (Ω F) a')
    {β : AlgebraicClosure (SAV.Place.finite w).Completion →+* PadicAlgCl ℓ}
    (hβ : IsIntegralLocalEmbedding w β)
    (hψg : ∀ x : levelChart K F U (s (coordOf j σ)), ∃ hx : g x ∈ Z.W,
      ψ (PiTensorProduct.singleAlgHom (R := Kbar K F)
        (A := fun ι ↦ LevelRing K F E U (s ι) ι) (coordOf j σ) x) = β (Z.r ⟨g x, hx⟩))
    (y : (A.baseChange K).Point (SAV.Place.finite w).Completion)
    (hy : PointKummer.reduce (A.baseChange K) Z.r a' = (A.baseChange K).toGeom _ y)
    (Q : A.Point (E ⊗[ℚ] ℚ_[ℓ])) (ι : ℚ_[ℓ] →+* (SAV.Place.finite w).Completion)
    (hι : Continuous ι)
    (hQ : A.map (Algebra.TensorProduct.lift (Algebra.ofId E _) ι.toRatAlgHom
      fun _ _ ↦ .all _ _) Q = baseChangePointEquiv A _ y) :
    ∃ κσ : LevelCoord K F E U (s (coordOf j σ)) →ₐ[E] Twist σ (PadicAlgCl ℓ),
      (∀ x, (κσ x : PadicAlgCl ℓ) = ψ (PiTensorProduct.singleAlgHom (R := Kbar K F)
        (A := fun ι : Coord K F E ↦ LevelRing K F E U (s ι) ι) (coordOf j σ) x)) ∧
      B.map κσ P = B.map (Algebra.TensorProduct.lift (Algebra.ofId E (Twist σ (PadicAlgCl ℓ)))
        ((toTwist σ (PadicAlgCl ℓ)).comp (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).toRatAlgHom)
        fun _ _ ↦ .all _ _) (homPoint h _ Q) := by
  have hgW : ∀ x : levelChart K F U (s (coordOf j σ)), g x ∈ Z.W := fun x ↦ (hψg x).1
  obtain ⟨r, hr, hrP⟩ := Z.exists_map_levelCoord_eq_homPoint_reduce h P a' hP g hg hgW
  let := levelAlgebra (E := E) j U s
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) (LevelChartRing K F E U s) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let ψ' : LevelChartRing K F E U s →ₐ[AlgebraicClosure ℚ] PadicAlgCl ℓ :=
    { ψ with commutes' := hψ }
  let k := (twistMap σ ψ').comp (levelCoordIncl j U s σ)
  -- On `E`, `β` is `σ` followed by `ℚ̄ → ℚ̄_ℓ`.
  have hβE (e : E) : β (algebraMap E (AlgebraicClosure (SAV.Place.finite w).Completion) e) =
      algebraMap E (Twist σ (PadicAlgCl ℓ)) e := by
    let x : LevelCoord K F E U (s (coordOf j σ)) := algebraMap E _ e
    have h1 : β (algebraMap E (AlgebraicClosure (SAV.Place.finite w).Completion) e) =
        β (r x) := by rw [r.commutes]
    have h2 : β (r x) = ψ (PiTensorProduct.singleAlgHom (R := Kbar K F)
        (A := fun ι ↦ LevelRing K F E U (s ι) ι) (coordOf j σ) x) :=
      ((hψg x).2.trans (congrArg β (hr x).symm)).symm
    have h3 : (k x : PadicAlgCl ℓ) = algebraMap E (Twist σ (PadicAlgCl ℓ)) e := k.commutes e
    exact h1.trans (h2.trans h3)
  let β' : AlgebraicClosure (SAV.Place.finite w).Completion →ₐ[E] Twist σ (PadicAlgCl ℓ) :=
    { β with commutes' := hβE }
  refine ⟨β'.comp r, fun x ↦ ?_, ?_⟩
  · rw [(hψg x).2]
    exact congrArg β (hr x)
  have htg : baseChangePointEquiv A _ ((A.baseChange K).toGeom _ y) =
      A.map ((SAV.toClosure K (SAV.Place.finite w).Completion).restrictScalars E)
        (baseChangePointEquiv A _ y) :=
    baseChangePointEquiv_map A _ (SAV.toClosure K _) _
  rw [B.map_comp, hrP, hy, ← homPoint_map, ← homPoint_map, htg, ← hQ, ← A.map_comp,
    ← A.map_comp]
  congr 3
  apply Algebra.TensorProduct.ext'
  intro e x
  rw [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
    map_mul, Algebra.ofId_apply, Algebra.ofId_apply, AlgHom.commutes]
  congr 1
  exact hβ.apply_algebraMap_eq ι hι x

end LevelPoint

/-- **Points over `E ⊗ ℚ_ℓ` from points over the completions of `E`** (layerfinite.tex
l.243–244: "`B(ℚ_ℓ) = ∏_{v ∣ ℓ} F_b(K_v)`"). Let `E ⊆ K` be number fields, `X` an abelian
variety over `E` and `ℓ` a prime. Points `z_u ∈ X(E_u)`, one at each finite place `u` of `E`,
come from one point `Z ∈ X(E ⊗ ℚ_ℓ)`: for every finite place `w` of `K` and every continuous
`ι : ℚ_ℓ → K_w` (so `w ∣ ℓ`), the image of `Z` under `e ⊗ x ↦ e · ι(x)` is the image of `z_u`
under a continuous `E`-embedding `E_u → K_w`, for some `u` (the place of `E` under `w`).

This is the semi-local decomposition `ℚ_ℓ ⊗_ℚ E ≅ ∏_{u ∣ ℓ} E_u` (J. Neukirch, *Algebraic Number
Theory*, Springer, 1999, Chapter II, Proposition (8.3); TauCeti's `TauCeti.semilocalEquiv`),
with `X(∏_i R_i) = ∏_i X(R_i)` for finitely many `R_i` (`piRingPointEquiv`), `ℚ_ℓ` as the
completion of `ℚ` at `ℓ`, and the completion map `E_u → K_w` for `w ∣ u`
(`IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension`): `Z` is the family `(z_u)_{u ∣ ℓ}`,
and `e ⊗ x ↦ e · ι(x)` is the projection to `E_u` followed by `E_u → K_w`, as both are
continuous in `x` and agree on `ℚ`.

Proof: from `Semilocal.padicSemilocalEquiv` and `piRingPointEquiv`. -/
theorem exists_point_tensor_padic {X : AbVar E} (ℓ : ℕ) [Fact ℓ.Prime]
    (z : ∀ u : HeightOneSpectrum (𝓞 E), X.Point (SAV.Place.finite u).Completion) :
    ∃ Z : X.Point (E ⊗[ℚ] ℚ_[ℓ]), ∀ (w : HeightOneSpectrum (𝓞 K))
      (ι : ℚ_[ℓ] →+* (SAV.Place.finite w).Completion), Continuous ι →
      ∃ (u : HeightOneSpectrum (𝓞 E))
        (θ : (SAV.Place.finite u).Completion →ₐ[E] (SAV.Place.finite w).Completion),
        Continuous θ ∧
          X.map (Algebra.TensorProduct.lift (Algebra.ofId E _) ι.toRatAlgHom
            fun _ _ ↦ .all _ _) Z = X.map θ (z u) := by
  let I := {u : HeightOneSpectrum (𝓞 E) //
    u.asIdeal.LiesOver (Semilocal.padicPrime ℓ).asIdeal}
  let Δ := Semilocal.padicSemilocalEquiv ℓ E
  let R : I → Type := fun u ↦ u.1.adicCompletion E
  refine ⟨X.map Δ.symm.toAlgHom ((piRingPointEquiv X R).symm fun u ↦ z u.1),
    fun w ι hι ↦ ?_⟩
  -- `w` lies over `ℓ`, and so does the place `u` of `E` under it.
  have hw : w.asIdeal.LiesOver (Semilocal.padicPrime ℓ).asIdeal :=
    Semilocal.liesOver_padicPrime_of_norm_lt_one ℓ w
      (norm_natCast_lt_one_of_continuous w ι hι)
  let u : HeightOneSpectrum (𝓞 E) := w.under (𝓞 E)
  have hu : u.asIdeal.LiesOver (Semilocal.padicPrime ℓ).asIdeal :=
    Ideal.LiesOver.tower_bot w.asIdeal u.asIdeal _
  -- The completion map `θ : E_u → K_w`.
  let θ : u.adicCompletion E →ₐ[E] w.adicCompletion K :=
    { toRingHom := u.adicCompletionExtension E K w
      commutes' := fun e ↦ u.adicCompletionExtension_coe E K w e }
  have hθ : Continuous θ := u.continuous_adicCompletionExtension E K w
  -- On `ℚ_ℓ`, `ι` is `ℚ_ℓ → E_u → K_w`: both are continuous and agree on `ℚ`.
  let j : ℚ_[ℓ] →+* w.adicCompletion K :=
    θ.toRingHom.comp (Semilocal.padicToCompletion ℓ E ⟨u, hu⟩)
  have hj : Continuous j := hθ.comp (Semilocal.continuous_padicToCompletion ℓ E ⟨u, hu⟩)
  have hιj : ∀ x, ι x = j x := congrFun <| (Padic.denseRange_ratCast ℓ).equalizer hι hj
    (funext fun q ↦ (map_ratCast ι q).trans (map_ratCast j q).symm)
  -- Hence `e ⊗ x ↦ e · ι(x)` is the projection to `E_u` followed by `θ`.
  have key (t : E ⊗[ℚ] ℚ_[ℓ]) : Algebra.TensorProduct.lift (Algebra.ofId E _) ι.toRatAlgHom
      (fun _ _ ↦ .all _ _) t = θ (Δ t ⟨u, hu⟩) := by
    induction t with
    | tmul e x =>
      rw [Algebra.TensorProduct.lift_tmul, Semilocal.padicSemilocalEquiv_tmul, map_mul,
        AlgHom.commutes, Algebra.ofId_apply]
      congr 1
      exact hιj x
    | add s t hs ht =>
      rw [map_add, map_add, hs, ht, Pi.add_apply, map_add]
      rfl
  have hmap : (Algebra.TensorProduct.lift (Algebra.ofId E _) ι.toRatAlgHom
      fun _ _ ↦ .all _ _).comp Δ.symm.toAlgHom =
        θ.comp (Pi.evalAlgHom E R ⟨u, hu⟩) := by
    refine AlgHom.ext fun y ↦ ?_
    obtain ⟨t, rfl⟩ := Δ.surjective y
    exact (congrArg _ (Δ.symm_apply_apply t)).trans (key t)
  refine ⟨u, θ, hθ, ?_⟩
  have hz : X.map (Pi.evalAlgHom E R ⟨u, hu⟩) ((piRingPointEquiv X R).symm fun u ↦ z u.1) =
      z u :=
    (piRingPointEquiv_apply X R _ ⟨u, hu⟩).symm.trans
      (congrFun ((piRingPointEquiv X R).apply_symm_apply fun u ↦ z u.1) ⟨u, hu⟩)
  rw [← X.map_comp, hmap]
  exact (X.map_comp θ _ _).trans (congrArg (X.map θ) hz)

end PartI

end SectionConjecture
