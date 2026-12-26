import SectionConjecture.PartI.NormalizedAbel
import SectionConjecture.PartI.UnramifiedRadicals

/-!
# A section divides the class of the torsor `Pic¹`

Let `X` be a smooth projective curve over a field `K` of characteristic zero with function field
`F`, `J` its Jacobian and `x₀ ∈ X(K̄)`. The class of the torsor `Pic¹_X` in `H¹(K, J)` is given by
the cocycle `σ ↦ [σ x₀ - x₀] ∈ J(K̄)`. A section `s` of `π₁(X) → G_K` makes this class divisible by
every `N > 0` in `H¹(K, J)`, and here is an explicit cocycle `c` with `N c(σ) = [σ x₀ - x₀]`
(`exists_cocycle_of_section`).

Let `η ∈ X(Ω)` be the generic point, `a = [η - x₀] ∈ J(Ω)` and `y ∈ J(Ω)` with `N y = a`. For
`g ∈ Gal(Ω/F)` with restriction `σ` to `K̄`, `a - g a = [σ x₀ - x₀]`. As `J(K̄)` is divisible and
contains the torsion of `J(Ω)`, the point `y - g y` is defined over `K̄`. So `g ↦ y - g y` is a
continuous cocycle of `Gal(Ω/F)` in `J(K̄)`, and `N (y - g y) = [σ x₀ - x₀]`. It is trivial on the
inertia groups of the places of `X`, since division by `N` on `J` is étale
(`PointKummer.fixed_division_of_fixed_inertiaKernel`), so it is a cocycle of `π₁(X)`. Compose it
with `s`.

This is one half of D. Harari and T. Szamuely, *Galois sections for abelianized fundamental groups*,
Math. Ann. 344 (2009), 779–800, arXiv:0808.2556, Theorem 1.2: if the abelianized fundamental
extension splits, the class of the torsor `Alb¹_X` lies in the maximal divisible subgroup of
`H¹(K, Alb_X)`. We need only the divisibility by each `N`.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory SAV AbelKummer ConstantExtension

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The class `[w - q] ∈ J(k)` of the difference of two `k`-points of `X`, the value at `w` of the
Abel–Jacobi map based at `q`. -/
abbrev pointDiff {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) {k : Type} [Field k]
    [Algebra K k] (q w : spec K k ⟶ X.toOver) : (ofTC 𝒥.J).Point k :=
  abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec q)) (AlgHom.id K k) w

/-- `[q - q] = 0`. -/
theorem pointDiff_self {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) {k : Type} [Field k]
    [Algebra K k] (q : spec K k ⟶ X.toOver) : pointDiff 𝒥 q q = 0 := by
  have h := abelValue_abelJacobi_translate 𝒥 q q q
  rwa [sub_self] at h

/-- `y - g y` for a division point `y` of the class `[η - x₀]` of the generic point is defined
over `K̄`, and its multiple by `N` is `[σ x₀ - x₀]`, where `σ` is the restriction of `g`. -/
theorem exists_sub_map_eq_of_nsmul_eq [CharZero K] {X : SmoothProjCurve K}
    (𝒥 : X.AbelJacobiSystem) (η : spec K F ⟶ X.toOver) (x₀ : spec K (Kbar K F) ⟶ X.toOver)
    {N : ℕ} (hN : 0 < N) {y : (ofTC 𝒥.J).Point (Ω F)}
    (hy : N • y = pointDiff 𝒥 (specMap (Kbar K F).val ≫ x₀)
      (specMap (IsScalarTower.toAlgHom K F (Ω F)) ≫ η)) (g : Gal(Ω F / F)) :
    ∃ t : (ofTC 𝒥.J).Point (Kbar K F),
      (ofTC 𝒥.J).map (Kbar K F).val t =
          y - (ofTC 𝒥.J).map (g.toAlgHom.restrictScalars K) y ∧
        N • t = pointDiff 𝒥 x₀ (specMap (res K F g).toAlgHom ≫ x₀) := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let i := (Kbar K F).val
  let b := IsScalarTower.toAlgHom K F (Ω F)
  let g' : Ω F ≃ₐ[K] Ω F := g.restrictScalars K
  have hb : g'.toAlgHom.comp b = b := AlgHom.ext g.commutes
  have hi : g'.toAlgHom.comp i = i.comp (res K F g).toAlgHom :=
    AlgHom.ext fun c ↦ (res_apply_coe K F g c).symm
  have hη : specMap g'.toAlgHom ≫ specMap b ≫ η = specMap b ≫ η := by
    rw [← Category.assoc, ← specMap_comp, hb]
  have hx : specMap g'.toAlgHom ≫ specMap i ≫ x₀ =
      specMap i ≫ specMap (res K F g).toAlgHom ≫ x₀ := by
    rw [← Category.assoc, ← specMap_comp, hi, specMap_comp, Category.assoc]
  have hdiff : N • (y - (ofTC 𝒥.J).map g'.toAlgHom y) =
      (ofTC 𝒥.J).map i (pointDiff 𝒥 x₀ (specMap (res K F g).toAlgHom ≫ x₀)) := by
    have h := abelValue_specMap 𝒥 g' (specMap i ≫ x₀) (specMap b ≫ η)
    rw [hη, hx] at h
    rw [smul_sub, ← map_nsmul, hy, sub_eq_iff_eq_add',
      map_abelValue_abelJacobi 𝒥 i]
    exact h
  obtain ⟨u, hu⟩ := PowAPI.surj (ofTC 𝒥.J) (Kbar K F) hN
    (pointDiff 𝒥 x₀ (specMap (res K F g).toAlgHom ≫ x₀))
  change N • u = _ at hu
  have htor : N • (y - (ofTC 𝒥.J).map g'.toAlgHom y - (ofTC 𝒥.J).map i u) = 0 := by
    rw [smul_sub, hdiff, ← map_nsmul, hu, sub_self]
  obtain ⟨v, -, hv⟩ := PowAPI.desc (ofTC 𝒥.J) hN i _ htor
  have ht : (ofTC 𝒥.J).map i (v + u) = y - (ofTC 𝒥.J).map g'.toAlgHom y := by
    rw [map_add, hv, sub_add_cancel]
  refine ⟨v + u, ht, (ofTC 𝒥.J).map_injective i ?_⟩
  rw [map_nsmul, ht, hdiff]

/-- **A section divides the class of `Pic¹_X`.** For a Galois section `s` of a curve `X` and every
`N > 0` there is a continuous cocycle `c : G_K → J(K̄)` with `N c(σ) = [σ x₀ - x₀]`. -/
theorem exists_cocycle_of_section [CharZero K] {X : SmoothProjCurve K}
    (𝒥 : X.AbelJacobiSystem) (η : spec K F ⟶ X.toOver) (x₀ : spec K (Kbar K F) ⟶ X.toOver)
    (s : GaloisSection K F) {N : ℕ} (hN : 0 < N) :
    ∃ c : GK K F → (ofTC 𝒥.J).Point (Kbar K F), IsLocallyConstant c ∧
      (∀ σ τ, c (σ * τ) = c σ + (ofTC 𝒥.J).map σ.toAlgHom (c τ)) ∧
      ∀ σ, N • c σ = pointDiff 𝒥 x₀ (specMap σ.toAlgHom ≫ x₀) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let J := ofTC 𝒥.J
  let i := (Kbar K F).val
  let act (g : Gal(Ω F / F)) : J.Point (Ω F) →+ J.Point (Ω F) :=
    J.map (g.toAlgHom.restrictScalars K)
  obtain ⟨y, hy⟩ := PowAPI.surj J (Ω F) hN
    (pointDiff 𝒥 (specMap (Kbar K F).val ≫ x₀) (specMap (IsScalarTower.toAlgHom K F (Ω F)) ≫ η))
  choose t ht htN using exists_sub_map_eq_of_nsmul_eq 𝒥 η x₀ hN hy
  change N • y = _ at hy
  have hinj : Function.Injective (J.map i) := J.map_injective i
  have hact (g h : Gal(Ω F / F)) (x : J.Point (Ω F)) : act (g * h) x = act g (act h x) :=
    J.map_comp (g.toAlgHom.restrictScalars K) (h.toAlgHom.restrictScalars K) x
  have hcoc (g h : Gal(Ω F / F)) : t (g * h) = t g + J.map (res K F g).toAlgHom (t h) := by
    apply hinj
    have hi : i.comp (res K F g).toAlgHom = (g.toAlgHom.restrictScalars K).comp i :=
      AlgHom.ext fun c ↦ res_apply_coe K F g c
    rw [map_add, ← J.map_comp, hi, J.map_comp, ht, ht, ht, map_sub]
    change y - act (g * h) y = y - act g y + (act g y - act g (act h y))
    rw [hact]
    abel
  -- the cocycle is trivial on inertia
  have hres (g : Gal(Ω F / F)) (hg : g ∈ inertiaKernel K F) : res K F g = 1 :=
    inertiaKernel_le_ker_res hg
  have hN0 (g : Gal(Ω F / F)) (hg : g ∈ inertiaKernel K F) : N • t g = 0 := by
    rw [htN, hres g hg]
    exact (congrArg (pointDiff 𝒥 x₀) ((congrArg (· ≫ x₀) specMap_id).trans
      (Category.id_comp x₀))).trans (pointDiff_self 𝒥 x₀)
  have hin (g : Gal(Ω F / F)) (hg : g ∈ inertiaKernel K F) : t g = 0 := by
    apply hinj
    rw [ht, map_zero, sub_eq_zero]
    refine (PointKummer.fixed_division_of_fixed_inertiaKernel J hN y (fun τ hτ ↦ ?_) g hg).symm
    have h := congrArg (J.map i) (hN0 τ hτ)
    rw [map_nsmul, ht, map_zero, smul_sub, sub_eq_zero, ← map_nsmul] at h
    exact h.symm
  -- descend to `π₁(X)`
  let T : Pi1 K F → J.Point (Kbar K F) := Quotient.lift t fun g h hgh ↦ by
    rw [← mul_inv_cancel_left g h, hcoc, hin _ (QuotientGroup.leftRel_apply.mp hgh), map_zero,
      add_zero]
  have hT (g : Gal(Ω F / F)) : T g = t g := rfl
  have htc : IsLocallyConstant t :=
    IsLocallyConstant.desc t (J.map i) (by
      have h : J.map i ∘ t = (fun x ↦ y - x) ∘ fun g : Gal(Ω F / F) ↦ act g y :=
        funext fun g ↦ ht g
      rw [h]
      exact (isLocallyConstant_functionFieldOrbit J y).comp _) hinj
  have hTc : IsLocallyConstant T := fun S ↦
    isOpen_coinduced.mpr (htc S)
  refine ⟨fun σ ↦ T (s.toHom σ), hTc.comp_continuous s.toHom.continuous_toFun, fun σ τ ↦ ?_,
    fun σ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (s.toHom σ)
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (s.toHom τ)
    dsimp only
    rw [map_mul, ← hg, ← hh, ← QuotientGroup.mk_mul, hT, hT, hT, hcoc, s.isSection σ g hg]
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (s.toHom σ)
    dsimp only
    rw [← hg, hT, htN, s.isSection σ g hg]

end SectionConjecture.Standard
