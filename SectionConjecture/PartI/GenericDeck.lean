import SectionConjecture.PartI.DeckFibres
import SectionConjecture.PartI.GeomLevelField
import SectionConjecture.PartI.RetainedClasses
import SectionConjecture.PartI.UniformAffineLevels

/-!
# The deck action of `Δ/Δ_n` on the generic point of `C_{n,K̄}`

Draft §5, splitglobal.tex l.9–12: the covers `C_n` of `X` have geometric deck group `J_X[p^n]`.
This file proves the ingredients of `CoverTower.exists_isDeckLevel` (`KummerDeck.lean`). For
`T = Δ^ab`, the isomorphism `θ_n : T/p^n ≅ J_X[p^n]` is the action of `Δ/Δ_n` on the generic
point `y_n : Spec Ω → C_{n,K̄}`, and `θT : T ≅ T_pJ_X` is the inverse limit of the `θ_n`.

* `baseChangePoint_comp_map`, `baseChangePoint_specMap_comp`: `baseChangePoint` commutes with the
  base change of morphisms, and with automorphisms of `Ω` that fix `K̄`.
* `natCard_tLevel`: `T/p^n` has `p^{2gn}` elements.
* `eq_one_of_forall_mem_powSubgroup`: `⋂ₙ T^{p^n} = 1`.
* `exists_addEquiv_tateModule_of_levelEquiv`: compatible isomorphisms `T/p^n ≅ A[p^n]` are the
  reductions of an isomorphism `T ≅ T_pA`.
* `CoverTower.eq_of_baseChangePoint_comp_τ`: the deck transformation moving a point is unique.
* `CoverTower.exists_τ_specMap_generic`: `σ y_n = τ_n(t) y_n` for some `t`.
* `CoverTower.specMap_comp_generic_eq_iff`: `σ y_n = y_n` exactly when `σ` fixes `F_n`.
* `CoverTower.natCard_deck`: `J_X[p^n]` has `p^{2gn}` points.
* `CoverTower.exists_levelEquiv_deck`: `σ ↦ t` induces an isomorphism `θ_n : T/p^n ≅ J_X[p^n]`.
* `CoverTower.tateModuleTransition_deck`: the `θ_n` are compatible.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.AbelianVariety Standard.GeometricTower
open scoped CategoryTheory.MonObj

section BaseChangePoint

variable {K E L : Type} [Field K] [Field E] [Algebra K E] [Field L] [Algebra K L]
  {Y : Over (Spec (.of K))}

/-- `baseChangePoint` commutes with the base change of a morphism `g : Y → Z` over `K`. -/
theorem baseChangePoint_comp_map {Z : Over (Spec (.of K))} (j : E →ₐ[K] L)
    (y : SAV.spec K L ⟶ Y) (g : Y ⟶ Z) :
    baseChangePoint j y ≫ ((baseChangeOver K E).map g).left = baseChangePoint j (y ≫ g) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback_map_left_fst, baseChangePoint, baseChangePoint,
      pullback.lift_fst_assoc, pullback.lift_fst]
    rfl
  · rw [Category.assoc, pullback_map_left_snd]
    simp only [baseChangePoint, pullback.lift_snd]

/-- Precomposing with an automorphism `s` of `L` that fixes `E` (through `j`) commutes with
`baseChangePoint`. -/
theorem baseChangePoint_specMap_comp (j : E →ₐ[K] L) (y : SAV.spec K L ⟶ Y) (s : L →ₐ[K] L)
    (hs : s.comp j = j) :
    baseChangePoint j (SAV.specMap s ≫ y) = (SAV.specMap s).left ≫ baseChangePoint j y := by
  apply pullback.hom_ext
  · simp only [baseChangePoint, pullback.lift_fst, Category.assoc, Over.comp_left]
  · simp only [baseChangePoint, pullback.lift_snd, Category.assoc]
    rw [← Over.comp_left, ← SAV.specMap_comp, hs]

end BaseChangePoint

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- An automorphism of `Ω` trivial on the constants fixes every embedding into `K̄ ⊆ Ω`. -/
theorem comp_val_comp_eq_of_mem_ker_res {E : Type} [Field E] [Algebra K E] (σ : (res K F).ker)
    (κ : E →ₐ[K] Kbar K F) :
    (((σ : Gal(Ω F/F)).restrictScalars K).toAlgHom).comp ((Kbar K F).val.comp κ) =
      (Kbar K F).val.comp κ := by
  ext x
  change (σ : Gal(Ω F/F)) ((κ x : Kbar K F) : Ω F) = ((κ x : Kbar K F) : Ω F)
  rw [← res_apply_coe, (MonoidHom.mem_ker).mp σ.2, AlgEquiv.one_apply]

section TLevel

variable {p : ℕ} [Fact p.Prime] [CharZero K]

/-- `T/p^n` has `p^{2gn}` elements (`index_powRange_geomTate`). -/
theorem natCard_tLevel (hF : IsCurveFunctionField K F) (n : ℕ) :
    Nat.card (TLevel (GeomProP K F p) (p ^ n)) = p ^ (2 * genus K F * n) := by
  rw [← PartI.index_powRange_geomTate K F hF p n, PartI.UniformLevels.powRange_eq_powSubgroup]
  rfl

variable [CharZero F]

/-- **`T = Δ^ab` is `p`-adically separated**: an element that is a `p^n`-th power for every `n`
is trivial, since `T ≅ ℤ_p^{2g}` (`exists_addEquiv_pi_padicInt`, with `isProP_geomProP` and
`index_powRange_geomTate`). -/
theorem eq_one_of_forall_mem_powSubgroup (hF : IsCurveFunctionField K F)
    {t : TopologicalAbelianization (GeomProP K F p)}
    (ht : ∀ n : ℕ, t ∈ powSubgroup (TopologicalAbelianization (GeomProP K F p)) (p ^ n)) :
    t = 1 := by
  have := compactSpace_topologicalAbelianization (GeomProP K F p)
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have : IsClosed ((commutator (GeomProP K F p)).topologicalClosure : Set (GeomProP K F p)) :=
    Subgroup.isClosed_topologicalClosure _
  have hA : TauCeti.IsProP p (GeomTate K F p) := (isProP_geomProP K F p).quotient _
  obtain ⟨c⟩ := PartI.UniformLevels.exists_addEquiv_pi_padicInt hA
    (isTopologicallyFinitelyGenerated_topologicalAbelianization hD)
    (PartI.index_powRange_geomTate K F hF p)
  apply Additive.ofMul.injective
  apply c.injective
  rw [ofMul_one, map_zero]
  funext i
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  have htn := ht n
  rw [← SetLike.mem_coe, coe_powSubgroup] at htn
  obtain ⟨u, rfl⟩ := htn
  rw [ofMul_pow, map_nsmul, Pi.smul_apply, Pi.zero_apply, map_zero, nsmul_eq_mul,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact Ideal.mul_mem_right _ _
    (Ideal.subset_span (Set.mem_singleton_iff.mpr (Nat.cast_pow p n)))

/-- **`θT` from compatible level isomorphisms** (splitglobal.tex l.9–12). Isomorphisms
`θ_n : T/p^n ≅ A[p^n]`, for `T = Δ^ab`, that are compatible with the transition maps
`A[p^{n+1}] → A[p^n]` are the reductions of an isomorphism `θT : T ≅ T_pA`. Its kernel is
`⋂ₙ T^{p^n} = 1` (`eq_one_of_forall_mem_powSubgroup`), and it is onto since `T` is compact and
the `T^{p^n}` are closed (`isClosed_powSubgroup`). -/
theorem exists_addEquiv_tateModule_of_levelEquiv (hF : IsCurveFunctionField K F) {A : Type}
    [AddCommGroup A]
    (θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* Multiplicative (TateModuleLevel p A n))
    (hθ : ∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
      tateModuleTransition p A n
          (Multiplicative.toAdd (θ (n + 1) (t : TLevel (GeomProP K F p) (p ^ (n + 1))))) =
        Multiplicative.toAdd (θ n (t : TLevel (GeomProP K F p) (p ^ n)))) :
    ∃ θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ TateModule p A,
      ∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
        θ n (t : TLevel (GeomProP K F p) (p ^ n)) =
          Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t))) := by
  have := compactSpace_topologicalAbelianization (GeomProP K F p)
  have := t2Space_topologicalAbelianization (GeomProP K F p)
  let g (n : ℕ) : Additive (TopologicalAbelianization (GeomProP K F p)) →+ TateModuleLevel p A n :=
    { toFun := fun t ↦ Multiplicative.toAdd (θ n ((Additive.toMul t :
        TopologicalAbelianization (GeomProP K F p)) : TLevel (GeomProP K F p) (p ^ n)))
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  have hg (n : ℕ) : (tateModuleTransition p A n).comp (g (n + 1)) = g n :=
    AddMonoidHom.ext fun t ↦ hθ n (Additive.toMul t)
  let Θ := TateModule.lift g hg
  have hinj : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Additive.toMul.injective
    refine eq_one_of_forall_mem_powSubgroup hF fun n ↦ ?_
    have h1 : θ n ((Additive.toMul x : TopologicalAbelianization (GeomProP K F p)) :
        TLevel (GeomProP K F p) (p ^ n)) = 1 :=
      Multiplicative.toAdd.injective (congrArg (TateModule.proj n) hx)
    rwa [map_eq_one_iff _ (θ n).injective, QuotientGroup.eq_one_iff] at h1
  have hsurj : Function.Surjective Θ := by
    intro x
    choose b hb using fun n ↦ (θ n).surjective (Multiplicative.ofAdd (TateModule.proj n x))
    choose t₀ ht₀ using fun n ↦ QuotientGroup.mk_surjective (b n)
    let S (n : ℕ) : Set (TopologicalAbelianization (GeomProP K F p)) :=
      {t | (t : TLevel (GeomProP K F p) (p ^ n)) = b n}
    have hcl (n : ℕ) : IsClosed (S n) := by
      have : S n = (fun t ↦ (t₀ n)⁻¹ * t) ⁻¹'
          (powSubgroup (TopologicalAbelianization (GeomProP K F p)) (p ^ n) : Set _) := by
        ext t
        simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
        rw [← ht₀ n, eq_comm, QuotientGroup.eq]
      rw [this]
      exact (isClosed_powSubgroup _).preimage (continuous_const.mul continuous_id)
    obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
      (fun n t ht ↦ by
        change (t : TLevel (GeomProP K F p) (p ^ n)) = b n
        apply (θ n).injective
        rw [hb n]
        apply Multiplicative.toAdd.injective
        rw [← hθ n t, show (t : TLevel (GeomProP K F p) (p ^ (n + 1))) = b (n + 1) from ht,
          hb (n + 1), toAdd_ofAdd, toAdd_ofAdd, TateModule.proj_succ])
      (fun n ↦ ⟨t₀ n, ht₀ n⟩) (hcl 0).isCompact hcl
    refine ⟨Additive.ofMul t, TateModule.ext fun n ↦ ?_⟩
    change Multiplicative.toAdd (θ n (t : TLevel (GeomProP K F p) (p ^ n))) = _
    rw [show (t : TLevel (GeomProP K F p) (p ^ n)) = b n from Set.mem_iInter.mp ht n, hb n,
      toAdd_ofAdd]
  exact ⟨AddEquiv.ofBijective Θ ⟨hinj, hsurj⟩, fun n t ↦ rfl⟩

end TLevel

local notation "K̄" => AlgebraicClosure K
local notation "sK̄" => Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))

namespace CoverTower

variable {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **The deck element moving a point is unique.** Let `L ⊇ K̄` through `κ` and `y` an `L`-point
of `C_n`. If `τ_n(t)` and `τ_n(t')` move the corresponding `L`-point of `C_{n,K̄}` to the same
point, then `t = t'`: `φ_n ∘ τ_n(t) = φ_n + t` (`τ_φ`), and `J_X(K̄) → J_X(L)` is injective
(`PointKummer.map_injective`). -/
theorem eq_of_baseChangePoint_comp_τ {n : ℕ} {L : Type} [Field L] [Algebra K L]
    (κ : K̄ →ₐ[K] L) (y : SAV.spec K L ⟶ (𝒞.C n).toOver) {t t' : 𝒞.Deck n}
    (h : baseChangePoint κ y ≫ (𝒞.τ n t).hom.left = baseChangePoint κ y ≫ (𝒞.τ n t').hom.left) :
    t = t' := by
  let Y : Over (Spec (.of K̄)) := Over.mk (SAV.specMap κ).left
  let z : Y ⟶ (𝒞.C n).baseChange K̄ :=
    Over.homMk (baseChangePoint κ y) (pullback.lift_snd _ _ _)
  have hz : z ≫ (𝒞.τ n t).hom = z ≫ (𝒞.τ n t').hom := by
    ext1
    exact h
  have key (s : 𝒞.Deck n) : (Over.map sK̄).map (z ≫ (𝒞.τ n s).hom) ≫ 𝒞.φ n =
      ((Over.map sK̄).map z ≫ 𝒞.φ n) * (toSpecOver Y ≫ 𝒞.deckPt s) := by
    have hτ : (Over.map sK̄).map (𝒞.τ n s).hom ≫ 𝒞.φ n =
        𝒞.φ n * (toSpecOver _ ≫ 𝒞.deckPt s) := 𝒞.τ_φ n s
    rw [Functor.map_comp, Category.assoc, hτ, MonObj.comp_mul, map_toSpecOver_assoc]
  have h1 : toSpecOver Y ≫ 𝒞.deckPt t = toSpecOver Y ≫ 𝒞.deckPt t' :=
    mul_left_cancel ((key t).symm.trans ((congrArg (fun w ↦ (Over.map sK̄).map w ≫ 𝒞.φ n)
      hz).trans (key t')))
  let g : SAV.spec K L ⟶ (Over.map sK̄).obj Y := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ (SAV.specMap κ).left ≫ sK̄ = _
    rw [Category.id_comp]
    exact (SAV.specMap κ).w)
  have hg : g ≫ toSpecOver Y = SAV.specMap κ := by
    ext1
    exact Category.id_comp _
  have h2 : (ofTC 𝒞.𝒥X.J).map κ (Additive.ofMul (𝒞.deckPt t)) =
      (ofTC 𝒞.𝒥X.J).map κ (Additive.ofMul (𝒞.deckPt t')) := by
    change Additive.ofMul (SAV.specMap κ ≫ 𝒞.deckPt t) =
      Additive.ofMul (SAV.specMap κ ≫ 𝒞.deckPt t')
    rw [← hg, Category.assoc, Category.assoc, h1]
  exact Multiplicative.toAdd.injective
    (Subtype.ext (PointKummer.map_injective (ofTC 𝒞.𝒥X.J) κ κ.toRingHom.injective h2))

/-- `τ_n` turns products into composites of the underlying morphisms of schemes. -/
theorem τ_hom_left_comp (n : ℕ) (s s' : 𝒞.Deck n) :
    (𝒞.τ n s).hom.left ≫ (𝒞.τ n s').hom.left = (𝒞.τ n (s * s')).hom.left := by
  rw [mul_comm, map_mul, ← Over.comp_left]
  rfl

/-- `τ_n(1)` is the identity. -/
theorem τ_one_hom_left (n : ℕ) : (𝒞.τ n 1).hom.left = 𝟙 _ := by
  rw [map_one]
  rfl

/-- The generic point `Spec Ω → C_n → X` (through `F ⊆ F_n ⊆ Ω`) is the generic point of `X`. -/
theorem specMap_val_comp_ηC_comp_π (n : ℕ) :
    (SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) ≫ 𝒞.π n =
      SAV.specMap (IsScalarTower.toAlgHom K F (Ω F)) ≫ 𝒞.ηX := by
  rw [Category.assoc, 𝒞.ηC_π, ← Category.assoc, ← SAV.specMap_comp]
  rfl

/-- `σ ∈ Gal(Ω/F)` fixes the generic point `Spec Ω → C_n` exactly when it fixes `F_n`, as
`ηC n` is a monomorphism. -/
theorem specMap_comp_generic_eq_iff (n : ℕ) (σ : Gal(Ω F/F)) :
    SAV.specMap ((σ.restrictScalars K).toAlgHom) ≫
        SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n =
      SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n ↔
    σ ∈ (coverField f p n).fixingSubgroup := by
  have := 𝒞.mono_ηC n
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have h1 : (SAV.specMap ((σ.restrictScalars K).toAlgHom) ≫
        SAV.specMap ((coverField f p n).val.restrictScalars K)).left =
          (SAV.specMap ((coverField f p n).val.restrictScalars K)).left := by
      rw [← cancel_mono (𝒞.ηC n).left, Over.comp_left, Category.assoc, ← Over.comp_left,
        ← Over.comp_left]
      exact congrArg CommaMorphism.left h
    rw [← SAV.specMap_comp] at h1
    have h2 := Spec.map_injective h1
    exact congrArg (fun φ ↦ φ.hom ⟨x, hx⟩) h2
  · intro h
    rw [← Category.assoc, ← SAV.specMap_comp]
    congr 2
    exact AlgHom.ext fun x ↦ h x x.2

variable [CharZero K]

/-- **Galois conjugates of the generic point of `C_{n,K̄}` differ by deck transformations**
(splitglobal.tex l.9–12). Let `y : Spec Ω → C_n` be the generic point (through `F_n ⊆ Ω`) and
`σ ∈ Gal(Ω/F)`. Then `σ y` and `y` lie over the same point of `X`, so `σ y = τ_n(t) y` as points
of `C_{n,K̄}` (`exists_τ_of_comp_π_eq`). -/
theorem exists_τ_specMap_generic (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) (n : ℕ)
    (κ : K̄ →ₐ[K] Ω F) (σ : Gal(Ω F/F)) :
    ∃ t : 𝒞.Deck n, baseChangePoint κ (SAV.specMap ((σ.restrictScalars K).toAlgHom) ≫
        SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) =
      baseChangePoint κ (SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) ≫
        (𝒞.τ n t).hom.left := by
  refine 𝒞.exists_τ_of_comp_π_eq hF hcont hres hab n κ _ _ ?_
  rw [𝒞.specMap_val_comp_ηC_comp_π, Category.assoc, 𝒞.specMap_val_comp_ηC_comp_π,
    ← Category.assoc, ← SAV.specMap_comp]
  congr 2
  exact AlgHom.ext fun x ↦ (σ.commutes x).symm

/-- `J_X[p^n]` has `p^{2gn}` points (`card_tateModuleLevel_eq`, `dimNat_jacobian_eq_genus`). -/
theorem natCard_deck (hF : IsCurveFunctionField K F) (n : ℕ) :
    Nat.card (𝒞.Deck n) = p ^ (2 * genus K F * n) := by
  rw [Nat.card_congr Multiplicative.toAdd, Standard.card_tateModuleLevel_eq (ofTC 𝒞.𝒥X.J) K̄ p n,
    Standard.dimNat_jacobian_eq_genus hF 𝒞.X 𝒞.ηX ⟨𝒞.flat_ηX, 𝒞.mono_ηX⟩ 𝒞.𝒥X, ← pow_mul,
    mul_comm n]

/-- **The deck classes are compatible** (splitglobal.tex l.9–12). Let `σ ∈ Gal(Ω/F)` fix the
image of `κ : K̄ → Ω` and move the generic points of `C_{n,K̄}` and `C_{n+1,K̄}` by `τ_n(t)` and
`τ_{n+1}(t')`. Then `p t' = t` in `J_X[p^n]`.

Proof. Let `Q_m = φ_m(y_m)` for the generic point `y_m` of `C_{m,K̄}`. Then `σ Q_n = Q_n + t` and
`σ Q_{n+1} = Q_{n+1} + t'` (`τ_φ`). Both `p^n Q_n` and `p^{n+1} Q_{n+1}` are `AJ_{x₀}` of the
generic point of `X` (`φ_pow`), so `p Q_{n+1} - Q_n` is a `p^n`-torsion point over `Ω`, hence a
constant (`eq_toSpecOver_comp_of_pow_eq_one`), fixed by `σ`. So `p t' - t` vanishes over `Ω`,
hence over `K̄` (`PointKummer.map_injective`). -/
theorem tateModuleTransition_deck (κ : K̄ →ₐ[K] Ω F) (σ : Gal(Ω F/F))
    (hσ : ((σ.restrictScalars K).toAlgHom).comp κ = κ) {n : ℕ} {t : 𝒞.Deck n}
    {t' : 𝒞.Deck (n + 1)}
    (ht : baseChangePoint κ (SAV.specMap ((σ.restrictScalars K).toAlgHom) ≫
        SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) =
      baseChangePoint κ (SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) ≫
        (𝒞.τ n t).hom.left)
    (ht' : baseChangePoint κ (SAV.specMap ((σ.restrictScalars K).toAlgHom) ≫
        SAV.specMap ((coverField f p (n + 1)).val.restrictScalars K) ≫ 𝒞.ηC (n + 1)) =
      baseChangePoint κ
          (SAV.specMap ((coverField f p (n + 1)).val.restrictScalars K) ≫ 𝒞.ηC (n + 1)) ≫
        (𝒞.τ (n + 1) t').hom.left) :
    tateModuleTransition p ((ofTC 𝒞.𝒥X.J).Point K̄) n (Multiplicative.toAdd t') =
      Multiplicative.toAdd t := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  let Y : Over (Spec (.of K̄)) := Over.mk (SAV.specMap κ).left
  have : IsIntegral Y.left := inferInstanceAs (IsIntegral (Spec (.of (Ω F))))
  -- `σ` as an automorphism of `Spec Ω` over `K̄`.
  let sY : Y ⟶ Y := Over.homMk (SAV.specMap ((σ.restrictScalars K).toAlgHom)).left (by
    change (SAV.specMap _).left ≫ (SAV.specMap κ).left = (SAV.specMap κ).left
    rw [← Over.comp_left, ← SAV.specMap_comp, hσ])
  -- The generic point of `C_{m,K̄}` and `Q_m = φ_m` of it.
  let z (m : ℕ) : Y ⟶ (𝒞.C m).baseChange K̄ := Over.homMk
    (baseChangePoint κ (SAV.specMap ((coverField f p m).val.restrictScalars K) ≫ 𝒞.ηC m))
    (pullback.lift_snd _ _ _)
  let v (m : ℕ) : (Over.map sK̄).obj Y ⟶ 𝒞.𝒥X.J.toOver := (Over.map sK̄).map (z m) ≫ 𝒞.φ m
  have hv (m : ℕ) (s : 𝒞.Deck m)
      (h : baseChangePoint κ (SAV.specMap ((σ.restrictScalars K).toAlgHom) ≫
          SAV.specMap ((coverField f p m).val.restrictScalars K) ≫ 𝒞.ηC m) =
        baseChangePoint κ (SAV.specMap ((coverField f p m).val.restrictScalars K) ≫ 𝒞.ηC m) ≫
          (𝒞.τ m s).hom.left) :
      (Over.map sK̄).map sY ≫ v m = v m * (toSpecOver Y ≫ 𝒞.deckPt s) := by
    have h1 : sY ≫ z m = z m ≫ (𝒞.τ m s).hom := by
      ext1
      change (SAV.specMap ((σ.restrictScalars K).toAlgHom)).left ≫ baseChangePoint κ _ =
        baseChangePoint κ _ ≫ (𝒞.τ m s).hom.left
      rw [← baseChangePoint_specMap_comp κ _ _ hσ, h]
    have hτ : (Over.map sK̄).map (𝒞.τ m s).hom ≫ 𝒞.φ m =
        𝒞.φ m * (toSpecOver _ ≫ 𝒞.deckPt s) := 𝒞.τ_φ m s
    change (Over.map sK̄).map sY ≫ (Over.map sK̄).map (z m) ≫ 𝒞.φ m =
      ((Over.map sK̄).map (z m) ≫ 𝒞.φ m) * _
    rw [← Category.assoc, ← Functor.map_comp, h1, Functor.map_comp, Category.assoc, hτ,
      MonObj.comp_mul, map_toSpecOver_assoc]
  -- `p^m Q_m = AJ_{x₀}(y_X)` does not depend on `m`.
  let zX : Y ⟶ 𝒞.X.baseChange K̄ := Over.homMk
    (baseChangePoint κ (SAV.specMap (IsScalarTower.toAlgHom K F (Ω F)) ≫ 𝒞.ηX))
    (pullback.lift_snd _ _ _)
  have hpow (m : ℕ) :
      v m ^ p ^ m = LocalCover.toJacOver 𝒞.𝒥X (zX ≫ 𝒞.𝒥X.abelJacobi K̄ 𝒞.x₀) := by
    have hzπ : z m ≫ (baseChangeOver K K̄).map (𝒞.π m) = zX := by
      ext1
      change baseChangePoint κ _ ≫ ((baseChangeOver K K̄).map (𝒞.π m)).left =
        baseChangePoint κ _
      rw [baseChangePoint_comp_map, 𝒞.specMap_val_comp_ηC_comp_π]
    have hφp : 𝒞.φ m ^ p ^ m = LocalCover.toJacOver 𝒞.𝒥X
        ((baseChangeOver K K̄).map (𝒞.π m) ≫ 𝒞.𝒥X.abelJacobi K̄ 𝒞.x₀) := by
      rw [𝒞.φ_pow, LocalCover.toJacOver_eq]
    change ((Over.map sK̄).map (z m) ≫ 𝒞.φ m) ^ p ^ m = _
    rw [← MonObj.comp_pow, hφp, ← LocalCover.toJacOver_comp, ← Category.assoc, hzπ]
  -- `p Q_{n+1} - Q_n` is a constant, fixed by `σ`.
  obtain ⟨c, hc⟩ := eq_toSpecOver_comp_of_pow_eq_one 𝒞.𝒥X.J hN (v (n + 1) ^ p / v n) (by
    rw [div_pow, ← pow_mul, ← pow_succ', hpow, hpow, div_self'])
  have hfix : (Over.map sK̄).map sY ≫ (v (n + 1) ^ p / v n) = v (n + 1) ^ p / v n := by
    rw [hc, map_toSpecOver_assoc]
  rw [GrpObj.comp_div, MonObj.comp_pow, hv n t ht, hv (n + 1) t' ht', mul_pow,
    mul_div_mul_comm, mul_eq_left, div_eq_one, ← MonObj.comp_pow] at hfix
  -- So `p t' = t` over `Ω`, hence over `K̄`.
  let g : SAV.spec K (Ω F) ⟶ (Over.map sK̄).obj Y := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ (SAV.specMap κ).left ≫ sK̄ = _
    rw [Category.id_comp]
    exact (SAV.specMap κ).w)
  have hg : g ≫ toSpecOver Y = SAV.specMap κ := by
    ext1
    exact Category.id_comp _
  have h2 : (ofTC 𝒞.𝒥X.J).map κ (Additive.ofMul (𝒞.deckPt t' ^ p)) =
      (ofTC 𝒞.𝒥X.J).map κ (Additive.ofMul (𝒞.deckPt t)) := by
    change Additive.ofMul (SAV.specMap κ ≫ 𝒞.deckPt t' ^ p) =
      Additive.ofMul (SAV.specMap κ ≫ 𝒞.deckPt t)
    rw [← hg, Category.assoc, Category.assoc, hfix]
  exact Subtype.ext (PointKummer.map_injective (ofTC 𝒞.𝒥X.J) κ κ.toRingHom.injective h2)

variable [CharZero F]

/-- **`θ_n`: the deck action of `Δ/Δ_n` on the generic point of `C_{n,K̄}`** (splitglobal.tex
l.9–12: the covers `C_n` have geometric deck group `J_X[p^n]`). For an identification `e` of the
constants `K̄ ⊆ Ω` with `K̄`, there is an isomorphism `θ_n : T/p^n ≅ J_X[p^n]` such that every
`σ ∈ Gal(Ω/K̄ · F)` moves the generic point of `C_{n,K̄}` by `τ_n(θ_n(σ mod Δ_n))`.

Proof. `σ y = τ_n(t) y` for a unique `t` (`exists_τ_specMap_generic`,
`eq_of_baseChangePoint_comp_τ`), and `σ ↦ t` is a homomorphism, as `σ` fixes `K̄`
(`baseChangePoint_specMap_comp`). It is trivial exactly on the `σ` that fix `F_n`
(`specMap_comp_generic_eq_iff`), that is on `Gal(Ω/K̄ · F_n)`, the preimage of `Δ_n`
(`fixingSubgroup_base_sup_coverField`). So it induces an injection `T/p^n → J_X[p^n]`, which is
bijective as both have `p^{2gn}` elements (`natCard_tLevel`, `natCard_deck`). -/
theorem exists_levelEquiv_deck (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (e : Kbar K F ≃ₐ[K] K̄) (n : ℕ) :
    ∃ θ : TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n, ∀ σ : (res K F).ker,
      baseChangePoint ((Kbar K F).val.comp e.symm.toAlgHom)
          (SAV.specMap (((σ : Gal(Ω F/F)).restrictScalars K).toAlgHom) ≫
            SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) =
        baseChangePoint ((Kbar K F).val.comp e.symm.toAlgHom)
            (SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) ≫
          (𝒞.τ n (θ ((project K F p σ : GeomTate K F p) :
            TLevel (GeomProP K F p) (p ^ n)))).hom.left := by
  classical
  choose d hd using fun σ : (res K F).ker ↦
    𝒞.exists_τ_specMap_generic hF hcont hres hab n ((Kbar K F).val.comp e.symm.toAlgHom)
      (σ : Gal(Ω F/F))
  have hsp (σ : (res K F).ker) (w : SAV.spec K (Ω F) ⟶ (𝒞.C n).toOver) :
      baseChangePoint ((Kbar K F).val.comp e.symm.toAlgHom)
          (SAV.specMap (((σ : Gal(Ω F/F)).restrictScalars K).toAlgHom) ≫ w) =
        (SAV.specMap (((σ : Gal(Ω F/F)).restrictScalars K).toAlgHom)).left ≫
          baseChangePoint ((Kbar K F).val.comp e.symm.toAlgHom) w :=
    baseChangePoint_specMap_comp _ w _ (comp_val_comp_eq_of_mem_ker_res σ e.symm.toAlgHom)
  have hmul (σ σ' : (res K F).ker) : d (σ * σ') = d σ * d σ' := by
    refine 𝒞.eq_of_baseChangePoint_comp_τ ((Kbar K F).val.comp e.symm.toAlgHom)
      (SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) ?_
    have hσσ' : SAV.specMap
        ((((σ * σ' : (res K F).ker) : Gal(Ω F/F)).restrictScalars K).toAlgHom) =
        SAV.specMap (((σ : Gal(Ω F/F)).restrictScalars K).toAlgHom) ≫
          SAV.specMap (((σ' : Gal(Ω F/F)).restrictScalars K).toAlgHom) := by
      rw [← SAV.specMap_comp]
      rfl
    rw [← hd, hσσ', Category.assoc, hsp, hd, ← Category.assoc, ← hsp, hd, Category.assoc,
      τ_hom_left_comp]
  have hker (σ : (res K F).ker) :
      d σ = 1 ↔ (σ : Gal(Ω F/F)) ∈ (coverField f p n).fixingSubgroup := by
    rw [← 𝒞.specMap_comp_generic_eq_iff n]
    constructor
    · intro h1
      have h2 := hd σ
      rw [h1, τ_one_hom_left, Category.comp_id] at h2
      have h3 := congrArg (· ≫ pullback.fst _ _) h2
      simp only [baseChangePoint, pullback.lift_fst] at h3
      exact Over.OverMorphism.ext h3
    · intro h1
      refine 𝒞.eq_of_baseChangePoint_comp_τ ((Kbar K F).val.comp e.symm.toAlgHom)
        (SAV.specMap ((coverField f p n).val.restrictScalars K) ≫ 𝒞.ηC n) ?_
      rw [← hd, h1, τ_one_hom_left, Category.comp_id]
  let L : (res K F).ker →* TLevel (GeomProP K F p) (p ^ n) :=
    (QuotientGroup.mk' _).comp ((QuotientGroup.mk' _).comp (project K F p))
  have hL : Function.Surjective L := (QuotientGroup.mk'_surjective _).comp
    ((QuotientGroup.mk'_surjective _).comp (project_surjective K F p))
  have hLker (σ : (res K F).ker) :
      L σ = 1 ↔ (σ : Gal(Ω F/F)) ∈ (coverField f p n).fixingSubgroup := by
    have h1 : (σ : Gal(Ω F/F)) ∈ (base K F ⊔ coverField f p n).fixingSubgroup ↔
        (σ : Gal(Ω F/F)) ∈ (coverField f p n).fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf, fixing_base K F]
      exact and_iff_right σ.2
    rw [← h1, fixingSubgroup_base_sup_coverField p hF f hcont hres n (fun g h ↦ hab g h n),
      mem_geomPreimage]
    exact ⟨fun h ↦ ⟨σ.2, (QuotientGroup.eq_one_iff (N := powSubgroup (GeomTate K F p) (p ^ n))
        ((project K F p σ : GeomProP K F p) : GeomTate K F p)).mp h⟩,
      fun ⟨_, h⟩ ↦ (QuotientGroup.eq_one_iff (N := powSubgroup (GeomTate K F p) (p ^ n))
        ((project K F p σ : GeomProP K F p) : GeomTate K F p)).mpr h⟩
  let D : (res K F).ker →* 𝒞.Deck n := MonoidHom.mk' d hmul
  have hDL : L.ker ≤ D.ker := fun σ hσ ↦ (hker σ).mpr ((hLker σ).mp hσ)
  let θ₀ : TLevel (GeomProP K F p) (p ^ n) →* 𝒞.Deck n := L.liftOfSurjective hL ⟨D, hDL⟩
  have hθ₀ (σ : (res K F).ker) : θ₀ (L σ) = d σ :=
    L.liftOfRightInverse_comp_apply _ _ ⟨D, hDL⟩ σ
  have hinj : Function.Injective θ₀ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨σ, rfl⟩ := hL x
    rw [hθ₀] at hx
    exact (hLker σ).mpr ((hker σ).mp hx)
  have := 𝒞.finite_deck n
  have hbij : Function.Bijective θ₀ := hinj.bijective_of_nat_card_le
    (by rw [natCard_tLevel hF, 𝒞.natCard_deck hF])
  refine ⟨MulEquiv.ofBijective θ₀ hbij, fun σ ↦ ?_⟩
  rw [MulEquiv.ofBijective_apply, hd σ, ← hθ₀ σ]
  rfl

end CoverTower

end SectionConjecture
