import SectionConjecture.Standard.ExtInternalHomRestriction

/-!
# Localization of `Ext` into a divisible module

Let `φ : H → G` be a continuous homomorphism of profinite groups, `A` a finite discrete `G`-module
killed by `n`, `Y` an `n`-divisible discrete `H`-module, and `M` a discrete `G`-module identified
with `Hom(A, Y)` as an `H`-module. `exists_ext_equiv_localization` gives isomorphisms
`Extʳ_H(A, Y) ≃ Hʳ(H, M)`. Composed with `Extʳ_G(A, X) → Extʳ_H(A, Y)`, for a compatible pair
`π : X → Y`, they give the localization maps of Poitou–Tate duality: on the image of `Extʳ_G(A, E)`,
for an `n`-divisible `E` with `M = Hom(A, E)`, they are the restriction `Hʳ(G, M) → Hʳ(H, M)`, and
they turn Yoneda products into cup products.
-/

namespace SectionConjecture.Standard

open CategoryTheory Abelian TauCeti TauCeti.ContCohomology DiscreteMod
open TauCeti.ContinuousCohomology (coeffMap coeffMap_id coeffMap_comp map_comp_coeffMap)

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H]
  {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] [DistribMulAction H A] [ContinuousSMul H A] [Finite A]
  {X Y M : Type} [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
  [DistribMulAction G X] [ContinuousSMul G X] [AddCommGroup Y] [TopologicalSpace Y]
  [DiscreteTopology Y] [DistribMulAction H Y] [ContinuousSMul H Y] [AddCommGroup M]
  [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]

omit [CompactSpace H] [TotallyDisconnectedSpace H] in
private lemma comp_insert {T T' A' B C : DiscreteMod H} (a : T' ⟶ T) (i : A' ⟶ B) (j : B ⟶ A')
    (hji : j ≫ i = 𝟙 B) {r s t : ℕ} (z : Ext T B s) (y : Ext B C r) (h : s + r = t) :
    (Ext.mk₀ a).comp (z.comp y h) (zero_add t) =
      ((Ext.mk₀ a).comp (z.comp (Ext.mk₀ j) (add_zero s)) (zero_add s)).comp
        ((Ext.mk₀ i).comp y (zero_add r)) h := by
  rw [Ext.comp_assoc _ _ _ (zero_add s) h (by lia),
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, hji, Ext.mk₀_id_comp]

/-- The inverse of `ofIsoRes`. -/
def ofIsoResInv (φ : H →ₜ* G) (hA : ∀ (h : H) (a : A), h • a = φ h • a) :
    (res φ).obj (of G A) ⟶ of H A :=
  ObjectProperty.homMk (Rep.ofHom ⟨LinearMap.id, fun h ↦ by ext a; exact (hA h a).symm⟩)

set_option hygiene false in
local notation "RES[" X "]" => TopRep.res (φ : H →* G) (ofDiscreteModule ℤ G X)

/-- **Localization of `Ext` into a divisible module.** See the header of this file. -/
theorem exists_ext_equiv_localization {cG : ExtComparison G} {cH : ExtComparison H}
    {n : ℕ} (hn : n ≠ 0) (hA : ∀ a : A, n • a = 0) (kG : ExtInternalHomComparison cG A n)
    (kH : ExtInternalHomComparison cH A n) (φ : H →ₜ* G) (hact : ∀ (h : H) (a : A), h • a = φ h • a)
    (hY : ∀ y : Y, ∃ y₀, n • y₀ = y) (π : X →+ Y) (hπ : ∀ (h : H) (x : X), π (φ h • x) = h • π x)
    (ev : M ≃+ (A →+ Y)) (hev : ∀ (h : H) (m : M) (a : A), ev (φ h • m) (φ h • a) = h • ev m a) :
    ∃ θ : ∀ r, Ext ((res φ).obj (of G A)) (of H Y) r ≃+ continuousCohomology r RES[M],
      (∀ (E : Type) [AddCommGroup E] [TopologicalSpace E] [DiscreteTopology E]
        [DistribMulAction G E] [ContinuousSMul G E] (hE : ∀ y : E, ∃ y₀, n • y₀ = y)
        (d : E →+[G] X) (e₀ : M →+[G] InternalHom G A E)
        (_ : ∀ m a, π (d ((e₀ m).toAddMonoidHom a)) = ev m a) (r : ℕ)
        (u : Ext (of G A) (of G E) r) (x : continuousCohomology r (ofDiscreteModule ℤ G M)),
        coeffMap (ofDiscreteModuleMap e₀.toAddMonoidHom.toIntLinearMap
          fun g m ↦ map_smul e₀ g m) r x = kG.iso r E hE u →
        θ r (extRes φ (of G A) π hπ r (u.comp (Ext.mk₀ (ofHom d)) (add_zero r))) =
          _root_.ContinuousCohomology.map φ (𝟙 RES[M]) r x) ∧
      ∀ {Z : TopRep ℤ H} (P : TopPairing RES[M] RES[A] Z) (k : Z ⟶ ofDiscreteModule ℤ H Y)
        (_ : ∀ (m : M) (a : A), k (P.bil m a) = ev m a) (r s : ℕ)
        (z : Ext (trivialZ G) (of G A) s) (w : Ext (of G A) (of G X) r),
        _root_.ContinuousCohomology.map φ (ofDiscreteModulePair (φ : H →* G) π.toIntLinearMap hπ)
            (r + s) (cG.iso (r + s) X (z.comp w (add_comm s r))) =
          coeffMap k (r + s) (P.cup r s (θ r (extRes φ (of G A) π hπ r w))
            (_root_.ContinuousCohomology.map φ (𝟙 RES[A]) s (cG.iso s A z))) := by
  -- `M` and `Hom(A, Y)` as coefficient objects
  let evH : M →+ InternalHom H A Y :=
    AddMonoidHom.mk' (fun m ↦ InternalHom.of H (ev m)) fun a b ↦
      congrArg (InternalHom.of H) (_root_.map_add ev a b)
  have hevH (h : H) (m : M) : evH (φ h • m) = h • evH m := by
    refine InternalHom.ext (AddMonoidHom.ext fun a ↦ ?_)
    change ev (φ h • m) a = h • ev m (h⁻¹ • a)
    rw [← hev, hact, map_inv, smul_inv_smul]
  let f : RES[M] ⟶ ofDiscreteModule ℤ H (InternalHom H A Y) :=
    ofDiscreteModulePair (φ : H →* G) evH.toIntLinearMap hevH
  let evI : InternalHom H A Y →+ M :=
    AddMonoidHom.mk' (fun ψ ↦ ev.symm ψ.toAddMonoidHom) fun a b ↦ _root_.map_add ev.symm _ _
  have hevI (ψ) : evH (evI ψ) = ψ := InternalHom.ext (ev.apply_symm_apply _)
  have hevI' (m) : evI (evH m) = m := ev.symm_apply_apply m
  let g : ofDiscreteModule ℤ H (InternalHom H A Y) ⟶ RES[M] :=
    TopRep.ofHom
      { toContinuousLinearMap := ⟨evI.toIntLinearMap, continuous_of_discreteTopology⟩
        isIntertwining' h := by
          refine ContinuousLinearMap.ext fun ψ ↦ ?_
          change evI (h • ψ) = φ h • evI ψ
          rw [← hevI' (φ h • evI ψ), hevH, hevI] }
  have hfg : f ≫ g = 𝟙 _ := by ext m; exact hevI' m
  have hgf : g ≫ f = 𝟙 _ := by ext m; exact hevI m
  have hfgr (r) (x) : coeffMap g r (coeffMap f r x) = x := by
    rw [← ConcreteCategory.comp_apply, ← coeffMap_comp, hfg, coeffMap_id]
    rfl
  have hgfr (r) (x) : coeffMap f r (coeffMap g r x) = x := by
    rw [← ConcreteCategory.comp_apply, ← coeffMap_comp, hgf, coeffMap_id]
    rfl
  let γ (r) : continuousCohomology r (ofDiscreteModule ℤ H (InternalHom H A Y)) ≃+
      continuousCohomology r RES[M] :=
    { toFun := coeffMap g r
      invFun := coeffMap f r
      left_inv := hgfr r
      right_inv := hfgr r
      map_add' := _root_.map_add _ }
  let i := ofIsoRes φ hact
  let j := ofIsoResInv φ hact
  have hij : i ≫ j = 𝟙 _ := (smooth H).ι.map_injective (by ext a; rfl)
  have hji : j ≫ i = 𝟙 _ := (smooth H).ι.map_injective (by ext a; rfl)
  let μ (r) : Ext ((res φ).obj (of G A)) (of H Y) r ≃+ Ext (of H A) (of H Y) r :=
    { toFun := fun e ↦ (Ext.mk₀ i).comp e (zero_add r)
      invFun := fun e ↦ (Ext.mk₀ j).comp e (zero_add r)
      left_inv := fun e ↦ by dsimp only; rw [Ext.mk₀_comp_mk₀_assoc, hji, Ext.mk₀_id_comp]
      right_inv := fun e ↦ by dsimp only; rw [Ext.mk₀_comp_mk₀_assoc, hij, Ext.mk₀_id_comp]
      map_add' := fun a b ↦ Ext.comp_add _ _ _ _ }
  refine ⟨fun r ↦ ((μ r).trans (kH.iso r Y hY)).trans (γ r), ?_, ?_⟩
  · intro E _ _ _ _ _ hE d e₀ he₀ r u x hx
    let b : E →+ Y := π.comp d.toAddMonoidHom
    have hb (h : H) (y : E) : b (φ h • y) = h • b y := by
      change π (d (φ h • y)) = h • π (d y)
      rw [map_smul, hπ]
    rw [extRes_comp_ofHom φ (of G A) d π hπ b hb fun _ ↦ rfl]
    change coeffMap g r (kH.iso r Y hY ((Ext.mk₀ i).comp (extRes φ (of G A) b hb r u)
      (zero_add r))) = _
    rw [ExtInternalHomComparison.iso_extRes hn hA kG kH φ hact r E Y hE hY b hb u, ← hx]
    have hsq : (TopRep.resFunctor (φ : H →* G)).map
        (ofDiscreteModuleMap e₀.toAddMonoidHom.toIntLinearMap fun g m ↦ map_smul e₀ g m) ≫
        ofDiscreteModulePair (φ : H →* G) (internalHomPair (G := G) (H := H) (A := A)
          b).toIntLinearMap (internalHomPair_smul φ hact b hb) = 𝟙 RES[M] ≫ f := by
      ext m
      exact InternalHom.ext (AddMonoidHom.ext fun a ↦ he₀ m a)
    have h := map_comp_coeffMap φ (𝟙 RES[M]) _ _ f hsq r
    have hy := congrArg (fun t ↦ TopModuleCat.Hom.hom t x) h
    refine (congrArg (coeffMap g r) hy.symm).trans ?_
    exact hfgr r _
  · intro Z P k hk r s z w
    have hid (h : H) (a : A) : AddMonoidHom.id A (φ h • a) = h • AddMonoidHom.id A a :=
      (hact h a).symm
    let a : RES[A] ⟶ ofDiscreteModule ℤ H A :=
      ofDiscreteModulePair (φ : H →* G) (AddMonoidHom.id A).toIntLinearMap hid
    let y := extRes φ (of G A) π hπ r w
    let z' : Ext (trivialZ H) (of H A) s := (Ext.mk₀ (resTrivialZIso φ).inv).comp
      ((z.mapExactFunctor (res φ)).comp (Ext.mk₀ j) (add_zero s)) (zero_add s)
    have h1 : cH.iso s A z' = _root_.ContinuousCohomology.map φ a s (cG.iso s A z) :=
      ExtComparison.iso_res G cG cH φ (AddMonoidHom.id A) hid s z
    have h2 := (ExtComparison.iso_res G cG cH φ π hπ (r + s) (z.comp w (add_comm s r))).symm
    have h3 : (Ext.mk₀ (resTrivialZIso φ).inv).comp
        (extRes φ (trivialZ G) π hπ (r + s) (z.comp w (add_comm s r))) (zero_add (r + s)) =
        z'.comp (μ r y) (add_comm s r) := by
      rw [extRes_comp]
      exact comp_insert _ i j hji _ _ (add_comm s r)
    have h4 := kH.iso_comp r Y hY s z' (μ r y)
    have h5 : coeffMap f r (γ r (kH.iso r Y hY (μ r y))) = kH.iso r Y hY (μ r y) := hgfr r _
    have h6 : _root_.ContinuousCohomology.map φ a s (cG.iso s A z) =
        coeffMap a s (_root_.ContinuousCohomology.map φ (𝟙 RES[A]) s (cG.iso s A z)) := by
      have h := map_comp_coeffMap (X := ofDiscreteModule ℤ G A) φ (𝟙 RES[A]) a (𝟙 _) a
        (by ext x; rfl) s
      rw [coeffMap_id, Category.id_comp] at h
      exact (congrArg (fun t ↦ TopModuleCat.Hom.hom t (cG.iso s A z)) h).symm
    refine h2.trans ((congrArg (cH.iso (r + s) Y) h3).trans (h4.trans ?_))
    rw [h1, h6, ← h5]
    exact (P.cup_coeffMap (evalTopPairing A Y).flip f a k hk r s _ _).symm

omit [DistribMulAction H A] [ContinuousSMul H A] in
/-- `exists_ext_equiv_localization` for the action of `H` on `A` through `φ`. -/
theorem exists_ext_equiv_localization_of_hom {cG : ExtComparison G}
    {n : ℕ} (hn : n ≠ 0) (hA : ∀ a : A, n • a = 0) (kG : ExtInternalHomComparison cG A n)
    (φ : H →ₜ* G)
    (hY : ∀ y : Y, ∃ y₀, n • y₀ = y) (π : X →+ Y) (hπ : ∀ (h : H) (x : X), π (φ h • x) = h • π x)
    (ev : M ≃+ (A →+ Y)) (hev : ∀ (h : H) (m : M) (a : A), ev (φ h • m) (φ h • a) = h • ev m a) :
    ∃ θ : ∀ r, Ext ((res φ).obj (of G A)) (of H Y) r ≃+ continuousCohomology r RES[M],
      (∀ (E : Type) [AddCommGroup E] [TopologicalSpace E] [DiscreteTopology E]
        [DistribMulAction G E] [ContinuousSMul G E] (hE : ∀ y : E, ∃ y₀, n • y₀ = y)
        (d : E →+[G] X) (e₀ : M →+[G] InternalHom G A E)
        (_ : ∀ m a, π (d ((e₀ m).toAddMonoidHom a)) = ev m a) (r : ℕ)
        (u : Ext (of G A) (of G E) r) (x : continuousCohomology r (ofDiscreteModule ℤ G M)),
        coeffMap (ofDiscreteModuleMap e₀.toAddMonoidHom.toIntLinearMap
          fun g m ↦ map_smul e₀ g m) r x = kG.iso r E hE u →
        θ r (extRes φ (of G A) π hπ r (u.comp (Ext.mk₀ (ofHom d)) (add_zero r))) =
          _root_.ContinuousCohomology.map φ (𝟙 RES[M]) r x) ∧
      ∀ {Z : TopRep ℤ H} (P : TopPairing RES[M] RES[A] Z) (k : Z ⟶ ofDiscreteModule ℤ H Y)
        (_ : ∀ (m : M) (a : A), k (P.bil m a) = ev m a) (r s : ℕ)
        (z : Ext (trivialZ G) (of G A) s) (w : Ext (of G A) (of G X) r),
        _root_.ContinuousCohomology.map φ (ofDiscreteModulePair (φ : H →* G) π.toIntLinearMap hπ)
            (r + s) (cG.iso (r + s) X (z.comp w (add_comm s r))) =
          coeffMap k (r + s) (P.cup r s (θ r (extRes φ (of G A) π hπ r w))
            (_root_.ContinuousCohomology.map φ (𝟙 RES[A]) s (cG.iso s A z))) := by
  let : DistribMulAction H A := DistribMulAction.compHom A (φ : H →* G)
  have : ContinuousSMul H A := ⟨(φ.continuous.comp continuous_fst).smul continuous_snd⟩
  obtain ⟨cH⟩ := nonempty_extComparison H
  obtain ⟨kH⟩ := nonempty_extInternalHomComparison cH A hn hA
  exact exists_ext_equiv_localization hn hA kG kH φ (fun _ _ ↦ rfl) hY π hπ ev hev

end SectionConjecture.Standard
