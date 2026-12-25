import SectionConjecture.Foundations.ConnectingRelation
import SectionConjecture.Standard.CocycleRepresentatives
import SectionConjecture.Standard.HochschildSerreMiddleRational.CocycleTwo

/-!
# Degree one of a four-term exact sequence of topological representations

Let `0 → M₀ → Y → Z → W → 0` be a sequence of topological representations of a group `Q`, exact in
the strong sense that a continuous family in the kernel of `Z → W` lifts continuously to `Y`. This
file proves, on inhomogeneous cochains, two facts about `E_* : H¹(Q, Z) → H¹(Q, W)`:

* a class with `E_* z = 0` has a connecting image in `H²(Q, M₀)` along `M₀ → Y → Z`
  (`exists_isConnecting_of_coeffMap_eq_zero`);
* `E_*` is onto when `H²(Q, Y) = 0` and `H³(Q, M₀) = 0` (`coeffMap_surjective`).

They are used for `M₀ = Xᴺ`, `Y = C(G, X)ᴺ`, `Z = (C(G, X) ⧸ X)ᴺ`, `W = H¹(N, X)`.
-/

namespace SectionConjecture.Standard.MiddleCup

open CategoryTheory TauCeti _root_.ContinuousCohomology TauCeti.ContinuousCohomology
open SectionConjecture.Foundations
open TauCeti.ContinuousCohomology (coeffMap)

section Cochains

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The class of a one-cocycle is represented by its homogeneous form. -/
theorem exists_cocycles_one {X : TopRep.{0} k G} (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2)
    (b : contZ1 X) : ∃ c : cocycles X 1, π X 1 c = cocycleClass hX b ∧
      (TopRep.homogeneousCochains X).iCycles 1 c = homCochain1 hX b := by
  refine ⟨(kerIsoCocycles X).hom (toKer hX b), rfl, ?_⟩
  have := ConcreteCategory.congr_hom (Limits.IsLimit.conePointUniqueUpToIso_hom_comp
    (TopModuleCat.isLimitKer _) ((TopRep.homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
    Limits.WalkingParallelPair.zero) (toKer hX b)
  simp only [Limits.Fork.ofι_π_app, ConcreteCategory.comp_apply] at this
  exact this

/-- The class of a two-cocycle is represented by its homogeneous form. -/
theorem exists_cocycles_two {X : TopRep.{0} k G} (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2)
    (b : contZ2 X) : ∃ c : cocycles X 2, π X 2 c = cocycleClass₂ hX b ∧
      (TopRep.homogeneousCochains X).iCycles 2 c = homCochainTwo hX b.1 b.2.1 :=
  ⟨(TopRep.homogeneousCochains X).cyclesMkOfEq _ 3 (by simp) (d_homCochainTwo hX b.2), rfl,
    HomologicalComplex.iCycles_cyclesMkOfEq _ _ _ _ _⟩

/-- **The connecting relation on inhomogeneous cochains**, from degree one to degree two. -/
theorem isConnecting_of_cochains {X Y Z : TopRep.{0} k G} (ι : X ⟶ Y) (κ : Y ⟶ Z)
    (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2) (hY : Continuous fun p : G × Y ↦ Y.ρ p.1 p.2)
    (hZ : Continuous fun p : G × Z ↦ Z.ρ p.1 p.2) (b : G → Y) (hb : Continuous b)
    (c' : contZ1 Z) (c : contZ2 X) (hκ : ∀ g, κ.hom (b g) = (c' : G → Z) g)
    (hι : ∀ g h, ι.hom ((c : G × G → X) (g, h)) = Y.ρ g (b h) - b (g * h) + b g) :
    IsConnecting ι κ (cocycleClass hZ c') (cocycleClass₂ hX c) := by
  obtain ⟨z', hz', hz'i⟩ := exists_cocycles_one hZ c'
  obtain ⟨z, hz, hzi⟩ := exists_cocycles_two hX c
  have hc : Continuous fun p : G × G ↦ Y.ρ p.1 (b p.2) - b (p.1 * p.2) + b p.1 :=
    ((hY.comp (continuous_fst.prodMk (hb.comp continuous_snd))).sub
      (hb.comp continuous_mul)).add (hb.comp continuous_fst)
  refine ⟨z', z, homCochainOne hY b hb, hz', hz, ?_, ?_⟩
  · rw [hz'i]
    refine Subtype.ext (ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦ ?_)
    change κ.hom (Y.ρ g (b (g⁻¹ * h))) = Z.ρ g ((c' : G → Z) (g⁻¹ * h))
    rw [TopRep.hom_comm_apply, hκ]
  · rw [hzi]
    refine (d_homCochainOne hY b hb hc).trans ?_
    refine Subtype.ext (ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦
      ContinuousMap.ext fun l ↦ ?_)
    change Y.ρ g (Y.ρ (g⁻¹ * h) (b (h⁻¹ * l)) - b (g⁻¹ * h * (h⁻¹ * l)) + b (g⁻¹ * h)) =
      ι.hom (X.ρ g ((c : G × G → X) (g⁻¹ * h, h⁻¹ * l)))
    rw [TopRep.hom_comm_apply, hι]

end Cochains

section FourTerm

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {M₀ Y Z W : TopRep.{0} k Q} (J : M₀ ⟶ Y) (K : Y ⟶ Z) (E : Z ⟶ W)
  (hM₀ : Continuous fun p : Q × M₀ ↦ M₀.ρ p.1 p.2) (hY : Continuous fun p : Q × Y ↦ Y.ρ p.1 p.2)
  (hZ : Continuous fun p : Q × Z ↦ Z.ρ p.1 p.2) (hW : Continuous fun p : Q × W ↦ W.ρ p.1 p.2)
  (hJ : Topology.IsEmbedding J.hom) (hJK : Function.Exact J.hom K.hom)
  (hlift : ∀ (S : Type) [TopologicalSpace S] (F : S → Z), Continuous F →
    (∀ s, E.hom (F s) = 0) → ∃ D : S → Y, Continuous D ∧ ∀ s, K.hom (D s) = F s)

include hJ hJK in
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
/-- A continuous family in the kernel of `K` lifts continuously along `J`. -/
theorem exists_lift_left {S : Type} [TopologicalSpace S] (F : S → Y) (hF : Continuous F)
    (h : ∀ s, K.hom (F s) = 0) : ∃ D : S → M₀, Continuous D ∧ ∀ s, J.hom (D s) = F s := by
  choose D hD using fun s ↦ (hJK (F s)).1 (h s)
  exact ⟨D, hJ.continuous_iff.2 (hF.congr fun s ↦ (hD s).symm), hD⟩

include hM₀ hY hZ hW hJ hJK hlift in
/-- A class of `H¹(Q, Z)` that dies in `H¹(Q, W)` has a connecting image in `H²(Q, M₀)`. -/
theorem exists_isConnecting_of_coeffMap_eq_zero (hE : Function.Surjective E.hom)
    (z : continuousCohomology 1 Z) (hz : coeffMap E 1 z = 0) :
    ∃ x : continuousCohomology 2 M₀, IsConnecting J K z x := by
  obtain ⟨c, rfl⟩ := cocycleClass_surjective hZ z
  have hz' := (map_cocycleClass (ContinuousMonoidHom.id Q) E hZ hW c).symm.trans hz
  obtain ⟨w, hw⟩ := coboundary_of_cocycleClass_eq_zero hW _ hz'
  obtain ⟨v, rfl⟩ := hE w
  let c' : contZ1 Z := c - ⟨_, coboundary_mem_contZ1 hZ v⟩
  have hc'v (q : Q) : (c' : Q → Z) q = (c : Q → Z) q - (Z.ρ q v - v) := rfl
  have hc' : cocycleClass hZ c' = cocycleClass hZ c := by
    rw [_root_.map_sub, cocycleClass_coboundary, sub_zero]
  obtain ⟨D, hDc, hD⟩ := hlift Q (c' : Q → Z) c'.2.1 fun q ↦ by
    have : E.hom ((c : Q → Z) q) = W.ρ q (E.hom v) - E.hom v := hw q
    rw [hc'v, _root_.map_sub, _root_.map_sub, this, TopRep.hom_comm_apply, sub_self]
  have hdc : Continuous fun p : Q × Q ↦ Y.ρ p.1 (D p.2) - D (p.1 * p.2) + D p.1 :=
    ((hY.comp (continuous_fst.prodMk (hDc.comp continuous_snd))).sub
      (hDc.comp continuous_mul)).add (hDc.comp continuous_fst)
  obtain ⟨c₀, hc₀c, hc₀⟩ := exists_lift_left J K hJ hJK _ hdc fun p ↦ by
    rw [_root_.map_add, _root_.map_sub, TopRep.hom_comm_apply, hD, hD, hD, c'.2.2]
    abel
  have hc₀Z : c₀ ∈ contZ2 M₀ := by
    refine ⟨hc₀c, fun q r s ↦ hJ.injective ?_⟩
    rw [_root_.map_sub, _root_.map_add, _root_.map_sub, TopRep.hom_comm_apply, hc₀, hc₀, hc₀, hc₀,
      _root_.map_zero]
    simp only [_root_.map_add, _root_.map_sub, _root_.map_mul, mul_apply_eq_comp, mul_assoc]
    abel
  refine ⟨cocycleClass₂ hM₀ ⟨c₀, hc₀Z⟩, ?_⟩
  rw [← hc']
  exact isConnecting_of_cochains J K hM₀ hY hZ D hDc c' ⟨c₀, hc₀Z⟩ hD fun g h ↦ hc₀ (g, h)

include hY hZ hW hJ hJK hlift in
/-- `H¹(Q, Z) → H¹(Q, W)` is onto when `H²(Q, Y) = 0` and `H³(Q, M₀) = 0`, the latter on
inhomogeneous cochains, if `Z → W` has a continuous section. -/
theorem coeffMap_surjective (σ : W → Z) (hσ : Continuous σ) (hEσ : ∀ w, E.hom (σ w) = w)
    (hEK : ∀ y, E.hom (K.hom y) = 0) (h2 : Subsingleton (continuousCohomology 2 Y))
    (h3 : ∀ z : Q × Q × Q → M₀.V, Continuous z →
      (∀ g h k l : Q, M₀.ρ g (z (h, k, l)) - z (g * h, k, l) + z (g, h * k, l) -
        z (g, h, k * l) + z (g, h, k) = 0) →
      ∃ b : Q × Q → M₀.V, Continuous b ∧ ∀ g h k,
        M₀.ρ g (b (h, k)) - b (g * h, k) + b (g, h * k) - b (g, h) = z (g, h, k)) :
    Function.Surjective (coeffMap E 1) := fun w ↦ by
  obtain ⟨α, rfl⟩ := cocycleClass_surjective hW w
  let a : Q → Z := fun q ↦ σ ((α : Q → W) q)
  have ha : Continuous a := hσ.comp α.2.1
  have hEa (q) : E.hom (a q) = (α : Q → W) q := hEσ _
  obtain ⟨D, hDc, hD⟩ := hlift (Q × Q) (fun p ↦ Z.ρ p.1 (a p.2) - a (p.1 * p.2) + a p.1)
    (((hZ.comp (continuous_fst.prodMk (ha.comp continuous_snd))).sub
      (ha.comp continuous_mul)).add (ha.comp continuous_fst)) fun p ↦ by
    rw [_root_.map_add, _root_.map_sub, TopRep.hom_comm_apply, hEa, hEa, hEa, α.2.2]
    abel
  have hD' (q r : Q) : K.hom (D (q, r)) = Z.ρ q (a r) - a (q * r) + a q := hD (q, r)
  obtain ⟨z₀, hz₀c, hz₀⟩ := exists_lift_left J K hJ hJK
    (fun p : Q × Q × Q ↦ Y.ρ p.1 (D (p.2.1, p.2.2)) - D (p.1 * p.2.1, p.2.2) +
      D (p.1, p.2.1 * p.2.2) - D (p.1, p.2.1))
    (((((hY.comp (continuous_fst.prodMk (hDc.comp continuous_snd))).sub
      (hDc.comp (by fun_prop))).add (hDc.comp (by fun_prop))).sub (hDc.comp (by fun_prop))))
    fun p ↦ by
      rw [_root_.map_sub, _root_.map_add, _root_.map_sub, TopRep.hom_comm_apply, hD', hD', hD', hD']
      simp only [_root_.map_add, _root_.map_sub, _root_.map_mul, mul_apply_eq_comp, mul_assoc]
      abel
  have hz₀' (q r s : Q) : J.hom (z₀ (q, r, s)) = Y.ρ q (D (r, s)) - D (q * r, s) +
      D (q, r * s) - D (q, r) := hz₀ (q, r, s)
  obtain ⟨β, hβc, hβ⟩ := h3 z₀ hz₀c fun g h l m ↦ hJ.injective (by
    rw [_root_.map_add, _root_.map_sub, _root_.map_add, _root_.map_sub, TopRep.hom_comm_apply,
      hz₀', hz₀', hz₀', hz₀', hz₀', _root_.map_zero]
    simp only [_root_.map_add, _root_.map_sub, _root_.map_mul, mul_apply_eq_comp, mul_assoc]
    abel)
  have hD₂ : (fun p ↦ D p - J.hom (β p)) ∈ contZ2 Y := by
    refine ⟨hDc.sub (J.hom.continuous.comp hβc), fun g h l ↦ ?_⟩
    have h1 := congrArg J.hom (hβ g h l)
    rw [_root_.map_sub, _root_.map_add, _root_.map_sub, TopRep.hom_comm_apply, hz₀'] at h1
    dsimp only
    rw [_root_.map_sub]
    linear_combination (norm := abel) -h1
  obtain ⟨b, hbc, hb⟩ := (cocycleClass₂_eq_zero_iff hY ⟨_, hD₂⟩).1 (Subsingleton.elim _ _)
  have hKb (g h : Q) : K.hom (D (g, h)) =
      Z.ρ g (K.hom (b h)) - K.hom (b (g * h)) + K.hom (b g) := by
    have h1 := congrArg K.hom (hb g h)
    change K.hom (D (g, h) - J.hom (β (g, h))) = _ at h1
    rwa [_root_.map_sub, hJK.apply_apply_eq_zero, sub_zero, _root_.map_add, _root_.map_sub,
      TopRep.hom_comm_apply] at h1
  have hã : (fun q ↦ a q - K.hom (b q)) ∈ contZ1 Z := by
    refine ⟨ha.sub (K.hom.continuous.comp hbc), fun g h ↦ ?_⟩
    have h1 := hKb g h
    rw [hD'] at h1
    dsimp only
    rw [_root_.map_sub]
    linear_combination (norm := abel) -h1
  refine ⟨cocycleClass hZ ⟨_, hã⟩,
    (map_cocycleClass (ContinuousMonoidHom.id Q) E hZ hW ⟨_, hã⟩).trans ?_⟩
  congr 1
  refine Subtype.ext (funext fun q ↦ ?_)
  change E.hom (a q - K.hom (b q)) = _
  rw [_root_.map_sub, hEK, sub_zero, hEa]

end FourTerm

end SectionConjecture.Standard.MiddleCup
