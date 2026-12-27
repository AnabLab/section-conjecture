import SectionConjecture.Foundations.ContinuousCoinduction
import SectionConjecture.Standard.CoinducedAcyclic
import SectionConjecture.Standard.HochschildSerreEdgeRational.Conjugation
import Mathlib.Algebra.Homology.HomologySequenceLemmas

import SectionConjecture.Ported.TauCeti.Euler.KernelCokernel
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains
import Mathlib.Algebra.Homology.HomologySequence

/-!
# Dimension shift and a four-term exact sequence for continuous cohomology

Both arguments lift cochains by a continuous section twisted by the action. Forgetting
the topology then gives short exact sequences of complexes of modules, so the usual
connecting morphisms and naturality apply.
-/

namespace SectionConjecture.Standard

open CategoryTheory ContinuousCohomology

noncomputable section

variable {R Q : Type} [Ring R] [TopologicalSpace R]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

private abbrev forgetTopology (R : Type) [Ring R] [TopologicalSpace R] :=
  forget₂ (TopModuleCat.{0} R) (ModuleCat.{0} R)

private abbrev moduleCochains (R Q : Type) [Ring R] [TopologicalSpace R] [Group Q]
    [TopologicalSpace Q] [IsTopologicalGroup Q] : TopRep.{0} R Q ⥤ CochainComplex (ModuleCat R) ℕ :=
  TauCeti.ContinuousCohomology.continuousCochainsFunctor R Q ⋙
    (forgetTopology R).mapHomologicalComplex (ComplexShape.up ℕ)

private abbrev coefficientSequence {X Y Z : TopRep.{0} R Q} (i : X ⟶ Y) (q : Y ⟶ Z)
    (h : Function.Exact i.hom q.hom) : ShortComplex (TopRep R Q) :=
  ShortComplex.mk i q (by
    ext x
    exact h.apply_apply_eq_zero x)

set_option maxHeartbeats 400000 in
private theorem moduleCochains_shortExact [LocallyCompactSpace Q] {X Y Z : TopRep.{0} R Q}
    (i : X ⟶ Y) (q : Y ⟶ Z) (hi : Topology.IsEmbedding i.hom)
    (h : Function.Exact i.hom q.hom)
    (hY : Continuous fun x : Q × Y.V ↦ Y.ρ x.1 x.2)
    (hZ : Continuous fun x : Q × Z.V ↦ Z.ρ x.1 x.2)
    (s : C(Z.V, Y.V)) (hs : ∀ z, q.hom (s z) = z) :
    ((coefficientSequence i q h).map (moduleCochains R Q)).ShortExact := by
  let σ : C(Q × Z.V, Y.V) :=
    ⟨fun x ↦ Y.ρ x.1 (s (Z.ρ x.1⁻¹ x.2)),
      hY.comp (continuous_fst.prodMk
        (s.continuous.comp (hZ.comp (continuous_fst.inv.prodMk continuous_snd))))⟩
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · change Function.Exact ((cochainsMap (X := X) (ContinuousMonoidHom.id Q) i).f n).hom
      ((cochainsMap (X := Y) (ContinuousMonoidHom.id Q) q).f n).hom
    exact TauCeti.ContinuousCohomology.cochainsMap_id_f_exact hi h n
  · change Function.Injective ((cochainsMap (X := X) (ContinuousMonoidHom.id Q) i).f n).hom
    exact TauCeti.ContinuousCohomology.cochainsMap_f_injective (ContinuousMonoidHom.id Q)
      (Y := X) i Function.surjective_id hi.injective n
  · change Function.Surjective ((cochainsMap (X := Y) (ContinuousMonoidHom.id Q) q).f n).hom
    refine TauCeti.ContinuousCohomology.cochainsMap_id_f_surjective_of_section q σ
      (fun a z ↦ ?_) (fun a b z ↦ ?_) n
    · change q.hom (Y.ρ a (s (Z.ρ a⁻¹ z))) = z
      rw [TopRep.hom_comm_apply, hs, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
        map_one, one_apply_eq_self]
    · change Y.ρ a (Y.ρ b (s (Z.ρ b⁻¹ z))) =
        Y.ρ (a * b) (s (Z.ρ (a * b)⁻¹ (Z.ρ a z)))
      rw [← mul_apply_eq_comp (Z.ρ (a * b)⁻¹), ← map_mul, mul_inv_rev, inv_mul_cancel_right,
        map_mul, mul_apply_eq_comp]

private theorem cohomology_subsingleton_iff (X : TopRep.{0} R Q) (n : ℕ) :
    Subsingleton (continuousCohomology n X) ↔
      Limits.IsZero (((moduleCochains R Q).obj X).homology n) := by
  let e : ((moduleCochains R Q).obj X).homology n ≅
      (forgetTopology R).obj (continuousCohomology n X) :=
    (X.homogeneousCochains.sc n).mapHomologyIso (forgetTopology R)
  exact ModuleCat.isZero_iff_subsingleton.symm.trans (Iso.isZero_iff e).symm

/-- For an exact sequence `0 → A → B → C → D → 0` of topological representations,
continuous sections of the two surjections onto `ker(C → D)` and `D` give the long exact
cohomology sequences of the two short exact sequences. If `H³(Q,A)`, `H²(Q,B)` and `H²(Q,D)`
vanish, then `H²(Q,C)` vanishes. This is the cohomology calculation for the restriction
step in `splitglobal.tex`, lines 331–346. -/
theorem subsingleton_continuousCohomology_two_of_four_term_exact [LocallyCompactSpace Q]
    {A B C D : TopRep.{0} R Q} (i : A ⟶ B) (j : B ⟶ C) (k : C ⟶ D)
    (hi : Topology.IsEmbedding i.hom) (hij : Function.Exact i.hom j.hom)
    (hjk : Function.Exact j.hom k.hom)
    (hB : Continuous fun x : Q × B.V ↦ B.ρ x.1 x.2)
    (hC : Continuous fun x : Q × C.V ↦ C.ρ x.1 x.2)
    (hD : Continuous fun x : Q × D.V ↦ D.ρ x.1 x.2)
    (s : C((TopRep.ker k).V, B.V)) (hs : ∀ x, j.hom (s x) = x.val)
    (t : C(D.V, C.V)) (ht : ∀ x, k.hom (t x) = x)
    (hA3 : Subsingleton (continuousCohomology 3 A))
    (hB2 : Subsingleton (continuousCohomology 2 B))
    (hD2 : Subsingleton (continuousCohomology 2 D)) :
    Subsingleton (continuousCohomology 2 C) := by
  let K := TopRep.ker k
  let jK : B ⟶ K := TopRep.ofHom
    { toContinuousLinearMap := j.hom.toContinuousLinearMap.codRestrict k.hom.ker
        hjk.apply_apply_eq_zero
      isIntertwining' := fun g ↦ by
        ext b
        exact TopRep.hom_comm_apply j g b }
  have hjK : Function.Exact i.hom jK.hom := fun b ↦
    ⟨fun hz ↦ (hij b).1 (congrArg Subtype.val hz),
      fun hr ↦ Subtype.ext ((hij b).2 hr)⟩
  have hK : Continuous fun x : Q × K.V ↦ K.ρ x.1 x.2 :=
    (hC.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hker : Function.Exact (TopRep.kerι k).hom k.hom := by
    intro c
    constructor
    · intro hc
      exact ⟨⟨c, hc⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.property
  have hι : Topology.IsEmbedding (TopRep.kerι k).hom := Topology.IsEmbedding.subtypeVal
  have hfirst := moduleCochains_shortExact i jK hi hjK hB hK s (fun x ↦ Subtype.ext (hs x))
  have hsecond := moduleCochains_shortExact (TopRep.kerι k) k hι hker hC hD t ht
  have hzeroK : Limits.IsZero (((moduleCochains R Q).obj K).homology 2) :=
    (hfirst.homology_exact₃ 2 3 rfl).isZero_X₂
      (((cohomology_subsingleton_iff B 2).1 hB2).eq_of_src _ _)
      (((cohomology_subsingleton_iff A 3).1 hA3).eq_of_tgt _ _)
  exact (cohomology_subsingleton_iff C 2).2 ((hsecond.homology_exact₂ 2).isZero_X₂
    (hzeroK.eq_of_src _ _) (((cohomology_subsingleton_iff D 2).1 hD2).eq_of_tgt _ _))

end

open Foundations.ContinuousCoinduction

noncomputable section

variable {k G N : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]

private abbrev coindCoefficients (j : N →ₜ* G) (M : TopRep.{0} k G) :
    ShortComplex (TopRep k N) :=
  ShortComplex.mk ((TopRep.resFunctor (j : N →* G)).map (coindι M))
    ((TopRep.resFunctor (j : N →* G)).map (coindπ M)) (by
      ext v
      exact (exact_coindι M).apply_apply_eq_zero v)

private abbrev coindCochains (j : N →ₜ* G) (M : TopRep.{0} k G) :
    ShortComplex (CochainComplex (TopModuleCat k) ℕ) :=
  (coindCoefficients j M).map
    (TauCeti.ContinuousCohomology.continuousCochainsFunctor k N)

private abbrev coindModuleCochains (j : N →ₜ* G) (M : TopRep.{0} k G) :
    ShortComplex (CochainComplex (ModuleCat k) ℕ) :=
  (coindCochains j M).map ((forgetTopology k).mapHomologicalComplex (ComplexShape.up ℕ))

omit [CompactSpace G] [CompactSpace N] [IsTopologicalGroup N] [IsTopologicalGroup G] in
private theorem continuous_res_action (j : N →ₜ* G) (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) :
    Continuous fun x : N × (TopRep.res (j : N →* G) X).V ↦
      (TopRep.res (j : N →* G) X).ρ x.1 x.2 :=
  hX.comp ((j.continuous.comp continuous_fst).prodMk continuous_snd)

set_option maxHeartbeats 400000 in
private theorem coindModuleCochains_shortExact (j : N →ₜ* G) (M : TopRep.{0} k G)
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2) :
    (coindModuleCochains j M).ShortExact := by
  let r := TopRep.resFunctor (k := k) (j : N →* G)
  exact moduleCochains_shortExact (r.map (coindι M)) (r.map (coindπ M))
    (isEmbedding_coindι M) (exact_coindι M)
    (continuous_res_action j M.coind₁ (continuous_coind₁_action M hM))
    (continuous_res_action j (coindQuot M) (continuous_coindQuot_action M hM))
    ⟨coindSection M, (coindSection M).continuous⟩ (coindπ_coindSection M)

private def coindConnecting (j : N →ₜ* G) (M : TopRep.{0} k G)
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2) :
    (forgetTopology k).obj (continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot M))) ⟶
      (forgetTopology k).obj (continuousCohomology 2 (TopRep.res (j : N →* G) M)) :=
  (((coindCochains j M).X₃.sc 1).mapHomologyIso (forgetTopology k)).inv ≫
    (coindModuleCochains_shortExact j M hM).δ 1 2 rfl ≫
      (((coindCochains j M).X₁.sc 2).mapHomologyIso (forgetTopology k)).hom

private theorem coindConnecting_isIso [T2Space G] [TotallyDisconnectedSpace G]
    (j : N →ₜ* G) (hj : Function.Injective j) (M : TopRep.{0} k G)
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2) :
    IsIso (coindConnecting j M hM) := by
  have hzero (n : ℕ) : Limits.IsZero ((coindModuleCochains j M).X₂.homology (n + 1)) := by
    have := subsingleton_continuousCohomology_res_coind₁ j hj M hM n
    exact (ModuleCat.isZero_of_subsingleton
      ((forgetTopology k).obj (continuousCohomology (n + 1) (TopRep.res (j : N →* G) M.coind₁)))).of_iso
        (((coindCochains j M).X₂.sc (n + 1)).mapHomologyIso (forgetTopology k))
  unfold coindConnecting
  exact IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso'
    ((coindModuleCochains_shortExact j M hM).isIso_δ 1 2 rfl (hzero 0) (hzero 1))
    (Iso.isIso_hom _))

/-- The connecting map for `0 → M → C(G,M) → C(G,M)/M → 0` identifies the degree-one
cohomology of the restricted quotient with the degree-two cohomology of the restricted
representation. This is the dimension shift for the restriction calculation in
`splitglobal.tex`, lines 331–346. -/
def coindQuotShift [T2Space G] [TotallyDisconnectedSpace G]
    (j : N →ₜ* G) (hj : Function.Injective j) (M : TopRep.{0} k G)
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2) :
    continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot M)) ≃ₗ[k]
      continuousCohomology 2 (TopRep.res (j : N →* G) M) := by
  let _ := coindConnecting_isIso j hj M hM
  exact LinearEquiv.ofBijective (coindConnecting j M hM).hom
    (ConcreteCategory.bijective_of_isIso (coindConnecting j M hM))

set_option maxHeartbeats 400000 in
private theorem coindConnecting_natural {P : Type} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P]
    (j : N →ₜ* G) (l : P →ₜ* G) (α : P →ₜ* N)
    (a : ∀ X : TopRep.{0} k G,
      TopRep.res (α : P →* N) (TopRep.res (j : N →* G) X) ⟶ TopRep.res (l : P →* G) X)
    (ha : ∀ {X Y : TopRep.{0} k G} (f : X ⟶ Y),
      a X ≫ (TopRep.resFunctor (l : P →* G)).map f =
        (TopRep.resFunctor (α : P →* N)).map ((TopRep.resFunctor (j : N →* G)).map f) ≫ a Y)
    (M : TopRep.{0} k G) (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
    (x : continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot M))) :
    (coindConnecting l M hM).hom ((map α (a (coindQuot M)) 1).hom x) =
      (map α (a M) 2).hom ((coindConnecting j M hM).hom x) := by
  have hm {X Y : TopRep.{0} k G} (f : X ⟶ Y) :
      cochainsMap α (a X) ≫ cochainsMap (ContinuousMonoidHom.id P)
        ((TopRep.resFunctor (l : P →* G)).map f) =
      cochainsMap (ContinuousMonoidHom.id N) ((TopRep.resFunctor (j : N →* G)).map f) ≫
        cochainsMap α (a Y) :=
    (cochainsMap_comp α (ContinuousMonoidHom.id P) _ _).symm.trans <|
      (congrArg (cochainsMap α) (ha f)).trans <|
        cochainsMap_comp (ContinuousMonoidHom.id N) α _ _
  let ψ : coindCochains j M ⟶ coindCochains l M :=
    ShortComplex.homMk (cochainsMap α (a M)) (cochainsMap α (a M.coind₁))
      (cochainsMap α (a (coindQuot M))) (hm (coindι M)) (hm (coindπ M))
  let Φ := ((forgetTopology k).mapHomologicalComplex (ComplexShape.up ℕ)).mapShortComplex.map ψ
  have hδ := HomologicalComplex.HomologySequence.δ_naturality Φ
    (coindModuleCochains_shortExact j M hM) (coindModuleCochains_shortExact l M hM) 1 2 rfl
  have h₁ := (Iso.eq_inv_comp _).1 (TauCeti.ContinuousCohomology.forget₂_map_map α (a M) 2)
  have h₃ := (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans
    (TauCeti.ContinuousCohomology.forget₂_map_map α (a (coindQuot M)) 1).symm)
  have h : coindConnecting j M hM ≫ (forgetTopology k).map (map α (a M) 2) =
      (forgetTopology k).map (map α (a (coindQuot M)) 1) ≫ coindConnecting l M hM :=
    ((CommSq.mk h₃).horiz_comp ((CommSq.mk hδ).horiz_comp (CommSq.mk h₁))).w
  exact (congrArg (fun f ↦ f.hom x) h).symm

/-- The dimension shift intertwines the conjugation actions on the two cohomology groups. -/
theorem coindQuotShift_conjAction [T2Space G] [TotallyDisconnectedSpace G]
    (j : N →ₜ* G) (hj : Function.Injective j) (M : TopRep.{0} k G)
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
    (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
    (x : continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot M))) :
    coindQuotShift j hj M hM ((conjAction j (coindQuot M) g α hα 1).hom x) =
      (conjAction j M g α hα 2).hom (coindQuotShift j hj M hM x) := by
  exact coindConnecting_natural j j α (fun X ↦ conjResHom j X g α hα)
    (fun f ↦ by ext v; exact TopRep.hom_comm_apply f g v) M hM x

/-- The dimension shift commutes with restriction from the ambient group. -/
theorem coindQuotShift_restrict [T2Space G] [TotallyDisconnectedSpace G]
    (j : N →ₜ* G) (hj : Function.Injective j) (M : TopRep.{0} k G)
    (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
    (x : continuousCohomology 1 (coindQuot M)) :
    coindQuotShift j hj M hM ((map j (𝟙 (TopRep.res (j : N →* G) (coindQuot M))) 1).hom x) =
      (map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom
        (coindQuotShift (ContinuousMonoidHom.id G) Function.injective_id M hM x) := by
  exact coindConnecting_natural (ContinuousMonoidHom.id G) j j (fun _ ↦ 𝟙 _)
    (fun f ↦ by ext v; rfl) M hM x

/-- Lifting conjugation-fixed classes in degree one for `C(G,M)/M` suffices to lift
conjugation-fixed classes in degree two for `M`, by the dimension shift in the
restriction calculation of `splitglobal.tex`, lines 331–346. -/
theorem exists_restriction_eq_two_of_coindQuot
    [T2Space G] [TotallyDisconnectedSpace G]
    (j : N →ₜ* G) (hj : Function.Injective j) (p : ℕ) [Fact p.Prime]
    (M : TopRep.{0} ℚ_[p] G) (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
    (h : ∀ x : continuousCohomology 1 (TopRep.res (j : N →* G) (coindQuot M)),
      (∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g),
        (conjAction j (coindQuot M) g α hα 1).hom x = x) →
        ∃ y : continuousCohomology 1 (coindQuot M),
          (map j (𝟙 (TopRep.res (j : N →* G) (coindQuot M))) 1).hom y = x)
    (x : continuousCohomology 2 (TopRep.res (j : N →* G) M))
    (hx : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g),
      (conjAction j M g α hα 2).hom x = x) :
    ∃ y : continuousCohomology 2 M, (map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom y = x := by
  let e := coindQuotShift j hj M hM
  let z := e.symm x
  have hz : e z = x := e.apply_symm_apply x
  obtain ⟨y, hy⟩ := h z fun g α hα ↦ e.injective (by
    calc
      e ((conjAction j (coindQuot M) g α hα 1).hom z) =
          (conjAction j M g α hα 2).hom (e z) := coindQuotShift_conjAction j hj M hM g α hα z
      _ = x := by rw [hz, hx g α hα]
      _ = e z := hz.symm)
  exact ⟨coindQuotShift (ContinuousMonoidHom.id G) Function.injective_id M hM y,
    (coindQuotShift_restrict j hj M hM y).symm.trans ((congrArg e hy).trans hz)⟩

end

end SectionConjecture.Standard
