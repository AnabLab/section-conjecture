import SectionConjecture.Standard.IdeleClassFormation.LayerCoefficients

/-!
# The invariant of a class formation on continuous cohomology

Every continuous class can be inflated from a finite layer. Two such descriptions
agree after passing to a common refinement, by injectivity of inflation. Thus the
invariants on finite layers give an invariant on continuous cohomology at each
open subgroup.
-/

noncomputable section

namespace SectionConjecture.Standard.QuotientLayer

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  {A : Type} [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A]
  [DiscreteTopology A] [ContinuousSMul G A]
  {U V W : OpenSubgroup G}

/-- Restriction of explicit continuous second cohomology to a smaller open subgroup. -/
def restrictTwo (A : Type) [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A]
    [DiscreteTopology A] [ContinuousSMul G A] (h : V ≤ U) :
    H2 U.toSubgroup A →+ H2 V.toSubgroup A :=
  explicitMap2 U.toSubgroup A V.toSubgroup A
    (ContinuousMonoidHom.subgroupInclusion (OpenSubgroup.toSubgroup_le.2 h))
    (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl)

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Restriction from an open subgroup to itself fixes each class. -/
@[simp]
theorem restrictTwo_self (x : H2 U.toSubgroup A) : restrictTwo A le_rfl x = x :=
  DFunLike.congr_fun (explicitMap2_id U.toSubgroup A) x

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Successive restrictions between open subgroups agree with direct restriction. -/
theorem restrictTwo_trans (h : V ≤ U) (h' : W ≤ V) (x : H2 U.toSubgroup A) :
    restrictTwo A h' (restrictTwo A h x) = restrictTwo A (h'.trans h) x :=
  DFunLike.congr_fun (explicitMap2_comp U.toSubgroup A V.toSubgroup A
    (ContinuousMonoidHom.subgroupInclusion (OpenSubgroup.toSubgroup_le.2 h))
    (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl) W.toSubgroup A
    (ContinuousMonoidHom.subgroupInclusion (OpenSubgroup.toSubgroup_le.2 h'))
    (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl)).symm x

variable {F : Formation G} (cf : ClassFormation F)
  (e : A ≃+ F.toRep.V) (he : ∀ (g : G) (a : A), e (g • a) = F.toRep.ρ g (e a))

private def Represents (x : H2 U.toSubgroup A) (a : AddCircle (1 : ℚ)) : Prop :=
  ∃ (L : NormalLayer G) (h : L.ground = U) (y : L.H F 2),
    L.explicitInfl2 e he y = restrictTwo A h.le x ∧ cf.inv L y = a

/-- Every continuous class is inflated from a layer whose top subgroup lies
inside a prescribed open subgroup of the ground subgroup. -/
theorem exists_layer_inflation (h : V ≤ U) (x : H2 U.toSubgroup A) :
    ∃ (L : NormalLayer G) (hu : L.ground = U) (y : L.H F 2),
      L.top ≤ V ∧ L.explicitInfl2 e he y = restrictTwo A hu.le x := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one V.isOpen V.one_mem
  have hNV : N.toOpenSubgroup ≤ V := hN
  let L : NormalLayer G := ⟨U, N.toOpenSubgroup, hNV.trans h, Subgroup.normal_subgroupOf⟩
  obtain ⟨L', T, y, hy⟩ := L.exists_explicitInfl2_eq e he x
  exact ⟨L', T.same_ground.symm, y, T.top_le.trans hNV, hy⟩

private theorem exists_represents (x : H2 U.toSubgroup A) :
    ∃ a, Represents cf e he (U := U) x a := by
  obtain ⟨L, h, y, _, hy⟩ := exists_layer_inflation e he (le_refl U) x
  exact ⟨_, L, h, y, hy, rfl⟩

private theorem represents_common {x y : H2 U.toSubgroup A} {a b : AddCircle (1 : ℚ)}
    (hx : Represents cf e he (U := U) x a) (hy : Represents cf e he (U := U) y b) :
    ∃ (L : NormalLayer G) (h : L.ground = U) (u v : L.H F 2),
      L.explicitInfl2 e he u = restrictTwo A h.le x ∧ cf.inv L u = a ∧
      L.explicitInfl2 e he v = restrictTwo A h.le y ∧ cf.inv L v = b := by
  obtain ⟨L, hl, u, hu, rfl⟩ := hx
  obtain ⟨M, hm, v, hv, rfl⟩ := hy
  obtain ⟨N, T, T'⟩ := LayerRefinement.exists_commonRefinement (hl.trans hm.symm)
  refine ⟨N, T.same_ground.symm.trans hl, T.cohomologyInfl F 2 u, T'.cohomologyInfl F 2 v,
    ?_, cf.inv_infl T u, ?_, cf.inv_infl T' v⟩
  · refine (NormalLayer.explicitInfl2_cohomologyInfl e he T u).trans ?_
    rw [hu]
    exact restrictTwo_trans hl.le T.same_ground.ge x
  · refine (NormalLayer.explicitInfl2_cohomologyInfl e he T' v).trans ?_
    rw [hv]
    exact restrictTwo_trans hm.le T'.same_ground.ge y

private theorem represents_unique {x : H2 U.toSubgroup A} {a b : AddCircle (1 : ℚ)}
    (ha : Represents cf e he (U := U) x a) (hb : Represents cf e he (U := U) x b) : a = b := by
  obtain ⟨L, h, u, v, hu, rfl, hv, rfl⟩ := represents_common cf e he ha hb
  exact congrArg _ (injective_layerInflation e he cf L (hu.trans hv.symm))

/-- The continuous invariant, computed on any finite layer defining the class. -/
def continuousInv (U : OpenSubgroup G) : H2 U.toSubgroup A →+ AddCircle (1 : ℚ) :=
  AddMonoidHom.mk' (fun x ↦ (exists_represents cf e he (U := U) x).choose) fun x y ↦ by
    obtain ⟨L, h, u, v, hu, ha, hv, hb⟩ := represents_common cf e he
      (exists_represents cf e he (U := U) x).choose_spec
      (exists_represents cf e he (U := U) y).choose_spec
    refine represents_unique cf e he (exists_represents cf e he (U := U) (x + y)).choose_spec
      ⟨L, h, u + v, ?_, ?_⟩
    · rw [map_add, hu, hv, map_add]
    · rw [map_add, ha, hb]

/-- The normalization on the inflation of a finite-layer class. -/
theorem continuousInv_infl (L : NormalLayer G) (x : L.H F 2) :
    continuousInv cf e he L.ground (L.explicitInfl2 e he x) = cf.inv L x :=
  represents_unique cf e he (exists_represents cf e he (U := L.ground) _).choose_spec
    ⟨L, rfl, x, (restrictTwo_self _).symm, rfl⟩

/-- The continuous invariant is injective. -/
theorem continuousInv_injective (U : OpenSubgroup G) :
    Function.Injective (continuousInv cf e he U) := by
  intro x y h
  obtain ⟨L, hl, u, v, hu, ha, hv, hb⟩ := represents_common cf e he
    (exists_represents cf e he (U := U) x).choose_spec
    (exists_represents cf e he (U := U) y).choose_spec
  have huv := cf.inv_injective L (ha.trans (h.trans hb.symm))
  have hxy := hu.symm.trans ((congrArg (L.explicitInfl2 e he) huv).trans hv)
  subst U
  simpa only [restrictTwo_self] using hxy

private def restrictLayer (L : NormalLayer G) (h : V ≤ L.ground) (h' : L.top ≤ V) :
    NormalLayer G where
  ground := V
  top := L.top
  top_le_ground := h'
  normal := by
    refine ⟨fun g hg v ↦ ?_⟩
    exact L.conj_mem_top (h v.2) (Subgroup.mem_subgroupOf.mp hg)

/-- Restriction multiplies the continuous invariant by the subgroup index. -/
theorem continuousInv_restrict (h : V ≤ U) (x : H2 U.toSubgroup A) :
    continuousInv cf e he V (restrictTwo A h x) =
      V.toSubgroup.relIndex U.toSubgroup • continuousInv cf e he U x := by
  obtain ⟨L, hl, y, hV, hy⟩ := exists_layer_inflation e he h x
  subst U
  rw [restrictTwo_self] at hy
  subst x
  let T : LayerRestriction (restrictLayer L h hV) L := ⟨rfl, h⟩
  have hr : restrictTwo A h (L.explicitInfl2 e he y) =
      (restrictLayer L h hV).explicitInfl2 e he (T.cohomologyRes F 2 y) :=
    (NormalLayer.explicitInfl2_cohomologyRes e he T y).symm
  rw [hr, continuousInv_infl cf e he L]
  exact (continuousInv_infl cf e he (restrictLayer L h hV) _).trans (cf.inv_restrict T y)

end SectionConjecture.Standard.QuotientLayer
