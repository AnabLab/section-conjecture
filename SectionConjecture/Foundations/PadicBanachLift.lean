import Mathlib.Analysis.Normed.Group.ControlledClosure
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Separation.DisjointCover
import SectionConjecture.Foundations.RationalCupShift
import SectionConjecture.Standard.BanachCohomologyVanishing
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains

/-!
# Lifting cochains along surjections of `p`-adic Banach representations

`IsPadicBanach p V` says that the topological `ℚ_p`-vector space `V` is isomorphic to a `ℚ_p`-Banach
space with ultrametric norm. This class contains the finite dimensional Hausdorff spaces and is
stable under closed subspaces and `C(G, -)` for `G` compact, so it contains `C(G, X) ⧸ X` and the
invariants of a subgroup (`IsPadicBanach.coindQuot`, `IsPadicBanach.invQ`).

A continuous linear surjection of Banach spaces need not have a continuous linear section, but
continuous families over a profinite space lift along it (`exists_continuous_lift`): locally
constant families are dense, they lift with bounded norm by the open mapping theorem, and one
passes to the limit by successive approximation. So, for a profinite group `Q`, homogeneous
cochains lift along surjections of Banach representations (`cochainsMap_surjective_of_lifts`), and
such a surjection has a long exact sequence in continuous cohomology.
-/

namespace SectionConjecture.Foundations

open CategoryTheory TauCeti _root_.ContinuousCohomology ContinuousCoinduction

/-- The topological `ℚ_p`-vector space `V` is isomorphic to a `ℚ_p`-Banach space with ultrametric
norm. -/
def IsPadicBanach (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module ℚ_[p] V]
    [TopologicalSpace V] : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℚ_[p] E) (_ : IsUltrametricDist E)
    (_ : CompleteSpace E), Nonempty (V ≃L[ℚ_[p]] E)

/-- Continuous families over profinite spaces lift along `T`. -/
def LiftsFamilies {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (T : Y → Z) : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
    (F : S → Z), Continuous F → ∃ D : S → Y, Continuous D ∧ ∀ s, T (D s) = F s

section Banach

/-- **Continuous families over a profinite space lift along a surjection of Banach spaces.** -/
theorem exists_continuous_lift {K U V : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup U] [NormedSpace K U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace K V] [CompleteSpace V] (T : U →L[K] V)
    (hT : Function.Surjective T) {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TotallyDisconnectedSpace S] (F : C(S, V)) : ∃ D : C(S, U), ∀ s, T (D s) = F s := by
  obtain ⟨C, hC, hTC⟩ := T.exists_preimage_norm_le hT
  let Φ : NormedAddGroupHom C(S, U) C(S, V) :=
    { toFun D := ⟨fun s ↦ T (D s), T.continuous.comp D.continuous⟩
      map_add' D D' := by ext s; exact map_add T _ _
      bound' := ⟨‖T‖, fun D ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦
        (T.le_opNorm _).trans (by gcongr; exact D.norm_coe_le_norm s)⟩ }
  -- the locally constant families
  let L : AddSubgroup C(S, V) :=
    { carrier := {g | IsLocallyConstant g}
      zero_mem' := IsLocallyConstant.const 0
      add_mem' := fun h h' ↦ IsLocallyConstant.add h h'
      neg_mem' := fun h ↦ IsLocallyConstant.neg h }
  have hL : Φ.SurjectiveOnWith L C := by
    intro g hg
    have hg' : IsLocallyConstant g := hg
    choose r hr hrn using hTC
    refine ⟨⟨fun s ↦ r (g s), (hg'.comp r).continuous⟩, ContinuousMap.ext fun s ↦ hr _, ?_⟩
    exact (ContinuousMap.norm_le _ (by positivity)).2 fun s ↦
      (hrn _).trans (by gcongr; exact g.norm_coe_le_norm s)
  have hF : F ∈ L.topologicalClosure := by
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    have hS : {x : V × V | dist x.1 x.2 < ε} ∈ nhdsSet (Set.diagonal V) := by
      refine (isOpen_lt continuous_dist continuous_const).mem_nhdsSet.2 ?_
      rintro ⟨x, y⟩ (rfl : x = y)
      simpa using hε
    obtain ⟨n, g, h, hg, hgh⟩ := F.exists_finite_approximation_of_mem_nhds_diagonal hS
    refine ⟨⟨fun s ↦ h (g s), continuous_of_discreteTopology.comp hg⟩,
      (IsLocallyConstant.iff_continuous g).2 hg |>.comp h, ?_⟩
    exact (ContinuousMap.dist_lt_iff hε).2 hgh
  obtain ⟨D, hD, -⟩ := controlled_closure_of_complete hC one_pos hL F hF
  exact ⟨D, fun s ↦ congr($hD s)⟩

variable {p : ℕ} [Fact p.Prime]

namespace IsPadicBanach

variable {V V' : Type} [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V]
  [AddCommGroup V'] [Module ℚ_[p] V'] [TopologicalSpace V']

/-- A closed subspace of a `p`-adic Banach space is one. -/
theorem of_isClosedEmbedding (h : IsPadicBanach p V') (φ : V →L[ℚ_[p]] V')
    (hφ : Topology.IsClosedEmbedding φ) : IsPadicBanach p V := by
  obtain ⟨E, _, _, _, _, ⟨e⟩⟩ := h
  let ψ : V →ₗ[ℚ_[p]] E := e.toLinearEquiv.toLinearMap ∘ₗ φ.toLinearMap
  have hψ : Topology.IsClosedEmbedding ψ := e.toHomeomorph.isClosedEmbedding.comp hφ
  have hc : IsClosed (LinearMap.range ψ : Set E) := by
    rw [LinearMap.coe_range]
    exact hψ.isClosed_range
  have : CompleteSpace (LinearMap.range ψ) := hc.completeSpace_coe
  refine ⟨LinearMap.range ψ, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨{ LinearEquiv.ofInjective ψ hψ.injective with
        continuous_toFun := hψ.continuous.subtype_mk _
        continuous_invFun := ?_ }⟩⟩
  refine hψ.isInducing.continuous_iff.2 (continuous_subtype_val.congr fun x ↦ ?_)
  exact (congrArg Subtype.val ((LinearEquiv.ofInjective ψ hψ.injective).apply_symm_apply x)).symm

/-- `C(G, V)` is a `p`-adic Banach space if `V` is, for `G` compact. -/
theorem continuousMap [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V] (h : IsPadicBanach p V)
    (G : Type) [TopologicalSpace G] [CompactSpace G] : IsPadicBanach p C(G, V) := by
  obtain ⟨E, _, _, _, _, ⟨e⟩⟩ := h
  have : IsUltrametricDist C(G, E) := isUltrametricDist_continuousMap
  exact ⟨C(G, E), inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨ContinuousLinearEquiv.equivOfInverse
      ((e : V →L[ℚ_[p]] E).compLeftContinuous ℚ_[p] G)
      ((e.symm : E →L[ℚ_[p]] V).compLeftContinuous ℚ_[p] G)
      (fun F ↦ ContinuousMap.ext fun x ↦ e.symm_apply_apply (F x))
      (fun F ↦ ContinuousMap.ext fun x ↦ e.apply_symm_apply (F x))⟩⟩

/-- A finite dimensional Hausdorff space is a `p`-adic Banach space. -/
theorem of_finiteDimensional [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V] [T2Space V]
    [FiniteDimensional ℚ_[p] V] : IsPadicBanach p V :=
  ⟨Fin (Module.finrank ℚ_[p] V) → ℚ_[p], inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩⟩

/-- A `p`-adic Banach space is Hausdorff. -/
theorem t2Space (h : IsPadicBanach p V) : T2Space V := by
  obtain ⟨E, _, _, _, _, ⟨e⟩⟩ := h
  exact e.toHomeomorph.symm.t2Space

/-- Continuous families over profinite spaces lift along surjections of `p`-adic Banach spaces. -/
theorem liftsFamilies (h : IsPadicBanach p V) (h' : IsPadicBanach p V') (T : V →L[ℚ_[p]] V')
    (hT : Function.Surjective T) : LiftsFamilies T := by
  obtain ⟨E, _, _, _, _, ⟨e⟩⟩ := h
  obtain ⟨E', _, _, _, _, ⟨e'⟩⟩ := h'
  intro S _ _ _ _ F hF
  obtain ⟨D, hD⟩ := exists_continuous_lift
    ((e' : V' →L[ℚ_[p]] E').comp (T.comp (e.symm : E →L[ℚ_[p]] V)))
    (e'.surjective.comp (hT.comp e.symm.surjective)) ⟨fun s ↦ e' (F s), e'.continuous.comp hF⟩
  exact ⟨fun s ↦ e.symm (D s), e.symm.continuous.comp D.continuous,
    fun s ↦ e'.injective (hD s)⟩

end IsPadicBanach

end Banach

section Representations

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- `C(G, X) ⧸ X` is a `p`-adic Banach space if `X` is. -/
theorem IsPadicBanach.coindQuot {X : TopRep.{0} ℚ_[p] G} (h : IsPadicBanach p X.V) :
    IsPadicBanach p (coindQuot X).V := by
  have := h.t2Space
  have hs : Topology.IsEmbedding (coindSection X) :=
    Function.LeftInverse.isEmbedding (coindπ_coindSection X) (coindπ X).hom.continuous
      (coindSection X).continuous
  refine (h.continuousMap G).of_isClosedEmbedding (coindSection X) ⟨hs, ?_⟩
  have : Set.range (coindSection X) =
      {F : C(G, X.V) | coindSection X ((coindπ X).hom F) = F} := by
    ext F
    constructor
    · rintro ⟨z, rfl⟩
      exact congrArg _ (coindπ_coindSection X z)
    · exact fun hF ↦ ⟨_, hF⟩
  rw [this]
  exact isClosed_eq ((coindSection X).continuous.comp (coindπ X).hom.continuous) continuous_id

variable {Q : Type} [Group Q] [TopologicalSpace Q]
  (f : G →ₜ* Q) (hf : Function.Surjective f)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The invariants of `ker f` in `X` form a `p`-adic Banach space if `X` is one. -/
theorem IsPadicBanach.invQ {X : TopRep.{0} ℚ_[p] G} (h : IsPadicBanach p X.V) :
    IsPadicBanach p (invQ f hf X).V := by
  have := h.t2Space
  refine h.of_isClosedEmbedding
    ((X.ρ.restrict (f : G →* Q).ker.subtype).invariants.subtypeL) ?_
  refine IsClosed.isClosedEmbedding_subtypeVal ?_
  have : ((X.ρ.restrict (f : G →* Q).ker.subtype).invariants : Set X.V) =
      ⋂ s : (f : G →* Q).ker, {v | X.ρ s v = v} := by
    ext v
    simp only [SetLike.mem_coe, ContRepresentation.mem_invariants, Set.mem_iInter]
    rfl
  change IsClosed ((X.ρ.restrict (f : G →* Q).ker.subtype).invariants : Set X.V)
  rw [this]
  exact isClosed_iInter fun s ↦ isClosed_eq (X.ρ s).continuous continuous_id

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The kernel of a map of representations on `p`-adic Banach spaces is one. -/
theorem IsPadicBanach.ker {X Y : TopRep.{0} ℚ_[p] G} (h : IsPadicBanach p X.V) [T2Space Y.V]
    (g : X ⟶ Y) : IsPadicBanach p (TopRep.ker g).V := by
  refine h.of_isClosedEmbedding (g.hom.toContinuousLinearMap.ker).subtypeL ?_
  exact IsClosed.isClosedEmbedding_subtypeVal (isClosed_singleton.preimage g.hom.continuous)

/-- Continuous cohomology of a `p`-adic Banach representation vanishes above the cohomological
dimension. -/
theorem IsPadicBanach.subsingleton_continuousCohomology [T2Space G] [TotallyDisconnectedSpace G]
    {X : TopRep.{0} ℚ_[p] G} (h : IsPadicBanach p X.V)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) {n : ℕ}
    (hcd : CohomologicalDimensionLE.{0} p G n) {i : ℕ} (hi : n < i) :
    Subsingleton (continuousCohomology i X) := by
  obtain ⟨E, _, _, _, _, ⟨e⟩⟩ := h
  let : NormedAddCommGroup X.V :=
    { toMetricSpace := (MetricSpace.induced e e.injective inferInstance).replaceTopology
        e.toHomeomorph.isInducing.eq_induced
      norm := fun v ↦ ‖e v‖
      dist_eq := fun x y ↦ by
        change dist (e x) (e y) = ‖e (-x + y)‖
        rw [dist_eq_norm_neg_add, _root_.map_add, _root_.map_neg] }
  let : NormedSpace ℚ_[p] X.V := ⟨fun r v ↦ by
    change ‖e (r • v)‖ ≤ ‖r‖ * ‖e v‖
    rw [_root_.map_smul, norm_smul]⟩
  have : IsUltrametricDist X.V := ⟨fun x y z ↦ dist_triangle_max (e x) (e y) (e z)⟩
  have : CompleteSpace X.V := by
    have hi : IsUniformInducing (e : X.V → E) := Isometry.isUniformInducing fun _ _ ↦ rfl
    exact (hi.completeSpace_congr e.surjective).2 inferInstance
  exact Standard.subsingleton_continuousCohomology_of_banach (W := X.V) p hcd X.ρ hX hi

end Representations

section Cochains

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] {Y Z : TopRep.{0} k Q}

/-- The levels of the coinduced resolution inherit lifts of families. -/
theorem liftsFamilies_resolutionMap (g : Y ⟶ Z) (hg : LiftsFamilies g.hom) :
    ∀ n, LiftsFamilies (resolutionMap (ContinuousMonoidHom.id Q) g n).hom
  | 0 => hg
  | n + 1 => fun S _ _ _ _ (F : S → C(Q, (TopRep.resolutionX Z n).V)) hF ↦ by
    obtain ⟨D, hDc, hD⟩ := liftsFamilies_resolutionMap g hg n (S × Q) (fun x ↦ F x.1 x.2)
      (continuous_eval.comp ((hF.comp continuous_fst).prodMk continuous_snd))
    exact ⟨fun s ↦ (⟨fun q ↦ D (s, q), by fun_prop⟩ : C(Q, (TopRep.resolutionX Y n).V)),
      ContinuousMap.continuous_of_continuous_uncurry _ hDc,
      fun s ↦ ContinuousMap.ext fun q ↦ hD (s, q)⟩

omit [T2Space Q] [TotallyDisconnectedSpace Q] in
/-- `Q` acts continuously on the levels of the coinduced resolution. -/
theorem continuous_resolutionX_action (hY : Continuous fun x : Q × Y.V ↦ Y.ρ x.1 x.2) :
    ∀ n, Continuous fun x : Q × (TopRep.resolutionX Y n).V ↦ (TopRep.resolutionX Y n).ρ x.1 x.2
  | 0 => hY
  | n + 1 => continuous_coind₁_action (TopRep.resolutionX Y n) (continuous_resolutionX_action hY n)

/-- **Homogeneous cochains of a profinite group lift** along a map of representations along which
continuous families over profinite spaces lift. -/
theorem cochainsMap_surjective_of_lifts (hY : Continuous fun x : Q × Y.V ↦ Y.ρ x.1 x.2)
    (g : Y ⟶ Z) (hg : LiftsFamilies g.hom) (n : ℕ) :
    Function.Surjective ((cochainsMap (X := Y) (ContinuousMonoidHom.id Q) g).f n).hom := by
  intro (F : (TopRep.resolutionX Z (n + 1)).ρ.invariants)
  let F₀ : C(Q, (TopRep.resolutionX Z n).V) := F.1
  have hF (q : Q) : (TopRep.resolutionX Z n).ρ q (F₀ 1) = F₀ q := by
    have := congrArg (fun F' : C(Q, (TopRep.resolutionX Z n).V) ↦ F' q) (F.2 q)
    refine Eq.trans ?_ this
    refine Eq.trans ?_ (TopRep.resolutionX_succ_ρ_apply_apply Z n q F₀ q).symm
    rw [inv_mul_cancel]
  obtain ⟨D, -, hD⟩ := liftsFamilies_resolutionMap g hg n Unit (fun _ ↦ F₀ 1) continuous_const
  let L : C(Q, (TopRep.resolutionX Y n).V) := ⟨fun q ↦ (TopRep.resolutionX Y n).ρ q (D ()),
    (continuous_resolutionX_action hY n).comp (continuous_id.prodMk continuous_const)⟩
  have hL : L ∈ (TopRep.resolutionX Y (n + 1)).ρ.invariants := fun q ↦ ContinuousMap.ext fun x ↦ by
    refine (TopRep.resolutionX_succ_ρ_apply_apply Y n q L x).trans ?_
    change (TopRep.resolutionX Y n).ρ q ((TopRep.resolutionX Y n).ρ (q⁻¹ * x) (D ())) =
      (TopRep.resolutionX Y n).ρ x (D ())
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  refine ⟨⟨L, hL⟩, Subtype.ext
    ((TauCeti.ContinuousCohomology.coe_cochainsMap_id_f_hom_apply g n ⟨L, hL⟩).trans ?_)⟩
  refine ContinuousMap.ext fun q ↦ ?_
  rw [TauCeti.ContinuousCohomology.resolutionMap_id_succ_apply]
  refine ((resolutionMap (ContinuousMonoidHom.id Q) g n).hom.isIntertwining q (D ())).trans ?_
  rw [hD]
  exact hF q

end Cochains

end SectionConjecture.Foundations
