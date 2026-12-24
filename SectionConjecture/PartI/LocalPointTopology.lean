import SectionConjecture.AbelianVarieties.Local.Law
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# The topology on local points of an abelian variety

For draft Theorem 7.5 (`thm:cutoff`, "The twists"): "At a fixed place the point set is compact
and the point section modulo any finite abelian level is locally constant". This needs a
topology on `G(L)` for an ultrametric normed field `L`.

Fix an origin chart `O` and a finite generating system `s` of its coordinate ring. The chart
ball of radius `t` consists of the points `O.point x` with `‖x a - a(0)‖ ≤ t` for `a ∈ s`.
For `t` small with respect to a quadratic law (`Law`), the points `P` with `P` and `-P` in
the chart ball form a subgroup (`symBallSubgroup`), by the quadratic law and the ultrametric
inequality. These subgroups form an additive group filter basis. The resulting topology
`chartTopology` makes `G(L)` a Hausdorff topological group, and the translates of the
symmetric chart balls form a basis of the neighbourhoods of every point (`hasBasis_nhds`).
-/

open Filter Topology SAV
open scoped Pointwise

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} (O : OriginChart G) (s : Finset O.R)
  (L : Type) [NormedField L] [Algebra k L]

/-- The chart ball of radius `t` around the origin (draft Theorem 7.5, `thm:cutoff`). -/
def chartBall (t : ℝ) : Set (G.Point L) :=
  {P | ∃ x : O.R →ₐ[k] L, O.toChart.point x = P ∧ Near s (O.atZero L) x t}

/-- The points `P` with `P` and `-P` in the chart ball (draft Theorem 7.5, `thm:cutoff`). -/
def symBall (t : ℝ) : Set (G.Point L) :=
  {P | P ∈ chartBall O s L t ∧ -P ∈ chartBall O s L t}

/-- A radius below the radius of some quadratic law, small against its constant (draft
Theorem 7.5, `thm:cutoff`). -/
def SmallRadius (t : ℝ) : Prop :=
  0 < t ∧ ∃ F : Law O L s, t ≤ F.radius ∧ F.K * t ≤ 1

variable {O s L}

/-- Chart balls grow with the radius. -/
lemma chartBall_mono {t u : ℝ} (h : t ≤ u) : chartBall O s L t ⊆ chartBall O s L u :=
  fun _ ⟨x, hx, hn⟩ => ⟨x, hx, hn.mono h⟩

/-- Symmetric chart balls grow with the radius. -/
lemma symBall_mono {t u : ℝ} (h : t ≤ u) : symBall O s L t ⊆ symBall O s L u :=
  fun _ hP => ⟨chartBall_mono h hP.1, chartBall_mono h hP.2⟩

/-- The origin lies in every chart ball of nonnegative radius. -/
lemma zero_mem_chartBall {t : ℝ} (ht : 0 ≤ t) : (0 : G.Point L) ∈ chartBall O s L t :=
  ⟨O.atZero L, O.point_atZero, Near.refl _ _ ht⟩

/-- The origin lies in every symmetric chart ball of nonnegative radius. -/
lemma zero_mem_symBall {t : ℝ} (ht : 0 ≤ t) : (0 : G.Point L) ∈ symBall O s L t :=
  ⟨zero_mem_chartBall ht, by rw [neg_zero]; exact zero_mem_chartBall ht⟩

/-- Smaller positive radii are small. -/
lemma SmallRadius.mono {t u : ℝ} (h : SmallRadius O s L u) (ht : 0 < t) (htu : t ≤ u) :
    SmallRadius O s L t := by
  obtain ⟨-, F, hr, hc⟩ := h
  exact ⟨ht, F, htu.trans hr, (mul_le_mul_of_nonneg_left htu F.nonneg).trans hc⟩

variable (O L) in
/-- Small radii exist once `s` generates the coordinate ring. -/
lemma exists_smallRadius (hs : Algebra.adjoin k (s : Set O.R) = ⊤) :
    ∃ t, SmallRadius O s L t := by
  obtain ⟨F⟩ := law O L hs
  have hK : 0 < F.K + 1 := by linarith [F.nonneg]
  refine ⟨min F.radius (F.K + 1)⁻¹, lt_min F.pos (inv_pos.mpr hK), F, min_le_left _ _, ?_⟩
  calc F.K * min F.radius (F.K + 1)⁻¹ ≤ F.K * (F.K + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) F.nonneg
    _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hK]
        linarith

variable [IsUltrametricDist L]

/-- Small chart balls are closed under addition: the quadratic law and the ultrametric
inequality, as in `Law.exists_nsmul_near` (draft Theorem 7.5, `thm:cutoff`). -/
lemma add_mem_chartBall {t : ℝ} (h : SmallRadius O s L t) {P Q : G.Point L}
    (hP : P ∈ chartBall O s L t) (hQ : Q ∈ chartBall O s L t) :
    P + Q ∈ chartBall O s L t := by
  obtain ⟨ht, F, hr, hc⟩ := h
  have hk : F.K * t ^ 2 ≤ t := by
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_left ht.le hc
  obtain ⟨v, rfl, hv⟩ := hP
  obtain ⟨w, rfl, hw⟩ := hQ
  obtain ⟨z, hz, he⟩ := F.add t ht.le hr v w hv hw
  refine ⟨z, hz, fun a ha => ?_⟩
  have hsum := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv a ha) (hw a ha))
  simpa only [sub_add_cancel] using
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((he a ha).trans hk) hsum)

/-- Small symmetric chart balls are closed under addition. -/
lemma add_mem_symBall {t : ℝ} (h : SmallRadius O s L t) {P Q : G.Point L}
    (hP : P ∈ symBall O s L t) (hQ : Q ∈ symBall O s L t) :
    P + Q ∈ symBall O s L t :=
  ⟨add_mem_chartBall h hP.1 hQ.1, by rw [neg_add_rev]; exact add_mem_chartBall h hQ.2 hP.2⟩

variable (O s L) in
/-- The small symmetric chart ball as a subgroup of `G(L)` (draft Theorem 7.5,
`thm:cutoff`). -/
def symBallSubgroup {t : ℝ} (h : SmallRadius O s L t) : AddSubgroup (G.Point L) where
  carrier := symBall O s L t
  zero_mem' := zero_mem_symBall h.1.le
  add_mem' := add_mem_symBall h
  neg_mem' := fun hP => ⟨hP.2, by rw [neg_neg]; exact hP.1⟩

variable (O s L) in
/-- The additive group filter basis of small symmetric chart balls (draft Theorem 7.5,
`thm:cutoff`). -/
@[instance_reducible]
def chartBasis (hs : Algebra.adjoin k (s : Set O.R) = ⊤) : AddGroupFilterBasis (G.Point L) where
  sets := {U | ∃ t, SmallRadius O s L t ∧ U = symBall O s L t}
  nonempty := by
    obtain ⟨t, ht⟩ := exists_smallRadius O L hs
    exact ⟨_, t, ht, rfl⟩
  inter_sets := by
    rintro _ _ ⟨t, ht, rfl⟩ ⟨u, hu, rfl⟩
    refine ⟨symBall O s L (min t u), ⟨min t u, ?_, rfl⟩,
      Set.subset_inter (symBall_mono (min_le_left _ _)) (symBall_mono (min_le_right _ _))⟩
    rcases min_choice t u with h | h <;> rw [h] <;> assumption
  zero' := by
    rintro _ ⟨t, ht, rfl⟩
    exact zero_mem_symBall ht.1.le
  add' := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    rintro _ ⟨P, hP, Q, hQ, rfl⟩
    exact add_mem_symBall ht hP hQ
  neg' := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, fun P hP => ⟨hP.2, by rw [neg_neg]; exact hP.1⟩⟩
  conj' := by
    rintro x₀ _ ⟨t, ht, rfl⟩
    refine ⟨_, ⟨t, ht, rfl⟩, fun P hP => ?_⟩
    change x₀ + P + -x₀ ∈ symBall O s L t
    rwa [add_comm x₀ P, add_neg_cancel_right]

variable (O s L) in
/-- **The chart topology on `G(L)`** (draft Theorem 7.5, `thm:cutoff`, "the point set is
compact"): the group topology whose neighbourhoods of `0` are generated by the small
symmetric chart balls. -/
@[instance_reducible]
def chartTopology (hs : Algebra.adjoin k (s : Set O.R) = ⊤) : TopologicalSpace (G.Point L) :=
  (chartBasis O s L hs).topology

variable (hs : Algebra.adjoin k (s : Set O.R) = ⊤)

include hs in
/-- `G(L)` is a topological group for the chart topology (draft Theorem 7.5,
`thm:cutoff`). -/
theorem isTopologicalAddGroup_chartTopology :
    @IsTopologicalAddGroup (G.Point L) (chartTopology O s L hs) _ :=
  (chartBasis O s L hs).isTopologicalAddGroup

include hs in
/-- **Translates of chart balls form a basis** (draft Theorem 7.5, `thm:cutoff`): the sets
`P + symBall t` for small radii `t` form a basis of the neighbourhoods of `P`. -/
theorem hasBasis_nhds (P : G.Point L) :
    HasBasis (@nhds _ (chartTopology O s L hs) P) (SmallRadius O s L)
      (fun t => (P + ·) '' symBall O s L t) :=
  ((chartBasis O s L hs).nhds_hasBasis P).to_hasBasis
    (fun _ ⟨t, ht, hV⟩ => ⟨t, ht, hV ▸ subset_rfl⟩)
    (fun t ht => ⟨_, ⟨t, ht, rfl⟩, subset_rfl⟩)

include hs in
/-- A small symmetric chart ball is a neighbourhood of `0`. -/
theorem symBall_mem_nhds {t : ℝ} (ht : SmallRadius O s L t) :
    symBall O s L t ∈ @nhds _ (chartTopology O s L hs) 0 := by
  simpa using (hasBasis_nhds (L := L) hs 0).mem_of_mem ht

include hs in
/-- Every chart ball of small radius is a neighbourhood of `0`. -/
theorem chartBall_mem_nhds {t : ℝ} (ht : SmallRadius O s L t) :
    chartBall O s L t ∈ @nhds _ (chartTopology O s L hs) 0 :=
  Filter.mem_of_superset (symBall_mem_nhds (L := L) hs ht) fun _ hP => hP.1

include hs in
/-- The small symmetric chart balls are open subgroups. -/
theorem isOpen_symBall {t : ℝ} (ht : SmallRadius O s L t) :
    IsOpen[chartTopology O s L hs] (symBall O s L t) := by
  let _ := chartTopology O s L hs
  have := isTopologicalAddGroup_chartTopology (L := L) hs
  exact (symBallSubgroup O s L ht).isOpen_of_mem_nhds (symBall_mem_nhds (L := L) hs ht)

include hs in
/-- The chart topology is Hausdorff: a point in every small chart ball is the origin, since
chart points are determined by the coordinates `s`. -/
theorem t2Space_chartTopology : @T2Space (G.Point L) (chartTopology O s L hs) := by
  let _ := chartTopology O s L hs
  have := isTopologicalAddGroup_chartTopology (L := L) hs
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun P hP => ?_
  obtain ⟨t₀, ht₀⟩ := exists_smallRadius O L hs
  by_contra! h
  have hball : ∀ ε, 0 < ε → P ∈ chartBall O s L ε := fun ε hε => by
    have hm : SmallRadius O s L (min ε t₀) := ht₀.mono (lt_min hε ht₀.1) (min_le_right _ _)
    obtain ⟨Q, hQ, rfl⟩ := h _ ((hasBasis_nhds (L := L) hs 0).mem_of_mem hm)
    simpa using chartBall_mono (min_le_left _ _) hQ.1
  obtain ⟨x, hx, -⟩ := hball 1 one_pos
  apply hP
  rw [← hx, ← O.point_atZero (L := L)]
  congr 1
  refine AlgHom.ext_of_adjoin_eq_top hs fun a ha => ?_
  have hle : ∀ ε, 0 < ε → ‖x a - O.atZero L a‖ ≤ ε := fun ε hε => by
    obtain ⟨y, hy, hyn⟩ := hball ε hε
    rw [O.toChart.point_injective (hy.trans hx.symm)] at hyn
    exact hyn a ha
  by_contra hne
  have hpos : 0 < ‖x a - O.atZero L a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  linarith [hle _ (half_pos hpos)]

variable (G) in
/-- A fixed origin chart of `G`, for the canonical topology `pointTopology`. -/
def pointChart : OriginChart G := Classical.choice (originChart_nonempty G)

variable (G) in
/-- A fixed finite generating system of the coordinate ring of `pointChart G`. -/
def pointGens : Finset (pointChart G).R :=
  Classical.choose (Algebra.FiniteType.out (R := k) (A := (pointChart G).R))

variable (G) in
/-- `pointGens G` generates the coordinate ring. -/
lemma adjoin_pointGens : Algebra.adjoin k ((pointGens G : Finset _) : Set (pointChart G).R) = ⊤ :=
  Classical.choose_spec (Algebra.FiniteType.out (R := k) (A := (pointChart G).R))

variable (G L) in
/-- **The topology on `G(L)`** for an ultrametric normed field `L`, e.g. a completion at a
finite place (draft Theorem 7.5, `thm:cutoff`): the chart topology of a fixed origin chart and
generating system. -/
@[instance_reducible]
def pointTopology : TopologicalSpace (G.Point L) :=
  chartTopology (pointChart G) (pointGens G) L (adjoin_pointGens G)

variable (G L) in
/-- `G(L)` is a topological group for `pointTopology`. -/
theorem isTopologicalAddGroup_pointTopology :
    @IsTopologicalAddGroup (G.Point L) (pointTopology G L) _ :=
  isTopologicalAddGroup_chartTopology (adjoin_pointGens G)

variable (G L) in
/-- `pointTopology` is Hausdorff. -/
theorem t2Space_pointTopology : @T2Space (G.Point L) (pointTopology G L) :=
  t2Space_chartTopology (adjoin_pointGens G)

end

end SectionConjecture.AV.Local
