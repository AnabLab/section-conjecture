import SectionConjecture.LogBound.PlaneAnchor.BranchParameters
import SectionConjecture.LogBound.PlaneAnchor.SmoothAvoid

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Analytic Filter Topology

namespace ExteriorLegs

open Set Real

variable {J : Type} [TopologicalSpace J] [Plots J]

/-- A map smooth along a segment carries it to a sitting path between the images of
its ends. -/
private lemma sits_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
    [IsSmoothModel E] (f : E → J) (a c : E) {x y : J} (hx : f a = x) (hy : f c = y)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, SmoothAt f (s • (c - a) + a)) :
    ∃ p : Path x y, Curves.Sits p ∧
      ∀ t, ∃ s ∈ Icc (0:ℝ) 1, p t = f (s • (c - a) + a) := by
  subst hx hy
  let g : ℝ → E := fun t => smoothTransition (3*t-1) • (c - a) + a
  have hs (t : ℝ) : smoothTransition (3*t-1) ∈ Icc (0:ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have df (t : ℝ) : SmoothAt (f ∘ g) t :=
    (hf _ (hs t)).comp (f := g) (smoothAt_of_contDiff (by fun_prop))
  have cont : Continuous (f ∘ g) :=
    continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have left (t : ℝ) (ht : t < 1/3) : (f ∘ g) t = f a := by
    simp [g, smoothTransition.zero_of_nonpos (show 3*t-1 ≤ 0 by linarith)]
  have right (t : ℝ) (ht : 2/3 < t) : (f ∘ g) t = f c := by
    simp [g, smoothTransition.one_of_one_le (show 1 ≤ 3*t-1 by linarith)]
  let q : Path (f a) (f c) := ⟨⟨_, cont.comp continuous_subtype_val⟩,
    left 0 (by norm_num), right 1 (by norm_num)⟩
  have eq (t : ℝ) : q.extend t = (f ∘ g) t := by
    rcases lt_or_ge t 0 with ht | ht
    · rw [q.extend_of_le_zero ht.le, left t (by linarith)]
    rcases lt_or_ge 1 t with ht' | ht'
    · rw [q.extend_of_one_le ht'.le, right t (by linarith)]
    rw [q.extend_apply ⟨ht, ht'⟩]
    rfl
  refine ⟨q, ⟨fun t => (df t).congr (.of_forall fun u => (eq u).symm), ?_, ?_⟩,
    fun t => ⟨_, hs t, rfl⟩⟩
  · exact (gt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (left t ht)
  · exact (lt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (right t ht)

omit [Plots J] in
private lemma trans_forall {x y z : J} {p : Path x y} {q : Path y z} {P : J → Prop}
    (hp : ∀ t, P (p t)) (hq : ∀ t, P (q t)) (t : unitInterval) : P ((p.trans q) t) := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

/-- Near a point of an open set, any two points are joined by a sitting path inside it,
along a segment of a chart. -/
private lemma sits_local (dim : PureDim J 1) {V : Set J} (hV : IsOpen V) {x : J}
    (hx : x ∈ V) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, ∃ p : Path y z, Curves.Sits p ∧ ∀ t, p t ∈ V := by
  obtain ⟨e, hxe⟩ := dim x
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.isOpen_inter_preimage e.open_target hV
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp hW (e x)
    ⟨e.map_source hxe, by simpa [e.left_inv hxe] using hx⟩
  refine ⟨_, inter_mem (e.open_source.mem_nhds hxe)
    ((e.continuousAt hxe) (Metric.ball_mem_nhds (e x) hr)), ?_⟩
  rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩
  have hg (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : s • (e z - e y) + e y ∈ Metric.ball (e x) r := by
    have := (convex_ball (e x) r).lineMap_mem hy' hz' hs
    rwa [AffineMap.lineMap_apply_module'] at this
  obtain ⟨p, hp, hm⟩ := sits_segment (fun w => e.symm w) (e y) (e z) (e.left_inv hy)
    (e.left_inv hz) fun s hs => e.symm.smoothAt (h (hg s hs)).1
  refine ⟨p, hp, fun t => ?_⟩
  obtain ⟨s, hs, ht⟩ := hm t
  rw [ht]
  exact (h (hg s hs)).2

/-- In a path-connected open set, any two points are joined by a sitting path inside it. -/
private lemma sits_join (dim : PureDim J 1) {V : Set J} (hV : IsOpen V)
    [PathConnectedSpace V] (x y : V) :
    ∃ p : Path x.val y.val, Curves.Sits p ∧ ∀ t, p t ∈ V := by
  refine Curves.path_class_induction
    (P := fun {x y : V} _ => ∃ p : Path x.val y.val, Curves.Sits p ∧ ∀ t, p t ∈ V) ?_ ?_
    (.mk (PathConnectedSpace.somePath x y))
  · intro x
    obtain ⟨U, hU, h⟩ := sits_local dim hV x.property
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU, ?_⟩
    intro y z p hp
    exact h y (by simpa using hp 0) z (by simpa using hp 1)
  · rintro x y z - - ⟨p, hp, hpV⟩ ⟨q, hq, hqV⟩
    exact ⟨p.trans q, hp.trans hq, trans_forall hpV hqV⟩

/-- Removing countably many points from a path-connected complex curve
preserves path connectedness. -/
private lemma punctured_pathConnected [PathConnectedSpace J] (dim : PureDim J 1) {T : Set J}
    (hT : T.Countable) : PathConnectedSpace ↥(Tᶜ) := by
  have := dim.cManifold
  let f := ContinuousMap.subtypeVal Tᶜ
  have h : (range f)ᶜ.Countable := by
    change (range (Subtype.val : ↥(Tᶜ) → J))ᶜ.Countable
    simpa only [Subtype.range_val, compl_compl] using hT
  obtain ⟨hd, -, hp⟩ := paths_removal (fun x => by rw [(dim x).cdim_eq]; decide)
    f .subtypeVal h
  refine ⟨hd.nonempty, fun x y => ?_⟩
  obtain ⟨⟨p⟩, -⟩ := hp x y (.mk (PathConnectedSpace.somePath (f x) (f y)))
  exact ⟨p⟩

/-- A point of a real segment between two radii in `[r, R]` has norm in `[r, R]`. -/
private lemma seg_norm {a c r R : ℝ} (hr : 0 ≤ r) (ha : a ∈ Icc r R) (hc : c ∈ Icc r R)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ‖s • ((c:ℂ) - a) + a‖ ∈ Icc r R := by
  have e : s • ((c:ℂ) - a) + a = ((s * (c - a) + a : ℝ) : ℂ) := by
    simp [Complex.real_smul]
  have h1 : r ≤ s * (c - a) + a := by
    nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hc.1), mul_nonneg (sub_nonneg.2 hs.2)
      (sub_nonneg.2 ha.1)]
  have h2 : s * (c - a) + a ≤ R := by
    nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hc.2), mul_nonneg (sub_nonneg.2 hs.2)
      (sub_nonneg.2 ha.2)]
  rw [e, Complex.norm_real, Real.norm_of_nonneg (hr.trans h1)]
  exact ⟨h1, h2⟩

end ExteriorLegs

/-- C2.5 and C2.16 of #2721, trperiod, Lemma `lem:gen`.
Place every return leg in the same closed exterior, including both rims.
The extra forbidden points are the inverse images of the line at infinity. -/
theorem exterior_legs {J : Type} [TopologicalSpace J] [T2Space J] [Plots J]
    [PathConnectedSpace J] (dim : PureDim J 1)
    {S : Set J} [Finite S] (b : S → ℂ → J)
    (center : ∀ i : S, b i 0 = i.val) (germ : ∀ i, HolIsoAt (b i) 0)
    {F : Set J} (hf : F.Finite) (disj : Disjoint S F) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j : S, ∃ p : Path (b i r) (b j r),
      Curves.Sits p ∧ ∀ t, p t ∉ F ∧ ∀ k, p t ∉ b k '' Metric.ball 0 r := by
  have hS : (S : Set J).Finite := Set.toFinite S
  obtain ⟨W, hWo, hWd⟩ := (hS.union hf).t2_separation
  choose g hg using fun i => (germ i).exists_inverse
  -- One closed disk on which every parameter is smooth, injective and lands in its
  -- separating neighbourhood.
  have hQ : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i : S,
      SmoothAt (b i) z ∧ b i z ∈ W i ∧ g i (b i z) = z := by
    refine eventually_all.mpr fun i => ?_
    have hc : ∀ᶠ z in 𝓝 (0:ℂ), b i z ∈ W i :=
      (germ i).holAt.continuousAt.preimage_mem_nhds
        (by rw [center]; exact (hWo i).2.mem_nhds (hWo i).1)
    exact ((germ i).holAt.eventually.mono fun z h => h.smoothAt).and
      (hc.and ((hg i).2.1.mono fun z h => h))
  obtain ⟨R, hR, hRsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hQ
  have hQ' {i : S} {z : ℂ} (hz : ‖z‖ ≤ R) :
      SmoothAt (b i) z ∧ b i z ∈ W i ∧ g i (b i z) = z :=
    hRsub (by simpa using hz) i
  have apart {i j : S} {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (e : b i z = b j w) :
      i = j := by
    by_contra hne
    have hd := hWd (Set.mem_union_left _ i.property) (Set.mem_union_left _ j.property)
      (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.mp hd (hQ' hz).2.1 (e ▸ (hQ' hw).2.1)
  have notF {i : S} {z : ℂ} (hz : ‖z‖ ≤ R) : b i z ∉ F := by
    intro hF
    have hne : i.val ≠ b i z := fun h => Set.disjoint_left.mp disj i.property (h ▸ hF)
    have hd := hWd (Set.mem_union_left _ i.property) (Set.mem_union_right _ hF) hne
    exact Set.disjoint_left.mp hd (hQ' hz).2.1 (hWo _).1
  -- The middle legs run in the complement of the centres and of `F`.
  let V : Set J := ((S : Set J) ∪ F)ᶜ
  have hVo : IsOpen V := (hS.union hf).isClosed.isOpen_compl
  have := ExteriorLegs.punctured_pathConnected dim (hS.union hf).countable
  have hR' : ‖((R : ℝ) : ℂ)‖ ≤ R := by simp [abs_of_pos hR]
  have endV (i : S) : b i R ∈ V := by
    rintro (hk | hF)
    · let k : S := ⟨_, hk⟩
      have h0 : ‖(0 : ℂ)‖ ≤ R := by simpa using hR.le
      have e : b i R = b k 0 := by rw [center]
      have hik := apart hR' h0 e
      rw [hik] at e
      have h1 := (hQ' (i := k) hR').2.2
      rw [e, (hQ' (i := k) h0).2.2] at h1
      exact hR.ne' (by exact_mod_cast h1.symm)
    · exact notF hR' hF
  choose m hm hmV using fun i j : S => ExteriorLegs.sits_join dim hVo ⟨_, endV i⟩ ⟨_, endV j⟩
  -- Small inner disks miss the compact middle legs.
  have avoid (i j k : S) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t, m i j t ∉ b k '' Metric.ball 0 r := by
    have hK : IsClosed (Set.range (m i j)) := (isCompact_range (m i j).continuous).isClosed
    have hk : b k 0 ∈ (Set.range (m i j))ᶜ := by
      rintro ⟨t, ht⟩
      exact hmV i j t (Or.inl (by rw [ht, center]; exact k.property))
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      ((germ k).holAt.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hk))
    filter_upwards [(gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds] with r hr t
    rintro ⟨z, hz, e⟩
    exact hsub (Metric.ball_subset_ball hr.le hz) ⟨t, e.symm⟩
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hR).filter_mono nhdsWithin_le_nhds,
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      avoid i j k] with r (hr0 : 0 < r) hrR hav i j
  -- The radial legs: points of norm in `[r, R]`.
  have leg_ok (i : S) {u : ℂ} (hu : ‖u‖ ∈ Set.Icc r R) :
      b i u ∉ F ∧ ∀ k, b i u ∉ b k '' Metric.ball 0 r := by
    refine ⟨notF hu.2, fun k ⟨z, hz, e⟩ => ?_⟩
    have hz' : ‖z‖ < r := by simpa using hz
    have hzR : ‖z‖ ≤ R := (hz'.trans hrR).le
    have hki := apart hzR hu.2 e
    rw [hki] at e
    have h1 := (hQ' (i := i) hzR).2.2
    rw [e, (hQ' (i := i) hu.2).2.2] at h1
    rw [← h1] at hz'
    exact absurd hu.1 (not_le.mpr hz')
  have hrI : r ∈ Set.Icc r R := ⟨le_rfl, hrR.le⟩
  have hRI : R ∈ Set.Icc r R := ⟨hrR.le, le_rfl⟩
  obtain ⟨l₁, hl₁, hl₁m⟩ := ExteriorLegs.sits_segment (b i) (r : ℂ) (R : ℂ) rfl rfl
    fun s hs => (hQ' (ExteriorLegs.seg_norm hr0.le hrI hRI hs).2).1
  obtain ⟨l₂, hl₂, hl₂m⟩ := ExteriorLegs.sits_segment (b j) (R : ℂ) (r : ℂ) rfl rfl
    fun s hs => (hQ' (ExteriorLegs.seg_norm hr0.le hRI hrI hs).2).1
  let P : J → Prop := fun x => x ∉ F ∧ ∀ k, x ∉ b k '' Metric.ball 0 r
  refine ⟨(l₁.trans (m i j)).trans l₂, (hl₁.trans (hm i j)).trans hl₂,
    ExteriorLegs.trans_forall (P := P) (ExteriorLegs.trans_forall (P := P) ?_ ?_) ?_⟩
  · intro t
    obtain ⟨s, hs, e⟩ := hl₁m t
    rw [e]
    exact leg_ok i (ExteriorLegs.seg_norm hr0.le hrI hRI hs)
  · intro t
    exact ⟨fun hF => hmV i j t (Or.inr hF), fun k => hav i j k t⟩
  · intro t
    obtain ⟨s, hs, e⟩ := hl₂m t
    rw [e]
    exact leg_ok j (ExteriorLegs.seg_norm hr0.le hRI hrI hs)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
