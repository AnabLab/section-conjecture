import SectionConjecture.Standard.GeometricPi1.PathLabel

/-!
# The path function of a flat labelling

Every flat labelling of a triangulated surface comes from a path function (`exists_pathHom`): the
labels define a principal bundle with discrete structure group over the surface, trivial over the
open star of every vertex, and the path function is its monodromy.
-/

noncomputable section

open Set Function Topology unitInterval
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

namespace SectionConjecture.Standard.GeometricPi1

variable {M G ι : Type} [TopologicalSpace M] [Group G]

/-- A potential for the labels of the edges of the triangle `i`. -/
def pot (l : ι × Fin 3 → G) (i : ι) : Fin 3 → G := ![1, l (i, 0), l (i, 0) * l (i, 1)]

theorem pot_step {α : ι × Fin 3 → ι × Fin 3} {l : ι × Fin 3 → G} (hl : IsFlat α l) (i : ι)
    (a : Fin 3) : (pot l i a)⁻¹ * pot l i (a + 1) = l (i, a) := by
  fin_cases a
  · simp [pot]
  · simp [pot]
  · have := hl.2 i
    change (l (i, 0) * l (i, 1))⁻¹ * 1 = l (i, 2)
    rw [mul_one, inv_eq_iff_mul_eq_one, this]

/-- The vertices whose open star contains a point of the triangle `i`, with the transition
functions between them. -/
def transitions (P : ι → C(ℂ, M)) (l : ι × Fin 3 → G) (i : ι) (z : ℂ) : Set (M × M × G) :=
  {x | ∃ a b, 0 < wt z a ∧ 0 < wt z b ∧
    x = (P i (corner a), P i (corner b), (pot l i a)⁻¹ * pot l i b)}

namespace IsTriangulation

variable {m : Mesh ι} {P : ι → C(ℂ, M)} (h : IsTriangulation m P)

include h

theorem fits_transitions {l : ι × Fin 3 → G} (hl : IsFlat m.twin l) :
    m.Fits (transitions P l) := by
  have key (e : ι × Fin 3) (t : ℝ) : transitions P l e.1 (edge e.2 t) ⊆
      transitions P l (m.twin e).1 (edge (m.twin e).2 (1 - t)) := by
    have h0 := h.glue e (t := 0) (by simp)
    have h1 := h.glue e (t := 1) (by simp)
    simp only [sub_zero, sub_self, edge_zero, edge_one] at h0 h1
    have h2 := pot_step hl e.1 e.2
    have h3 := pot_step hl (m.twin e).1 (m.twin e).2
    rw [Prod.mk.eta, hl.1 e] at h3
    rw [Prod.mk.eta] at h2
    have h4 : (pot l e.1 (e.2 + 1))⁻¹ * pot l e.1 e.2 = (l e)⁻¹ := by rw [← h2]; group
    have h5 : (pot l (m.twin e).1 ((m.twin e).2 + 1))⁻¹ * pot l (m.twin e).1 (m.twin e).2 =
        l e := by
      rw [← inv_inv (l e), ← h3]; group
    have hw {b : Fin 3} (hb : 0 < wt (edge e.2 t) b) :
        b = e.2 ∧ 0 < 1 - t ∨ b = e.2 + 1 ∧ 0 < t := by
      rcases trichotomy3 e.2 b with rfl | rfl | rfl
      · exact .inl ⟨rfl, by rwa [wt_edge_first] at hb⟩
      · exact .inr ⟨rfl, by rwa [wt_edge_second] at hb⟩
      · rw [wt_edge_third] at hb; exact absurd hb (lt_irrefl _)
    have hw₁ : 0 < 1 - t → 0 < wt (edge (m.twin e).2 (1 - t)) ((m.twin e).2 + 1) := by
      rw [wt_edge_second]; exact id
    have hw₂ : 0 < t → 0 < wt (edge (m.twin e).2 (1 - t)) (m.twin e).2 := by
      rw [wt_edge_first, sub_sub_cancel]; exact id
    rintro _ ⟨a, b, ha, hb, rfl⟩
    rcases hw ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ <;> rcases hw hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩
    · exact ⟨_, _, hw₁ ha', hw₁ hb', by rw [h0]; simp⟩
    · exact ⟨_, _, hw₁ ha', hw₂ hb', by rw [h0, h1, h2, h5]⟩
    · exact ⟨_, _, hw₂ ha', hw₁ hb', by rw [h0, h1, h3, h4]⟩
    · exact ⟨_, _, hw₂ ha', hw₂ hb', by rw [h1]; simp⟩
  refine h.fits.mpr fun e t _ ↦ (key e t).antisymm ?_
  have := key (m.twin e) (1 - t)
  rwa [m.invol, sub_sub_cancel] at this

/-- The transition functions of a flat labelling between the open stars of the vertices. -/
theorem exists_transition {l : ι × Fin 3 → G} (hl : IsFlat m.twin l) :
    ∃ (c : M → M → M → G) (B : M → Set M), (∀ i, ∀ z ∈ patch, ∀ a b, 0 < wt z a → 0 < wt z b →
      c (P i (corner a)) (P i (corner b)) (P i z) = (pot l i a)⁻¹ * pot l i b) ∧
      ∀ v, ∀ i, ∀ z ∈ patch, P i z ∈ B v ↔ ∃ a, 0 < wt z a ∧ P i (corner a) = v := by
  classical
  obtain ⟨S, hS⟩ := h.presents.desc (h.fits_transitions hl)
  have hS' (i : ι) (z : ℂ) (hz : z ∈ patch) : S (P i z) = transitions P l i z := hS i hz
  refine ⟨fun v w x ↦ if H : ∃ g, (v, w, g) ∈ S x then H.choose else 1,
    fun v ↦ {x | ∃ g, (v, v, g) ∈ S x}, fun i z hz a b ha hb ↦ ?_, fun v i z hz ↦ ?_⟩
  · have H : ∃ g, (P i (corner a), P i (corner b), g) ∈ S (P i z) :=
      ⟨_, by rw [hS' i z hz]; exact ⟨a, b, ha, hb, rfl⟩⟩
    beta_reduce
    rw [dite_eq_left H]
    have h1 := H.choose_spec
    generalize H.choose = g at h1
    rw [hS' i z hz] at h1
    obtain ⟨a', b', -, -, h2⟩ := h1
    simp only [Prod.mk.injEq] at h2
    obtain rfl := corner_injective (h.inj i (corner_mem a) (corner_mem a') h2.1)
    obtain rfl := corner_injective (h.inj i (corner_mem b) (corner_mem b') h2.2.1)
    exact h2.2.2
  · simp only [mem_ofPred_eq, hS' i z hz]
    constructor
    · rintro ⟨g, a, b, ha, hb, h2⟩
      exact ⟨a, ha, (congrArg Prod.fst h2).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, a, a, ha, ha, rfl⟩

omit [TopologicalSpace M] h in
theorem exists_wt_pos {z : ℂ} : ∃ a, 0 < wt z a := by
  by_contra! H
  have := Finset.sum_nonpos fun a (_ : a ∈ Finset.univ) ↦ H a
  rw [wt_sum] at this
  linarith

variable [Finite ι] [T2Space M]

/-- **Flat labellings come from path functions.** -/
theorem exists_pathHom {l : ι × Fin 3 → G} (hl : IsFlat m.twin l) :
    ∃ F : PathHom M G, label P F = l := by
  obtain ⟨c, B, hc, hB⟩ := h.exists_transition hl
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hcover (x : M) : ∃ v, x ∈ B v := by
    obtain ⟨i, z, hz, rfl⟩ := h.presents.surj x
    obtain ⟨a, ha⟩ := exists_wt_pos (z := z)
    exact ⟨_, (hB _ i z hz).mpr ⟨a, ha, rfl⟩⟩
  choose idx hidx using hcover
  have hpos (i : ι) (z : ℂ) (a : Fin 3) (ha : 0 < wt z a) : ∀ᶠ w in 𝓝[patch] z, 0 < wt w a :=
    ((continuous_wt a).continuousAt.eventually_const_lt ha).filter_mono nhdsWithin_le_nhds
  let Z : FiberBundleCore M M G :=
    { baseSet := B
      isOpen_baseSet v := by
        rw [isOpen_iff_eventually]
        intro x hx
        refine h.presents.eventually_iff.mpr ?_
        rintro i z hz rfl
        obtain ⟨a, ha, rfl⟩ := (hB v i z hz).mp hx
        filter_upwards [hpos i z a ha, self_mem_nhdsWithin] with w hw hw'
        exact (hB _ i w hw').mpr ⟨a, hw, rfl⟩
      indexAt := idx
      mem_baseSet_at := hidx
      coordChange v w x g := c w v x * g
      coordChange_self := by
        rintro v x hx g
        obtain ⟨i, z, hz, rfl⟩ := h.presents.surj x
        obtain ⟨a, ha, rfl⟩ := (hB v i z hz).mp hx
        rw [hc i z hz a a ha ha]; simp
      continuousOn_coordChange v w := by
        refine ContinuousOn.mul ?_ continuousOn_snd
        rintro ⟨x, g⟩ ⟨⟨hv, hw⟩, -⟩
        refine ContinuousAt.continuousWithinAt ?_
        refine ContinuousAt.comp (f := Prod.fst) (g := c w v) ?_ continuousAt_fst
        refine h.presents.continuousAt_of_comp ?_
        rintro i z hz rfl
        obtain ⟨a, ha, rfl⟩ := (hB v i z hz).mp hv
        obtain ⟨b, hb, rfl⟩ := (hB w i z hz).mp hw
        refine continuousWithinAt_const (b := (pot l i b)⁻¹ * pot l i a) |>.congr_of_eventuallyEq
          ?_ (hc i z hz b a hb ha)
        filter_upwards [hpos i z a ha, hpos i z b hb, self_mem_nhdsWithin] with w ha hb hw
        exact hc i w hw b a hb ha
      coordChange_comp := by
        rintro u v w x ⟨⟨hu, hv⟩, hw⟩ g
        obtain ⟨i, z, hz, rfl⟩ := h.presents.surj x
        obtain ⟨a, ha, rfl⟩ := (hB u i z hz).mp hu
        obtain ⟨b, hb, rfl⟩ := (hB v i z hz).mp hv
        obtain ⟨d, hd, rfl⟩ := (hB w i z hz).mp hw
        rw [hc i z hz d b hd hb, hc i z hz b a hb ha, hc i z hz d a hd ha]
        group }
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  let mk (x : M) (g : G) : Z.TotalSpace := ⟨x, g⟩
  let pt (x : M) (g : G) : Pfiber Z.proj x := ⟨mk x g, rfl⟩
  have hpt (x : M) (e : Pfiber Z.proj x) : ∃ g, pt x g = e := by
    obtain ⟨⟨y, g⟩, rfl⟩ := e
    exact ⟨g, rfl⟩
  have hpti (x : M) {g g' : G} (H : pt x g = pt x g') : g = g' := by
    have h1 := congrArg Subtype.val H
    injection h1
  -- The right translations.
  let R (g : G) (e : Z.TotalSpace) : Z.TotalSpace := ⟨e.1, (show G from e.2) * g⟩
  have hR (g : G) : Continuous (R g) := by
    refine continuous_iff_continuousAt.mpr fun e ↦ ?_
    let τ := Z.localTriv (idx e.1)
    have he : e ∈ τ.source := hidx e.1
    have h1 : ContinuousAt
        (fun e' ↦ τ.toOpenPartialHomeomorph.symm ((τ e').1, (τ e').2 * g)) e := by
      refine ContinuousAt.comp (f := fun e' ↦ ((τ e').1, (τ e').2 * g)) ?_ ?_
      · refine τ.toOpenPartialHomeomorph.continuousAt_symm ?_
        exact τ.mem_target.mpr (hidx e.1)
      · have h2 : ContinuousAt τ e := τ.toOpenPartialHomeomorph.continuousAt he
        exact h2.fst.prodMk (h2.snd.mul continuousAt_const)
    refine h1.congr ?_
    filter_upwards [τ.open_source.mem_nhds he] with e' he'
    refine (?_ : _ = _)
    have h3 : R g e' ∈ τ.source := he'
    rw [← τ.toOpenPartialHomeomorph.left_inv h3]
    congr 1
    exact Prod.ext rfl (mul_assoc _ _ _)
  have hmonR {x y : M} (γ : Path.Homotopic.Quotient x y) (g g' : G) {k : G}
      (H : hcov.monodromy γ (pt x g) = pt y k) : hcov.monodromy γ (pt x (g * g')) =
        pt y (k * g') := by
    have h1 := Covering.map_fiberOver hcov hcov (hR g') (fun _ ↦ rfl) γ (pt x g)
    have h2 := congrArg (Covering.fiberOver (p := Z.proj) (q := Z.proj) (g := R g')
      (fun _ ↦ rfl) y) H
    exact h1.trans h2
  -- The path function is the monodromy.
  choose f hf using fun (x y : M) (γ : Path.Homotopic.Quotient x y) ↦
    hpt y (hcov.monodromy γ (pt x 1))
  let F : PathHom M G :=
    { toFun {x y} γ := (f x y γ)⁻¹
      map_trans {x y z} γ δ := by
        rw [← mul_inv_rev]
        congr 1
        refine hpti z ?_
        rw [hf]
        have h1 := hmonR δ 1 (f x y γ) (hf y z δ).symm
        rw [one_mul, hf] at h1
        exact ((Covering.action hcov).act_trans γ δ _).trans h1 }
  refine ⟨F, funext fun e ↦ ?_⟩
  -- The lift of a triangle to the bundle.
  obtain ⟨i, a⟩ := e
  choose b hb using fun z : ℂ ↦ exists_wt_pos (z := z)
  let L (z : ℂ) : Z.TotalSpace :=
    mk (P i z) (c (idx (P i z)) (P i (corner (b z))) (P i z) * (pot l i (b z))⁻¹)
  have hL (z : ℂ) (hz : z ∈ patch) (a : Fin 3) (ha : 0 < wt z a) :
      L z = mk (P i z) (c (idx (P i z)) (P i (corner a)) (P i z) * (pot l i a)⁻¹) := by
    obtain ⟨d, hd, hd'⟩ := (hB _ i z hz).mp (hidx (P i z))
    refine congrArg (mk _) ?_
    rw [← hd', hc i z hz _ _ hd (hb z), hc i z hz _ _ hd ha]
    group
  have hLc : ContinuousOn L patch := by
    intro z hz
    let τ := Z.localTriv (P i (corner (b z)))
    have h1 : ContinuousWithinAt (fun w ↦ τ.toOpenPartialHomeomorph.symm
        (P i w, (pot l i (b z))⁻¹)) patch z := by
      refine ContinuousAt.comp_continuousWithinAt (f := fun w ↦ (P i w, (pot l i (b z))⁻¹)) ?_
        ((P i).continuous.continuousWithinAt.prodMk continuousWithinAt_const)
      refine τ.toOpenPartialHomeomorph.continuousAt_symm (τ.mem_target.mpr ?_)
      exact (hB _ i z hz).mpr ⟨_, hb z, rfl⟩
    refine h1.congr_of_eventuallyEq ?_ (hL z hz _ (hb z))
    filter_upwards [hpos i z _ (hb z), self_mem_nhdsWithin] with w hw hw'
    exact hL w hw' _ hw
  have hLcorner (a : Fin 3) : L (corner a) = mk (P i (corner a)) (pot l i a)⁻¹ := by
    obtain ⟨d, hd, hd'⟩ := (hB _ i _ (corner_mem a)).mp (hidx (P i (corner a)))
    have hda : d = a := by
      by_contra hne
      rw [wt_corner, ite_eq_right (Ne.symm hne)] at hd
      exact lt_irrefl _ hd
    subst hda
    rw [hL _ (corner_mem d) d hd]
    refine congrArg (mk _) ?_
    rw [← hd', hc i _ (corner_mem d) d d hd hd]
    group
  have h1 := monodromy_mk hcov (edgePath P (i, a)) (fun t ↦ L (edge a t))
    (hLc.comp_continuous ((continuous_edge _).comp continuous_subtype_val)
      fun t ↦ edge_mem a t.2) fun t ↦ rfl
  have h2 : hcov.monodromy (.mk (edgePath P (i, a))) (pt _ (pot l i a)⁻¹) =
      pt _ (pot l i (a + 1))⁻¹ := by
    refine (congrArg _ (Subtype.ext ?_)).trans (h1.trans (Subtype.ext ?_))
    · simp [pt, hLcorner]
    · simp [pt, hLcorner]
  have h3 := hmonR _ _ (pot l i a) h2
  rw [inv_mul_cancel, ← hf] at h3
  change (f _ _ _)⁻¹ = _
  rw [hpti _ h3, mul_inv_rev, inv_inv]
  exact pot_step hl i a

end IsTriangulation

end SectionConjecture.Standard.GeometricPi1
