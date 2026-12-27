import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Retraction onto the exterior of a nodal fibre

Use coordinates (parameter, position) away from the nodes. An auxiliary
label records the boundary parameter on each collar and a dummy value
elsewhere. No smoothness of the label or of the boundary is required.

In one chart multiply the parameter by one minus a bump function, keeping
the position fixed. Each such operation fixes the entire central fibre.
Consequently finite composition retracts a neighbourhood of a compact
part of the central fibre, even when the position coordinates in different
charts do not agree. The retraction retains the prescribed labels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Set Filter Metric Topology

variable {X B F L : Type} [TopologicalSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Product charts over the parameter space on the part of the
family under consideration. Only the first coordinates must agree.
The label can record e.g. the branch and its angle on the seam. -/
structure Charts (B F : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : X → B) (label : X → L) where
  atlas : Set (OpenPartialHomeomorph X (B × F))
  base : ∀ e ∈ atlas, ∀ x ∈ e.source, (e x).1 = p x
  marked : ∀ e ∈ atlas, ∀ x ∈ e.source, ∀ y ∈ e.source, (e x).2 = (e y).2 → label x = label y
  change : ∀ e ∈ atlas, ∀ c ∈ atlas, ∀ x ∈ e.source, x ∈ c.source →
    ContDiffAt ℝ 1 (c ∘ e.symm) (e x)

variable {p : X → B} {label : X → L} (A : Charts B F p label)

/-- Properties along the central fibre preserved under composition. -/
structure Regular (r : X → X) : Prop where
  fixed : ∀ x, p x = 0 → r x = x
  continuous : ∀ x, p x = 0 → ContinuousAt r x
  marked : ∀ x, p x = 0 → ∀ᶠ y in 𝓝 x, label (r y) = label y
  smooth : ∀ e ∈ A.atlas, ∀ x ∈ e.source, p x = 0 →
    ContDiffAt ℝ 1 (e ∘ r ∘ e.symm) (e x)

namespace Regular

variable {A} {r s : X → X}

private theorem identity_in_chart (e : OpenPartialHomeomorph X (B × F))
    {x : X} (hx : x ∈ e.source) (h : r =ᶠ[𝓝 x] id) :
    ContDiffAt ℝ 1 (e ∘ r ∘ e.symm) (e x) := by
  refine contDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [e.tendsto_symm hx |>.eventually h, e.eventually_right_inverse' hx]
    with y hy he
  exact (congrArg e hy).trans he

theorem identity (A : Charts B F p label) : Regular A id where
  fixed _ _ := rfl
  continuous _ _ := continuousAt_id
  marked _ _ := Eventually.of_forall fun _ => rfl
  smooth e _ _ hx _ := identity_in_chart e hx EventuallyEq.rfl

theorem comp (hr : Regular A r) (hs : Regular A s) : Regular A (r ∘ s) where
  fixed x h := by rw [Function.comp_apply, hs.fixed x h, hr.fixed x h]
  continuous x h := by
    have h' : ContinuousAt r (s x) := by rw [hs.fixed x h]; exact hr.continuous x h
    exact h'.comp (hs.continuous x h)
  marked x h := by
    have ht : Tendsto s (𝓝 x) (𝓝 x) := by
      simpa only [hs.fixed x h] using (hs.continuous x h).tendsto
    filter_upwards [ht.eventually (hr.marked x h), hs.marked x h] with y h₁ h₂
    exact h₁.trans h₂
  smooth e he x hx h := by
    have ht : Tendsto s (𝓝 x) (𝓝 x) := by
      simpa only [hs.fixed x h] using (hs.continuous x h).tendsto
    have hd : ContDiffAt ℝ 1 (e ∘ r ∘ e.symm) ((e ∘ s ∘ e.symm) (e x)) := by
      simpa only [Function.comp_apply, e.left_inv hx, hs.fixed x h] using hr.smooth e he x hx h
    refine (hd.comp _ (hs.smooth e he x hx h)).congr_of_eventuallyEq ?_
    filter_upwards [(ht.comp (e.tendsto_symm hx)).eventually (e.eventually_left_inverse hx)]
      with y hy
    exact congrArg (e ∘ r) hy.symm

end Regular

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ F]

private def lower {a : B × F} (χ : ContDiffBump a) (u : B × F) : B × F :=
  ((1 - χ u) • u.1, u.2)

private theorem lower_smooth {a : B × F} (χ : ContDiffBump a) (u : B × F) :
    ContDiffAt ℝ 1 (lower χ) u :=
  ((contDiffAt_const.sub χ.contDiffAt).smul contDiffAt_fst).prodMk contDiffAt_snd

open Classical in
private def move (e : OpenPartialHomeomorph X (B × F)) {a : B × F}
    (χ : ContDiffBump a) (x : X) : X :=
  if x ∈ e.source then e.symm (lower χ (e x)) else x

variable {A} {x : X} {e : OpenPartialHomeomorph X (B × F)} {a : B × F} {χ : ContDiffBump a}

private theorem lower_fixed (he : e ∈ A.atlas) (hx : x ∈ e.source) (h : p x = 0) :
    lower χ (e x) = e x := by
  apply Prod.ext
  · simp only [lower, A.base e he x hx, h, smul_zero]
  · rfl

private theorem move_outside [T2Space X] (hc : closedBall a χ.rOut ⊆ e.target)
    (hx : x ∉ e.source) : move e χ =ᶠ[𝓝 x] id := by
  have hclosed := ((isCompact_closedBall a χ.rOut).image_of_continuousOn
    (e.continuousOn_symm.mono hc)).isClosed
  have hnot : x ∉ e.symm '' closedBall a χ.rOut := by
    rintro ⟨y, hy, rfl⟩
    exact hx (e.map_target (hc hy))
  filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with y hy
  by_cases h : y ∈ e.source
  · have hn : e y ∉ closedBall a χ.rOut := fun hm => hy ⟨e y, hm, e.left_inv h⟩
    have hz := χ.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr hn))
    simp only [move, ite_eq_left h, lower, hz, sub_zero, one_smul, Prod.mk.eta, e.left_inv h, id_eq]
  · simp only [move, ite_eq_right h, id_eq]

private theorem lower_tendsto (he : e ∈ A.atlas) (hx : x ∈ e.source) (h : p x = 0) :
    Tendsto (lower χ ∘ e) (𝓝 x) (𝓝 (e x)) := by
  simpa only [lower_fixed (χ := χ) he hx h] using
    (lower_smooth χ (e x)).continuousAt.tendsto.comp (e.continuousAt hx).tendsto

private theorem move_regular [T2Space X] (he : e ∈ A.atlas)
    (hc : closedBall a χ.rOut ⊆ e.target) : Regular A (move e χ) where
  fixed x h := by
    by_cases hx : x ∈ e.source
    · rw [move, ite_eq_left hx, lower_fixed he hx h, e.left_inv hx]
    · rw [move, ite_eq_right hx]
  continuous x h := by
    by_cases hx : x ∈ e.source
    · have ht := (e.tendsto_symm hx).comp (lower_tendsto (χ := χ) he hx h)
      have h₁ : move e χ =ᶠ[𝓝 x] e.symm ∘ lower χ ∘ e := by
        filter_upwards [e.open_source.mem_nhds hx] with y hy
        exact ite_eq_left hy
      have hm : move e χ x = x := by rw [move, ite_eq_left hx, lower_fixed he hx h, e.left_inv hx]
      rw [ContinuousAt, hm]
      exact ht.congr' h₁.symm
    · exact continuousAt_id.congr (move_outside hc hx).symm
  marked x h := by
    by_cases hx : x ∈ e.source
    · filter_upwards [e.open_source.mem_nhds hx, (lower_tendsto (χ := χ) he hx h).eventually
        (e.open_target.eventually_mem (e.map_source hx))] with y hy ht
      rw [move, ite_eq_left hy]
      refine A.marked e he _ (e.map_target ht) y hy ?_
      rw [e.right_inv ht]
      rfl
    · exact (move_outside hc hx).mono fun _ h => congrArg label h
  smooth c hca x hx h := by
    by_cases hxe : x ∈ e.source
    · have hce := A.change c hca e he x hx hxe
      have hec := A.change e he c hca x hxe hx
      have h₁ : ContDiffAt ℝ 1 (lower χ) ((e ∘ c.symm) (c x)) := lower_smooth _ _
      have h₂ : ContDiffAt ℝ 1 (c ∘ e.symm) ((lower χ ∘ e ∘ c.symm) (c x)) := by
        simpa only [Function.comp_apply, c.left_inv hx, lower_fixed (χ := χ) he hxe h] using hec
      refine (h₂.comp _ (h₁.comp _ hce)).congr_of_eventuallyEq ?_
      filter_upwards [(c.tendsto_symm hx).eventually (e.open_source.eventually_mem hxe)] with y hy
      simp only [Function.comp_apply, move, ite_eq_left hy]
    · exact Regular.identity_in_chart c hx (move_outside hc hxe)

private theorem local_move [T2Space X] (he : e ∈ A.atlas)
    (hx : x ∈ e.source) (h : p x = 0) :
    ∃ r, Regular A r ∧ ∀ᶠ y in 𝓝 x, p (r y) = 0 := by
  obtain ⟨δ, hd, hδ⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let χ : ContDiffBump (e x) := ⟨δ / 2, δ, half_pos hd, half_lt_self hd⟩
  refine ⟨move e χ, move_regular he hδ, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx, (lower_tendsto (χ := χ) he hx h).eventually
      (e.open_target.eventually_mem (e.map_source hx)),
      (e.continuousAt hx).eventually χ.eventuallyEq_one] with y hy ht hyχ
  change χ (e y) = 1 at hyχ
  change lower χ (e y) ∈ e.target at ht
  rw [move, ite_eq_left hy, ← A.base e he _ (e.map_target ht), e.right_inv ht]
  simp only [lower, hyχ, sub_self, zero_smul]

/-- A single retraction works around the entire compact set. The
order of composition need not satisfy any compatibility condition. -/
theorem Charts.retraction [T2Space X] (A : Charts B F p label)
    {K : Set X} (hk : IsCompact K) (h₀ : ∀ x ∈ K, p x = 0)
    (cover : ∀ x ∈ K, ∃ e ∈ A.atlas, x ∈ e.source) :
    ∃ r, Regular A r ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, p (r y) = 0 := by
  suffices ∃ r, Regular A r ∧ ∀ x ∈ K, p x = 0 → ∀ᶠ y in 𝓝 x, p (r y) = 0 by
    obtain ⟨r, hr, hh⟩ := this
    exact ⟨r, hr, fun x hx => hh x hx (h₀ x hx)⟩
  refine hk.induction_on ⟨id, Regular.identity A, by simp⟩ ?_ ?_ ?_
  · rintro s t hs ⟨r, hr, hh⟩
    exact ⟨r, hr, fun x hx => hh x (hs hx)⟩
  · rintro u v ⟨r, hr, hu⟩ ⟨s, hs, hv⟩
    refine ⟨r ∘ s, hr.comp hs, ?_⟩
    rintro x (hx | hx) h
    · have ht : Tendsto s (𝓝 x) (𝓝 x) := by
        simpa only [hs.fixed x h] using (hs.continuous x h).tendsto
      exact ht.eventually (hu x hx h)
    · filter_upwards [hv x hx h] with y hy
      rw [Function.comp_apply, hr.fixed _ hy, hy]
  · intro x hx
    obtain ⟨e, he, hxe⟩ := cover x hx
    obtain ⟨r, hr, hh⟩ := local_move he hxe (h₀ x hx)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr hh),
      r, hr, fun _ hy _ => hy⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
