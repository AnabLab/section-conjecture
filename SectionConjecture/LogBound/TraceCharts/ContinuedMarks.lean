import SectionConjecture.LogBound.TraceCharts.SliceMarks
import SectionConjecture.LogBound.TraceCharts.EtaleLift

/-!
# The continued markings along a slice, for every lift

Part (I4b)/(I4c) of #2120. The window needs the continued markings of a lift at every point of
the graph, while sheets of a slice exist only where the base family is holomorphic and `shade`
does not vanish. So the continued marking is defined intrinsically (`RoomMarks.continued`): the
markings of the continuation of the central point `δ` along the polydisk `ball 0 ρ` of the
slice above the base family `P`, if there is one, and `q₀` otherwise. A continuation is unique
(`EtaleLift.eqOn_of_isPreconnected`), so any continuation computes it (`continued_eq`), for
instance the sheet of a slice through `δ` (`continued_eq_sheetMarks`).

It is holomorphic in the lift (`differentiableAt_continued`), with hypotheses only near the
lift: the base family holomorphic on a polydisk around the slice that is wider than the slice,
the central point continuous and above the base family near the lift, and the peg not vanishing
above the point. The definition only sees the base family, the central point and `q₀`, so a
window built from it is periodic as soon as these are.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Metric Filter Topology

namespace RoomMarks

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A} {c : A}
  {F : Torsor C.B G} {e : ℕ+} (r : Room c F e) {κ : Type} [Fintype κ]

/-- A continuation of a point `δ` of the room along `ball 0 ρ` above the base family `P`. -/
def IsContinuation (P : (κ → ℂ) → r.D →+* ℂ) (ρ : ℝ) (δ : r.E →+* ℂ)
    (v : (κ → ℂ) → r.E →+* ℂ) : Prop :=
  (∀ a, ContinuousOn (fun w => v w a) (ball 0 ρ)) ∧
    (∀ w ∈ ball (0 : κ → ℂ) ρ, ∀ x, v w (algebraMap r.D r.E x) = P w x) ∧ v 0 = δ

open Classical in
/-- **The continued markings along a slice**: the markings of the continuation of `δ` along
`ball 0 ρ` above `P`, if there is one, and `q₀` otherwise. -/
def continued (P : (κ → ℂ) → r.D →+* ℂ) (ρ : ℝ) (δ : r.E →+* ℂ) (q₀ : F →+* ℂ) (w : κ → ℂ) :
    F →+* ℂ :=
  if h : ∃ v, IsContinuation r P ρ δ v then markFamily r h.choose q₀ w else q₀

/-- Any continuation computes the continued markings. -/
theorem continued_eq {P : (κ → ℂ) → r.D →+* ℂ} {ρ : ℝ} (hρ : 0 < ρ) {δ : r.E →+* ℂ}
    {v : (κ → ℂ) → r.E →+* ℂ} (hv : IsContinuation r P ρ δ v) (q₀ : F →+* ℂ) {w : κ → ℂ}
    (hw : w ∈ ball (0 : κ → ℂ) ρ) : continued r P ρ δ q₀ w = markFamily r v q₀ w := by
  unfold continued
  split_ifs with h
  · apply markFamily_congr
    have hc := h.choose_spec
    exact EtaleLift.eqOn_of_isPreconnected (P := r.D) (convex_ball 0 ρ).isPreconnected hc.1 hv.1
      (fun w hw x => by rw [hc.2.1 w hw, hv.2.1 w hw]) (mem_ball_self hρ)
      (hc.2.2.trans hv.2.2.symm) hw
  · exact absurd ⟨v, hv⟩ h

/-- The continued markings are the markings of the sheet of a slice through `δ`. -/
theorem continued_eq_sheetMarks {P : (κ → ℂ) → r.D →+* ℂ} {ρ : ℝ}
    (Sl : DiskSheets r.E (0 : κ → ℂ) ρ P) (hρ : 0 < ρ) (δ : r.E →+* ℂ)
    (hδ : ∀ x, δ (algebraMap r.D r.E x) = P 0 x) (q₀ : F →+* ℂ) {w : κ → ℂ}
    (hw : w ∈ ball (0 : κ → ℂ) ρ) :
    continued r P ρ δ q₀ w = sheetMarks r Sl hρ δ hδ q₀ w :=
  continued_eq r hρ ⟨fun a z hz => (Sl.holo _ a z hz).continuousAt.continuousWithinAt,
    fun _ hz x => Sl.above _ hz x, Sl.b_through hρ δ hδ⟩ q₀ hw

variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The continued markings are holomorphic in the lift.** Let the base family `P` of the room
be holomorphic on a polydisk around the slice of `t₀` that is wider than the slices, and the
central point `δ t` continuous at `t₀` and above the base family near `t₀`. Where the peg does
not vanish above the point, the continued markings are differentiable in the lift at `t₀`. -/
theorem differentiableAt_continued [IsDomain r.D] {P : (ι ⊕ κ → ℂ) → r.D →+* ℂ} {y : E → ι → ℂ}
    {t₀ : E} (hy : DifferentiableAt ℂ y t₀) {ρ ρ₀ : ℝ} (hρ : 0 < ρ) (hρρ₀ : ρ < ρ₀)
    (hP : ∀ x, AnalyticOnNhd ℂ (fun v => P v x) (ball (Sum.elim (y t₀) 0) ρ₀))
    {δ : E → r.E →+* ℂ} (hδ : ∀ a, ContinuousAt (fun t => δ t a) t₀)
    (habove : ∀ᶠ t in 𝓝 t₀, ∀ x, δ t (algebraMap r.D r.E x) = P (Sum.elim (y t) 0) x)
    (q₀ : F →+* ℂ) {w : κ → ℂ} (hw : w ∈ ball (0 : κ → ℂ) ρ)
    (hpeg : ∀ pt : r.E →+* ℂ, (∀ x, pt (algebraMap r.D r.E x) = P (Sum.elim (y t₀) w) x) →
      pt r.peg ≠ 0) (f : F) :
    DifferentiableAt ℂ
      (fun t => continued r (fun w => P (Sum.elim (y t) w)) ρ (δ t) q₀ w f) t₀ := by
  have hρ₀ : 0 < ρ₀ := hρ.trans hρρ₀
  obtain ⟨S₀⟩ := nonempty_sheets r hρ₀ hP
  obtain ⟨i, hi⟩ := S₀.centre hρ₀ habove.self_of_nhds
  have hin : ∀ᶠ t in 𝓝 t₀, ∀ w ∈ ball (0 : κ → ℂ) ρ,
      Sum.elim (y t) w ∈ ball (Sum.elim (y t₀) 0) ρ₀ := by
    filter_upwards [hy.continuousAt.eventually_mem (ball_mem_nhds (y t₀) hρ₀)] with t ht w hw
    rw [mem_ball, dist_pi_lt_iff hρ₀]
    rintro (k | k)
    · exact lt_of_le_of_lt (dist_le_pi_dist (y t) (y t₀) k) ht
    · exact lt_of_le_of_lt (dist_le_pi_dist w 0 k) ((mem_ball.mp hw).trans hρρ₀)
  have hcont : ∀ v : ι → ℂ, Continuous fun w : κ → ℂ => (Sum.elim v w : ι ⊕ κ → ℂ) := by
    intro v
    refine continuous_pi fun k => ?_
    cases k with
    | inl k => exact continuous_const
    | inr k => exact continuous_apply k
  have hemb : ∀ w : κ → ℂ, DifferentiableAt ℂ (fun t => (Sum.elim (y t) w : ι ⊕ κ → ℂ)) t₀ := by
    intro w
    refine differentiableAt_pi.mpr fun k => ?_
    cases k with
    | inl k => exact (differentiableAt_apply k _).comp t₀ hy
    | inr k => exact differentiableAt_const _
  have hsel : ∀ᶠ t in 𝓝 t₀, δ t = S₀.b i (Sum.elim (y t) 0) :=
    S₀.eventually_eq_b (π := fun t => Sum.elim (y t) 0) (hemb 0).continuousAt
      (mem_ball_self hρ₀) hδ habove hi.symm
  have hmem : Sum.elim (y t₀) w ∈ ball (Sum.elim (y t₀) 0) ρ₀ := hin.self_of_nhds w hw
  have hH : ∀ x, DifferentiableAt ℂ (fun t => S₀.b i (Sum.elim (y t) w) x) t₀ := fun x =>
    ((S₀.holo i x _ hmem).differentiableAt.comp t₀ (hemb w) :)
  refine (differentiableAt_markFamily r (fun t => S₀.b i (Sum.elim (y t) w)) q₀ hH
    (hpeg _ fun x => S₀.above i hmem x) f).congr_of_eventuallyEq ?_
  filter_upwards [hin, hsel] with t ht hs
  have hv : IsContinuation r (fun w => P (Sum.elim (y t) w)) ρ (δ t)
      (fun w => S₀.b i (Sum.elim (y t) w)) :=
    ⟨fun a w' hw' => ((S₀.holo i a _ (ht w' hw')).continuousAt.comp
      (hcont (y t) |>.continuousAt (x := w'))).continuousWithinAt,
      fun w' hw' x => S₀.above i (ht w' hw') x, hs.symm⟩
  rw [continued_eq r hρ hv q₀ hw]
  rfl

end RoomMarks

end

end SectionConjecture.LogBound.TraceCharts
