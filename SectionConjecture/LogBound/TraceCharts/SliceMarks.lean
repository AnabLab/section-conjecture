import SectionConjecture.LogBound.TraceCharts.SheetSelection
import SectionConjecture.LogBound.TraceCharts.RoomMarks

/-!
# The continued markings are holomorphic in the lift

Part (I4b) of #2120, step 3 of the plan in comment 8094345431. The continued markings of a lift
are defined lift by lift: over the base point of the lift, the central point `δ t` of the room
is continued in the displacement variables `w = (s, r)` alone, over a polydisk `ball 0 ρ`
(`RoomMarks.sheetMarks` of sheets `Sl t` of the slice). This file shows that they are
nevertheless holomorphic in the lift.

Let `S₀` be the sheets of the room over a polydisk in all the variables `(y, w)`, where `y` are
the base coordinates. If the base coordinates `y t` of the lift and its central point `δ t` are
continuous, and `δ t₀` lies on the sheet `S₀.b i`, then near `t₀` the continued markings of the
lift `t` are the markings of `S₀.b i` on the slice `y = y t`
(`eventually_sheetMarks_eq`: separation `DiskSheets.eventually_eq_b` and restriction to a slice
`DiskSheets.eqOn_slice`). So they are holomorphic in `t` wherever the peg does not vanish
(`differentiableAt_sheetMarks`). The sheets `S₀` need not be given: it suffices that the base
family be holomorphic on a polydisk around the slice wider than the slices
(`differentiableAt_sheetMarks_of_analyticOn`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Metric Filter Topology

namespace RoomMarks

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A} {c : A}
  {F : Torsor C.B G} {e : ℕ+} (r : Room c F e)

/-- The markings of a family of points at one parameter depend only on the point there. -/
theorem markFamily_congr {T : Type} {H₁ H₂ : T → r.E →+* ℂ} (q₀ : F →+* ℂ) {t : T}
    (h : H₁ t = H₂ t) : markFamily r H₁ q₀ t = markFamily r H₂ q₀ t := by
  classical
  change (fun pt : r.E →+* ℂ => if hp : pt r.peg ≠ 0 then mark r pt hp else q₀) (H₁ t) =
    (fun pt : r.E →+* ℂ => if hp : pt r.peg ≠ 0 then mark r pt hp else q₀) (H₂ t)
  rw [h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The markings along a family of points that is differentiable at `t₀` are differentiable at
`t₀`, if the peg does not vanish there. -/
theorem differentiableAt_markFamily (H : E → r.E →+* ℂ) (q₀ : F →+* ℂ) {t₀ : E}
    (hH : ∀ x, DifferentiableAt ℂ (fun t => H t x) t₀) (h₀ : H t₀ r.peg ≠ 0) (f : F) :
    DifferentiableAt ℂ (fun t => markFamily r H q₀ t f) t₀ := by
  obtain ⟨x, n, hx⟩ := exists_mark_eq_div r f
  have hne : ∀ᶠ t in 𝓝 t₀, H t r.peg ≠ 0 :=
    (hH r.peg).continuousAt.eventually_ne h₀
  refine ((hH x).mul (((hH r.peg).pow n).inv (pow_ne_zero _ h₀))).congr_of_eventuallyEq ?_
  filter_upwards [hne] with t ht
  rw [markFamily_of_ne r H q₀ ht, hx, div_eq_mul_inv]
  rfl

variable {ι κ : Type} [Fintype ι] [Fintype κ] {c₀ : ι ⊕ κ → ℂ} {ρ₀ : ℝ}
  {P : (ι ⊕ κ → ℂ) → r.D →+* ℂ} (S₀ : DiskSheets r.E c₀ ρ₀ P) {ρ : ℝ} (hρ : 0 < ρ)

theorem through_congr {κ' : Type} [Fintype κ'] {c' : κ' → ℂ} {ρ' : ℝ}
    {p' : (κ' → ℂ) → r.D →+* ℂ} (S : DiskSheets r.E c' ρ' p') (hρ' : 0 < ρ')
    {q q' : r.E →+* ℂ} (h : q = q') (hq : ∀ x, q (algebraMap r.D r.E x) = p' c' x)
    (hq' : ∀ x, q' (algebraMap r.D r.E x) = p' c' x) :
    S.through hρ' q hq = S.through hρ' q' hq' := by
  subst h
  rfl

/-- **The continued markings are locally those of one sheet.** Near `t₀`, the continued
markings of the lift `t` over the slice `y = y t` are the markings of the sheet `S₀.b i` on that
slice. -/
theorem eventually_sheetMarks_eq {T : Type} [TopologicalSpace T] {t₀ : T} {y : T → ι → ℂ}
    (hy : ContinuousAt y t₀) (Sl : ∀ t, DiskSheets r.E (0 : κ → ℂ) ρ fun w => P (Sum.elim (y t) w))
    (hin : ∀ᶠ t in 𝓝 t₀, ∀ w ∈ ball (0 : κ → ℂ) ρ, Sum.elim (y t) w ∈ ball c₀ ρ₀)
    {δ : T → r.E →+* ℂ} (hδ : ∀ a, ContinuousAt (fun t => δ t a) t₀)
    (habove : ∀ t x, δ t (algebraMap r.D r.E x) = P (Sum.elim (y t) 0) x)
    {i : Fin (Module.finrank r.D r.E)} (hi : δ t₀ = S₀.b i (Sum.elim (y t₀) 0))
    (q₀ : F →+* ℂ) :
    ∀ᶠ t in 𝓝 t₀, ∀ w ∈ ball (0 : κ → ℂ) ρ,
      sheetMarks r (Sl t) hρ (δ t) (habove t) q₀ w =
        markFamily r (fun w' => S₀.b i (Sum.elim (y t) w')) q₀ w := by
  have hπ : ContinuousAt (fun t => Sum.elim (y t) (0 : κ → ℂ)) t₀ := by
    refine continuousAt_pi.mpr fun k => ?_
    cases k with
    | inl k => exact (continuousAt_apply k _).comp hy
    | inr k => exact continuousAt_const
  have hπ₀ : Sum.elim (y t₀) (0 : κ → ℂ) ∈ ball c₀ ρ₀ :=
    hin.self_of_nhds 0 (mem_ball_self hρ)
  filter_upwards [S₀.eventually_eq_b hπ hπ₀ hδ (Eventually.of_forall habove) hi, hin]
    with t ht hint
  intro w hw
  have hcont : ContinuousOn (Sum.elim (y t)) (ball (0 : κ → ℂ) ρ) := by
    refine (continuous_pi fun k => ?_).continuousOn
    cases k with
    | inl k => exact continuous_const
    | inr k => exact continuous_apply k
  have hδ' : ∀ x, S₀.b i (Sum.elim (y t) 0) (algebraMap r.D r.E x) = P (Sum.elim (y t) 0) x :=
    fun x => S₀.above i (hint 0 (mem_ball_self hρ)) x
  have hs := S₀.eqOn_slice (Sl t) hρ hcont (fun w hw => hint w hw) (fun _ _ => rfl) i hδ'
  apply markFamily_congr
  rw [through_congr r (Sl t) hρ ht (habove t) hδ']
  exact hs hw

/-- **The continued markings are holomorphic in the lift.** If the base coordinates of the
lift are differentiable at `t₀`, then at every displacement `w` of the polydisk where the peg
of `S₀.b i` does not vanish, the continued marking of every `f` is differentiable at `t₀`. -/
theorem differentiableAt_sheetMarks {y : E → ι → ℂ} {t₀ : E} (hy : DifferentiableAt ℂ y t₀)
    (Sl : ∀ t, DiskSheets r.E (0 : κ → ℂ) ρ fun w => P (Sum.elim (y t) w))
    (hin : ∀ᶠ t in 𝓝 t₀, ∀ w ∈ ball (0 : κ → ℂ) ρ, Sum.elim (y t) w ∈ ball c₀ ρ₀)
    {δ : E → r.E →+* ℂ} (hδ : ∀ a, ContinuousAt (fun t => δ t a) t₀)
    (habove : ∀ t x, δ t (algebraMap r.D r.E x) = P (Sum.elim (y t) 0) x)
    {i : Fin (Module.finrank r.D r.E)} (hi : δ t₀ = S₀.b i (Sum.elim (y t₀) 0))
    (q₀ : F →+* ℂ) {w : κ → ℂ} (hw : w ∈ ball (0 : κ → ℂ) ρ)
    (hpeg : S₀.b i (Sum.elim (y t₀) w) r.peg ≠ 0) (f : F) :
    DifferentiableAt ℂ (fun t => sheetMarks r (Sl t) hρ (δ t) (habove t) q₀ w f) t₀ := by
  have hev := eventually_sheetMarks_eq r S₀ hρ hy.continuousAt Sl hin hδ habove hi q₀
  have hemb : DifferentiableAt ℂ (fun t => Sum.elim (y t) w) t₀ := by
    refine differentiableAt_pi.mpr fun k => ?_
    cases k with
    | inl k => exact (differentiableAt_apply k _).comp t₀ hy
    | inr k => exact differentiableAt_const _
  have hmem : Sum.elim (y t₀) w ∈ ball c₀ ρ₀ := hin.self_of_nhds w hw
  have hH : ∀ x, DifferentiableAt ℂ (fun t => S₀.b i (Sum.elim (y t) w) x) t₀ := fun x =>
    ((S₀.holo i x _ hmem).differentiableAt.comp t₀ hemb :)
  refine (differentiableAt_markFamily r (fun t => S₀.b i (Sum.elim (y t) w)) q₀ hH hpeg
    f).congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  exact (congrArg (fun g : F →+* ℂ => g f) (ht w hw)).trans (by rfl)

omit S₀ in
/-- **The continued markings are holomorphic in the lift**, without given sheets over all the
variables: it suffices that the base family be holomorphic on a polydisk around the slice of
`t₀` which is wider than the slices, and that the peg not vanish above the point. -/
theorem differentiableAt_sheetMarks_of_analyticOn [IsDomain r.D] {y : E → ι → ℂ} {t₀ : E}
    (hy : DifferentiableAt ℂ y t₀) (hρρ₀ : ρ < ρ₀)
    (hP : ∀ x, AnalyticOnNhd ℂ (fun v => P v x) (ball (Sum.elim (y t₀) 0) ρ₀))
    (Sl : ∀ t, DiskSheets r.E (0 : κ → ℂ) ρ fun w => P (Sum.elim (y t) w))
    {δ : E → r.E →+* ℂ} (hδ : ∀ a, ContinuousAt (fun t => δ t a) t₀)
    (habove : ∀ t x, δ t (algebraMap r.D r.E x) = P (Sum.elim (y t) 0) x)
    (q₀ : F →+* ℂ) {w : κ → ℂ} (hw : w ∈ ball (0 : κ → ℂ) ρ)
    (hpeg : ∀ pt : r.E →+* ℂ, (∀ x, pt (algebraMap r.D r.E x) = P (Sum.elim (y t₀) w) x) →
      pt r.peg ≠ 0) (f : F) :
    DifferentiableAt ℂ (fun t => sheetMarks r (Sl t) hρ (δ t) (habove t) q₀ w f) t₀ := by
  have hρ₀ : 0 < ρ₀ := hρ.trans hρρ₀
  obtain ⟨S₀⟩ := nonempty_sheets r hρ₀ hP
  obtain ⟨i, hi⟩ := S₀.centre hρ₀ (habove t₀)
  have hin : ∀ᶠ t in 𝓝 t₀, ∀ w ∈ ball (0 : κ → ℂ) ρ,
      Sum.elim (y t) w ∈ ball (Sum.elim (y t₀) 0) ρ₀ := by
    filter_upwards [hy.continuousAt.eventually_mem (ball_mem_nhds (y t₀) hρ₀)] with t ht w hw
    rw [mem_ball, dist_pi_lt_iff hρ₀]
    rintro (k | k)
    · exact lt_of_le_of_lt (dist_le_pi_dist (y t) (y t₀) k) ht
    · exact lt_of_le_of_lt (dist_le_pi_dist w 0 k) ((mem_ball.mp hw).trans hρρ₀)
  exact differentiableAt_sheetMarks r S₀ hρ hy Sl hin hδ habove hi.symm q₀ hw
    (hpeg _ fun x => S₀.above i (hin.self_of_nhds w hw) x) f

end RoomMarks

end

end SectionConjecture.LogBound.TraceCharts
