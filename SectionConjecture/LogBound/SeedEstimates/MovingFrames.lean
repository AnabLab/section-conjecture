import SectionConjecture.LogBound.SeedEstimates.FamilyFrames
import SectionConjecture.LogBound.SeedEstimates.ReferenceBounds
import SectionConjecture.LogBound.JointPlan.Centres.MovingInput

/-!
# Doubt 3: one depth on a compact subchart, and the analytic seed frame at displaced centres

Part of #2721 (oai-miner's review, comment 8107064145, section 3) and of the register #3672,
doubt 3. The seed occurrence is the analytic frame of the limiting Hodge flag along the walk
from a centre `y` in a direction `a` (`legFrame`, `AnalyticFrame.of_legFrame_flag`), with all
passive evaluations part of `y`. No field of definition of `y` is used.

The input of `of_legFrame_flag` is one depth `u` with `X.Ready y u` on a set of centres. Here it
is produced on a compact subchart `W` of the region `X.S` of the cusp estimate, fixed before the
world. OAI chooses the adapted gauge pointwise (`BoundedDetector.cuspEstimate`: for every `y`
some `(g, e)` with `BoundedGauge` at `y`), so one gauge need not be invertible on all of `W`:

* `exists_local_section` (standard): compactness is needed on the marked space `X.B.D.Mark`
  (the universal cover), not on the base. A compact subchart below, inside an evenly covered
  neighbourhood, lifts by a continuous local section to a compact set of markings, and
  continuation of the marking along a path inside the neighbourhood stays on that section.
  Varying dyadic level markings are a separate bounded untwisting (the gauge `g` of
  `MovingInput.circle`), not part of the compact set.
* `exists_ready_cover` (standard): finitely many adapted gauges `(g i, e i)`, compact pieces
  `V i` covering `W` on which the frame of `g i` is invertible, and one depth `u` with `Ready`
  on every piece and `‖a‖ ≤ exp u` for every direction in a bounded set `Λ`.
* `flag_eq_of_adapted` (standard): on the overlap of two pieces the two adapted frames along a
  walk give the same flag, so the moving flag does not depend on the piece.
* `moving_frame`: at every internal centre of `☆W` (displaced, possibly transcendental), for a
  standard direction in `Λ`, one analytic frame on the small disc of any cost class above the
  limited numbers, reading the adapted Hodge frame of one of the finitely many gauges.
* `AnalyticFrame.deep_of_scale`: the field `deep` of `MovingInput` for an analytic frame, at the
  depth `exp(-(c+3)k)`, for every centre with the same constant.

Producer hypotheses, kept explicit: `W ⊆ X.S`, an adapted gauge with invertible frame at each
point of `W` (`exists_ready_cover`; supplied for every point by `BoundedGauge` through
`regauged_good`), and that the issued centres lie in `☆W`. Nearness of a
displaced centre to the image `j.lift '' Here` of the stage does not give `W ⊆ X.S` for the
region of `bounded_detectors`; the route that avoids this is a cusp estimate on `W` itself from
`UniformPeriod.cuspEstimate` and a `Window W` (as in `ReferenceWindow` and
`LegendreBlock.Estimate`), so that `X.S = W`.

Not here: the sample and the circle (logbound-helper-2), `Link.pair` and the bound `η/128`
(logbound-helper), the interpolation itself (`AnalyticFrame.interpolate`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps
open Transport HodgeMetric
open scoped Matrix.Norms.Elementwise

noncomputable section

section Sheet

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]

/-- (L) A bounded local horizontal lift: around the image of a marked point a covering map has a
continuous local section through it, and every path upstairs from that point whose image stays
in the neighbourhood stays on the section. So a compact subchart `K ⊆ U` below gives the compact
set `s '' K` of markings, and the markings of displaced centres reached by continuation inside
`U` lie on it; other integral Betti continuations (other sheets) are not used. -/
theorem exists_local_section {π : Z → Y} (hπ : IsCoveringMap π) (z₀ : Z) :
    ∃ U : Set Y, IsOpen U ∧ π z₀ ∈ U ∧ ∃ s : Y → Z, ContinuousOn s U ∧ s (π z₀) = z₀ ∧
      (∀ y ∈ U, π (s y) = y) ∧
      ∀ γ : C(unitInterval, Z), γ 0 = z₀ → (∀ t, π (γ t) ∈ U) → ∀ t, γ t = s (π (γ t)) := by
  have h := hπ (π z₀)
  have : Nonempty (π ⁻¹' {π z₀}) := ⟨⟨z₀, rfl⟩⟩
  have : DiscreteTopology (π ⁻¹' {π z₀}) := h.1
  let T := h.toTrivialization
  have hz₀ : π z₀ ∈ T.baseSet := h.mem_toTrivialization_baseSet
  have hs₀ : z₀ ∈ T.source := T.mem_source.mpr hz₀
  refine ⟨T.baseSet, T.open_baseSet, hz₀, fun y => T.toOpenPartialHomeomorph.symm (y, (T z₀).2),
    T.continuousOn_symm_prodMk_left, ?_, fun y hy => T.proj_symm_apply' hy, ?_⟩
  · have e : T z₀ = (π z₀, (T z₀).2) := Prod.ext (T.coe_fst hs₀) rfl
    change T.toOpenPartialHomeomorph.symm (π z₀, (T z₀).2) = z₀
    rw [← e]
    exact T.toOpenPartialHomeomorph.left_inv hs₀
  · intro γ hγ hU r
    have hsrc (r : unitInterval) : γ r ∈ T.source := T.mem_source.mpr (hU r)
    have hc₀ : Continuous fun r => T.toOpenPartialHomeomorph (γ r) :=
      T.toOpenPartialHomeomorph.continuousOn.comp_continuous γ.continuous hsrc
    have hc : Continuous fun r => (T (γ r)).2 := continuous_snd.comp hc₀
    have hr : (T (γ r)).2 = (T z₀).2 :=
      (PreconnectedSpace.constant inferInstance hc (x := r) (y := 0)).trans
        (congrArg (fun z => (T z).2) hγ)
    have e : T (γ r) = (π (γ r), (T z₀).2) := Prod.ext (T.coe_fst (hsrc r)) hr
    change γ r = T.toOpenPartialHomeomorph.symm (π (γ r), (T z₀).2)
    rw [← e]
    exact (T.toOpenPartialHomeomorph.left_inv (hsrc r)).symm

end Sheet

section Star

/-- Membership in a union of two standard sets splits at an internal point. -/
theorem star_union {α : Type} (A B : Set α) :
    ∀ᵂ M, ∀ y : ★α, ☆(y ∈ A ∪ B) → ☆(y ∈ A) ∨ ☆(y ∈ B) := by
  eventually M =>
  intro y h
  transfer [h]
  exact h

/-- An internal point of a finite union of standard sets lies in one of them. -/
theorem star_iUnion {α : Type} : ∀ (N : ℕ) (V : Fin N → Set α),
    ∀ᵂ M, ∀ y : ★α, ☆(y ∈ ⋃ i, V i) → ∃ i, ☆(y ∈ V i) := by
  intro N
  induction N with
  | zero =>
    intro V
    eventually M =>
    intro y h
    have e : (⋃ i, V i) = ∅ := by simp
    rw [e] at h
    exfalso
    transfer [h]
    exact h
  | succ N ih =>
    intro V
    have e : (⋃ i, V i) = V 0 ∪ ⋃ i : Fin N, V i.succ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    eventually M =>
    intro y h
    rw [e] at h
    rcases ‡(star_union (V 0) (⋃ i : Fin N, V i.succ)) y h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨i, hi⟩ := ‡(ih fun i => V i.succ) y h
      exact ⟨i.succ, hi⟩

end Star

section Cover

variable [Tangent.Current] {n : Type} [Fintype n] [DecidableEq n]

/-- The estimate `X` with the adapted gauge `(g, e)` in place of its own. -/
abbrev regauged (X : HodgeEstimate n) (g : Matrix n n X.B.A) (e : n → ℤ) :
    HodgeEstimate n :=
  { X with g := g, e := e }

/-- Regauging keeps the estimate good: only the adapted gauge and its height bound change. So
the pointwise gauges of `BoundedDetector.cuspEstimate` (`BoundedGauge`: adapted, invertible at
the point, height at most `q`, for every marked point) supply the hypothesis `hg` of
`exists_ready_cover` on any `W`. -/
theorem regauged_good (X : HodgeEstimate n) {d : ℕ} (h : X.Good d) {g : Matrix n n X.B.A}
    {e : n → ℤ} (ha : X.V.Adapts g e)
    (hq : FlagGeneration.GrowthBounds.HeightBound.withinBound .two X.q g) :
    (regauged X g e).Good d :=
  { h with adapts := ha, withinBound := hq }

/-- One depth on a compact subchart of the region of the cusp estimate: finitely many adapted
gauges, compact pieces covering `W` on which their frames are invertible, and one `u`. -/
theorem exists_ready_cover (X : HodgeEstimate n) {d : ℕ} (W : Set X.B.D.Mark)
    (hc : IsCompact W) (hs : W ⊆ X.S)
    (hg : ∀ y ∈ W, ∃ (g : Matrix n n X.B.A) (e : n → ℤ),
      (regauged X g e).Good d ∧ IsUnit ((regauged X g e).frame y))
    (Λ : Set (X.ι → ℂ)) (hΛ : Bornology.IsBounded Λ) :
    ∃ (N : ℕ) (g : Fin N → Matrix n n X.B.A) (e : Fin N → n → ℤ) (V : Fin N → Set X.B.D.Mark)
      (u : ℝ), (∀ i, (regauged X (g i) (e i)).Good d) ∧ (∀ i, IsCompact (V i)) ∧
      (∀ i, V i ⊆ W) ∧ W ⊆ ⋃ i, V i ∧ 1 ≤ u ∧ (∀ a ∈ Λ, ‖a‖ ≤ Real.exp u) ∧
      ∀ i, ∀ y ∈ V i, (regauged X (g i) (e i)).Ready y u ∧ both (X.c.P y) ≤ Real.exp u ∧
        ‖(regauged X (g i) (e i)).frame y‖ ≤ Real.exp u := by
  classical
  choose g₀ e₀ hgood hunit using hg
  have hcont (g : Matrix n n X.B.A) (e : n → ℤ) :
      Continuous fun y => ‖((regauged X g e).frame y).det‖ :=
    (Continuous.matrix_det (continuous_matrix fun i j =>
      (Sol.continuous_apply (g i j)).comp
        (X.B.base.pt.continuous.comp X.B.D.loc.continuous))).norm
  let D (y : W) (z : X.B.D.Mark) : ℝ := ‖((regauged X (g₀ y y.2) (e₀ y y.2)).frame z).det‖
  have hDc (y : W) : Continuous (D y) := hcont (g₀ y y.2) (e₀ y y.2)
  have hDpos (y : W) : 0 < D y y :=
    norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp (hunit y y.2)).ne_zero
  let δ (y : W) : ℝ := D y y / 2
  let U (y : W) : Set X.B.D.Mark := {z | δ y < D y z}
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U
    (fun y => isOpen_lt continuous_const (hDc y))
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, show δ _ < D _ _ by
      exact half_lt_self (hDpos ⟨y, hy⟩)⟩)
  let N := t.card
  let pt (i : Fin N) : W := (t.equivFin.symm i).1
  let V (i : Fin N) : Set X.B.D.Mark := W ∩ {z | δ (pt i) ≤ D (pt i) z}
  have hVc (i : Fin N) : IsCompact (V i) := hc.inter_right (isClosed_le continuous_const (hDc _))
  have hVW (i : Fin N) : V i ⊆ W := Set.inter_subset_left
  have hVu (i : Fin N) :
      ∀ y ∈ V i, IsUnit ((regauged X (g₀ _ (pt i).2) (e₀ _ (pt i).2)).frame y) := by
    intro y hy
    have hpos : 0 < D (pt i) y := lt_of_lt_of_le (half_pos (hDpos _)) hy.2
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hpos))
  have hcov : W ⊆ ⋃ i, V i := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp (ht hz)
    refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨j, hj⟩, hz, ?_⟩
    have e : pt (t.equivFin ⟨j, hj⟩) = j := by simp [pt]
    rw [e]
    exact (show δ j < D j z from hzj).le
  have hread (i : Fin N) := uniform_ready (regauged X (g₀ _ (pt i).2) (e₀ _ (pt i).2))
    (hgood _ (pt i).2) (V i) (hVc i) (fun y hy => hs (hVW i hy)) (hVu i) 0
  choose u₀ hu₀ hua hu₀r using hread
  obtain ⟨R, hR⟩ := hΛ.exists_norm_le
  let u : ℝ := max 1 R + ∑ i, |u₀ i|
  have hsum : 0 ≤ ∑ i, |u₀ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h1 : 1 ≤ u := (le_max_left _ _).trans (le_add_of_nonneg_right hsum)
  have hle (i : Fin N) : u₀ i ≤ u :=
    (le_abs_self _).trans <| (Finset.single_le_sum (f := fun j => |u₀ j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans <|
      le_add_of_nonneg_left (zero_le_one.trans (le_max_left _ _))
  have hexp : u ≤ Real.exp u := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
  refine ⟨N, fun i => g₀ _ (pt i).2, fun i => e₀ _ (pt i).2, V, u, fun i => hgood _ _, hVc, hVW,
    hcov, h1, fun a ha => ?_, fun i y hy => ?_⟩
  · exact (hR a ha).trans ((le_max_right _ _).trans ((le_add_of_nonneg_right hsum).trans hexp))
  · obtain ⟨⟨mem, unit, -, room⟩, hb, hf⟩ := hu₀r i y hy
    have he := Real.exp_le_exp.mpr (hle i)
    exact ⟨⟨mem, unit, h1, room.trans he⟩, hb.trans he, hf.trans he⟩

/-- Two adapted gauges give the same flag along a walk wherever both frames are invertible:
the moving flag does not depend on the piece of the cover. -/
theorem flag_eq_of_adapted (X : HodgeEstimate n) {d : ℕ} {g₁ g₂ : Matrix n n X.B.A}
    {e₁ e₂ : n → ℤ} (h₁ : (regauged X g₁ e₁).Good d) (h₂ : (regauged X g₂ e₂).Good d)
    (y : X.B.D.Mark) (a : X.ι → ℂ) (s : ℂ)
    (u₁ : IsUnit ((regauged X g₁ e₁).frame (X.walk y a s)))
    (u₂ : IsUnit ((regauged X g₂ e₂).frame (X.walk y a s))) :
    push (legFrame (regauged X g₁ e₁) y a s) (std e₁) =
      push (legFrame (regauged X g₂ e₂) y a s) (std e₂) := by
  have k₁ : push ((regauged X g₁ e₁).frame (X.walk y a s)) (std e₁) =
      X.V.Fd (X.B.base.pt (X.B.D.loc (X.walk y a s))) := (h₁.adapts _ u₁).symm
  have k₂ : push ((regauged X g₂ e₂).frame (X.walk y a s)) (std e₂) =
      X.V.Fd (X.B.base.pt (X.B.D.loc (X.walk y a s))) := (h₂.adapts _ u₂).symm
  unfold legFrame
  rw [push_mul, push_mul]
  exact congrArg _ (k₁.trans k₂.symm)

/-- The analytic seed frame at every internal centre of the compact subchart, from the cover of
`exists_ready_cover`: one of the finitely many standard gauges, and an analytic frame reading
its adapted Hodge frame along the walk in the standard direction `a`. -/
theorem moving_frame {X : HodgeEstimate n} {d N : ℕ} {g : Fin N → Matrix n n X.B.A}
    {e : Fin N → n → ℤ} {V : Fin N → Set X.B.D.Mark} {W : Set X.B.D.Mark} {u : ℝ}
    (hgood : ∀ i, (regauged X (g i) (e i)).Good d) (hcov : W ⊆ ⋃ i, V i)
    (hr : ∀ i, ∀ y ∈ V i, (regauged X (g i) (e i)).Ready y u)
    {a : X.ι → ℂ} (ha : ‖a‖ ≤ Real.exp u) {m : ℕ} (ε : n ≃ Fin m) :
    ∀ᵂ M, ∀ [IndexWorld M] {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ y : ★X.B.D.Mark, ☆(y ∈ W) → ∃ i : Fin N, ☆(y ∈ V i) ∧
        ∃ A : AnalyticFrame p (Fin m), A.d = e i ∘ ε.symm ∧
        ∀ z, InSmallDisc p z → A.F z = asFlt ℂ (Fin m)
          ✧(FlagInterpolation.push
            (⬡(famGerm (fun y s =>
              (legFrame (regauged X (g i) (e i)) y a s).submatrix ε.symm ε.symm) y) z)
            (FlagInterpolation.std fun j => natDegrees (e i ∘ ε.symm) (Fin.val j))) := by
  have hall := Filter.eventually_all.mpr fun i : Fin N =>
    AnalyticFrame.of_legFrame_flag (hgood i) (hr i) ha ε
  eventually M =>
  intro _ p _ low y hy
  have hy' : ☆(y ∈ ⋃ i, V i) := by
    transfer [hy]
    exact hcov hy
  obtain ⟨i, hi⟩ := ‡(star_iUnion N V) y hy'
  have pieces := ‡hall
  obtain ⟨A, hd, hF⟩ := pieces i low y hi
  exact ⟨i, hi, A, hd, hF⟩

end Cover

section Deep

open JointPlan.DiskCentre

variable [M : World] [Arith M]
variable {k β : ★ℝ} {c : ℕ} {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]

/-- The field `deep` of `MovingInput` for an analytic frame (as `deep_of_scale` for a small
disc): with the central case `X.F = A.F 0` and a small-disc class below the subpowers of
`exp k`, the moving flags are near the central case on the disk of radius `exp(-(c+3)k)`. -/
theorem AnalyticFrame.deep_of_scale [Giant (swell k β)] (hk : Huge k) {X : Case I}
    {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p I) (origin : X.F = A.F 0)
    (hp : BoundLE p (Subpower (sExp k))) :
    ∀ z, cnorm z ≤ sExp (-((c + 3 : ℕ) : ★ℝ) * k) →
      X.NearCases k β (c + 3) {X with F := A.F z} := by
  have : Giant k := ⟨hk⟩
  have : Giant (sExp k) := ⟨hk.exp⟩
  have : MulTo (sharp k (c + 3)) p (sharp k (c + 3)) := hp.mul_right
  have hq : ((-((c + 3 : ℕ) : ℚ) : ℚ) : ★ℝ) = -((c + 3 : ℕ) : ★ℝ) := by push_cast; ring
  have hq' : ((-((c + 3 : ℕ) : ℚ) : ℚ) : ℝ) = -((c + 3 : ℕ) : ℝ) := by push_cast; ring
  intro z hz
  have w : InSmallDisc p z := by
    show Mist p (cnorm z)
    exact mist_of_le hk hp (-((c + 3 : ℕ) : ℚ)) (neg_neg_of_pos (Nat.cast_pos.mpr (by omega)))
      (ComplexAPI.cnorm_nonneg z) (by rw [hq]; exact hz)
  have b : Holds (sharp k (c + 3)) z := by
    show Cost (sExp k) (-((c + 3 : ℕ) : ℝ)) (cnorm z)
    rw [← hq']
    exact cost_exp_le hk _ (by rw [hq]; exact hz)
  refine ⟨?_, ⟨1, one_pos, .refl _⟩, .refl _⟩
  change NearFlags _ X.F (A.F z)
  rw [origin]
  exact (A.view_near w b).symm

end Deep

end

end SectionConjecture.LogBound.SeedEstimates
