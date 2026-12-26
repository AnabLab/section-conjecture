import SectionConjecture.LogBound.SeedEstimates.CircleSeed
import SectionConjecture.LogBound.SeedEstimates.CirclePattern

/-!
# From the phase assignments to the still moving system

Addendum, the moving system, D2 and M4. Keep the sector and the turn
at each leaf. Use stillness only at the output of the construction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

/-- A leaf of the construction emits its recentered register at all
phases of one pick. The budget is uniform in that pick as well. -/
theorem leaf : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {S : Transport.Scale} (h : S.Good) {I : Type} [FrameIx I] [DecidableEq I] [Fintype I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I}
    {D : S.Pick → GL I (★ℝ)} {x : S.PhaseSection (ixOf I)},
    S.Symbol X F D 0 x → (∀ q, ☆((⬡(x q)).Regular)) →
    ∃ P : ℕ, ∀ (p : S.Pick) (l : S.Pool p) {β} (w : β ∈ Set.Icc S.b₀ S.b₁)
      {a c} (e : OrientationData S.k β a c) {K : Band} {t : Temp}
      (width : rig.width = t.width),
      t.lo = 0 → OrientationData.ComesFromEngine a → 8 * (c+3 : ℕ) ≤ S.C →
      Wide S.k (OrientationData.margin P) K →
      Reads (e.toRegisterModel.recast t width)
        (fun u : S.Phase β => readout e.W K (x ⟨p, β, w, u⟩))
        (fun u => untwist (X.move p u.turn)
          (e.meter.run K (sectorCase X F D h ⟨p, β, w, u⟩ l))) := by
  eventually M =>
  intro _ _ S h I _ _ _ X F D x s reg
  obtain ⟨P, cmp⟩ := ‡phases h s reg
  refine ⟨P, ?_⟩
  intro p l β w a c e K t width lo warm depth wide
  exact Reads.single fun u => cmp ⟨p, β, w, u⟩ l e width lo warm depth wide

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {I : Type} [FrameIx I] [DecidableEq I] [Fintype I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I}
    {D : S.Pick → GL I (★ℝ)} {p : S.Pick} {h : S.Good} {l : S.Pool p}
    {β : ★ℝ} {w : β ∈ Set.Icc S.b₀ S.b₁} {a : ★ Arena} {c : ℕ}
    {e : OrientationData S.k β a c} {K : Band} {t : Temp}
    {width : rig.width = t.width} {B : Wire} {x : S.Phase β → B.Register a}

/-- Only now are the two phase actions removed. The resulting pattern
works on all the original sources at once, even for markings selected
after the choice of the pattern. -/
theorem Reads.still
    (r : Reads (e.toRegisterModel.recast t width) x
      (fun u => untwist (X.move p u.turn)
        (e.meter.run K (sectorCase X F D h ⟨p, β, w, u⟩ l))))
    (fixed : X.Still) {A : ★ℂ → ModuleFlag (★ℂ) I}
    (view : ∀ z (hz : InSmallDisc S.Soft z), A z = push (X.P p).val (l.view F hz)) :
    ∃ d : Grid.Pattern B (K.line I), ∀ u : S.Phase β,
      (e.toRegisterModel.recast t width).Rep (d.eval (x u))
        (untwist (X.move p 0) (e.meter.run K ⟨A u.s, quiescent (X.H p), D p⟩)) := by
  obtain ⟨d, cmp⟩ := r.pattern
  refine ⟨d, fun u => ?_⟩
  have a := cmp u
  let q : S.Visitor := ⟨p, β, w, u⟩
  rw [view u.s (q.wet h)]
  simp only [sectorCase, Transport.Scale.focusHead, fixed.spin, Units.val_one, push_one,
    fixed.move p u.turn 0] at a
  exact a

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed
