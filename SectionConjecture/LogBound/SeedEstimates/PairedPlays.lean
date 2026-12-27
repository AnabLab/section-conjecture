import SectionConjecture.LogBound.SeedEstimates.PairedTones
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.PairedFrames
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Horizontal
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AnalyticCoordinates
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarShifts
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution

/-!
Use the normalized pairing of the two smooth samples and their actual
flags on the marked family. To check horizontality only the two lists
of affine coordinates along each punctured fibre need be analytic.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Diagonal

open OAI.AlgebraicGeometry.ZilberPink Transport HodgeMetric FlagGeneration
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix Filter
open SectionConjecture.LogBound.LegendreBlock
open FormalFlags FlagInterpolation
open scoped Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {n : Type} [DecidableEq n] [Fintype n] [Nonempty n]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {H : Hall}
    {a : Marking P H} {V : PeriodVariation B n} {f g : Pass H B.U}
    (D : Diagonal a V f g) (full : ∀ x ∈ P.landing, a.Full (system V f g) x)

/-- Only the fibre variable has to be analytic. -/
def OnFibres (a : Marking P H) (h : Pass H B.U) : Prop :=
  ∀ t : T, ∃ r : ℂ → Option ι → ℂ,
    ∀ z : ↥P.dom, z.val.1 = t →
      B.open.coord (h.pt (a.base z)) = r z.val.2 ∧
      ∀ i, AnalyticAt ℂ (fun w => r w i) z.val.2

/-- The pairing and filtration of the same two normalized samples. -/
def chart : ArchChart (D.marked full) where
  B _ := V.vine.pair.tensor V.vine.pair.dual
  F x := ModuleFlag.tensor (V.F (f.lift (a.mark x))) (dualF (V.F (g.lift (a.mark x))))

omit [Nonempty n] in
private theorem hol {r : Pass H B.U} (hr : OnFibres a r) (u : ℂ → P.Y) (z : ℂ)
    (hb : ∀ᶠ w in 𝓝 z, P.base (u w) = P.base (u z)) (ha : AnalyticAt ℂ (P.z ∘ u) z)
    (b : B.U.A) : AnalyticAt ℂ (fun w => B.U.loc (r.lift (a.mark (u w))) b) z := by
  apply B.open.analyticAt (f := fun w => B.U.loc (r.lift (a.mark (u w)))) _ b
  obtain ⟨h, hh⟩ := hr (P.base (u z))
  intro i
  have hy : AnalyticAt ℂ (fun w => h w i) ((P.z ∘ u) z) := (hh (P.loc (u z)) rfl).2 i
  refine (hy.comp ha).congr ?_
  filter_upwards [hb] with w hw
  rw [r.loc_lift, a.agrees, (hh _ hw).1]
  rfl

private theorem turn (x y : P.Y) (p : P.co x = P.co y) :
    (D.marked full).turn x y p =
      (GeneralLinearGroup.map (algebraMap ℤ ℂ) (D.move x y p)).val := by
  rfl

private theorem anti (x : P.Y) :
    IteratedPeriods.Antipodal ((D.chart full).B x) 0 ((D.chart full).F x) := by
  have h := (D.good.vine_anti (f.lift (a.mark x))).tensor
    (D.good.vine_anti (g.lift (a.mark x))).dual
  rw [add_neg_cancel] at h
  exact h

omit [Nonempty n] in
private theorem on (A : GL n ℂ) (F : ModuleFlag ℂ n) (i) :
    push A.val F i = glSub A (F i) := (glSub_eq_map ..).symm

/-- The finite band can be enlarged once before choosing the marking. -/
theorem plays {N : ℕ} (hN : (V.vine.pair.tensor V.vine.pair.dual).L ≤ N)
    (hf : OnFibres a f) (hg : OnFibres a g) : (D.chart full).Plays N where
  antipodal := D.anti full
  fits x := by
    have h := (D.anti full x).1
    let W := (D.chart full).F x
    let L := (V.vine.pair.tensor V.vine.pair.dual).L
    have top : W (- (L : ℤ)) = ⊤ := h.top
    have bot : W ((L : ℤ) + 1) = ⊥ := h.bot
    exact ⟨h.anti, top_unique (top.ge.trans (h.anti (neg_le_neg (Int.ofNat_le.mpr hN)))),
      bot_unique ((h.anti (add_le_add_left (Int.ofNat_le.mpr hN) 1)).trans bot.le)⟩
  pair_local := IsLocallyConstant.const _
  pair_change x y p := by
    rw [D.turn full, move, map_glTens, map_glDual]
    have iso (r : Pass H B.U) (e) :
        V.vine.pair.Isom (GeneralLinearGroup.map (algebraMap ℤ ℂ)
          (D.shift (r.lift (a.mark x)) (r.lift (a.mark y)) e)).val := by
      rw [D.shiftC, D.good.P_eq _ _ e, mul_inv_cancel_right]
      exact normedPair_isom _ (D.good.isom ..)
    exact (iso f _).tensor (iso g _).glDual
  change x y p := by
    rw [D.turn full, move, map_glTens, map_glDual]
    have step (r : Pass H B.U) (e) :
        V.F (r.lift (a.mark y)) =
          push (GeneralLinearGroup.map (algebraMap ℤ ℂ)
            (D.shift (r.lift (a.mark x)) (r.lift (a.mark y)) e)).val (V.F (r.lift (a.mark x))) := by
      rw [D.shiftC, D.good.P_eq _ _ e, mul_inv_cancel_right]
      exact D.good.flag_step ..
    have ep : H.loc (a.mark x) = H.loc (a.mark y) := by
      rw [a.agrees, a.agrees, show P.loc x = P.loc y from Subtype.ext p]
    have back : dualF (V.F (g.lift (a.mark y))) =
        push (glDual (GeneralLinearGroup.map (algebraMap ℤ ℂ)
          (D.shift _ _ (g.overlaps ep)))).val (dualF (V.F (g.lift (a.mark x)))) := by
      rw [step g (g.overlaps ep)]
      funext i
      rw [on, dualF, on, dotPerp_glSub]
      rfl
    unfold chart
    dsimp only
    rw [step f (f.overlaps ep), back]
    exact (ModuleFlag.map_tensor ..).symm
  horizontal u z hc hb ha := by
    have l := D.good.horizontal (fun w => f.lift (a.mark (u w))) z
      (f.lift.continuous.continuousAt.comp (a.mark.continuous.continuousAt.comp hc))
      (hol hf u z hb ha)
    have r := D.good.horizontal (fun w => g.lift (a.mark (u w))) z
      (g.lift.continuous.continuousAt.comp (a.mark.continuous.continuousAt.comp hc))
      (hol hg u z hb ha)
    exact l.tensor (r.dual (.of_forall fun _ => (D.good.anti _).1.anti))
      (.of_forall fun _ => (D.good.anti _).1) (.of_forall fun _ => (D.good.anti _).dual.1)
  tones := D.tones full

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Diagonal
