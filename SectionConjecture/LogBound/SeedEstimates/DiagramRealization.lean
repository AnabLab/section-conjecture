import OAI.AlgebraicGeometry.ZilberPink.Availability.RealizationBounds

/-!
# The analytic realization of a generated diagram

Addendum `prop:moving` (M3) and `prop:disks` (D5); trmark 7–57; #2721, the geometric input G1,
fields `good reel griff u frame origin F view` of the moving disk input. A generated Laurent
flag `Y` of the moving system, with its realization data `S.HorizontalData X Y D`, is realized
on every small disc of the scale. The comparison frame `X.P p` and its inverse are soft. The flag
descends to the fraction field of the disc ring. At the centre the realized flag is the pushed
specialization of `Y`, so a case whose flag is that specialization is the value at zero
(the comparison through zero).

* `DiagramRealization`: the realization fields on one small disc, with the same names and
  types as in the moving disk input (all but `rack`, which bounds the gauge of the case).
* `DiagramRealization.ofHorizontal`: the fields from `HorizontalData`, as in
  `GridFamily.moored`.
* `DiagramRealization.ofLReal`: the same from the realization tree, through `Scale.Good.coat`.
* `DiagramRealization.ofSymbol`: the same from a symbol, with the case flag the quiescent flag
  of the Hodge comparison (`Symbol.painted`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open MarkedSystems.FormalFlags FlagInterpolation Nonstandard
open scoped LaurentSeries

section Fields

variable [M : World] [Arith M] {K : Type} [Field K] [CharZero K] {p : ★ℝ → Prop}
  {σ : K →+* ★ℂ} {I : Type} [Fintype I] [DecidableEq I]

/-- **The realization of a Laurent flag on one small disc** (M3, D5): a comparison frame `u`,
bounded with its inverse at the scale of the disc, such that the flag descends to the fraction
field of the disc ring, the case flag `G` is the pushed flag at the centre, and `F` is the
pushed flag on the whole small disc. The fields are those of the moving disk input on #2721
that concern the flag; the bound `rack` on the gauge of the case is not among them. -/
structure DiagramRealization (l : SmallDisc p σ) (Y : ModuleFlag K⸨X⸩ I)
    (G : ModuleFlag (★ℂ) I) where
  /-- The flag is good. -/
  good : Y.Good
  /-- The flag is horizontal (Griffiths transversality). -/
  griff : Y.Griff (cov dsLaurent 0)
  /-- The comparison frame. -/
  u : GL I (★ℂ)
  /-- The flag descends to the fraction field of the disc ring. -/
  reel : l.d.DescendsToFractionField Y
  /-- The frame and its inverse are bounded at the scale of the disc. -/
  frame : Both p u
  /-- The comparison through zero: the case flag is the pushed flag at the centre. -/
  origin : G = push u.val (l.view Y (wet_zero p))
  /-- The realized flags. -/
  F : ★ℂ → ModuleFlag (★ℂ) I
  /-- On the small disc the realized flag is the pushed view of `Y`. -/
  view : ∀ z (h : InSmallDisc p z), F z = push u.val (l.view Y h)

end Fields

section Scale

variable [M : World] [Arith M] [AutWorld M] [TwoAdic M] {S : Scale}
  {I : Type} [Fintype I] [DecidableEq I] {X : ComparisonFamily S.diagram I}
  {Y : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}

/-- **The realization from horizontal data** (`GridFamily.moored`, trmark 45–57): on the small
disc `l` of the pick `p`, take the comparison frame `X.P p`. Its bounds are `Sound.P`, the descent
is `HorizontalData.reel`, and at the centre the view is the specialization
(`SmallDisc.view_origin`). So the case flag must be `push (X.P p).val (Y.sp.vecScale (S.twist p))`,
and away from the small disc the realized flag is the case flag. -/
def DiagramRealization.ofHorizontal (a : S.HorizontalData X Y D) (p : S.Pick) (l : S.Pool p)
    {G : ModuleFlag (★ℂ) I} (hG : G = push (X.P p).val (Y.sp.vecScale (S.twist p))) :
    DiagramRealization l Y G where
  good := a.good
  griff := a.horizontal
  u := X.P p
  reel := a.reel p l
  frame := a.sound.P p
  origin := by rw [SmallDisc.view_origin]; exact hG
  F z := by
    classical
    exact if h : InSmallDisc S.Soft z then push (X.P p).val (l.view Y h) else G
  view z h := by
    classical
    exact dite_eq_left h

/-- **The realization from the realization tree** (`Scale.Good.coat`): a Laurent flag realized by
`(mill S).LReal X Y D` is realized on every small disc of the scale, with the comparison frame
`X.P p`. -/
def DiagramRealization.ofLReal [Tangent.Current] (k : S.Good) (h : (mill S).LReal X Y D)
    (p : S.Pick) (l : S.Pool p) {G : ModuleFlag (★ℂ) I}
    (hG : G = push (X.P p).val (Y.sp.vecScale (S.twist p))) : DiagramRealization l Y G :=
  DiagramRealization.ofHorizontal (k.coat h) p l hG

/-- The comparison frame of `DiagramRealization.ofLReal` is the frame of the comparison family. -/
theorem DiagramRealization.ofLReal_u [Tangent.Current] (k : S.Good) (h : (mill S).LReal X Y D)
    (p : S.Pick) (l : S.Pool p) {G : ModuleFlag (★ℂ) I}
    (hG : G = push (X.P p).val (Y.sp.vecScale (S.twist p))) :
    (DiagramRealization.ofLReal k h p l hG).u = X.P p := rfl

/-- **The realization of a symbol** (`Scale.Symbol`, trmark 45–57): a symbol of `Y` is
realized on every small disc of the scale, with the comparison frame `X.P p`. The comparison
through zero is the grading compatibility `Symbol.painted`: the case flag is the quiescent
flag of the Hodge comparison `X.H p`. -/
def DiagramRealization.ofSymbol [FrameIx I] {w : ★ℤ} {x : S.PhaseSection (ixOf I)}
    (a : S.Symbol X Y D w x) (p : S.Pick) (l : S.Pool p) :
    DiagramRealization l Y (quiescent (X.H p)) :=
  DiagramRealization.ofHorizontal a.toHorizontalData p l (a.painted p).eq.symm

end Scale

end
end SectionConjecture.LogBound.SeedEstimates
