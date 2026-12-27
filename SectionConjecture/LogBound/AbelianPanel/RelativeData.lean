import SectionConjecture.LogBound.AbelianPanel.Level

/-!
# Restricting the abelian panel to the common Kummer open

For #2719 and #2721. The logarithms are anchored on a principal
restriction of the original Hall. On that restriction the detector
argument only needs the panel, its estimates and its two filtrations.
All of these use the original coordinates.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module OAI.AlgebraicGeometry.ZilberPink

namespace SectionConjecture.LogBound.AbelianPanel

/-- The inputs from the relative panel used in the simultaneous
realization of the generators on a common open. -/
structure RelativeData (S : Hall) (ι : Type) [Fintype ι] [DecidableEq ι] where
  P : Panel 2 S (Unit ⊕ ι)
  sound : P.Sound
  regular : Coefficients.Moderate P.P
  support : Set ι
  weight : ∀ v p, (P.fiber v).W p = std (-relativeWeight) (-p)
  filtration : ∀ v, (P.fiber v).F = push (P.P v).val (std (relativeGrade support))

variable {H S : Hall} {G : AGp (Sp H.E)} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι] {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {L : C(H.Mark, E.total.Lie (base H))}

/-- The original chart is a special case, with both filtrations in
the coordinates of the standard panel. -/
def Standard.asRelative (A : Standard E Z a L) : RelativeData H ι where
  P := A.F.P
  sound := A.F.sound
  regular := A.regular
  support := A.support
  weight := A.weight
  filtration := A.filtration

/-- Restrict without making any further choice of logarithm or basis. -/
def Standard.onPass (A : Standard E Z a L) (p : Pass S H) : RelativeData S ι where
  P := A.F.P.pull p
  sound := A.F.sound.pull p
  regular := Coefficients.Moderate.pull A.regular p
  support := A.support
  weight v := A.weight (p.lift v)
  filtration v := A.filtration (p.lift v)

end SectionConjecture.LogBound.AbelianPanel
