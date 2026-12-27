import SectionConjecture.LogBound.PlaneAnchor.RegularFraction
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveGraph
import SectionConjecture.LogBound.PlaneAnchor.GraphPairingUnit
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic

/-!
# The smooth projective weight-one coefficient

This file proves C2.8 of the curve construction for issue #2721, as specified in issue #3421. The
degree-one cohomology of a smooth projective family over a hall, in an integral marking and a de
Rham frame adapted to the Hodge filtration, gives a coefficient `Coeff H n` of weight one with the
given transport, period matrix, grades and connection. Its pairing identity
`Pᵀ * Q * P = 2π • J` holds without any growth hypothesis, and the coefficient is good as soon as
the period matrix is moderate.

The pairing comes from `projective_graph`, whose hypothesis on fractions is `regular_fraction`,
and is normalized by `graph_pairing_unit`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Regular

open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

/-- Keep the same transport, graded basis and period matrix. Give the pairing
identity before asking for growth so that it can be used to bound the inverse. -/
theorem smooth_coefficient [BettiMarkingLaws] {H : Hall} {n : Type}
    [DecidableEq n] [Fintype n] (X : SchFT H.A) [Smooth X.π] [IsProjective X.π]
    (m : Marking H n (Cell.single X) 1) (lat : m.Lattice)
    (d : Basis n H.A ((Cell.single X).HN 1))
    (P : Panel 2 H n) (hp : m.DefinesPeriodFrame d P)
    (r : n → ℤ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hf : ∀ s, (P.fiber s).F = MumfordTate.Spec.push (P.P s).val
      (IteratedPeriods.standardFiltration r)) :
    ∃ D : Coeff H n, D.toArithmeticSystem = P.toArithmeticSystem ∧
      D.P = P.P ∧ D.grade = r ∧ D.w = 1 ∧ D.omega = P.conn ∧
      D.c.val = 2 * (Real.pi : ℂ) ∧
      (∀ s, (D.P s).valᵀ * D.B.Q * (D.P s).val =
        D.c.val • D.J.val.map (H.eval s)) ∧
      (Moderate P.P → D.Good) := by
  have hsrc : Source (Cell.single X) := .single (.compact X)
  have := @GriffithsVariation.holds
  have hs : P.Sound := GriffithsVariation.sound hsrc.compatible hp
  have hh : P.Horizontal := GriffithsVariation.horizontal hsrc.compatible hp.toDefinesRail
  obtain ⟨B, J, glow, cmp⟩ := projective_graph X m d P hp (regular_fraction H)
  obtain ⟨b, j, c, polar, -, sign, hc, pol⟩ := graph_pairing_unit P hh B J glow cmp
  have hi := BettiMarkingLaws.integral hp.toDefinesArithmeticTransport lat
  refine ⟨{ P.toArithmeticSystem with
    w := 1, grade := r, P := P.P, B := b, J := j, c := c, omega := P.conn },
    rfl, rfl, rfl, rfl, rfl, hc, pol, fun hm => ?_⟩
  exact
    { P_eq := P.P_eq
      anti := fun s => (hf s).subst (motive := IteratedPeriods.Antipodal b 1) (polar.anti s)
      sign := sign
      pol := pol
      integral := hi.1
      bettiIntegral := hi.2
      fits := hs.conn
      -- all grades are `0` or `1`, so the strict inequality never holds
      griff := fun i k h => by
        have h' : r i < r k - 1 := h
        have := hr i
        have := hr k
        omega
      moderate := hm }

end SectionConjecture.LogBound.PlaneAnchor.Regular
