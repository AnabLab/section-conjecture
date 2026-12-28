import SectionConjecture.LogBound.SeedEstimates.TranslatedTorusPair
import SectionConjecture.LogBound.AbelianPanel.IntegralFlags

/-!
# A local determination of the sampled arc

A local standard panel gives the sampled Lie row and changes both Betti
flags by the same integral substitution. The main logarithm in the path
pair is independent of this choice.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open AbelianPanel (base)
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open Groups PeriodBounds MarkedSystems FormalFlags GeometricFamilies
open AGp Cell Module Matrix PeriodFlags JointPlan.Centres
open JointPlan.Centres.PeriodMarking TorusSamples
open JointPlan.Centres.Restriction.Basis (quotientGL)
open FlagInterpolation (push)

variable {H J : Hall} {h d R : ℕ} {G : AGp (Sp H.E)} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))} [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)}

/-- One choice at one lift. Only the last marked point enters the comparison. -/
def ArcSheet (R : ℕ) (A : AbelianPanel.Standard E Z m.betti L)
    (V : Panel 2 H (Request h d)) (W : Panel 2 H (Request h (R - 1)))
    (r : Pass J H) (v : EmbeddingReturn J) (z₀ : Fin h → ℤ) (ℓ : Fin h → ℂ) : Prop :=
  ∃ (L' : C(H.Mark, E.total.Lie (base H))) (A' : AbelianPanel.Standard E Z m.betti L')
    (V' : Panel 2 H (Request h d)),
    A'.b = A.b ∧ A'.Ω = A.Ω ∧ A'.support = A.support ∧
    PolynomialPower A'.F.P d V' ∧
    (extendBasis (base H) A.b).equivFun (L' (r.lift v.y)) = ℓ ∧
    let B := quotientGL R (translateGL d z₀)
    let U := (tilt (jetSum (R := R) V W) R).pull r
    let U' := (tilt (jetSum (R := R) V' W) R).pull r
    (∀ F : ModuleFlag ℂ (Ix h d R),
      push B.val (push (U.P v.y).val F) = push (U'.P v.y).val F) ∧
    push B.val (quiescent (v.shot U).H) = quiescent (v.shot U').H

set_option maxHeartbeats 400000 in
/-- The sampled flag and the omitted-step test use the original inverse
periods. The first logarithm x is unrestricted, since only the true
component of the integral path pair is used here. -/
theorem ArcSheet.arc_flags (A : AbelianPanel.Standard E Z m.betti L)
    {L' : C(H.Mark, E.total.Lie (base H))} (A' : AbelianPanel.Standard E Z m.betti L')
    {V' : Panel 2 H (Request h d)} (eb : A'.b = A.b) (eΩ : A'.Ω = A.Ω)
    (es : A'.support = A.support) (left' : PolynomialPower A'.F.P d V')
    (w : H.Mark) (ℓ : Fin h → ℂ) (row : (extendBasis (base H) A.b).equivFun (L' w) = ℓ)
    (e : Even h) (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ))
    (adapt : ∀ t j, (extendBasis (base H) A.b).repr t (holomorphic e j) = π (E.p.d (base H) t) j)
    (av : G.AbVar) (hm : m.Integral) (support : A.support = {i : Fin h | i.val < h / 2})
    (x y : G.Lie (base H)) (lower : Bool → Fin h → ℂ) (n : ℕ) (hn : n ≠ 0)
    (torsion : n • G.exp (base H) y = 0) :
    let paths := AbelianPanel.integralPaths m hm π x y lower n hn torsion
    let arc := (paths.marking e true).translate ((A.Ω⁻¹).valᵀ *ᵥ ℓ)
    (A'.F.P.P w).val = Matrix.fromBlocks 1 (Matrix.of fun _ j => ℓ j) 0 A.Ω.val ∧
    (V'.fiber w).F = (arc.coefficients d).mhs.F ∧
    (Reserved.atOrigin arc ↔ ∀ j : Fin h, j.val < h / 2 → ℓ j = 0) := by
  intro paths arc
  have adapt' (t) (j) : (extendBasis (base H) A'.b).repr t (holomorphic e j) =
      π (E.p.d (base H) t) j := by rw [eb, adapt]
  obtain ⟨_, _, atArc⟩ := A'.integral_flags e π adapt' av hm (es.trans support) left'
    w y lower n hn torsion
  have hrow : (extendBasis (base H) A'.b).equivFun (L' w) = ℓ := by rw [eb, row]
  constructor
  · rw [A'.row, eΩ]
    exact congrArg (fun f : Fin h → ℂ =>
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun (_ : Unit) j => f j) 0 A.Ω.val)
      hrow
  · have test := atArc w
    dsimp only at test
    rw [eΩ, hrow] at test
    exact test

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
