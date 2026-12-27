import SectionConjecture.LogBound.PlaneAnchor.SectionPanel
import SectionConjecture.LogBound.PlaneAnchor.LimitConnection

/-!
# Using the section panel over the whole face
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Matrix.Norms.Elementwise Kronecker

variable [Current] {S D W U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {E : Edge D.A U.A} {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U}
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : D.Mark → LinkFrame n}

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "φ" => algebraMap ℚ ℂ

open LimitColumns LimitFrame
open scoped KaehlerDifferential

variable {C : Continuation F} {d : n → ℤ} {T : ArithmeticSystem 2 S n}
    {M : ∀ s, PlaneFiber C (ι.lift s) d} (Y : SectionPanel C ι T M)

omit [Current] in
/-- Horizontality of the marked regular Hom matrix suffices for soundness
of the quotient, with a constant Betti projection on every plot. -/
theorem SectionPanel.sound (law : ProjectionLaw n) (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1)
    {ω : Matrix n n Ω[S.A⁄ℚ]}
    (hu : LimitConnection.Tangential
      (fun s => (F (ι.lift s)).continued ⊗ₖ C.V.invᵀ) ω) : Y.Y.Sound := by
  apply LimitConnection.sound (q := projection (C.N.map φ)
    (fun i => (C.j i : ℂ)) (fun i => (C.k i : ℂ)) (C.a : ℂ)) hu _ hd Y.flag
  intro s
  exact (Y.period s).trans (congrArg (fun r => r * put ℂ n 1) (C.value law (ι.lift s)))

/-- Pull the section panel to the full face. The sole comparison of
regular values is on the continued plane matrices. -/
def SectionPanel.face (law : ProjectionLaw n) (π : Pass D S)
    (same : ∀ u, (F (ι.lift (π.lift u))).continued = (F u).continued)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ 1)
    (hw : ∀ u i,
      (LimitWeight.weight (((F u).D.val - 1).map φ).mulVecLin i).map
        ((F u).g.val.map φ).mulVecLin = LimitWeight.weight (C.N.map φ).mulVecLin i)
    (R : Matrix n n D.A) (b : D.A) (c : ℂ) (hc : c ≠ 0)
    (res : ∀ u, (F u).Residues (R.map (D.eval u)) (D.eval u b) c) :
    Face (Y.Y.pull π) F where
  R := R
  b := b
  d := d
  grades := hd
  flag := fun u => Y.flag (π.lift u)
  weight := by
    intro u i
    rw [hw u i]
    change _ ≤ (Y.Y.fiber (π.lift u)).W i
    rw [Y.weight]
  period := by
    intro u
    rw [Panel.pull_P, Y.period, C.value law, C.value law u, same u]
  scale := c
  ne := hc
  plane u := (res u).plane
  legendre u := (res u).legendre

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
