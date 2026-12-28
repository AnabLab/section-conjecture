import SectionConjecture.LogBound.SeedEstimates.Puncture
import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import SectionConjecture.LogBound.SeedEstimates.FamilyFrames
import SectionConjecture.LogBound.JointPlan.Centres.RawBlocks

/-!
# The ordinary root on a window with a fixed change of Betti coordinates

Part 4 of #2721, trmark 7–18, 49–58, 95–161 and Addendum, Proposition `prop:moving`.
A window belongs to one specific plan before specialization. Its moving family need
only match the analytic continuation off zero. The display may adapt the bases of
the moving and scalar sums on the full list before restriction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push pull std Shows Fits)
open SectionConjecture.LogBound.JointPlan.Centres
open Filter Topology

variable {R P ι : Type} [CommRing R] [Tangent.Current]
variable [Finite ι] {D : Bare R P ι}
    {d : Plan D.φ D.root.n D.root.shot D.root.flag}

/-- The window includes the chosen paths in its marks. The two sides may use
different windows. The fixed change b acts on Betti rows after the numbering. -/
structure Bare.Window (D : Bare R P ι) (d : Plan D.φ D.root.n D.root.shot D.root.flag) where
  m : ℕ
  order : Fin m ≃ D.root.n.α
  b : GL D.root.n ℂ
  W : Set P
  deg : Fin m → ℤ
  r : ℝ
  C : ℝ
  hr : 0 < r
  hC : 0 ≤ C
  F : P → ℂ → Tape ℂ (Fin m)
  Ψ : P → ℂ → Matrix (Fin m) (Fin m) ℂ
  bounds : FrameFamilyBounds W deg Ψ r C
  shows : ∀ p ∈ W, ∀ z, z ≠ 0 → ‖z‖ < r → Shows (F p z) deg (Ψ p z)
  branch : ∀ p ∈ W, ∃ G, Puncture p d G ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), G z = push (MatrixApprox.basisMap ℂ order) (F p z)
  N : ℕ
  hodge : ∀ p ∈ W, Fits N (D.root.shot p).M.F

namespace Bare.Window

variable (w : D.Window d)

/-- One fixed map from numbered Betti coordinates to table coordinates. -/
def change : Matrix D.root.n (Fin w.m) ℂ :=
  w.b.val * MatrixApprox.basisMap ℂ w.order

/-- Specialization of the ordered root before the final
restriction and quotient. The value F p 0 is never used. -/
def Specializes : Prop :=
  ∀ p ∈ w.W, Antitone (D.atZero p) ∧
    push (D.root.shot p).P.val (D.atZero p) =
      push (MatrixApprox.basisMap ℂ w.order) (push (w.Ψ p 0) (std w.deg))

open SectionConjecture.LogBound.JointPlan.Centres.WireSide
open SectionConjecture.LogBound.JointPlan.Centres.Restriction

/-- The ordinary maker can install these two bases literally and change to the
display matrices by the four triangular tests in Presents. The scalar bases are free.
This check has no Laurent specialization, tape identity or section test as a premise. -/
def Source {I X O : FI} {h t r : ℕ} (p : P)
    (M : WireSide.Matrices D.root.n I X O h t r) : Prop :=
  p ∈ w.W ∧ ∃ (Q : BlockBases (systems D.root.n h t r I X O)) (g : GL D.root.n ℂ),
    Q.Presents M ∧ Q.moving.degree = w.deg ∘ w.order.symm ∧
    Q.moving.mat = (w.change * w.Ψ p 0).submatrix id w.order.symm ∧
    DiagonalGrading (D.root.shot p).H g Q.dormantMoving.degree ∧
    Q.dormantMoving.mat = w.b.val * g.val

/-- Ordinary identities in the raw moving blocks, for any nomination on M.
The last conjunct is the exact premise of AnalyticFrame.of_saturated_family. -/
def Ordinary (p : P) (eA eD : Tape ℂ D.root.n) : Prop :=
  p ∈ w.W ∧ Antitone (D.atZero p) ∧
  eA = push (w.b.val * (D.root.shot p).P.val) (D.atZero p) ∧
  eD = push w.b.val (quiescent (D.root.shot p).H) ∧
  push w.change (push (w.Ψ p 0) (std w.deg)) = eA ∧
  ∀ j x, x ∈ pull w.change eA j ↔
    ∃ u : ℂ → Fin w.m → ℂ, AnalyticAt ℂ u 0 ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), u z ∈ w.F p z j) ∧ u 0 = x

/-- The moving parts of a literal preliminary display can be chosen before adaptation.
The general display still needs the triangular tests against the actual table. -/
def MakeSource : Prop :=
  ∀ {I X O : FI} {h t r : ℕ} (p : P), p ∈ w.W →
    ∀ (A G : BlockFrame (LongScalar (systems D.root.n h t r I X O)))
      (moving : D.root.n.α → ℝ) (allowance : ℝ),
    ∃ Q : BlockBases (systems D.root.n h t r I X O),
      Q.scalar = A ∧ Q.dormantScalar = G ∧
      w.Source p (Q.matrices moving allowance)

/-- The ordinary source comparison at every retained lift. -/
def SourceGoal : Prop :=
  D.Exhibits d → w.MakeSource ∧ w.Specializes ∧
  ∀ {I X O : FI} {h t r : ℕ} (p : P) (M : WireSide.Matrices D.root.n I X O h t r),
    w.Source p M → ∀ q : WireSide.RawBlocks M, w.Ordinary p q.activeMoving q.dormantMoving

end Bare.Window
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
