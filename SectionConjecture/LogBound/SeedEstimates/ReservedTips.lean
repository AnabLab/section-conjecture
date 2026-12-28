import SectionConjecture.LogBound.SeedEstimates.FixedPattern

/-!
# The walks of a reserved reading, and their tips

Trmark 189–220 (#2120, the H certificate). A proof of `OnReserved` chooses,
at every pair of angles, a walk, a marking and a sample at every tip. Keep
exactly these choices as a `ReservedPick`, so that the tips of
`TicketTable.FixedPattern` are read on the very walks of `OnReserved`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {w : Wire b ℓ σ}
    {u : w.Letters} {wet : w.Wet}
    {J : Type} {T : J → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) b.n}
    {Z : J → Type} {c : ∀ j, ShearRoutes (B j).gen (Z j)}
    {E : ∀ j, ArchChart (B j)} {v : Spin → Smooth b.n} {τ : Spin → Equiv.Perm b.X}
    {V : ∀ j, Set (T j)} {Ddet : ℕ} {D₀ r : ℝ}

/-- The walks and markings chosen by a proof of `OnReserved`, at every pair
of angles. -/
def ReservedPick.ofReserved (h : u.OnReserved wet (B := B) (c := c) E v τ V Ddet D₀ r) :
    ReservedPick w where
  J := J
  T := T
  P := P
  B := B
  Z := Z
  c := c
  wet := wet
  τ x θ := τ (pair x θ)
  j x θ := (h x θ).choose
  y x θ := (h x θ).choose_spec.choose
  o x θ := (h x θ).choose_spec.choose_spec.choose_spec.choose
  s x θ := (h x θ).choose_spec.choose_spec.choose_spec.choose_spec.choose
  m x θ := (h x θ).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- **The tips of a reserved reading.** On the walks chosen by a proof of
`OnReserved`, every tip reads the issued row in the translated frame. -/
theorem ReservedPick.atTips_ofReserved
    (h : u.OnReserved wet (B := B) (c := c) E v τ V Ddet D₀ r) (x θ : Circle) :
    u.AtTips (ReservedPick.ofReserved h).wet ((ReservedPick.ofReserved h).s x θ)
      ((ReservedPick.ofReserved h).m x θ) ((ReservedPick.ofReserved h).τ x θ)
      ((ReservedPick.ofReserved h).o x θ) x :=
  (h x θ).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
