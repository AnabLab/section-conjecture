import SectionConjecture.LogBound.TraceCharts.SeedShotFamily
import SectionConjecture.LogBound.SeedEstimates.LetterTable
import SectionConjecture.LogBound.SeedEstimates.SeedTicket

/-!
# The original joint frame of an issued H ticket

Trmark 188–211 and 298–332. Read the zero vertex at the algebraic issue,
before any passive displacement. Track both deck translations and the
terminal ticket at the original level, before reducing to the bin.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Arith LocalSplitting FullRows Specialize EndpointBase

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring

local notation "xb" => AtOrder.base a F levels e₀ he₀
variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ} {b₀ : ℕ}
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)

local notation "U₀" => SeedLine.seedCoords (a.line i) (F i) b₀
local notation "X₀" => SeedLine.spread (a.line i) (SeedFrames.level (F i) b₀)

open Receiver
open SeedEstimates.ArchSlice (Wire)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

open SeedEstimates.ArchSlice (HRead Moving issuedWire_onAxes)
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {a F levels e₀ he₀ u h₀ L₁ π u₁}
    {ℓ : PrescribedBranch ℂ} {e₁ : J₁ → ℕ+}

namespace BeltSource

variable {D₀ : TensorBand} (x : a.BeltSource F levels b₀ D₀)
    (a₁ : a.ShotPrice F levels e₀ he₀ u x.i h₀ x.hi L₁ π u₁ e₁ ℓ)
    (σ₁ : qbar →+* ℂ)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle)


open SeedEstimates.ArchSlice (LetterTable)

/-- Project the original joint point into this vertex of this seed.
Both the level and its frame system are those of the ledger. -/
def originalZero (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) (h₀ : 1 ≤ b₀) :
    ((a.line x.i).seedLevel (F x.i) (levels x.i)).A →+*
      Puiseux ((a.line x.i).seedCoords (F x.i) b₀).Var qbar :=
  ((a.line x.i).seedSampledVertex (he₀ x.i) (x.pr 0) h₀ x.hi
    (AtOrder.base a F levels e₀ he₀ u)
    (AtOrder.point a F levels e₀ he₀ u ⟨x.i, x.pr 0⟩)).1

variable (δ : a.TicketShift F levels e₀ he₀)

local notation "frame₀" => SeedLine.seedLevel (a.line x.i) (F x.i) (levels x.i)
local notation "turn₀" => x.g (x.pr 0) * δ.raw u x.i (x.pr 0)
local notation "wire₀" =>
  BeltSource.wire (BeltSource.translate x (δ.raw u)) a₁ σ₁ depth hs₁ hc₁ phase

set_option maxHeartbeats 400000 in
/-- The issued wire uses the original frame, normalized and then translated
by the prescribed shot. No analytic chart change occurs in this equality. -/
theorem wire_zero_frame :
    ((wire₀).γ 0).1 = (frame₀).push (turn₀) (x.originalZero u h₀) := by
  have same : a.SameReadings F levels e₀ he₀ u u :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  exact (a.sampledWire_values F levels e₀ he₀ u x.i h₀ x.hi x.pr
    (x.translate (δ.raw u)).g L₁ π u₁ a₁.ink a₁.lit e₁ a₁.change a₁.lifts a₁.degree
    a₁.slots a₁.fits σ₁ a₁.ramification depth hs₁ hc₁ phase x.jets x.act x.sh
    u same π rfl (fun _ => 0) 0).2 0

set_option maxHeartbeats 400000 in
/-- Use the ticket on the written wire. Its step carries the actual zero
marking of that wire, even when the same frame occurs in several bins. -/
theorem ticket_zero_frame (cols : LetterTable D₀ (wire₀).M.G (wire₀).r.n)
    (ticket : Wire.Ticket (LetterTable.write (wire₀) cols)) :
    (frame₀).push ((show GL (F x.i).I (ZMod (2 ^ levels x.i)) from ticket.step) * (turn₀))
      (x.originalZero u h₀) = ticket.central.1 := by
  rw [Torsor.push_mul, ← x.wire_zero_frame a₁ σ₁ depth hs₁ hc₁ phase δ]
  exact ticket.carries

/-- Rebase invariance is on the original marking, before the normalization. -/
theorem originalZero_eq {v : AtOrder.joint a F levels e₀ he₀ →+* qbar}
    (same : a.SameReadings F levels e₀ he₀ u v) :
    x.originalZero u h₀ = x.originalZero v h₀ :=
  (a.line x.i).seedVertex_eq (he₀ x.i) (x.pr 0) h₀ x.hi
    (AtOrder.point a F levels e₀ he₀ u ⟨x.i, x.pr 0⟩)
    (AtOrder.point a F levels e₀ he₀ v ⟨x.i, x.pr 0⟩)
    (same.1 x.i) (same.2 x.i (x.pr 0))

private theorem mixed_before {S : Bottom} (M : MarkedChart S) (U : Coords S)
    (m : M.F.A →+* Puiseux U.Var qbar) (g : M.G)
    (h : M.IsMixed U (M.F.push g m)) : M.IsMixed U m := by
  have h' := ((isVertex_iff_isMixed M U _).mpr h).push g⁻¹
  rw [← Torsor.push_mul, inv_mul_cancel, Torsor.push_one] at h'
  exact (isVertex_iff_isMixed M U _).mp h'

set_option maxHeartbeats 400000 in
/-- The original vertex is a frame over the mixed centre because it is
carried to the ticket's central frame by the specified group element. -/
theorem originalZero_mixed (cols : LetterTable D₀ (wire₀).M.G (wire₀).r.n)
    (ticket : Wire.Ticket (LetterTable.write (wire₀) cols)) :
    (wire₀).M.IsMixed (wire₀).U (x.originalZero u h₀) := by
  let step : GL (F x.i).I (ZMod (2 ^ levels x.i)) := ticket.step
  refine mixed_before (wire₀).M (wire₀).U (x.originalZero u h₀) (step * (turn₀)) ?_
  have eq : (wire₀).M.F.push (step * (turn₀)) (x.originalZero u h₀) = ticket.central.1 :=
    x.ticket_zero_frame a₁ σ₁ depth hs₁ hc₁ phase δ cols ticket
  exact (congrArg ((wire₀).M.IsMixed (wire₀).U) eq).mpr ticket.central.2

set_option maxHeartbeats 400000 in
/-- The zero-vertex input of the fixed pattern on the actual table. Apply the
shot's translation to the prescribed central frame at the same vertex. -/
theorem start_on_pattern {Y₀ : Type} {shear : Fin (x.l + 1) → Equiv.Perm Y₀}
    (cols : LetterTable D₀ (wire₀).M.G (wire₀).r.n)
    (ticket : Wire.Ticket (LetterTable.write (wire₀) cols))
    {central : (frame₀).A →+* Puiseux ((a.line x.i).seedCoords (F x.i) b₀).Var qbar}
    (start : (a.sampledRoute F levels e₀ he₀ u x.i h₀ x.hi x.pr
      (δ.raw u x.i) shear 0).1 = central)
    (atTicket : (frame₀).push (x.g (x.pr 0)) central = ticket.central.1) :
    ((wire₀).γ 0).1 = ticket.central.1 :=
  (x.wire_zero_frame a₁ σ₁ depth hs₁ hc₁ phase δ).trans
    ((Torsor.push_mul ..).trans
      ((congrArg ((frame₀).push (x.g (x.pr 0))) start).trans atTicket))

end BeltSource
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
