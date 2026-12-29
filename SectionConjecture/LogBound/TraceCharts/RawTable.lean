import SectionConjecture.LogBound.TraceCharts.SeedShotFamily
import SectionConjecture.LogBound.SeedEstimates.LedgerTickets

/-!
# Issued table points on the translated seed wires

Place the table at the actual projection of the seed ticket. A closed walk
returns to the same marking because both the raw vertex and the two deck
changes are indexed by the named vertex. The original coordinate level is
kept until the columns are projected to the occupied bin.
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

open SeedEstimates SeedEstimates.ArchSlice
open RootedSweep MarkedSystems HodgeState PeriodCalibration

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {K₀ : Region}
    (x : a.BeltSource F levels b₀ ⟨Groups.FI.of I₀, K₀⟩)
    (a₁ : a.ShotPrice F levels e₀ he₀ u x.i h₀ x.hi L₁ π u₁ e₁ ℓ)
    (σ₁ : qbar →+* ℂ)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle) (δ : a.TicketShift F levels e₀ he₀)

local notation "wire₀" =>
  BeltSource.wire (BeltSource.translate x (δ.raw u)) a₁ σ₁ depth hs₁ hc₁ phase

set_option maxHeartbeats 400000 in
/-- The same named vertex on this wire always carries the same frame. -/
theorem same_vertex (i j : Fin (x.l + 1)) (same : x.pr i = x.pr j) :
    ((wire₀).γ i).1 = ((wire₀).γ j).1 := by
  have hv : a.SameReadings F levels e₀ he₀ u u := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have read := (a.sampledWire_values F levels e₀ he₀ u x.i h₀ x.hi x.pr
    (x.translate (δ.raw u)).g L₁ π u₁ a₁.ink a₁.lit e₁ a₁.change a₁.lifts a₁.degree
    a₁.slots a₁.fits σ₁ a₁.ramification depth hs₁ hc₁ phase x.jets x.act x.sh
    u hv π rfl (fun _ => 0) 0).2
  refine (read i).trans (Eq.trans ?_ (read j).symm)
  exact congrArg (fun v => ((a.line x.i).seedLevel (F x.i) (levels x.i)).push
    ((x.translate (δ.raw u)).g v)
    ((a.line x.i).seedSampledVertex (he₀ x.i) v h₀ x.hi
      (AtOrder.base a F levels e₀ he₀ u)
      (AtOrder.point a F levels e₀ he₀ u ⟨x.i, v⟩)).1) same

variable {N₀ bound : ℕ} (Q : FrameCover I₀ N₀ bound)

local notation "seed₀" => SeedLines.line a x.i

set_option maxHeartbeats 400000 in
/-- Read one closed walk at the ticket's actual level and take the
arithmetic point by restriction along the prescribed level comparison. -/
def tablePoint
    (table : TableLevel (wire₀).M Q.C (Q.G.levels (levels x.i)))
    (size : K₀.len ≤ levels x.i) (pos : I₀ ↪ Fin x.l)
    (tip : ∀ i, (pos i).succ ≠ Fin.last x.l)
    (aux : ∀ i, table.base ((seed₀).M.centre (x.pr (pos i).succ)) = Q.C.aux)
    (start : (seed₀).M.centre (x.pr 0) = (seed₀).M.cusp)
    (middle : ∀ j, j ≠ 0 → j ≠ Fin.last x.l →
      (seed₀).M.centre (x.pr j) ∉ (seed₀).M.line.holes)
    (back : x.pr (Fin.last x.l) = x.pr 0)
    (cusp : table.base (seed₀).M.cusp = 0) :
    TablePoint Q.G (wire₀) := by
  have arc (j : Fin (x.l + 1)) :
      (wire₀).r.arc j =
        if (seed₀).M.centre (x.pr j) ∈ (seed₀).M.line.holes then Polynomial.X else 0 := rfl
  have away (j) (hj : j ≠ 0) (hl : j ≠ Fin.last x.l) : (wire₀).r.arc j = 0 :=
    (arc j).trans (ite_eq_right (middle j hj hl))
  refine ⟨(wire₀).M.q.comp table.base.symm.toRingHom, levels x.i, table, size, pos,
    fun i => away _ (Fin.succ_ne_zero _) (tip i), table.centre _ rfl, aux, start, ?_,
    away, x.same_vertex a₁ σ₁ depth hs₁ hc₁ phase δ _ _ back, (seed₀).cusp_mem, cusp⟩
  exact (arc 0).trans (ite_eq_left (start.symm ▸ (seed₀).cusp_mem))

/-- Fix the representation and shears on the plan before reading a ticket.
The same table can be used on every raw marking of the normalized walk. -/
def withLetters (r : LetterTable ⟨Groups.FI.of I₀, K₀⟩
    (GL (F x.i).I (ZMod (2 ^ levels x.i))) x.l) :
    a.BeltSource F levels b₀ ⟨Groups.FI.of I₀, K₀⟩ :=
  { x with act := r.action, sh := r.shear }

set_option maxHeartbeats 400000 in
/-- Equality of the reduced column at each tip, with the original reduction
and position, suffices to identify the issued wire. The mark and price stay
on the given ticket. -/
theorem write_on_ticket
    (r : LetterTable ⟨Groups.FI.of I₀, K₀⟩
      (GL (F x.i).I (ZMod (2 ^ levels x.i))) x.l)
    (t : TablePoint Q.G (wire₀))
    (down : t.rows.down = r.down) (pos : t.rows.pos = r.pos)
    (col : ∀ i j, t.rows.col i j = r.col i j) :
    LetterTable.write (wire₀) t.rows =
      ((x.withLetters r).translate (δ.raw u)).wire a₁ σ₁ depth hs₁ hc₁ phase := by
  have equal : t.rows = r := by
    exact (congrArg₂ (fun d p => LetterTable.mk d p t.rows.col) down pos).trans
      (congrArg (LetterTable.mk r.down r.pos) (funext fun i => funext (col i)))
  rw [equal]
  rfl

section Band

variable (b : TensorBand) [de : DecidableEq b.n] [fi : Fintype b.n]
    (y : a.BeltSource F levels b₀ ⟨Groups.FI.of b.n, b.R⟩)
    (r : LetterTable ⟨Groups.FI.of b.n, b.R⟩
      (GL (F y.i).I (ZMod (2 ^ levels y.i))) y.l)

/-- Install the same columns on the enumeration fixed by the plan. -/
def atBand : a.BeltSource F levels b₀ b :=
  let t : LetterTable b (GL (F y.i).I (ZMod (2 ^ levels y.i))) y.l := by
    cases Subsingleton.elim b.I.dec de
    cases Subsingleton.elim b.I.fin fi
    exact r
  ⟨y.i, y.hi, y.v, y.q, y.l, y.pr, y.g, y.jets, t.action, t.shear⟩

variable (cost : a.ShotPrice F levels e₀ he₀ u y.i h₀ y.hi L₁ π u₁ e₁ ℓ)

local notation "bandWire" =>
  BeltSource.wire (BeltSource.translate y (δ.raw u)) cost σ₁ depth hs₁ hc₁ phase

set_option maxHeartbeats 400000 in
/-- The slot in the ticket table is precisely the ordered shot.
The only transport is between finite enumerations of the same ports. -/
theorem wire_atBand
    (page : FrameCover b.n N₀ bound)
    (t : TablePoint page.G (bandWire))
    (down : t.rows.down = r.down) (pos : t.rows.pos = r.pos)
    (col : ∀ i j, t.rows.col i j = r.col i j) :
    (wireOnBand b (LetterTable.write (bandWire) t.rows)
      (LetterTable.letters (bandWire) t.rows)).1 =
      ((atBand b y r).translate (δ.raw u)).wire cost σ₁ depth hs₁ hc₁ phase := by
  cases Subsingleton.elim b.I.dec de
  cases Subsingleton.elim b.I.fin fi
  exact y.write_on_ticket cost σ₁ depth hs₁ hc₁ phase δ page r t down pos col

end Band

end BeltSource
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end


noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Matrix RootedSweep MarkedSystems
open scoped Grid Alphabet

variable {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}

namespace Wire.Ticket

variable {b : TensorBand} (w : Wire b ℓ σ)

/-- Use the actual translated zero vertex as the opening frame.
This construction precedes the embedding and the chart choice. -/
def atStart (centre : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X) :
    Ticket w where
  central := ⟨(w.γ 0).1, (isVertex_iff_isMixed w.M w.U _).mp
    ((congrArg₂ (fun x t => IsVertex w.M w.U x t (w.γ 0).1) centre arc).mp (w.γ 0).2)⟩
  step := 1
  carries := Torsor.push_one _ _

end Wire.Ticket

namespace TicketTable

variable {B : Type}
    {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n N bound : ℕ}
    (F : ∀ b, FrameCover (ι b) N bound) (p : Plan R n)
    (w : ∀ b (g : Bin R b), Occupied p b g → Wire ⟨Groups.FI.of (ι b), g.r⟩ ℓ σ)
    (t : ∀ b g h, TablePoint (F b).G (w b g h))

/-- One actual wire per occupied bin, with the initial ticket and
all its table columns retained at their original positions. -/
def atStart : TicketTable F p ℓ σ where
  wire := w
  point := t
  ticket b g h := Wire.Ticket.atStart (LetterTable.write (w b g h) (t b g h).rows)
    (t b g h).centre (t b g h).arc

/-- Register the frame system and level, before any reduction to a bin. -/
theorem atStart_over {S : Type} {hall : S → MarkedSystems.Hall}
    (frames : ∀ s, SeedFrames (hall s)) (levels : S → ℕ) (line : B → S)
    (source : ∀ b, (⟨(F b).C.W, (F b).toSeedFrames⟩ : Σ H, SeedFrames H) =
      ⟨hall (line b), frames (line b)⟩)
    (height : ∀ b g h, (t b g h).n = levels (line b)) :
    (atStart F p w t).Over frames levels line :=
  fun b => ⟨source b, height b⟩

end TicketTable
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
end
