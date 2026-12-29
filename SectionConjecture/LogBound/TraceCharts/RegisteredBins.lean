import SectionConjecture.LogBound.TraceCharts.RawTable
import SectionConjecture.LogBound.TraceCharts.TicketFrame
import SectionConjecture.LogBound.SeedEstimates.TableCoordinates

/-!
# The ordered chart of the original ticket table

Use one source, representation, and auxiliary column family per occupied bin.
The chosen prices can vary with the ticket. Every copy of a bin uses the
slot embedding of the corresponding belt, including on the two active axes.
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

namespace IssuedBins

open SeedEstimates SeedEstimates.ArchSlice RootedSweep HodgeState PeriodCalibration

variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type}
    [∀ b, DecidableEq (ι₀ b)] [∀ b, Fintype (ι₀ b)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (x : ∀ b (g : Bin v.R b), Occupied v.p b g →
      a.BeltSource F levels b₀ ⟨Groups.FI.of (ι₀ b), g.r⟩)
    (cols : ∀ b (g : Bin v.R b) h,
      LetterTable ⟨Groups.FI.of (ι₀ b), g.r⟩
      (GL (F (x b g h).i).I (ZMod (2 ^ levels (x b g h).i))) (x b g h).l)

/-- Repetitions of a bin use its prescribed representation and shears.
The price and the raw ticket are still free. -/
def source (z : B₀ × Fin v.N) : a.BeltSource F levels b₀ (band ι₀ v.p z) :=
  BeltSource.atBand (band ι₀ v.p z) (x z.1 (v.p.bin z) ⟨z.2, rfl⟩)
    (cols z.1 (v.p.bin z) ⟨z.2, rfl⟩)

variable (δ : a.TicketShift F levels e₀ he₀) (σ₁ : qbar →+* ℂ)
    (e : Λ → ℕ+) (W : Λ → ℝ) (θ : Λ → Circle)
    (ψ : J₁ ↪ Λ) (ax : Bool ↪ Λ)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (paid : ∀ b g h, a.ShotPrice F levels e₀ he₀ u (x b g h).i h₀ (x b g h).hi
      L₁ π u₁ (e ∘ ψ) ℓ)
    (hs : W (ψ d₁.sigma) = ℓ.S true) (hc : W (ψ d₁.cusp) = ℓ.S false)
    {N₀ bound : ℕ} (Q : ∀ b, FrameCover (ι₀ b) N₀ bound)

/-- Keep the arithmetic wire before the change to the plan's finite order. -/
abbrev row (b : B₀) (g : Bin v.R b) (h : Occupied v.p b g) :
    Wire ⟨Groups.FI.of (ι₀ b), g.r⟩ ℓ σ₁ :=
  ((x b g h).translate (δ.raw u)).wire (paid b g h) σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)

variable (pt : ∀ b g h, TablePoint (Q b).G (row v x δ σ₁ e W θ ψ paid hs hc b g h))

local notation "table₀" =>
  TicketTable.atStart Q (Moving.p v) (row v x δ σ₁ e W θ ψ paid hs hc) pt

set_option maxHeartbeats 400000 in
omit [Fintype Λ] in
/-- The central frame retained on the table is the translate of the
original joint projection at this slot, at the full ledger level. -/
theorem start (b : B₀) (g : Bin v.R b) (h : Occupied v.p b g) :
    let y := x b g h
    ((a.line y.i).seedLevel (F y.i) (levels y.i)).push
      (y.g (y.pr 0) * δ.raw u y.i (y.pr 0)) (y.originalZero u h₀) =
      ((table₀).ticket b g h).central.1 :=
  ((x b g h).wire_zero_frame (paid b g h) σ₁ (W ∘ ψ) hs hc (θ ∘ ψ) δ).symm

local notation "src₀" =>
  fun z => BeltSource.translate (source v x cols z) (δ.raw u)
local notation "price₀" =>
  fun z => paid (Prod.fst z) (Plan.bin (Moving.p v) z) (Exists.intro (Prod.snd z) rfl)
local notation "read₀" =>
  beltRead v (src₀) (price₀) σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)
local notation "chart₀" =>
  beltChart v (src₀) σ₁ e W θ ψ ax hψ (price₀) hs hc

set_option maxHeartbeats 400000 in
omit [Fintype Λ] in
/-- All the rows of the ordered H reading and the chart of this very
reading are the ones on the ticket table. The comparison of the auxiliary
columns is required on this ticket, at the prescribed bin precision. -/
theorem on_table
    (down : ∀ b g h, (pt b g h).rows.down = (cols b g h).down)
    (pos : ∀ b g h, (pt b g h).rows.pos = (cols b g h).pos)
    (col : ∀ b g h i j, (pt b g h).rows.col i j = (cols b g h).col i j) :
    ∃ written : (read₀).moving.r = (table₀).rows,
      Nonempty ((table₀).OnChart written (chart₀)) := by
  have written : (read₀).moving.r = (table₀).rows := by
    funext z
    let b := z.1
    let g := v.p.bin z
    have h : Occupied v.p b g := ⟨z.2, rfl⟩
    exact (BeltSource.wire_atBand σ₁ (W ∘ ψ) hs hc (θ ∘ ψ) δ
      (band ι₀ v.p z) (x b g h) (cols b g h) (paid b g h)
      (Q b) (pt b g h) (down b g h) (pos b g h) (col b g h)).symm
  exact ⟨written, (table₀).shared_chart written (chart₀) ψ fun _ => HEq.rfl⟩

end IssuedBins
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
