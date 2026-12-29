import SectionConjecture.LogBound.TraceCharts.SeedRoute
import SectionConjecture.LogBound.SeedEstimates.LedgerTickets
import SectionConjecture.LogBound.SeedEstimates.OpeningTicket

/-!
# The original joint sheet of an ordinary ticket

Trmark 188–220, 370–395 and trchoice 407–421. An entry keeps the
actual route and every vertex of its mark in the full level torsor.
The original sheet supplies the unshifted cusp marking before either
the wire translation or the ticket step. All occupied bins are read
at the same point of the joint marking algebra.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open VolumeComparison Puiseux MovingGates
open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport


open SeedEstimates SeedEstimates.ArchSlice SeedEstimates.RootedSweep
open Matrix
open HodgeBounds.PuiseuxBounds (Room)
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open SeedEstimates.HodgeState ArchSlice.Wire.Letters
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport.PeriodCalibration SeedEstimates.CircleSeed.GeometricTree.Ordinary
open scoped Grid Alphabet

local instance receiptRouteDigit : Digit := ⟨2, Nat.prime_two⟩

/-- The route, full markings and the two endpoints of the comparison.
Keep the dependent data together, so identifying the starting frame
also identifies its coefficient ring and the actual marked chart. -/
structure IssuedRoute where
  bottom : Bottom
  coords : Coords bottom
  chart : MarkedChart bottom
  path : Route bottom Unit
  marks : path.Markings chart coords
  before : chart.F.A →+* Puiseux coords.Var qbar
  step : chart.G
  after : chart.F.A →+* Puiseux coords.Var qbar

namespace SeedLines

variable [IsAlgClosed k]

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]


local notation "xb" => AtOrder.base (Ω := qbar) a F levels e₀ he₀
local notation "levelAt" i => SeedLine.seedLevel (a.line i) (F i) (levels i)


variable (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)

set_option maxHeartbeats 400000 in
/-- The algebraic route at one occurrence of a moving seed. Repeated
vertices use the same projection of `u` and the same translation. -/
def onSheet (i : S) (hi : 1 ≤ levels i)
    {l : ℕ} (pr : Fin (l + 1) → J i)
    (g : J i → GL (F i).I (ZMod (2 ^ levels i)))
    (step : GL (F i).I (ZMod (2 ^ levels i))) : IssuedRoute where
  bottom := (a.line i).M.D.bottom (a.line i).M.line (a.line i).M.cusp ((F i).level 1)
  coords := (a.line i).seedCoords (F i) 1
  chart := (a.line i).seedMarked (F := F i) (b := levels i) (e := e₀) (he₀ i) le_rfl hi ((xb u).comp (a.coverBase i))
  path := ((a.line i).spread ((F i).level 1)).route pr (fun _ => Equiv.refl Unit)
  marks := a.sampledRoute F levels e₀ he₀ u i le_rfl hi pr g (fun _ => Equiv.refl Unit)
  before := ((a.line i).seedSampledVertex (F := F i) (b := levels i) (e := e₀) (he₀ i) (pr 0) le_rfl hi (xb u)
    (AtOrder.point (Ω := qbar) a F levels e₀ he₀ u ⟨i, pr 0⟩)).1
  step := step
  after := (levelAt i).push (step * g (pr 0))
    ((a.line i).seedSampledVertex (F := F i) (b := levels i) (e := e₀) (he₀ i) (pr 0) le_rfl hi (xb u)
      (AtOrder.point (Ω := qbar) a F levels e₀ he₀ u ⟨i, pr 0⟩)).1

variable [Tangent.Current] {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type}
    [∀ b, DecidableEq (ι₀ b)] [∀ b, Fintype (ι₀ b)]
    {R : B₀ → ℕ → Type} {m n₀ det : ℕ}
    {Fc : ∀ b, FrameCover (ι₀ b) n₀ det} {p₀ : Plan R m}
    {ℓ : PrescribedBranch ℂ} {σ₀ : qbar →+* ℂ} (table : TicketTable Fc p₀ ℓ σ₀)

/-- The source of the actual ticket and the chart of the chosen room.
The same ticket is used by `SeatReturn` after a measured return. -/
def atRoom (b : B₀) (g : Bin R b) (h : Occupied p₀ b g)
    (r : Room (table.wire b g h).S.c (table.wire b g h).M.F (table.wire b g h).M.e)
    (δ : r.E →+* qbar) (hδ : r.Over (table.wire b g h).M.q δ) : IssuedRoute :=
  let wire := table.wire b g h
  let raw := SectionPorts.originalTicket (F := Fc b) (table.point b g h) r δ hδ
  ⟨wire.S, wire.U, wire.M, wire.r, wire.γ, raw.central.1, (table.ticket b g h).step,
    (table.ticket b g h).central.1⟩

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- The issue-time part of a crossing. The vertex `pr 0` belongs to
the prescribed walk of the actual code. The read in the room uses the
restriction of the selected sheet on all its functions. -/
structure IssuedBin (i : S) (b : B₀) (g : Bin R b) (h : Occupied p₀ b g) where
  hi : 1 ≤ levels i
  len : ℕ
  pr : Fin (len + 1) → J i
  cusp : (a.line i).M.centre (pr 0) = (a.line i).M.cusp
  change : J i → GL (F i).I (ZMod (2 ^ levels i))
  step : GL (F i).I (ZMod (2 ^ levels i))
  room : Room (table.wire b g h).S.c (table.wire b g h).M.F (table.wire b g h).M.e
  full : FullRoom room
  δ : room.E →+* qbar
  overRoom : room.Over (table.wire b g h).M.q δ
  reindex : room.E ≃+* (AtOrder.room a F levels e₀ he₀ ⟨i, pr 0⟩).E
  value : δ = ((AtOrder.point (Ω := qbar) a F levels e₀ he₀ u ⟨i, pr 0⟩).toRingHom.comp
    ((a.line i).seedRes (F := F i) (b := levels i) (e := e₀) (he₀ i) (pr 0))).comp reindex.toRingHom
  original : atRoom table b g h room δ overRoom = a.onSheet F levels e₀ he₀ u i hi pr change step
  /-- The holes are those of the displayed composite, whose full line
  record is retained by the joint placement. -/
  holes : (table.wire b g h).S.C.holes.card = (Fc b).C.holes.card
  base : ∀ x, HEq ((table.point b g h).table.base x) x
  line : ∀ x, HEq ((table.point b g h).table.line x) x
  read : ∀ x, HEq ((table.point b g h).table.read x) x
  deck : ∀ x, HEq ((table.point b g h).table.deck.symm x) x

/-- Every occupied bin is read on the same ordered sheet of the lift.
The frame equality includes the ledger's tower, with its given levels. -/
structure IssuedTable where
  line : B₀ → S
  ledger : table.Over F levels line
  bin : ∀ b g h, a.IssuedBin F levels e₀ he₀ u table (line b) b g h

omit [Tangent.Current] in
/-- Transport the action together with the chart on which it is read. -/
private theorem action_at_room {x y : IssuedRoute} (e : x = y)
    (g : y.chart.G) (push : y.chart.F.push g y.before = y.after) :
    ∃ f : x.chart.G, HEq f g ∧ x.chart.F.push f x.before = x.after := by
  subst y
  exact ⟨g, HEq.rfl, push⟩

variable {a F levels e₀ he₀ u table}
omit [Fintype B₀] in

set_option maxHeartbeats 400000 in
/-- At the opening, the reduction of the seed change is the actual
ticket step after the translation of the original zero vertex. This
comparison is at the full level, before restriction to the band. -/
theorem IssuedBin.projected {i : S} {b : B₀} {g : Bin R b} {h : Occupied p₀ b g}
    (m : a.IssuedBin F levels e₀ he₀ u table i b g h)
    {H₀ : Hall} {d : SectionPorts H₀ (Fc b).O} {x₀ : H₀.Mark} {σ : qbar →+* ℂ}
    {raw : Wire.Ticket (LetterTable.write (table.wire b g h) (table.point b g h).rows)}
    {B' G' : GL (ι₀ b) ℤ_[2]}
    (o : d.OpeningOn (F := Fc b) (table.point b g h) x₀ σ m.room m.δ m.overRoom raw
      (table.ticket b g h) B' G') :
    HEq (ArithmeticSystem.toDigitRing (table.point b g h).n G') (m.step * m.change (m.pr 0)) := by
  obtain ⟨f, same, push⟩ := action_at_room m.original (m.step * m.change (m.pr 0)) rfl
  have eq := SectionPorts.OpeningOn.deck_eq o push
  have out := (table.point b g h).table.deck.symm_apply_eq.mpr eq.symm
  exact (heq_of_eq out.symm).trans ((m.deck f).trans same)

end SeedLines
end SectionConjecture.LogBound.TraceCharts
