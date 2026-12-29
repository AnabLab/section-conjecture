import SectionConjecture.LogBound.PriceChange.IssueRow
import SectionConjecture.LogBound.TraceCharts.RegisteredBins

/-!
# The registration at a translated H reading

Trmark 155–220 and 298–332. At one raw ticket construct the registered
reading from its chart, the actual seed levels and the tip witnesses.
This step takes place on a fixed moving page.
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

variable (δ : a.TicketShift F levels e₀ he₀) (σ₁ : qbar →+* ℂ)
    (e : Λ → ℕ+) (W : Λ → ℝ) (θ : Λ → Circle)
    (ψ : J₁ ↪ Λ) (ax : Bool ↪ Λ)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (paid : ∀ b g h, a.ShotPrice F levels e₀ he₀ u (x b g h).i h₀ (x b g h).hi
      L₁ π u₁ (e ∘ ψ) ℓ)
    (hs : W (ψ d₁.sigma) = ℓ.S true) (hc : W (ψ d₁.cusp) = ℓ.S false)
    {N₀ bound : ℕ} (Q : ∀ b, FrameCover (ι₀ b) N₀ bound)

variable (pt : ∀ b g h, TablePoint (Q b).G (row v x δ σ₁ e W θ ψ paid hs hc b g h))

local notation "table₀" =>
  TicketTable.atStart Q (Moving.p v) (row v x δ σ₁ e W θ ψ paid hs hc) pt

local notation "src₀" =>
  fun z => BeltSource.translate (source v x cols z) (δ.raw u)
local notation "price₀" =>
  fun z => paid (Prod.fst z) (Plan.bin (Moving.p v) z) (Exists.intro (Prod.snd z) rfl)
local notation "read₀" =>
  beltRead v (src₀) (price₀) σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)
local notation "chart₀" =>
  beltChart v (src₀) σ₁ e W θ ψ ax hψ (price₀) hs hc

set_option quotPrecheck false in
local notation "letters₀" b:max g:max h:max =>
  LetterTable.letters ((table₀).wire b g h) ((table₀).point b g h).rows

set_option maxHeartbeats 400000 in
/-- The reading uses precisely the original projected wires of the table.
Their auxiliary tips are those on the reserved walks. -/
def register
    (line : B₀ → S) (hframes : ∀ b, (⟨(Q b).C.W, (Q b).toSeedFrames⟩ : Σ H, SeedFrames H) =
      ⟨(a.line (line b)).cage.W, F (line b)⟩)
    (height : ∀ b g h, (pt b g h).n = levels (line b))
    (down : ∀ b g h, (pt b g h).rows.down = (cols b g h).down)
    (pos : ∀ b g h, (pt b g h).rows.pos = (cols b g h).pos)
    (col : ∀ b g h i j, (pt b g h).rows.col i j = (cols b g h).col i j)
    (d : ∀ b g h, Wire.ReservedPick
      (LetterTable.write ((table₀).wire b g h) ((table₀).point b g h).rows))
    (tips : ∀ b g h (t z : Circle), (letters₀ b g h).AtTips (d b g h).wet
      ((d b g h).s t z) ((d b g h).m t z) ((d b g h).τ t z) ((d b g h).o t z) t) :
    HRead.Registered F levels (v := v) (Y := Λ) ⟨read₀, chart₀⟩ := by
  have hw := on_table v x cols δ σ₁ e W θ ψ ax hψ paid hs hc Q pt down pos col
  exact
    { decEq := fun b => inferInstanceAs (DecidableEq (ι₀ b))
      fintype := fun b => inferInstanceAs (Fintype (ι₀ b))
      N := N₀
      bound := bound
      Q := Q
      table := table₀
      line := line
      ledger := TicketTable.atStart_over Q v.p _ pt F levels line hframes height
      written := hw.choose
      chart := Classical.choice hw.choose_spec
      tips := d
      fixed := ⟨fun _ _ _ => rfl, tips⟩ }

end IssuedBins
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
