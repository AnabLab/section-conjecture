import SectionConjecture.LogBound.TraceCharts.DisplayLine
import SectionConjecture.LogBound.TraceCharts.RawTable
import SectionConjecture.LogBound.SeedEstimates.TourWord

/-!
# The H ticket of the original ordered word

The start, all visits, auxiliary positions and return come from one
displayed table. Translation acts on the actual full marking at each
named vertex. It does not change the ordered excursion.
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

variable {N₀ bound : ℕ} (Q : FrameCover I₀ N₀ bound)

local notation "seed₀" => SeedLines.line a x.i

open Wire Wire.ReferenceFeet

set_option maxHeartbeats 400000 in
/-- The chart at a seat of the belt is the one from the display, with
the same ordered tip positions. All comparisons retain the whole level. -/
theorem table_of_word {m : ℕ} (o : ExcursionOrder (fun _ : I₀ => m + 2) x.l)
    (pr : Vertex I₀ m → J x.i) (z₀ : Vertex I₀ m → Q.J.A)
    (same : (⟨(seed₀).hall, (seed₀).cage, F x.i, (seed₀).M.cusp, (seed₀).M.centre ∘ pr⟩ :
        DisplayLine (Vertex I₀ m)) = ⟨Q.J, Q.C, Q.toSeedFrames, 0, z₀⟩)
    (path : ∀ j, x.pr j = pr (word o j))
    (size : K₀.len ≤ levels x.i)
    (start : z₀ cusp = 0) (aux : z₀ tip = Q.C.aux)
    (clear : ∀ j, j ≠ 0 → j ≠ Fin.last x.l → z₀ (word o j) ∉ Q.C.holes) :
    ∃ d : TablePoint Q.G (wire₀), d.n = levels x.i ∧ d.pos = o.pos ∧
      (∀ r, HEq (d.table.read r) r) ∧ (∀ g, HEq (d.table.deck.symm g) g) := by
  obtain ⟨level, zero, centres, holes, _, _, read, deck⟩ :=
    (seed₀).displayed_table (he₀ x.i) h₀ x.hi Q pr z₀ same
      ((AtOrder.base a F levels e₀ he₀ u).comp (a.coverBase x.i))
  have first : (seed₀).M.centre (x.pr 0) = (seed₀).M.cusp := by
    apply level.base.injective
    rw [path, word_start, centres, start, zero]
  have inside (i : I₀) : (o.pos i).succ ≠ Fin.last x.l := by
    intro h
    have eq := (word_tip o i).symm.trans ((congrArg (word o) h).trans (word_end o))
    cases eq
  have last : x.pr (Fin.last x.l) = x.pr 0 := by
    rw [path, path 0, word_start, word_end]
  refine ⟨x.tablePoint a₁ σ₁ depth hs₁ hc₁ phase δ Q level size o.pos inside ?_ first
    ?_ last zero, rfl, rfl, read, deck⟩
  · intro i
    rw [path, word_tip]
    exact (centres _).trans aux
  · intro j nj ne
    rw [path, holes]
    exact clear j nj ne

end BeltSource
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
