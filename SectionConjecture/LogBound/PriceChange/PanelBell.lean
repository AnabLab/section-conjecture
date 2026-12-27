import SectionConjecture.LogBound.PriceChange.ArrayGroup
import SectionConjecture.LogBound.ArchOutput.IssuedWindow
import SectionConjecture.LogBound.ThermalSamples.Pass
import SectionConjecture.LogBound.MarkedDraws.Payments

/-!
# The price of a physical window on a retained day

Trmean 190–222 and §23.8. The physical chart uses the actual
thermal price of the observation on each retained day. Changing
the private angle or the window leaves the price and side fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open Schanuel Presentation ThermalPrice PriceRows RowLaws SignedSamples InternalSheets

variable {k : ℝ} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (tick (τ i))} (a : Sample k U τ T)

/-- The temperature, price and side agree on every retained day. -/
theorem Sample.bell (i : ℕ) :
    a.c.pod.W.bell (τ i) = ⟨tick (τ i), T i, .east⟩ := by
  rw [Env.bell, VolumeData.mk.injEq]
  exact ⟨congrFun a.c.tick _, a.value i, a.east _⟩

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

/-- The palette of any issued block has the actual thermal entry
of its observation, independently of the row's angular data. -/
theorem Sample.bell_palette (i : ℕ) {κ : ℝ} {hk : 2 ≤ κ} {l n : ℕ} {q : ℝ}
    {c : Parameters} {ρ : Type}
    (G : MarkedRows hk (τ i) l n q (c.ordinary + c.privateDim))
    (x : PriceRows.Arch c (τ i) ρ) (h : T i = (palette G x).1.2) :
    a.c.pod.W.bell (τ i) = ⟨(units hk (τ i) l).lam, (palette G x).1.2, .east⟩ := by
  rw [a.bell, h]

end
end SectionConjecture.LogBound.ThermalSamples

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling Construction
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection

open RowAssembly FlagTests Schanuel.ThermalPrice
local instance bellLevelLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {F : Prescription D} (e : Level r E B t d R F i)
    (sel : ℕ → ℕ) (u : (e.stage.T.retain sel).experiment.Outcome)

open PriceRows SignedSamples InternalSheets
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

/-- The sample used for the original array has the issued price
at every private translate of the retained observation. -/
theorem Sample.bell_atArch {κ : ℝ}
    (a : Sample κ u.cloud (sel ∘ u.index) (oil e sel u))
    (n j : ℕ) {hk : 2 ≤ κ} {l h : ℕ} {q : ℝ}
    (G₀ : MarkedRows hk (sel (u.index n)) l h q
      (e.params.ordinary + e.params.privateDim)) :
    a.c.pod.W.bell (sel (u.index n)) =
      ⟨(units hk (sel (u.index n)) l).lam,
        (palette G₀ (e.pkt.atArch F.w d e.params (e.point sel u n j))).1.2, .east⟩ :=
  a.bell_palette n G₀ (e.pkt.atArch F.w d e.params (e.point sel u n j)) (same e sel u n j)

end
end SectionConjecture.LogBound.ThermalSamples

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open PassiveWindows Schanuel.Pairing
open scoped Alphabet

local instance arrayBellSky : InterpolationSystem := recovery.sky

open LeafTemplates BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Arena ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

local instance bellRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry)
    (ha : 0 < α)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (i : Request h d × Test)

open Plant.Readings (count)

variable {r n : ℕ} (cal : WindowCalendar w k (e i.1 i.2))
    {b : (fest a.c.fuel.ink (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Fin (count Γ m i) → Phases n)
    (D : ∀ j, ((v.pairAt i j).seed ha inner).Disk b)
    {N : ℕ} (order : Fin N ≃ Fin (count Γ m i) × Fin (a.priceBoard cal r).board.P)

open PriceRows RowLaws SignedSamples InternalSheets
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

/-- Every marking, including the one selected by an arithmetic label,
uses the original physical board of this thermal sample. -/
theorem array_bell (j : Fin (count Γ m i)) (day : ℕ) {hk : 2 ≤ k}
    {l h' : ℕ} {q : ℝ} {c : Parameters} {ρ : Type}
    (G₀ : MarkedRows hk (τ day) l h' q (c.ordinary + c.privateDim))
    (x : PriceRows.Arch c (τ day) ρ) (hp : T day = (palette G₀ x).1.2) :
    ((v.arrayGroup ha inner i cal hb φ D order).v j).F.W.bell (τ day) =
      ⟨(units hk (τ day) l).lam, (palette G₀ x).1.2, .east⟩ :=
  a.bell_palette day G₀ x hp

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
