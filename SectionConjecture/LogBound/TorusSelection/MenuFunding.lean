import SectionConjecture.LogBound.TorusSelection.BothLists

/-!
# A single reservation for the issued and measured lists

Trchoice 348–425. The price inputs retain a bound on the clock and
the limits of the wires. Several choices of ranks and determinant
bounds may give these same limits. Choose one witness as a function
of the price inputs, before any packet, label, replica or mark.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}

open SeedEstimates SeedEstimates.TourFormats
variable [Algebra f.π.F ℂ] {z : LocalAt u}
variable {q : WorkingAt z} {v : BudgetAt z}

namespace PriceMenu

variable (menu : PriceMenu q) (floor : menu.scalar.Z → ℝ) (probe : ℕ)
    {cert : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar}
    (ins : PriceInputs q cert)

/-- A reservation at the actual wire limits with the floors for
both lists. The scalar tours use the moving book's speed. -/
def Funded : Prop :=
  ∃ paid : menu.frames.ReservedRates menu.list.frames.routes menu.list.frames.size
      menu.list.frames.threshold cert.quote.reservation ins.limits ins.T₀,
    (probe ≤ paid.rank ∧ ∀ z, menu.scalar.rankBound z ≤ paid.rank) ∧
    (∀ j z, menu.scalar.tourDepth paid.rates.rates.speed floor z ≤ ins.T₀ j)

variable {menu floor probe ins}

namespace Funded

variable (h : menu.Funded floor probe ins)

/-- One choice at the price input. Proof irrelevance keeps this
choice unchanged through the packet construction. -/
noncomputable def reserve :=
  Classical.choose h

/-- The probe and the scalar rank use this same book. -/
theorem ranks : probe ≤ h.reserve.rank ∧ ∀ z, menu.scalar.rankBound z ≤ h.reserve.rank :=
  (Classical.choose_spec h).1

/-- The chosen calendar pays for the scalar tours. -/
theorem depth (j z) :
    menu.scalar.tourDepth h.reserve.rates.rates.speed floor z ≤ ins.T₀ j :=
  (Classical.choose_spec h).2 j z

/-- The reservation's bounds on the grid and determinant at each seat. -/
theorem large (z) (b) :
    menu.frames.N z b ≤ h.reserve.N ∧ menu.frames.bound z b ≤ h.reserve.bounds.det z :=
  (h.reserve.covers z b).2

private theorem bounded (h : menu.Funded floor probe ins) :
    ∃ n : ℕ, ∀ z, h.reserve.bounds.holes z ≤ n := by
  let := menu.frames.finite
  obtain ⟨n, hn⟩ := (Set.finite_range h.reserve.bounds.holes).bddAbove
  exact ⟨n, fun z => hn ⟨z, rfl⟩⟩

/-- One hole bound for the entire menu. This also handles an empty menu. -/
noncomputable def holeBound : ℕ := Classical.choose (bounded h)

/-- The original cover at each tag satisfies the bound used by the seat record. -/
theorem holes (z) (b) :
    (menu.frames.frames z b).C.holes.card ≤ h.holeBound :=
  (h.reserve.covers z b).1.trans (Classical.choose_spec (bounded h) z)

end Funded
end PriceMenu
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
