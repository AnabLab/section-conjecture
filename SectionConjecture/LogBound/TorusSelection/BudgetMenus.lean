import SectionConjecture.LogBound.TorusSelection.ScalarQuote
import SectionConjecture.LogBound.PriceChange.MenuEntry

/-!
# The finite menu on a working open

Trchoice 371–425 and trwindow 34–49. Choose a temperature floor for
each open after the reservation. The finite family fixes both the
table of designs and the fee needed for the subsequent installations.
Registering and delaying preserve this bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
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
variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
variable {q : WorkingAt z} {v : BudgetAt z}

open SeedEstimates PricePlan OperandLetters

open PriceChange TourFormats.ScalarBills CatalogueLevels.PhysicalLayer

variable {s : SourceTerms} {t : ScalarFormats} {r : Quoted z s v}
    {bills : TourFormats.ScalarBills r.reservation t}

/-- One menu of temperatures and reference alphabets over the given
source. Keep the depth and multiplicity of the ordinary displays. -/
abbrev Booked (bills : TourFormats.ScalarBills r.reservation t) (T₀ : ℝ) :=
  bills.Menus ((u.shape.format u.band.width).levels a.r.window.lambda₀) z.t₀ T₀

/-- The choice of tails, lower bounds and delays for one open. -/
structure Charges (q : WorkingAt z) (j : ℕ) where
  τ : Type
  [finite : Finite τ]
  base : Prescription a.r q.E z.B q.t (q.w j) τ
  terminal : ℝ
  K : ℝ
  floor : ℕ

attribute [local instance] Charges.finite ListTerms.finite ListTerms.tails

namespace Charges

variable {j : ℕ} {T₀ : ℝ} (w : Charges q j) (m₀ : Booked bills T₀)

/-- The log coefficient and degree are unchanged. Only the format
is increased to pay for the two plans and the terminal action. -/
def lists : ListTerms q j where
  τ := w.τ
  base := { w.base with env := { w.base.env with
    F := max w.base.env.F (m₀.ceiling w.terminal)
    one := w.base.env.one.trans (le_max_left _ _) } }
  Λ := Request (2 * f.π.a) a.d × Choices s.formats t
  templates := m₀.templates
  K := w.K
  floor := w.floor

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Every address on the delayed plan retains the original price and
the very arithmetic terms used in the selected five. -/
theorem payment {g : PricePlan a.r q.E z.B q.t (q.w j)}
    (issued : let l := w.lists m₀
      let n := Prescription.limit l.sizes
      let b := l.plan.base l.Λ v.regime (max j l.floor) n
      ∃ I C, g = (b.register l.Λ v.regime n).delayFor I C)
    (P : Prescriptions (2 * f.π.a) a.d g.Active)
    (pick : Request (2 * f.π.a) a.d → g.Active → Choices s.formats t)
    (sel : ∀ ν y, P.five ν y = m₀.templates (ν, pick ν y)) :
    (∀ ν y, ∃ i, P.five ν y = (w.lists m₀).templates i) ∧
    ∀ ν y j₀, let e₀ := m₀.entry ν (pick ν y) j₀
      e₀.plan.design e₀.pick = (P.five ν y).reading j₀ ∧
      e₀.plan.T ≤ g.env.F ∧
      8 * (((1 + 2 ^ e₀.plan.q) * (m₀.E + m₀.E) : ℕ) + 1 : ℝ) + 2 ≤ g.env.F ∧
      10 * gateAllowance (bills.input e₀.index).moving +
        5 * gateAllowance (bills.input e₀.index).scalar + w.terminal ≤ g.env.F := by
  obtain ⟨I, C, eq⟩ := issued
  let l := w.lists m₀
  have h : l.plan.Fits l.Λ v.regime (max j l.floor) (Prescription.limit l.sizes) g := by
    rw [eq]
    exact Prescription.fits_delayFor ..
  have ceiling : m₀.ceiling w.terminal ≤ g.env.F :=
    (le_max_right w.base.env.F _).trans ((le_max_left _ _).trans h.format)
  refine ⟨fun ν y => ⟨(ν, pick ν y), sel ν y⟩, ?_⟩
  intro ν y j₀ e₀
  exact ⟨e₀.design.trans (congrArg (fun t : Five => t.reading j₀) (sel ν y).symm),
    e₀.paid ceiling⟩

end Charges

/-- Keep the exact earlier model and use only the selected menus in
the lists. The charge for a terminal action can depend on the menu
at this open. The dyadic order is independent of the arc scale. -/
def bookedPrices {M : Type*} (model : M) {T₀ : ℕ → ℝ}
    (books : ∀ j, Booked bills (T₀ j)) (w : ∀ j, Charges q j)
    (r₀ : ℕ) (limits : WireLimits) (ε bound : ℝ) (Emax : ℕ → ℝ) : PriceData q v M :=
  ⟨model, s, r, r₀, limits, ε, bound, fun j => (w j).lists (books j), Emax⟩

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Algebra f.π.F ℂ] in
/-- Make the reservation once. Even the temperature floors may be
chosen after the physical regime and the two invoices are available. -/
theorem quote_menus (s : SourceTerms) (t : ScalarFormats) (z : LocalAt u) :
    ∃ (v : BudgetAt z) (r : Quoted z s v)
      (bills : TourFormats.ScalarBills r.reservation t),
    ∀ T₀ : ℕ → ℝ, ∃ books : ∀ j, Booked bills (T₀ j),
      ∀ j k₀ l, ReferenceBound (books j).E
        (CatalogueLevels.PhysicalLayer.jointReference u.shape u.band.width a.r.window.lambda₀
          z.t₀ r.reservation.J k₀ (bills.input l).left (bills.input l).right) := by
  obtain ⟨v, r, ⟨bills⟩⟩ := source_with_scalar s t z
  refine ⟨v, r, bills, ?_⟩
  intro T₀
  exact Classical.axiomOfChoice (fun j =>
    bills.menus u.shape u.band.width a.r.window.lambda₀ z.t₀ (T₀ j))

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
