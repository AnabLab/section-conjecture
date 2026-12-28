import SectionConjecture.LogBound.TorusSelection.ScalarQuote
import SectionConjecture.LogBound.TorusLevels.BeltIssue

/-!
# Reserving the depth of the two physical readings

Choose the grid depth before the joint invoice. The same cusp coefficient
is then available to both charts and to the two retained tables. The
perturbation and error axes use a fixed additional four units, so their
lower bounds agree with the upper bound on the issued error allocation.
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

open TorusLevels SeedEstimates
open scoped Classical

variable {e : Setup l} {a : StageAt e} {u : RegisterAt a}

/-- Strengthen the grid floor while retaining the scalar bills and the
original lower bound depending on the strip. -/
theorem source_with_belt (s : SourceTerms) (t : ScalarFormats) (z : LocalAt u) :
    ∃ (v : BudgetAt z) (r : Quoted z s v), Nonempty (TourFormats.ScalarBills r.reservation t) ∧
      2 * ((r.depth + 3 : ℕ) : ℝ) ≤ v.regime.C := by
  obtain ⟨c, hc, grid⟩ := PhysicalPrograms.stage_geometry
  have hB := JointPlan.Frame.sourceCap_nonneg (S := u.shape) (width := u.band.width)
    (t := z.t₀) (ε := a.r.window.lambda₀)
  obtain ⟨r, bills, span, depth⟩ := s.formats.reserve_both (s := t) (2 * f.π.a) a.d
    a.r.window.toBand (hδ := z.hδ) (hB := hB) (L := s.L) s.length
    (fun n J L => max (s.inner n J L) (2 * ((c + 3 : ℕ) : ℝ)))
  obtain ⟨inner, lo⟩ := max_le_iff.mp depth
  have space : ((c + 3 : ℕ) : ℝ) ≤ r.cusp := by
    linarith only [lo, Nat.cast_nonneg (α := ℝ) (c + 3)]
  exact ⟨⟨_, r.span, r.cusp, le_rfl, r.hl, r.hc⟩,
    ⟨r, rfl, span, inner, c, hc, grid, space, PhysicalPrograms.exponents _ _ _ _ _ r.hl r.hc⟩,
    bills, lo⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection

namespace SectionConjecture.LogBound.PriceChange.RoleSlots

noncomputable section

open Filter Construction Scales OAI.NumberTheory.Transcendence

/-- The exponent used by the packed comparison also fits the numerical
window of the receiver. The correction estimate may use its own exponent. -/
theorem belt_cost_exponent (B : Band) :
    0 < B.τ₁ ∧ B.τ₁ < B.lower / 5 ∧ B.τ₁ < 1 ∧ B.τ₁ < B.γ / 8 := by
  unfold Band.τ₁ Band.lower Band.upper
  obtain ⟨pos, small⟩ := B.gamma
  constructor
  · positivity
  exact ⟨by linarith, by linarith, by linarith⟩

variable (w : Regime) {κ charge : ℝ} (hk : 0 < κ) (hc : 0 < charge)
    (a : ℝ) {Δ : Type} {o n r : ℕ} (layout : Slots Δ o n)
    (wind : Arc Δ → ℕ+) (shift : Arc Δ → Circle)
    (ord : Orders) (hr : r ≤ ord.level) (aux deep₀ : {x : ℝ // 0 < x})

/-- Fix the depths on the original layout before forming either H bank.
The scalar auxiliary argument and the deep ramp stay free. -/
def BeltAxes.ofRegime : BeltAxes Δ o n r a charge where
  layout := layout
  wind := wind
  shift := shift
  ord := ord
  dep :=
    { Sm := ⟨w.C * κ, mul_pos w.depth hk⟩
      Ss := ⟨w.C * κ, mul_pos w.depth hk⟩
      auxiliary := aux
      deep := deep₀
      delta := ⟨w.C + 4, add_pos w.depth (by norm_num)⟩
      error := ⟨w.C + 4, add_pos w.depth (by norm_num)⟩
      time := ⟨charge, hc⟩
      a := a }
  level := hr
  exponent := rfl
  time := rfl

/-- The first three conclusions supply the inputs of
`eventually_belt_sample_depth`. The last is the receiver's upper bound
on each actual error slot, independent of the coefficient field. -/
theorem BeltAxes.ofRegime_depths [Fintype Δ] {c : ℕ}
    (floor : 2 * ((c + 3 : ℕ) : ℝ) ≤ w.C) :
    let q := BeltAxes.ofRegime w hk hc a layout wind shift ord hr aux deep₀
    (∃ b ∈ Set.Icc (2 * ((c + 3 : ℕ) : ℝ)) w.C, q.dep.Sm.val = b * κ) ∧
    w.C + 4 ≤ q.dep.delta.val ∧ w.C + 4 ≤ q.dep.error.val ∧
    q.dep.Sm.val / κ = w.C ∧ q.dep.Ss.val = w.C * κ ∧
    ∀ (s : ℝ) (V : IntermediateField ℚ qbar) [FiniteDimensional ℚ V] (j : Δ),
      (q.allocation κ s V).axes.S (some j) ≤ (w.C + 4) * κ := by
  intro q
  exact ⟨⟨w.C, ⟨floor, le_rfl⟩, rfl⟩, le_rfl, le_rfl,
    mul_div_cancel_right₀ w.C hk.ne', rfl, fun _ _ _ _ => le_rfl⟩

end
end SectionConjecture.LogBound.PriceChange.RoleSlots
