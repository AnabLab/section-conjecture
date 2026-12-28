import SectionConjecture.LogBound.PassiveWindows.MarkedSource
import SectionConjecture.LogBound.PriceRows.Align
import SectionConjecture.LogBound.ScanReading.Clipping

/-!
# The source error after rounding both operands

Trmean 37–109 and trchoice 371–438. The two expressions are
rounded before the mesh strike. Charge the rounding error once
in root mean square at the original signal, leaving the assignment
of physical labels and lifts unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows.MarkedSource

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks Schanuel.Pairing
open WindowErrors FinitePanels Volume OperandTests PriceRows
open scoped Classical

local instance : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {m d n : ℕ} {r : Regime} {k : ℝ} {Γ : Type}
    {β ε : ℝ} {z : UnitAddTorus (Fin d)} {X : Γ → ℝ} {op : Operands.{1} n}
    {q : Grouped r k d} [NeZero q.P] (s : MarkedSource q m z X op β ε)
    {o : s.α} (hu : ∀ j, s.u.Sealed o ((s.a j).A.r false))
    (hv : ∀ j, s.v.Sealed o ((s.a j).A.r true)) (ho : ∀ j, (s.a j).A.V o = idG)

/-- Keep the original physical charts and actions, rounding the
two expressions and their clipping radii in the same grid. -/
def roundedTerms (p : ℕ) (δ : ℝ) (j : Fin q.m) :
    Terms (alignTerm p δ s.u) (alignTerm p δ s.v) (s.p j) :=
  let a := s.a j
  let A := a.A
  let A₀ := ScanReading.ofSealed (r := fun b => align p δ (A.r b))
    (alignTerm_sealed p δ (hu j)) (alignTerm_sealed p δ (hv j)) A.bank A.mild (ho j) A.g A.hg
  ⟨a.X, a.S, a.j, a.s, A₀, a.T, a.Q, a.x, a.y, a.full⟩

/-- Rounding the shifts of an expression moves the output of the
rounded program by at most the grid step on each marking. -/
private theorem dist_roundedTerms_output (p : ℕ) [Fact p.Prime] {δ : ℝ} (hd : 0 < δ)
    (j : Fin q.m) (w : Term s.α) :
    dist ((s.roundedTerms hu hv ho p δ j).program.output (alignTerm p δ w))
      ((s.a j).program.output w) ≤ δ :=
  alignTerm_dist p hd w (s.a j).leaves

/-- A pointwise error `δ` on every marking adds `δ / R` to the
allowance of a root mean square estimate at the signal `R`. -/
private theorem sum_sq_le_of_le_add {N : ℕ} {x y : Fin N → ℝ} {β δ R : ℝ} (hβ : 0 ≤ β)
    (hd : 0 ≤ δ) (hR : 0 < R) (hx : ∀ j, 0 ≤ x j) (hxy : ∀ j, x j ≤ δ + y j)
    (hy : ∑ j, y j ^ 2 ≤ N * (β * R) ^ 2) :
    ∑ j, x j ^ 2 ≤ N * ((β + δ / R) * R) ^ 2 := by
  have h := sum_sq_le_add (z := fun _ => δ) (mul_nonneg hβ hR.le) hd hx
    (fun j => (hxy j).trans_eq (add_comm _ _)) hy (by simp)
  rwa [add_mul, div_mul_cancel₀ _ hR.ne']

/-- Install the specified rounded programs themselves. The caller
can use the resulting terms and gates in both signed observations.
The error identity leaves the physical positions unchanged. -/
def roundedAt (p : ℕ) [Fact p.Prime] {δ : ℝ} (hd : 0 < δ) (hβ : 0 ≤ β)
    {target : ℝ} (fee : β + δ / signal k m = target) :
    MarkedSource q m z X (prices (s.roundedTerms hu hv ho p δ) s.e s.hn s.hr)
      target ε := by
  refine {
    α := s.α
    u := alignTerm p δ s.u
    v := alignTerm p δ s.v
    p := s.p
    a := s.roundedTerms hu hv ho p δ
    e := s.e
    lift := s.lift
    hn := s.hn
    hr := s.hr
    same := rfl
    b := s.b
    scale := s.scale
    first := ?_
    second := ?_
    cost := s.cost
    scalar := s.scalar
    geometric := s.geometric }
  · rw [← fee]
    exact sum_sq_le_of_le_add hβ hd.le s.hr (fun _ => dist_nonneg)
      (fun j => (dist_triangle _ ((s.a j).program.output s.u) _).trans
        (add_le_add_left (s.dist_roundedTerms_output hu hv ho p hd j s.u) _)) s.first
  · rw [← fee]
    exact sum_sq_le_of_le_add hβ hd.le s.hr (fun _ => dist_nonneg)
      (fun j => (dist_triangle _ ((s.a j).program.output s.v) _).trans
        (add_le_add_left (s.dist_roundedTerms_output hu hv ho p hd j s.v) _)) s.second

/-- The rounded prices have a marked source at the same geometric
error. The operand allowance increases by the rounding step divided
by the source signal. Preserve both maps used to count repetitions. -/
theorem rounded_source :
  ∀ (p : ℕ) [Fact p.Prime] {δ : ℝ}, 0 < δ → 0 ≤ β →
    ∃ t : MarkedSource q m z X
        (prices (s.roundedTerms hu hv ho p δ) s.e s.hn s.hr)
        (β + δ / signal k m) ε,
      t.e = s.e ∧ t.lift = s.lift := by
  intro p _ δ hd hβ
  exact ⟨s.roundedAt hu hv ho p hd hβ rfl, rfl, rfl⟩

end
end SectionConjecture.LogBound.PassiveWindows.MarkedSource
