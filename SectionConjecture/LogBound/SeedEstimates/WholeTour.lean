import SectionConjecture.LogBound.SeedEstimates.HorizontalExcursion

/-!
# The two comparisons on one issued moving wire

Trcal 207–312. Work at the actual grid and tariff. A single family
of comparison charts on the two circles supplies the horizontal visits
and, at vertical angle one, the reference path. Both comparisons use
the same assignment, row order and cusp determination.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} (u : Letters w) (wet : w.Wet)
    {k : ℝ} {seed : ThermalData k} {temp : Therm} {W : GridW seed temp}
    {D err η M : ℝ} {L h Ddet : ℕ}

/-- In `Paired.of_visits` take `v` to be the selected grade on the
band, and `τ` its issued label permutation. Use the very same
excursion at angle one in `Path.of_excursions`. -/
theorem whole_tour (N : ℕ) (v : Spin → Smooth b.n) (τ : Spin → Equiv.Perm b.X)
    (cost : ∀ ψ, PairingBounds b (v ψ).B W D (err*η) h)
    (holes : w.S.C.holes.card ≤ h) (jets : 1 ≤ w.C) (size : (w.C : ℝ) ≤ D)
    (length : 2*w.r.n+1 ≤ L) (first : u.row 0 = 1)
    (start : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (middle : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1)
    (large : radius b.I temp.width M ≤ D)
    (chart : ∀ x θ, ∃ a : u.Excursion wet x Ddet, ∃ E : ArchChart a.B,
      let ψ := pair x θ
      a.P.Punctured ∧ E.Plays N ∧
      (v ψ).B = E.B a.s.atMark ∧ (v ψ).F = E.F a.s.atMark ∧
      a.τ = τ ψ ∧ w.C = a.m.C ∧ a.m.β a.s.start = lift wet x θ 0 ∧
      StopEdges wet ψ (a.P.U (a.P.base a.y)) D k ∧
      ∀ z ∈ a.P.landing, a.P.base z = a.P.base a.y →
        ∀ i, FrameBound (E.B z) (E.F z) (a.B.gen.note (a.c.name i) z) M) :
    (∀ ψ, Nonempty (ShiftedBandVisits u wet ψ (τ ψ) W (v ψ) D (err*η) L)) ∧
    u.Path wet Ddet := by
  choose a E ha using chart
  refine ⟨?_, Path.of_excursions start arc middle closed first fun x => ⟨a x 1⟩⟩
  have both (x θ : Circle) :
      Nonempty (ShiftedBandVisits u wet (pair x θ) (τ (pair x θ)) W
        (v (pair x θ)) D (err*η) L) := by
    obtain ⟨hp, he, hb, hf, ht, count, initial, edges, frames⟩ := ha x θ
    rw [← ht]
    exact ((a x θ).horizontal θ (v (pair x θ)) hp he hb hf (cost _) holes count jets size
      length initial closed middle edges first frames large).2
  intro ψ
  have eq : pair (ψ true) (ψ false) = ψ := by funext i; cases i <;> rfl
  exact eq ▸ both (ψ true) (ψ false)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
