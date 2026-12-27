import SectionConjecture.LogBound.SeedEstimates.WireVisits
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PeriodAssignment

/-!
# Charge the issued row at the actual auxiliary lift

Trcal 207–246. Pull the arithmetic row back to the analytic sheet
and then to Betti coordinates. At each marked stop this permutation
is the single integral shear of the chosen generator. At every other
point it is the identity, including on a repeated cusp sheet.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates VolumeComparison Puiseux Matrix
open scoped Grid UpperHalfPlane Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} (u : Letters w) (τ : Equiv.Perm b.X)
    (g : Fin (w.r.n + 1) → w.M.G)

/-- The arithmetic row is contravariant. Perform both changes on the
main register only, preserving the ordering of the auxiliary labels. -/
def bettiRow (j : Fin (w.r.n + 1)) : Token b :=
  let q := left b (τ * (u.main (g j))⁻¹)
  q * (u.row j)⁻¹ * q⁻¹

theorem bettiRow_pull (j : Fin (w.r.n + 1)) :
    let e := left b (u.main (g j))
    e⁻¹ * u.row j * e = (left b τ)⁻¹ * (u.bettiRow τ g j)⁻¹ * left b τ := by
  simp only [bettiRow, map_mul, map_inv]
  group

theorem bettiRow_at (j : Fin (w.r.n + 1)) (i : b.n) (v : b.n → ℤ)
    (hit : left b (τ * (u.main (g j))⁻¹) * (u.row j)⁻¹ =
      flick b false i v * left b (τ * (u.main (g j))⁻¹)) :
    u.bettiRow τ g j = flick b false i v := by
  simp only [bettiRow, hit, mul_inv_cancel_right]

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
    {B : MarkedBlock P b.n} {E : ArchChart B} {N : ℕ} {temp : Therm} {D M : ℝ}

/-- Use one charge on every row of the original horizontal path. Only
the marked insertions need the frame bound, at their own lifts. -/
theorem bettiRow_allowed (s : HyperbolicMarking P t) (plays : E.Plays N)
    (y : Fin (w.r.n + 1) → ℍ) (pos : b.n ↪ Fin w.r.n) (name : b.n → B.gen.Name)
    (first : u.row 0 = 1) (skip : ∀ j : Fin w.r.n, j ∉ Set.range pos → u.row j.succ = 1)
    (hits : ∀ i, u.bettiRow τ g (pos i).succ =
      flick b false i (B.gen.note (name i) (s.loft.mark (y (pos i).succ))))
    (lands : ∀ i, s.loft.mark (y (pos i).succ) ∈ P.landing)
    (frames : ∀ x ∈ P.landing, P.base x = t →
      ∀ i, FrameBound (E.B x) (E.F x) (B.gen.note (name i) x) M)
    (nonneg : 0 ≤ D) (large : radius b.I temp.width M ≤ D) (j : Fin (w.r.n + 1)) :
    VertexShear.Allowed b (E.B s.atMark) (E.stands s (y j)) temp D (u.bettiRow τ g j) := by
  have trivial (k : Fin (w.r.n + 1)) (h : u.row k = 1) :
      VertexShear.Allowed b (E.B s.atMark) (E.stands s (y k)) temp D (u.bettiRow τ g k) := by
    rw [show u.bettiRow τ g k = 1 by simp [bettiRow, h]]
    exact .mono .skip nonneg
  cases j using Fin.cases with
  | zero => exact trivial 0 first
  | succ j =>
    by_cases hj : j ∈ Set.range pos
    · obtain ⟨i, rfl⟩ := hj
      rw [hits, E.stands_apply, ← plays.basePair s (y (pos i).succ)]
      exact .mono (.unit (frames _ (lands i) (s.loft.base _) i) false i) large
    · exact trivial _ (skip _ hj)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
