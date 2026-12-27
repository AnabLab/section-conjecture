import SectionConjecture.LogBound.SeedEstimates.ChartStart
import SectionConjecture.LogBound.SeedEstimates.WholeTour

/-!
# Reading the initial point and both comparisons on the same tour

Trcal 114–189, 207–312. Supply the affine line and coordinate of the
first stop to the finite family, before using the visits on a grid.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open scoped Grid Alphabet UpperHalfPlane

namespace Wire.Letters

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} (u : Letters w) (wet : w.Wet)
    {k : ℝ} {seed : ThermalData k} {temp : Therm} {W : GridW seed temp}
    {D err η : ℝ} {L h Ddet N : ℕ}

/-- The geometric input on a whole seed wire. The test at the initial
stop uses the open line of the actual marking, and the coordinate of
the original evaluated point. -/
def TourAt (k width D : ℝ) (L Ddet N : ℕ) (v : Spin → Smooth b.n)
    (τ : Spin → Equiv.Perm b.X)
    (initial : Spin → TopologicalSpace.Opens ℂ → ℂ → Prop) : Prop :=
  1 ≤ w.C ∧ (w.C : ℝ) ≤ D ∧ 2*w.r.n+1 ≤ L ∧ u.row 0 = 1 ∧
  w.r.centre 0 = w.S.c ∧ w.r.arc 0 = Polynomial.X ∧
  (∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0) ∧
  (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1 ∧
  ∃ M : ℝ, radius b.I width M ≤ D ∧
    ∀ x θ, ∃ a : u.Excursion wet x Ddet, ∃ E : ArchChart a.B,
      let ψ := pair x θ
      let U := a.P.U (a.P.base a.y)
      initial ψ U (lift wet x θ 0 (Jet.coord w.S.C w.M.F)) ∧
      a.P.Punctured ∧ E.Plays N ∧
      (v ψ).B = E.B a.s.atMark ∧ (v ψ).F = E.F a.s.atMark ∧
      a.τ = τ ψ ∧ w.C = a.m.C ∧ a.m.β a.s.start = lift wet x θ 0 ∧
      StopEdges wet ψ U D k ∧
      ∀ z ∈ a.P.landing, a.P.base z = a.P.base a.y →
        ∀ i, FrameBound (E.B z) (E.F z) (a.B.gen.note (a.c.name i) z) M

variable {B : Type} {ι : B → Type} [∀ i, DecidableEq (ι i)] [∀ i, Fintype (ι i)]
    {Tag : B → Type} {T : (Σ i, Tag i) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    {E : ∀ j, ArchChart (β j)} {V : ∀ j, Set (T j)}
    {i : B} {s : Spin → Smooth (ι i)} {H : ℝ}

/-- Recover the location on the original register, the visits in band
coordinates, and the vertical path from a single choice of excursions. -/
theorem located_tour {v : Spin → Smooth b.n} {τ : Spin → Equiv.Perm b.X}
    (hk : 0 ≤ k) (large : D ≤ H) (holes : w.S.C.holes.card ≤ h)
    (cost : ∀ ψ, PairingBounds b (v ψ).B W D (err*η) h)
    (tour : u.TourAt wet k temp.width D L Ddet N v τ (fun ψ => ChartStart E V i (s ψ))) :
    (∀ ψ, Located E V H k i (s ψ)) ∧
    (∀ ψ, Nonempty (ShiftedBandVisits u wet ψ (τ ψ) W (v ψ) D (err*η) L)) ∧
    u.Path wet Ddet := by
  obtain ⟨jets, size, len, first, start, arc, middle, closed, M, bound, chart⟩ := tour
  choose a c hc using chart
  refine ⟨?_, u.whole_tour wet N v τ cost holes jets size len first start arc middle closed
    bound (fun x θ => ⟨a x θ, c x θ, (hc x θ).2⟩)⟩
  have loc (x θ : Circle) : Located E V H k i (s (pair x θ)) := by
    obtain ⟨h₀, _, _, _, _, _, _, _, edges, _⟩ := hc x θ
    have pos : 0 < w.r.n := lt_of_lt_of_le (by decide : 0 < 2) (a x θ).order.long
    exact h₀.located (edges ⟨0, pos⟩) hk large
  intro ψ
  have eq : pair (ψ true) (ψ false) = ψ := by funext t; cases t <;> rfl
  exact eq ▸ loc (ψ true) (ψ false)

end Wire.Letters

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
