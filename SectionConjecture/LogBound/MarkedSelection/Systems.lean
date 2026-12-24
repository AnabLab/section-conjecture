import SectionConjecture.LogBound.MarkedSelection.Order

/-!
# The simultaneous marked inputs from the geometric systems

Proposition 12.1, Theorem 19.1 and §§20–23. A sufficient
criterion with the original packets and individual estimates.
-/

namespace SectionConjecture.LogBound.MarkedSelection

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


open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts

variable (l : o.Charts f.π.toProjector)

/-- The specific geometric construction needed for the marked
lists. The common chart exponent is fixed before the two degree
parameters. The test widths are fixed before the reference time
and tolerance. The translation exponent is the one already used
by both binary levels of the packet. -/
def Systems : Prop :=
  ∀ G₀ : Ground f.π.F p,
    ∃ X : Finset l.T.R, ∀ Y : Finset l.T.R, X ⊆ Y →
      ∀ T : Division.Tower l.sectionAtZero (fun a : Y => a.val),
      ∃ C₁ : ℕ, ∀ r : Stages f C₁, ∀ hr : r.Affine,
        ∀ d R₀ : ℕ, 0 < d → d < R₀ → ∃ F : Realization.Bands,
          ∀ t₀ : ℕ, 1 ≤ t₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
            Requirements T hr G₀ F r.window.lambda₀ d R₀ t₀ δ

/-- Theorem 19.1 with the complete order of the preliminary
choices. The specialized points, convergence through the working
charts, row pricing and passage to the arithmetic lists no longer
need to be provided by the geometric construction. -/
theorem inputs [CharZero k] [Algebra.IsAlgebraic ℚ k] (ha : m ≤ f.π.a)
    (hs : Systems l) :
    ∃ C₁ : ℕ, ∀ r : Stages f C₁, ∀ hr : r.Affine,
      ∀ d R₀ : ℕ, 0 < d → d < R₀ → ∃ (F : Realization.Bands) (ε : ℝ),
        0 < ε ∧ ∀ t₀ : ℕ, 1 ≤ t₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          JointInputs.Inputs l hr F ε d R₀ t₀ δ := by
  obtain ⟨g⟩ := ground f
  obtain ⟨X, hX⟩ := hs g
  obtain ⟨Y, hY, ⟨T⟩⟩ := doubling l X
  obtain ⟨C₁, hC⟩ := hX Y hY T
  refine ⟨C₁, fun r hr d R₀ hd hR => ?_⟩
  obtain ⟨F, hF⟩ := hC r hr d R₀ hd hR
  refine ⟨F, r.window.lambda₀, r.window.positive, fun t₀ ht δ hδ hu => ?_⟩
  exact use_requirements T hr g F _ d R₀ t₀ δ ha (hF t₀ ht δ hδ hu)

end
end SectionConjecture.LogBound.MarkedSelection
