import SectionConjecture.LogBound.RowAssembly.Levels

/-!
# One common field, multiple and tail for all prescriptions

Proposition 12.1, (12.5) and §23.8. Keep the order of
the auxiliary choices when specifying additional local data.
-/

namespace SectionConjecture.LogBound.RowAssembly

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


open AV.Local Vertical.Coefficients Counterexample.Original.Charts

variable {σ ρ : Type} [Finite σ] [Finite ρ] {u : σ → l.T.R}
  (T : Division.Tower l.sectionAtZero u) (z : ρ → l.T.R) (B : Disk l.T ℂ_[p])

/-- Choose the patch inside the target disk, and the finite
local field before the integer and smallness requirements.
The multiple and the finite extension suffice for every fixed
complex box and every fixed extra neighbourhood. -/
theorem arrival [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (hr : r.Affine) (ha : m ≤ f.π.a) :
    ∃ A : Patch T (PadicAlgCl p), Nested A B ∧
      ∀ᶠ S : Finset (PadicAlgCl p) in atTop, FiniteDimensional ℚ_[p] (field ℚ_[p] S) ∧
        ∀ (N : ℕ), 0 < N → ∀ H ∈ 𝓝 l.zero,
          ∃ s : l.Multiple, N ∣ s.M ∧ s.tuple ∈ H ∧
            Nonempty (LocalData A z S s) ∧
            ∀ (E₀ : IntermediateField f.π.F ℂ_[p]), FiniteDimensional f.π.F E₀ →
              ∃ (D : s.Ring c) (E : IntermediateField f.π.F ℂ_[p]) (t : ℕ),
                FiniteDimensional f.π.F E ∧ E₀ ≤ E ∧ Ready r E B t D := by
  obtain ⟨A, hA⟩ := nested T B
  refine ⟨A, hA, ?_⟩
  filter_upwards [choose_over A z ha] with S hS
  refine ⟨hS.1, ?_⟩
  intro N hN H hH
  obtain ⟨s, hs, ht, ⟨d⟩⟩ := hS.2 N hN H hH
  exact ⟨s, hs, ht, ⟨d⟩, fun E₀ _ => MarkedDraws.supply hr hA d E₀⟩

end
end SectionConjecture.LogBound.RowAssembly
