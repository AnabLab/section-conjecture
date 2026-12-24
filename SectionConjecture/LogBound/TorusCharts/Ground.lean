import SectionConjecture.LogBound.TorusCharts.Transfer

/-!
# The ground field can be chosen before specialization

Lemmas 12.2 and 17.1. Include the fixed graph field in the
finite extension before choosing the affine model. The same
extension continues to work after all further enlargements.
-/

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower Packet.positive

open MarkedCentres MarkedTransfer
variable {A : MarkedJets.Preparation T z}

open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
open RationalRows MarkedAgreement

variable [Algebra.IsAlgebraic ℚ k]
  {τ : Type} {V : Values l.T τ} {F : V.Presentation u}
  (A : MarkedJets.Preparation T z) (Z : Extra (F.slots ρ f.π.a))

/-- Enlargement retaining all earlier field requirements,
independently of the model and the selected sheets. -/
theorem enlarge (X : Plan s c A) (E : IntermediateField f.π.F ℂ_[p])
    [FiniteDimensional f.π.F E] :
    ∃ E₀ : IntermediateField f.π.F ℂ_[p],
      FiniteDimensional f.π.F E₀ ∧ E ≤ E₀ ∧
      ∀ E' : IntermediateField f.π.F ℂ_[p], E₀ ≤ E' → X.Included E' ∧
        Contains E' (A.field ⊔ Z.ground.field) := by
  have := A.finite
  have := Z.ground.finite
  obtain ⟨E₁, h₁, hE, hK⟩ := include_field (A.field ⊔ Z.ground.field) E
  obtain ⟨E₀, h₀, he, h⟩ := X.enlarge E₁
  exact ⟨E₀, h₀, hE.trans he, fun E' he' =>
    ⟨h E' he', fun a ha => he' (he (hK a ha))⟩⟩

/-- Choose the extended equations in the prescribed field even
on a later model. -/
theorem on_model (H : D.ListOnOpen z A.rate A.field A.exponent)
    (h : Contains E (A.field ⊔ Z.ground.field)) :
    ∃ L : ListBound H (F.slots ρ f.π.a), Contains E L.ground.field := by
  obtain ⟨L, hL⟩ := prepare_list Z H
  exact ⟨L, hL.symm ▸ h⟩

end
end SectionConjecture.LogBound.TorusCharts
