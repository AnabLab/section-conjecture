import Mathlib.FieldTheory.Normal.Closure
import SectionConjecture.LogBound.MarkedAgreement.Plan
import SectionConjecture.LogBound.TorusCharts.Transfer

/-!
# Include all conjugates of the fixed path coefficients

Proof-GroundFields §4. The smaller field and a finite set of new
coefficients fit in one finite normal extension. Enlarge the field
of the marked sample before choosing the ring and packet. This also
retains all tests of the original plan.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedAgreement

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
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
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres MarkedTransfer

variable {A : MarkedJets.Preparation T z} [Algebra.IsAlgebraic ℚ k]

/-- The field can contain the tower fixed before choosing the
paths, and the coefficients of all the required copies of paths.
Every larger receiver field works for the whole finite family. -/
theorem Plan.include_conjugates (X : Plan s c A)
    (K₂ : IntermediateField ℚ k) [FiniteDimensional ℚ K₂] (S : Finset k)
    (E : IntermediateField f.π.F ℂ_[p]) [FiniteDimensional f.π.F E] :
    ∃ K₀ : IntermediateField ℚ k, FiniteDimensional ℚ K₀ ∧ Normal ℚ K₀ ∧
      K₂ ≤ K₀ ∧ (∀ a ∈ S, a ∈ K₀) ∧
      ∃ E₀ : IntermediateField f.π.F ℂ_[p], FiniteDimensional f.π.F E₀ ∧ E ≤ E₀ ∧
        ∀ E' : IntermediateField f.π.F ℂ_[p], E₀ ≤ E' →
          X.Included E' ∧ TorusCharts.Contains E' K₀ := by
  let L := IntermediateField.adjoin ℚ (S : Set k)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    (fun a _ => Algebra.IsIntegral.isIntegral a)
  let K₀ := IntermediateField.normalClosure ℚ (K₂ ⊔ L : IntermediateField ℚ k) k
  have h : K₂ ⊔ L ≤ K₀ := IntermediateField.le_normalClosure _
  have : Normal ℚ k := { splits' := fun _ => IsAlgClosed.splits _ }
  have hf : FiniteDimensional ℚ K₀ := by
    unfold K₀
    infer_instance
  refine ⟨K₀, hf, ?_, le_sup_left.trans h, fun a ha => ?_, ?_⟩
  · unfold K₀
    infer_instance
  · exact (show L ≤ K₀ from le_sup_right.trans h) (IntermediateField.subset_adjoin ℚ _ ha)
  · obtain ⟨D, hd, hE, hx⟩ := X.enlarge E
    obtain ⟨E₀, he, hD, hy⟩ := include_field K₀ D
    exact ⟨E₀, he, hE.trans hD, fun E' h' =>
      ⟨hx E' (hD.trans h'), fun a ha => h' (hy a ha)⟩⟩

end
end SectionConjecture.LogBound.MarkedAgreement
