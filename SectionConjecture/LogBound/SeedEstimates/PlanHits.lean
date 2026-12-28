import SectionConjecture.LogBound.SeedEstimates.RequestTarget
import SectionConjecture.LogBound.SeedEstimates.RequestAntipodal

/-!
# The marked comparison on one product line

The bound depends only on the plan. Every angle uses the same pair
of functions and one integral matrix at the full product rank.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix VariationTuple HodgeBounds HodgeBounds.FourierGates HodgeBounds.DiagramBounds
open ArchSlice.Wire.Letters
open scoped LaurentSeries

open RootedSweep

variable [Tangent.Current]

/-- Read the two simultaneous rays at the actual pair of angles, retaining
the width of the very pairing on which the hits are taken. -/
theorem GradePresentation.Home.angles {m : FI} {A : GradePresentation m}
    {ℓ : PrescribedBranch ℂ} {x y : Spin → Smooth m.α} (h : A.Home ℓ x y)
    {W : ℕ} (small : A.V.B.L < W) :
    ∃ d₀ : GL m.α ℤ_[2],
      (∀ z, x z = placed d₀ (y z)) ∧ (∀ z, (x z).B.L < W) ∧
      ∀ b θ, ∃ s τ, Source.AtAngles ℓ b θ s τ ∧
        A.V.Hit (RingHom.id ℂ) s τ (y (DiagramBounds.pair b θ)) := by
  obtain ⟨d₀, home⟩ := h.1
  refine ⟨d₀, home, fun z => ?_, fun b θ => ⟨_, _, ⟨rfl, rfl⟩, h.2 (DiagramBounds.pair b θ)⟩⟩
  obtain ⟨f, e⟩ := h.2 z
  rw [home, e]
  exact small

/-- When the note is taken at the actual landing, even the change
of marking can be fixed to be the identity. -/
theorem GradePresentation.Home.diagonal_angles {m : FI} {A : GradePresentation m}
    {ℓ : PrescribedBranch ℂ} {y : Spin → Smooth m.α} (h : A.Home ℓ y y)
    {W : ℕ} (small : A.V.B.L < W) :
    (∀ z, y z = placed 1 (y z)) ∧ (∀ z, (y z).B.L < W) ∧
      ∀ b θ, ∃ s τ, Source.AtAngles ℓ b θ s τ ∧
        A.V.Hit (RingHom.id ℂ) s τ (y (DiagramBounds.pair b θ)) := by
  obtain ⟨_, _, width, hit⟩ := h.angles small
  exact ⟨h.identity, width, hit⟩

universe z v

namespace Requests

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    {N : Generators d} {B : Tests N}

/-- The actual tuple of target arcs, the ordered grades and the
comparison with one fixed integral change through all spins. -/
theorem plan_hits {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s) :
    ∃ n : ℕ, (∀ c, (at_code.{z,v} p h c).2.fee ≤ n) ∧
      ∀ (c : p.tree.Code) (ℓ : PrescribedBranch ℂ) (w : EmbeddingReturn E.1),
      let q := requests.{z,v} p h c
      let f := (at_code.{z,v} p h c).1
      let u := (at_code.{z,v} p h c).2
      let A := u.atArcs (q.arcsAt ℓ w)
      A.Bright u.fee ∧ A.Antipodal ∧
      Fintype.card (p.tree.input c).2.n.α ≤ n ∧ A.V.B.L < n + 1 ∧
      ((∀ j, ∃ m, ((q.ask j).gradeAt ℓ w).Fits m (ℓ.S true) (M5.rootAngle ℓ)) →
        let y := f.direct ℓ (atLanding w)
        (∀ z, y z = placed 1 (y z)) ∧ (∀ z, (y z).B.L < n + 1) ∧
          ∀ b θ, ∃ s τ, Source.AtAngles ℓ b θ s τ ∧
            A.V.Hit (RingHom.id ℂ) s τ (y (DiagramBounds.pair b θ))) ∧
      ((∀ j, (q.ask j).FitsAt ℓ w) →
        ∃ d₀ : GL (p.tree.input c).2.n.α ℤ_[2],
          (∀ z, f.direct ℓ w z = placed d₀ (f.diag ℓ w z)) ∧
          (∀ z, (f.direct ℓ w z).B.L < n + 1) ∧
          ∀ b θ, ∃ s τ, Source.AtAngles ℓ b θ s τ ∧
            A.V.Hit (RingHom.id ℂ) s τ (f.diag ℓ w (DiagramBounds.pair b θ))) := by
  obtain ⟨n, bound⟩ := uniform_variation.{z,v} p h
  refine ⟨n, fun c => (bound c).1, ?_⟩
  intro c ℓ w q f u A
  obtain ⟨bright, rank, width⟩ := (bound c).2 (q.arcsAt ℓ w)
  exact ⟨bright, u.antipodal _, rank, width,
    fun fits => (u.on_diagonal ℓ w fits).diagonal_angles width,
    fun fits => (u.at_target ℓ w fits).angles width⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
