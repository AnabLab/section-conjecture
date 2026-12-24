import SectionConjecture.LogBound.TorusSamples.Start
import SectionConjecture.LogBound.CatalogueLevels.Joint

/-!
# One envelope for both scalar tests

Sections 17.3 and 23.8. The graph test and the original test
are paid on the same draw. The two constants are fixed together,
with the original power of the logarithm.
-/

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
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

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}


/-- A chart exponent large enough for the joint estimate also
works for the original equations. -/
theorem old {n : ℕ} (he : n + e ≤ C₁) : e ≤ C₁ :=
  (Nat.le_add_left _ _).trans he

/-- One allowance, valid for each of the two scalar tests. -/
def maximum (r : Stages f C₁) (he : α.exponent + e ≤ C₁) (R : ℕ) : ℝ :=
  max (TorusSamples.amount L R r he) (OrdinarySamples.amount r H R (old he))

/-- The first slot is for the enlarged list with torus entries.
The working neighborhoods and watch list are retained verbatim. -/
def front (r : Stages f C₁) (he : α.exponent + e ≤ C₁) (R : ℕ) (U : Opens D)
    (w : Working U) (watch : Finset D.S) (env : Envelope) : Frame D :=
  ⟨U, w, ⟨1, allowance env (Module.finrank ℚ f.π.F) (maximum L r he R),
    le_max_right _ _, watch⟩⟩

/-- The common price covers each of the two tests in its own slot. -/
theorem enough {b c f : ℝ} (env : Envelope) (hf : 0 ≤ f) :
    let A := allowance env f (max b c)
    f * (2 * b) ≤ A.F * A.C ^ 2 ∧ f * (2 * c) ≤ A.F * A.C ^ 2 := by
  have h := CatalogueLevels.enough env hf (max b c)
  exact ⟨le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two) hf) h,
    le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two) hf) h⟩

end
end SectionConjecture.LogBound.TorusLevels
