import SectionConjecture.LogBound.OrdinaryLevels.Fill
import SectionConjecture.LogBound.OrdinaryLevels.Budget
import SectionConjecture.LogBound.RowExtension.Start

/-!
# The initial list for arbitrary prescribed parameters

Section 23.8. A first experiment with one arithmetic row and both thermal tests.
-/

namespace SectionConjecture.LogBound.OrdinaryLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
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

open MarkedCentres MarkedAgreement PriceRows Scales
attribute [local instance] Minors.field Minors.number Minors.finite labels_finite
variable [Finite σ] [Finite ρ]
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection OrdinarySamples

variable {d : ℕ} {Y : Roof qbar Set.univ}

open ThermalSamples RowExtension
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds


variable (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
  (B : Disk l.T ℂ_[p]) (t d : ℕ) (Y : Roof qbar Set.univ) (place : Reverse.Place p)
  (A : SmallDivision.Patch T ℂ_[p]) (H : D.ListOnOpen z α K e) (R : ℕ) (pair : Pair p Y)
  (he : e ≤ C₁) (V : Opens D) (w : Working V) (watch : Finset D.S)

/-- The initial format before putting the ordinary row in
place. The working neighborhoods and every requested accuracy
test are kept unchanged. -/
def blank : Frame D :=
  ⟨V, w, ⟨0, budget (Module.finrank ℚ f.π.F) (amount r H R he), le_max_right _ _, watch⟩⟩

/-- Fill the first list with the prescribed parameters and both
thermal tests, on every packet in the stated open. No assumption
on the availability of the other arithmetic rows is needed here. -/
theorem initial (hs : A.ball.s ⊆ B.s) (hr : B.r ≤ A.ball.r)
    (hw : V.W ⊆ MarkedJets.domain H)
    (params : ∀ i, Packet r E D B V.W t i w.w.q → Parameters) :
    Fill r E B t d Y place (extendFrame (blank r H R he V w watch) 1) (fun i v =>
      Equipped v pair ∧
        (∃ C : ∀ a : v.pkt.Label, Centre v.pkt a H, Present v C R) ∧
        v.params = params i v.pkt) := by
  apply OrdinaryLevels.fill A H R pair hs hr hw he (fits (Nat.cast_nonneg _) _)
  let _ := place.valuation
  refine Eventually.of_forall fun i _ P => ?_
  let empty : ∀ n, ℕ → Fin 0 → Entry (P.draw w.w d (params i P) Y n) :=
    fun _ _ j => Fin.elim0 j
  exact ⟨⟨params i P, start empty, noReports (start empty)⟩,
    start_checks empty (fun _ j => Fin.elim0 j), fun _ => rfl⟩

end
end SectionConjecture.LogBound.OrdinaryLevels
