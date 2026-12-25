import SectionConjecture.LogBound.TorusSamples.Outcome
import SectionConjecture.LogBound.RowExtension.Squares

/-!
# Starting the marked list with the larger matrix test

Section 17.3 and §23.8. Append all other tests to this one.
The original labels and the thermal mesh are unchanged.
-/

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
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
attribute [local instance] finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection

variable {d : ℕ} {Y : Roof qbar Set.univ}


open RowExtension

variable (g : Frame D) (P : Packet r E D B g.want.W t i g.work.w.q)
  (d : ℕ) (v : Parameters) (Y : Roof qbar Set.univ)
  (C : ∀ a : P.Label, Centre P a H) (R : ℕ)

/-- The first row can be repeated across the available slots.
One slot at each replica suffices. The cloud keeps only the square
indices `n` (`IsSquare (n + 1)`), on which the receiver scores are
exact (`PriceRows.scored_frost_square`, together with its rational
score condition). This restriction is a choice of the formalization
inside the ultrafilter cloud limit of the Addendum (l.483, l.936),
where exactness at `p` comes from rounding (l.257); §23.1 does not
use square indices. -/
def initial : Content g d Y P :=
  let rows : ∀ n, ℕ → Fin g.format.count → Entry (P.draw g.work.w d v Y n) :=
    fun n _ _ => P.ordinaryRow g.work.w d v Y (fun a => test L hv (C a) R) n
  ⟨v, startSquares rows, noReports (startSquares rows)⟩

/-- The initial cloud keeps exactly the square indices. -/
@[simp] theorem initial_keep (j n : ℕ) :
    (initial L hv g P d v Y C R).cloud.keep j n ↔ IsSquare (n + 1) := Iff.rfl

/-- The full torus test is present before all other comparisons. -/
theorem present (h : 0 < g.format.count) :
    Present L hv (initial L hv g P d v Y C R).level C R :=
  fun _ _ => ⟨⟨0, h⟩, rfl⟩

/-- The initial cloud has no discarded sets. The same allowance
works before specifying any active mesh or exponent pair. -/
theorem checks [HasFullValueGroup] (pool : Fountain p)
    (he : α.exponent + e ≤ C₁)
    (hc : Module.finrank ℚ f.π.F * (2 * amount L R r he) ≤
      g.format.env.F * g.format.env.C ^ 2) :
    Checks (initial L hv g P d v Y C R).cloud pool g.format.env := by
  have hu : 0 < r.window.upper := div_pos r.window.gamma.1 (by norm_num)
  have hd : 0 < r.window.δ := div_pos r.window.positive (by norm_num)
  have h : r.window.admits r.window.upper (1 - r.window.δ) :=
    ⟨⟨by unfold Band.lower; linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩
  apply startSquares_checks
  exact fun j _ => ⟨0, Eventually.of_forall fun n => ⟨_, _, h,
    priced L hv g.work.w P d v Y C R pool g.format.env he 0 _ (by linarith) n j hc⟩⟩

end
end SectionConjecture.LogBound.TorusSamples
