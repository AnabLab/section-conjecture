import SectionConjecture.LogBound.TorusSamples.Cost
import SectionConjecture.LogBound.TorusSamples.Frames
import SectionConjecture.LogBound.OrdinarySamples.Row

/-!
# An additional ordinary row for the torus graph

Sections 17.3 and 23.8. Charge the full list at all centres as
one scalar test on the original draw.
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
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (Y : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists

variable (C : ∀ a : P.Label, Centre P a H) (R : ℕ)


/-- One allowance to use at every scale and alternative. -/
def amount (r : Stages f C₁) (he : α.exponent + e ≤ C₁) :=
  (cost L r he R).choose

omit [NumberField f.π.F] [Algebra f.π.F ℂ] in
/-- Nonnegativity also covers an empty graph and cutoff zero. -/
theorem amount_nonneg (r : Stages f C₁) (he : α.exponent + e ≤ C₁) :
    0 ≤ amount L R r he := (cost L r he R).choose_spec.1

/-- Apply the scalar inequality to this test on the same law
as the other entries. -/
theorem priced [HasFullValueGroup] (pool : Fountain p) (env : Envelope)
    (he : α.exponent + e ≤ C₁) (M a₀ : ℝ) {s₀ : ℝ} (hs : s₀ ≤ 1) (n j : ℕ)
    (hc : Module.finrank ℚ f.π.F * (2 * amount L R r he) ≤ env.F * env.C ^ 2) :
    CostedLists.Priced w P d v Y pool env M a₀ s₀ n j
      (P.ordinaryRow w d v Y (fun a => test L hv (C a) R) n) :=
  CostedLists.Priced.minors _ (amount_nonneg L R r he)
    (fun a => (cost L r he R).choose_spec.2 hv (C a))
    (OrdinarySamples.scalar env P.size.le hs hc)

/-- Successful payment gives the matrix estimates at the chosen
complex embedding of the sampled alternative. -/
theorem selected {n : ℕ} {x : v.Point p P.Label (Request (2 * f.π.a) d) n}
    (hx : (P.ordinaryRow w d v Y (fun a => test L hv (C a) R) n).cost x < 1) :
    Passed L hv (C x.1.1.2.1) R x.1.1.2.2.1 :=
  passed _ _ _ _ _ (P.ordinary_success w d v Y (fun a => test L hv (C a) R) hx)

end
end SectionConjecture.LogBound.TorusSamples
