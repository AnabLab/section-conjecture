import SectionConjecture.LogBound.OrdinaryLevels.Receivers
import SectionConjecture.LogBound.MarkedLimits.Branch

/-!
# All Taylor tests at the chosen representative

Sections 12–14, Proposition 12.1 (`prop:two`) and Lemma 14.1. Keep the originally chosen representative for the marked displacement.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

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
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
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

variable (X : MarkedAgreement.Plan s c A) {F : Prescription D} (v : Level r E B t d Y F i)
  (C : ∀ a : v.pkt.Label, Centre v.pkt a H)
  (sel : ℕ → ℕ) (o₀ : (v.stage.T.retain sel).experiment.Outcome)

open MarkedLimits
variable {j : v.pkt.point.C.sample.R.reps} (ν : Request (2 * f.π.a) d)

/-- The centre at infinity, after applying the chosen embedding
at the receiver. Every cutoff and column uses this same map. -/
def AgreesAt (j : v.pkt.point.C.sample.R.reps) : Prop :=
  let p₀ := (v.basePoint sel o₀).2
  let ψ := (p₀.2.2 ν).comp (C p₀.1).ext.toQ
  let g := (C p₀.1).g
  ψ ∘ MarkedJets.entries g (r.level i) = localEntries v.pkt u z j ∧
    ∀ R : ℕ,
      (∀ b : Labels H R, MvPolynomial.aeval (localEntries v.pkt u z j)
        (H.list.rows (r.level i) R b) = 0) ∧
      ∀ d : ℕ, (matrix d (algebraMap k k) (MarkedJets.entries g (r.level i))
        (H.list.rows (r.level i) R)).map ψ =
          matrix d (algebraMap k ℂ_[p]) (localEntries v.pkt u z j)
            (H.list.rows (r.level i) R)

omit [Algebra.IsAlgebraic ℚ k] [Finite σ] [Finite ρ] in
/-- Any realization of the marked reading works, so the
representative used for the short digits also suffices for
the equations. No second choice of a branch is necessary. -/
theorem agreesAt (hi : X.Included E) (hg : F.W ⊆ X.guard D)
    (hj : AtIndex v sel o₀ ν j) : AgreesAt v C sel o₀ ν j := by
  obtain ⟨φ, β, hφ⟩ := hj
  let p₀ := (v.basePoint sel o₀).2
  let ψ := p₀.2.2 ν
  have hw := v.records sel o₀ ν
  have he := X.entry_eq (C p₀.1) ψ hi hg hw j φ hφ.1 hφ.2.2.1 hφ.2.2.2.2.2
  refine ⟨he, fun R => ?_⟩
  have hc := X.equations (C p₀.1) ψ hi hw (r.level i) R
  exact ⟨zero_eq _ _ _ _ _ hc he rfl (MarkedJets.vanish (C p₀.1).g _ R),
    taylor_eq _ _ _ _ _ hc he⟩

end
end SectionConjecture.LogBound.CatalogueLevels
