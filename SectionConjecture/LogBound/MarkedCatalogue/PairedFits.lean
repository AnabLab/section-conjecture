import SectionConjecture.LogBound.MarkedCatalogue.CommonFits
import SectionConjecture.LogBound.MarkedCatalogue.FixedOffsets

/-!
# The common subsequence estimate from the paired gate costs

§23.8 and addendum Proposition 44. Fix the rational coefficients, stack bound
and constant parts of the two gate contributions before the cloud index. All
labels of a prescribed entry at that index use one admissible exponent.
-/

namespace SectionConjecture.LogBound.MarkedCatalogue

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

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags SignedSamples RowAssembly

variable [HasFullValueGroup] (pool : Fountain p) {h : ℕ} {q W : ℝ}
variable {w P v R} {env : Envelope} {M α σ : ℝ}
attribute [local instance] Prescribed.finite

namespace Prescribed

variable {d} {D₀ : ℕ} (ρ : Prescribed w P d v R D₀)

omit [NumberField f.π.F] in
/-- The common component of `CatalogueLevels.Raw` for prescriptions satisfying
the physical bounds on the two parts of each block. -/
theorem common_of_parts (env : Envelope)
    (power : v.Λ → ℝ)
    (hweight : ∀ u, v.weight u = (r.round.k i : ℝ) ^ power u)
    (hupper : ∀ u, power u ≤ r.window.upper)
    (hc : ∀ j (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d) (he : e.test ≠ .H),
      ∃ F : MarkedRows.Fixed, ∀ᶠ n in atTop, ∀ hn : ρ.start j ≤ n, ∃ σ,
        σ ∈ Set.Icc (1 - r.window.δ) (1 - r.window.δ / 2) ∧
        ∀ a, ((ρ.four n j hn e he).rows a).Parts F env (commonHeight w P) σ) :
    ∀ j, ∀ u : ℕ → ℕ, StrictMono u → ∀ x : ∀ m, (ρ.series pool (u m) j).I,
      ∃ M : ℝ, ∃ᶠ m in atTop, ∃ α σ, r.window.admits α σ ∧
        ((ρ.series pool (u m) j).common (x m)).Fits env M α σ := by
  apply ρ.common_of_powers pool env power hweight hupper
  intro j e he
  obtain ⟨F, hf⟩ := hc j e he
  refine ⟨F.offset, ?_⟩
  filter_upwards [hf] with n hn hs
  obtain ⟨σ, hσ, h⟩ := hn hs
  exact ⟨σ, hσ, fun a => (h a).budget (one_le_commonHeight w P)⟩

end Prescribed
end
end SectionConjecture.LogBound.MarkedCatalogue
