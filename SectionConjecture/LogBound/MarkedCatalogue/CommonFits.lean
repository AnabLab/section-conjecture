import SectionConjecture.LogBound.MarkedCatalogue.CommonBudget
import SectionConjecture.LogBound.MovingGates.PoweredArc

/-!
# Common fits of the prescribed series

In §23.8 a common test is read with both signs at one threshold. Use the same
growth estimates for the two suites. For a varying sequence of tests, pass to
a fixed request, test, alternative, strike and order before fixing the offset.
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

variable (w P) in
omit [NumberField f.π.F] [HasFullValueGroup] in
/-- The factor multiplying the logarithmic height in the common comparison is
large enough to pay for the archimedean allowance in §23.5. -/
theorem one_le_commonHeight : 1 ≤ commonHeight w P := by
  have hk : 1 ≤ (r.round.k i : ℝ) := P.size.le
  have hh : 0 ≤ markedHeight w P := by
    exact add_nonneg (add_nonneg zero_le_one (Arith.affineHeight_nonneg _)) (Real.log_nonneg hk)
  have hu : 0 ≤ r.window.upper := div_nonneg r.window.gamma.1.le (by norm_num)
  exact (Real.one_le_rpow hk (by positivity : 0 ≤ 6 * r.window.upper)).trans
    (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hk) _) hh))

section Four

omit [NumberField f.π.F]

/-- Price the gates at each label and bound the temperature of the common
receiver. These data are independent of the request and of the two signs.
See §23.5 and §23.8, trchoice.tex 345–349 and 407–421. -/
def FourData.CommonBudget (x : FourData w P v n j h q W) (env : Envelope)
    (M α σ : ℝ) : Prop :=
  (∀ a, (x.rows a).CommonBudget env M (commonHeight w P) (commonRate w P σ) σ) ∧
  v.weight x.u ≤ (r.round.k i : ℝ) ^ α

/-- Each of the two signed comparisons of §23.8 meets the common price bound
at both places. The choice of request does not enter the bound. -/
theorem FourData.fits (x : FourData w P v n j h q W)
    (ν : Request (2 * f.π.a) d) (hb : 3 ≤ n) (hx : x.CommonBudget env M α σ) :
    (x.four d pool ν hb).Fits env M α σ := by
  exact ⟨fun a ↦ (x.rows a).bounded_suite (hx.1 a) true, hx.2,
    fun a ↦ (x.rows a).bounded_suite (hx.1 a) false, hx.2⟩

end Four

attribute [local instance] Prescribed.finite

namespace Prescribed

variable {d} {D₀ : ℕ} (ρ : Prescribed w P d v R D₀)

omit [NumberField f.π.F] in
/-- The common comparisons in `CatalogueLevels.Raw.common` for the series of §23.8.
It suffices to bound the marked rows of each fixed entry for all sufficiently late
cloud indices. Finiteness of the prescribed entries gives one recurring entry
on any subsequence, so the offset can depend on that entry and the replica. -/
theorem common (env : Envelope)
    (hc : ∀ j (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d) (he : e.test ≠ .H),
      ∃ M : ℝ, ∀ᶠ n in atTop, ∀ hn : ρ.start j ≤ n, ∃ α σ, r.window.admits α σ ∧
        (ρ.four n j hn e he).CommonBudget env M α σ) :
    ∀ j, ∀ u : ℕ → ℕ, StrictMono u → ∀ x : ∀ m, (ρ.series pool (u m) j).I,
      ∃ M : ℝ, ∃ᶠ m in atTop, ∃ α σ, r.window.admits α σ ∧
        ((ρ.series pool (u m) j).common (x m)).Fits env M α σ := by
  intro j u hu x
  let E := {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // e.test ≠ .H}
  let y (m : ℕ) : E := ⟨(x m).val, (x m).property.2⟩
  have hf : ∃ᶠ m in atTop, ∃ e : E, y m = e := Frequently.of_forall fun m ↦ ⟨_, rfl⟩
  obtain ⟨e, he⟩ := frequently_exists.mp hf
  obtain ⟨M, hM⟩ := hc j e.1 e.2
  refine ⟨M, (he.and_eventually (hu.tendsto_atTop.eventually hM)).mono ?_⟩
  rintro m ⟨hm, hn⟩
  subst e
  obtain ⟨α, σ, hασ, h⟩ := hn (x m).property.1
  exact ⟨α, σ, hασ, FourData.fits d pool _ (x m).val.ν
    ((ρ.three j).trans (x m).property.1) h⟩

omit [NumberField f.π.F] in
/-- With the receiver factors chosen as powers of the scale (§23.5), the
upper endpoint of the weight band works for every common entry. This proves
the temperature condition once for all requests, strikes and signs. -/
theorem common_of_powers (env : Envelope)
    (power : v.Λ → ℝ)
    (hweight : ∀ u, v.weight u = (r.round.k i : ℝ) ^ power u)
    (hupper : ∀ u, power u ≤ r.window.upper)
    (hc : ∀ j (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d) (he : e.test ≠ .H),
      ∃ M : ℝ, ∀ᶠ n in atTop, ∀ hn : ρ.start j ≤ n, ∃ σ,
        σ ∈ Set.Icc (1 - r.window.δ) (1 - r.window.δ / 2) ∧
        ∀ a, ((ρ.four n j hn e he).rows a).CommonBudget env M
          (commonHeight w P) (commonRate w P σ) σ) :
    ∀ j, ∀ u : ℕ → ℕ, StrictMono u → ∀ x : ∀ m, (ρ.series pool (u m) j).I,
      ∃ M : ℝ, ∃ᶠ m in atTop, ∃ α σ, r.window.admits α σ ∧
        ((ρ.series pool (u m) j).common (x m)).Fits env M α σ := by
  have hu : 0 ≤ r.window.upper := div_nonneg r.window.gamma.1.le (by norm_num)
  have hlo : r.window.lower ≤ r.window.upper := half_le_self hu
  apply ρ.common pool env
  intro j e he
  obtain ⟨M, hM⟩ := hc j e he
  refine ⟨M, hM.mono ?_⟩
  intro n hn hs
  obtain ⟨σ, hσ, h⟩ := hn hs
  refine ⟨r.window.upper, σ, ⟨⟨hlo, le_rfl⟩, hσ⟩, h, ?_⟩
  rw [hweight]
  exact Real.rpow_le_rpow_of_exponent_le P.size.le (hupper _)

end Prescribed

end

end SectionConjecture.LogBound.MarkedCatalogue
