import SectionConjecture.LogBound.MarkedCatalogue.CommonFits

/-!
# Arc fits of the prescribed series

For the test on `H` of §23.8 (trchoice.tex 321–349 and 407–421, trmean.tex 190–200) the five
payments are priced by `SignedSamples.Five.Fits`: the lead rows at infinity at the arc rate of
(23.2), the constants of the pointwise charge of (23.3), the trace loss, the internal rows at the
common rate of (23.1), and the temperature of the internal test.

The arc rows at infinity do not involve the height of the marked tuple (fxgrid.tex 88–94,
Lemma 23.1 at fxgrid.tex 129–136, trchoice.tex 33–88 and 268–273; addendum Proposition 44, the
proof of (23.2)). On the arc the moving slopes are polylogarithmic, the shared scalar slope is
`k ^ (6 a₊)`, the two final arc gates add the ramp slope `k ^ (1 - a₋ / 2)`, and the arc
parameter `t` has a polylogarithmic slope at its depth `c_* k ^ a`. So the block budget of the
lead rows is checked with the `ordinary` height and the rate `RowCost.arch`, on two kinds of
axes: depth `k ^ s` for every variable other than `t`, and depth `k ^ a` for `t`.

* `FullRows.accepts_blockBudget`: one axis of a block at a prescribed ratio.
* `SignedSamples.MarkedRows.arcBudget_of_gates`: sufficient estimates for the complex arc price of
  a block of marked rows.
* `MarkedCatalogue.FiveData.ArcBudget`, `FiveData.fits`: the price data of a prescribed five-term
  program, and its fits.
* `MarkedCatalogue.Prescribed.arc`, `Prescribed.arc_of_powers`: the field `arc` of
  `CatalogueLevels.Raw` for the prescribed series.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux

variable {L K : Type} [Field K] [NumberField K] {e : L → ℕ+}

/-- **One axis of a block at a prescribed ratio** (§23.5, trchoice.tex 157–206 and 268–273;
addendum Proposition 44). The gates have slope at most `d * (g * X)` in the variable `i` and the
scalar entries none, at a depth of at least `d * Y` up to the factor `5 * g`. Then the block slope
is accepted at every rate above `X / Y`: the archimedean convolution allowance one is paid by
`1 ≤ X`, and the reindexing factor `d` cancels in the ratio. -/
theorem accepts_blockBudget (s t : GrowthBudget K e) (R : ℕ) {i : L} {g d X Y S q : ℝ}
    (hg : 1 ≤ g) (hd : 1 ≤ d) (hX : 1 ≤ X) (hY : 0 < Y)
    (hs : s.slope i ≤ d * (g * X)) (ht : t.slope i ≤ 0)
    (hS : d * Y ≤ 5 * g * S) (hq : X / Y ≤ q) :
    PriceBounds.Accepts (5 * g) q ((blockBudget s t R).slope i) S := by
  have hp : 0 < d := zero_lt_one.trans_le hd
  have h1 : 1 ≤ d * (g * X) :=
    one_le_mul_of_one_le_of_one_le hd (one_le_mul_of_one_le_of_one_le hg hX)
  refine ⟨d * X, d * Y, ⟨mul_pos hp hY, ?_, hS⟩, ?_⟩
  · have hv := (slope_blockBudget_le s t R i).trans (add_le_add hs ht)
    nlinarith only [hv, h1, hg]
  · rwa [mul_div_mul_left _ _ hp.ne']

end

end SectionConjecture.LogBound.FullRows

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PriceRows FullRows CostedLists PriceBounds Scales

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h : ℕ} {q : ℝ} {o : ℕ}

/-- **Sufficient estimates for the complex arc price of a block** (§23.2–5: fxgrid.tex 88–94 and
Lemma 23.1 at 129–136, trchoice.tex 33–88, 157–206 and 257–273, (23.2); addendum Proposition 44).
This is `commonBudget_of_gates` with the `ordinary` height `k ^ (6 a₊)` in place of the common
height, so no bound involves the height of the marked tuple. The size, the orders and the fixed
offset are as for the common price. The offset of the gates is paid by `C`, by the moving order
`D` times the ordinary height and by the Taylor order `T` times `k`. Every variable outside
`time` (sampling, ramp, cusp and error variables) has slope at most `ordinary + ramp` up to the
factor `g` at depth `k ^ σ`, after reindexing by `d`. The variables in `time` (the arc parameter
`t`) have a slope bounded by `g` at depth `k ^ α`. -/
theorem arcBudget_of_gates (B : MarkedRows hk b j h q o) (band : Band)
    {env : Envelope} {M α σ g C D T ε : ℝ} (hg : 1 ≤ g)
    (hN : (Fintype.card B.L : ℝ) ≤ B.N) (hf : B.N ≤ env.F)
    (hz : B.Z ≤ env.F * (κ / κ ^ σ) ^ 2)
    (hlog : 5 * g ≤ env.C * (1 + Real.log κ) ^ env.degree)
    (hD : 0 ≤ D) (hT : 1 ≤ T) (he : ε ≤ 1)
    (hmov : temperature b j * D ≤ 2 * ε * Real.sqrt (Real.log κ))
    (htay : temperature b j * T ≤ 5 * g * (κ * Real.sqrt (Real.log κ)) / κ ^ 9)
    (hfixed : 2 * B.t.offset + 5 * C + max (2 * Real.log B.R) 0 ≤ M)
    (hoff : B.s.offset ≤
      C + g * (D * ordinary band κ + Real.log (2 * D)) + g * ((1 + T) * κ))
    (ht : B.t = rowsScalarBudget B.e B.rows) (time : Set B.L)
    {d : B.L → ℝ} (hd : ∀ i, 1 ≤ d i)
    (hs : ∀ i ∉ time, B.s.slope i ≤ d i * (g * (ordinary band κ + ramp band κ)))
    (hdepth : ∀ i ∉ time, d i * κ ^ σ ≤ 5 * g * B.S i)
    (hts : ∀ i ∈ time, B.s.slope i ≤ d i * g)
    (htd : ∀ i ∈ time, d i * κ ^ α ≤ 5 * g * B.S i) :
    B.CommonBudget env M (ordinary band κ) (RowCost.arch band κ α σ) σ := by
  have hκ : 1 ≤ κ := by linarith
  have hp : 0 < κ := by linarith
  have hG : 1 ≤ 5 * g := by linarith
  refine ⟨hN, 5 * g, D, T, C, ⟨(Nat.cast_nonneg _).trans hN, hf,
    zero_le_one.trans B.one, hz, zero_le_one.trans hG, hlog⟩,
    Orders.of_raw hk hG hD hT he hmov htay, hfixed, ?_, fun i ↦ ?_⟩
  · rwa [mul_div_cancel_left₀ _ (by norm_num : (5 : ℝ) ≠ 0)]
  have ht' : B.t.slope i ≤ 0 := by
    rw [ht]
    simp [rowsScalarBudget]
  have h₁ : 0 ≤ κ⁻¹ := inv_nonneg.mpr hp.le
  by_cases hi : i ∈ time
  · refine accepts_blockBudget B.s B.t B.R hg (hd i) le_rfl (Real.rpow_pos_of_pos hp α)
      ((hts i hi).trans_eq (by rw [mul_one])) ht' (htd i hi) ?_
    have h₂ : 0 ≤ κ ^ (6 * band.upper) / κ ^ σ := by positivity
    have h₃ : 0 ≤ κ ^ (1 - band.lower / 2) / κ ^ σ := by positivity
    rw [RowCost.arch, one_div]
    linarith only [h₁, h₂, h₃]
  · have hr : 0 ≤ ramp band κ := Real.rpow_nonneg hp.le _
    refine accepts_blockBudget B.s B.t B.R hg (hd i)
      ((ordinary_one band hκ).trans (le_add_of_nonneg_right hr)) (Real.rpow_pos_of_pos hp σ)
      (hs i hi) ht' (hdepth i hi) ?_
    have h₂ : 0 ≤ (κ ^ α)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hp.le _)
    rw [RowCost.arch, ordinary, ramp, add_div]
    linarith only [h₁, h₂]

end

end SectionConjecture.LogBound.SignedSamples.MarkedRows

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
open Flags SignedSamples RowAssembly PriceBounds

variable [HasFullValueGroup] (pool : Fountain p) {h : ℕ} {q W : ℝ}
variable {w P v R} {env : Envelope} {M : ℝ}

section Five

omit [NumberField f.π.F]

/-- **The price data of a prescribed five-term program** (§23.4–5 and §23.8: trchoice.tex
257–273, 321–349 and 407–421; trmean.tex 190–200; addendum Proposition 44). At the exponents
`x.α`, `x.σ` of the program: the lead rows meet the complex arc price at every label (the
`ordinary` height and the rate `RowCost.arch` of (23.2), with no height of the marked tuple), the
normalisation, count and rate of the positive arc term meet the size conditions of the pointwise
charge (23.3), the trace loss fits, and the internal rows meet the common price of (23.1) at every
label. The temperature bound of the internal test is kept apart (`FiveData.fits`). -/
def FiveData.ArcBudget (x : FiveData w P v R n j h q W) (env : Envelope) (M : ℝ) : Prop :=
  (∀ a, (x.lead a).CommonBudget env M (ordinary r.window.toBand (r.round.k i))
      (RowCost.arch r.window.toBand (r.round.k i) x.α x.σ) x.σ) ∧
    Size (r.round.k i) x.σ env.F env.C env.degree x.count x.Z x.rate ∧
    x.loss.Fits env x.σ ∧
    ∀ a, (x.internal a).CommonBudget env M (commonHeight w P) (commonRate w P x.σ) x.σ

/-- **The five payments of a prescribed `H` program fit** (§23.8, trchoice.tex 321–349 and
407–421). The lead rows are read with the sign `true` and the internal rows with the sign
`false`, and each suite is bounded by `MarkedRows.bounded_suite`. The choice of request does not
enter the bound. -/
theorem FiveData.fits (x : FiveData w P v R n j h q W) (ν : Request (2 * f.π.a) d)
    (hb : 3 ≤ n) (hx : x.ArcBudget env M) (hw : v.weight x.u ≤ (r.round.k i : ℝ) ^ x.α) :
    (x.five d pool ν hb).Fits env M :=
  ⟨fun a ↦ (x.lead a).bounded_suite (hx.1 a) true, hx.2.1, hx.2.2.1,
    fun a ↦ (x.internal a).bounded_suite (hx.2.2.2 a) false, hw⟩

end Five

attribute [local instance] Prescribed.finite

namespace Prescribed

variable {d} {D₀ : ℕ} (ρ : Prescribed w P d v R D₀)

omit [NumberField f.π.F] in
/-- **The arc fits of the prescribed series** (§23.8, trchoice.tex 321–349 and 407–421): the field
`arc` in `CatalogueLevels.Raw` for the series of `Prescribed`. It suffices that every fixed entry
for `H` has admissible exponents, the temperature bound of its internal test and its price data
for all sufficiently late cloud indices, with an offset depending on the entry and the replica.
On a subsequence some entry recurs, as there are finitely many, and its offset is used. -/
theorem arc (env : Envelope)
    (hc : ∀ j (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d) (he : e.test = .H),
      ∃ M : ℝ, ∀ᶠ n in atTop, ∀ hn : ρ.start j ≤ n,
        r.window.admits (ρ.five n j hn e he).α (ρ.five n j hn e he).σ ∧
        v.weight (ρ.five n j hn e he).u ≤ (r.round.k i : ℝ) ^ (ρ.five n j hn e he).α ∧
        (ρ.five n j hn e he).ArcBudget env M) :
    ∀ j, ∀ u : ℕ → ℕ, StrictMono u → ∀ y : ∀ m, (ρ.series pool (u m) j).J,
      ∃ L : ℝ, ∃ᶠ m in atTop,
        r.window.admits ((ρ.series pool (u m) j).α (y m)) ((ρ.series pool (u m) j).σ (y m)) ∧
          ((ρ.series pool (u m) j).arc (y m)).Fits env L := by
  intro j u hu y
  let E := {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // e.test = .H}
  let z (m : ℕ) : E := ⟨(y m).val, (y m).property.2⟩
  have hf : ∃ᶠ m in atTop, ∃ e : E, z m = e := Frequently.of_forall fun m ↦ ⟨_, rfl⟩
  obtain ⟨e, he⟩ := frequently_exists.mp hf
  obtain ⟨M, hM⟩ := hc j e.1 e.2
  refine ⟨M, (he.and_eventually (hu.tendsto_atTop.eventually hM)).mono ?_⟩
  rintro m ⟨hm, hn⟩
  subst e
  obtain ⟨hα, hw, h⟩ := hn (y m).property.1
  exact ⟨hα, FiveData.fits d pool _ (y m).val.ν ((ρ.three j).trans (y m).property.1) h hw⟩

omit [NumberField f.π.F] in
/-- **The arc fits with receiver factors that are powers of the scale** (§23.5 and §23.8;
blueprint `Proof-PrescribedRows.md` §13: the internal test of an arc program uses the weight
`k ^ a` of its arc exponent). If every temperature level has the weight `k ^ power u`, the
temperature bound of the internal test of an entry for `H` reduces to `power u ≤ α`. -/
theorem arc_of_powers (env : Envelope) (power : v.Λ → ℝ)
    (hweight : ∀ u, v.weight u = (r.round.k i : ℝ) ^ power u)
    (hc : ∀ j (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d) (he : e.test = .H),
      ∃ M : ℝ, ∀ᶠ n in atTop, ∀ hn : ρ.start j ≤ n,
        r.window.admits (ρ.five n j hn e he).α (ρ.five n j hn e he).σ ∧
        power (ρ.five n j hn e he).u ≤ (ρ.five n j hn e he).α ∧
        (ρ.five n j hn e he).ArcBudget env M) :
    ∀ j, ∀ u : ℕ → ℕ, StrictMono u → ∀ y : ∀ m, (ρ.series pool (u m) j).J,
      ∃ L : ℝ, ∃ᶠ m in atTop,
        r.window.admits ((ρ.series pool (u m) j).α (y m)) ((ρ.series pool (u m) j).σ (y m)) ∧
          ((ρ.series pool (u m) j).arc (y m)).Fits env L := by
  apply ρ.arc pool env
  intro j e he
  obtain ⟨M, hM⟩ := hc j e he
  refine ⟨M, hM.mono fun n hn hs ↦ ?_⟩
  obtain ⟨hα, hu, h⟩ := hn hs
  refine ⟨hα, ?_, h⟩
  rw [hweight]
  exact Real.rpow_le_rpow_of_exponent_le P.size.le hu

end Prescribed

end

end SectionConjecture.LogBound.MarkedCatalogue
