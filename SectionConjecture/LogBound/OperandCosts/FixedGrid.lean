import SectionConjecture.LogBound.OperandCosts.Estimates

/-!
# A fixed rounding margin on each replica

Trmean 190–222 and trchoice 371–425. The trial rows in a replica
must read one pair of rounded expressions throughout the raw cloud.
Reserve a quarter of the tolerance in the envelope before placing
the banks. Install both orders and the internal H block at this
step, independent of the raw day, the label and the address.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists
namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

open Construction ProgramModes

variable (hi : g.threshold ≤ i) {z : Regime}
  (V : Calendars r.window.toBand g.depth (r.round.k i) z)
  (T : OperandLetters.Instructions (2 * f.π.a) d g.Active)

open SignedSamples OperandSheets OperandCosts
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number


/-- Reserve room on all five tests of the issued instruction table.
Neither the calendar nor the placement enters this bound. -/
def ScoreRoom (η : ℝ) : Prop :=
  ∀ n j ν y t, (T.design n j ν y t).pair.scoreBound +
    (g.cutoff + η / 4) ≤ g.env.F

namespace Placements

variable {g P hi V T} {A : g.Placements P hi V T} (u : A.Priced)
  {η : ℝ} (hη : 0 < η) (room : g.ScoreRoom T η)

/-- A step in the original units of the replica. -/
def fixedMargin (κ η : ℝ) (j : ℕ) : ℝ :=
  (η / 2 - η / 4) * signal κ j

include hη in
theorem fixedMargin_pos {κ : ℝ} (hk : 2 ≤ κ) (j : ℕ) :
    0 < fixedMargin κ η j :=
  mul_pos (by linarith) (signal_pos (one_lt_two.trans_le hk) _)

theorem fixedMargin_units {κ : ℝ} (hk : 2 ≤ κ) (n j : ℕ) :
    fixedMargin κ η j / (units hk n j).R = η / 4 := by
  rw [fixedMargin, show (units hk n j).R = signal κ j from rfl,
    mul_div_cancel_right₀ _ (signal_pos (one_lt_two.trans_le hk) j).ne']
  ring

include hη room in
/-- In particular the strict room needed to complete the idle entries. -/
theorem room_at_cutoff (n j : ℕ) (ν : Request (2 * f.π.a) d) (y : g.Active) (t : LogBound.Test) :
    (T.design n j ν y t).pair.scoreBound + g.cutoff < g.env.F :=
  lt_of_lt_of_le (add_lt_add_right (by linarith : g.cutoff < g.cutoff + η / 4) _)
    (room n j ν y t)

include u room in
theorem Priced.fixedFits (n j : ℕ) (hn : (g.issuedCounts P hi V T).start j ≤ n) (ν y t a) :
    (A.main n j hn ν y t a).Fits (P.two w.w) n j
      (g.cutoff + fixedMargin (r.round.k i) η j / (units (P.two w.w) n j).R) g.env := by
  apply enlarge (u.main n j hn ν y t a)
  rw [fixedMargin_units]
  exact room n j ν y t

variable (cost : Prices g i z T.limit)

/-- The two unsigned operand blocks before the choice of strike.
The H internal block uses the same grid as the main block. -/
def Priced.fixedPairs :
    g.OperandPairs P hi V (T.terms (one_lt_two.trans_le (P.two w.w))) where
  margin _ j := fixedMargin (r.round.k i) η j
  positive _ j := fixedMargin_pos hη (P.two w.w) j
  main n j hn ν y t a := (u.fixedFits room n j hn ν y t a).registered T ν y t
  internal n j hn ν y a := ((u.inside n j hn ν y a).fits
    (u.fixedFits room n j hn ν y .H a)).registered T ν y .H
  growth := cost.growth
  one := cost.one
  logarithm := cost.logarithm
  fee := cost.fee

/-- The change in score ceiling leaves the depth estimates intact. -/
theorem Priced.fixed_depths [Fintype P.Label] (h : A.Estimates cost) :
    (u.fixedPairs hη room cost).Depths := by
  have hg := zero_lt_one.trans_le cost.one
  have hH := zero_lt_one.trans_le (one_le_commonHeight w.w P)
  apply OperandPairs.Depths.of_labels
  · intro j ν y t ht a
    obtain ⟨C₁, C₂, hC⟩ := h.common j ν y t ht a
    refine ⟨C₁, C₂, ?_⟩
    filter_upwards [hC] with n hn hstart
    exact ordinary_depths T ν y t (u.fixedFits room n j hstart ν y t a) hg hH (hn hstart)
  · intro j ν y a
    obtain ⟨C₁, C₂, hC⟩ := h.arc j ν y a
    refine ⟨C₁, C₂, ?_⟩
    filter_upwards [hC] with n hn hstart
    have l := u.fixedFits room n j hstart ν y .H a
    exact ⟨lead_depths T ν y .H l hg (hn hstart).1,
      ordinary_depths T ν y .H ((u.inside n j hstart ν y a).fits l) hg hH (hn hstart).2⟩

end Placements
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
