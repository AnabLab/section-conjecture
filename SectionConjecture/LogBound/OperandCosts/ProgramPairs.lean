import SectionConjecture.LogBound.OperandCosts.FixedGrid
import SectionConjecture.LogBound.TorusLevels.HProgram

/-!
# The H operand pairs from the two banks of the H program

Doubt 4b in #3672, step 2 (P2a); part of #2101 and #2130, rows F9/G9 at H of #2098. Statement
by logbound-helper-3.

Trmean 190–222, trchoice 371–425 and 407–425, Proof-PrescribedRows §§4, 6–8. The general
placements (`Placements`) read the internal H rows from the lead bank with other charges
(`OperandCosts.Inside`). For the H program (`OperandSheets.HProgram`) they come from a second bank,
the common expansion on the same frame. Place the main banks as before, with the lead bank of the
program at H, and issue the internal H pair from the internal bank of the program on the same
prescribed grid (`Placements.fixedMargin`).

* `ProgramPlacements`: the main banks and an H program at each H instruction, whose lead bank is
  the main bank at H.
* `ProgramPlacements.Priced`: the prices; besides those of the main banks, the depths, the pit
  and the moving leaves of the common expansion (the conditions of `HProgram.internal_fits`).
* `ProgramPlacements.Estimates`: the depth estimates; at H the ordinary test on the internal bank
  of the program.
* `ProgramPlacements.Priced.fixedPairs`: the operand pairs on the prescribed grid;
  `fixed_depths`: their depths.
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

/-- **Placed banks with an H program.** A main bank for each label at every instruction, as in
`Placements`, and at each H instruction and label an H program with `ns` samples and `ds` cusp
branches on the H design and the calendar length, whose lead bank is the main bank at H. -/
structure ProgramPlacements (ns ds : ℕ) [NeZero ns] [NeZero ds] where
  main : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n →
    ∀ ν y t, P.Label → Banks (T.design n j ν y t) ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim)
  program : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n → ∀ ν y, P.Label →
    HProgram (T.design n j ν y .H) ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim) ns ds
  lead : ∀ n j hn ν y a, main n j hn ν y .H a = (program n j hn ν y a).lead

namespace ProgramPlacements

variable {g P hi V T} {ns ds : ℕ} [NeZero ns] [NeZero ds]
  (A : g.ProgramPlacements P hi V T ns ds)

open scoped Classical in
/-- **Prices of the placed banks with an H program**, measured before allocating the rounding
margin: the strict room and the main banks as in `Placements.Priced`; for the common expansion
of each H program its depths, its pit and its moving leaves, the three conditions of
`HProgram.internal_fits`. The ports of the windows carry the classical decidable equality of
`OperandSheets.HProgram`. -/
structure Priced : Prop where
  room : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n → ∀ ν y t,
    (T.design n j ν y t).pair.scoreBound + g.cutoff < g.env.F
  main : ∀ n j hn ν y t a, (A.main n j hn ν y t a).Fits (P.two w.w) n j g.cutoff g.env
  depth : ∀ n j hn ν y a q, 0 < (A.program n j hn ν y a).common.S q
  pit : ∀ n j hn ν y a, tick n * (5 * (A.program n j hn ν y a).common.s.pit
    (A.program n j hn ν y a).common.S) ≤ signal (r.round.k i) j * g.env.F
  motion : ∀ n j hn ν y a q c, (A.program n j hn ν y a).common.s.Carries
    (((A.program n j hn ν y a).common.leaf q c).leaf.point (A.program n j hn ν y a).common.js
      (A.program n j hn ν y a).common.jc ns ds (A.program n j hn ν y a).common.ι
      (A.program n j hn ν y a).common.hζ)

/-- **Depth estimates on each label**, as `Placements.Estimates`; at H the ordinary test is on
the internal bank of the H program. -/
structure Estimates (cost : Placements.Prices g i z T.limit) : Prop where
  common : ∀ j ν y t, t ≠ LogBound.Test.H → ∀ a : P.Label,
    ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.issuedCounts P hi V T).start j ≤ n,
      Common (A.main n j hn ν y t a) g.env.F (commonHeight w.w P) y.1.exponent
        cost.growth C₁ C₂ (OperandPairs.orders hn y)
  arc : ∀ j ν y (a : P.Label),
    ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.issuedCounts P hi V T).start j ≤ n,
      OperandCosts.Lead (A.main n j hn ν y .H a) g.env.F r.window.toBand
        y.1.val.val.1 y.1.exponent cost.growth C₁ C₂ (OperandPairs.orders hn y) ∧
      Common (A.program n j hn ν y a).internal g.env.F (commonHeight w.w P)
        y.1.exponent cost.growth C₁ C₂ (OperandPairs.orders hn y)

variable {A} (u : A.Priced) {η : ℝ} (hη : 0 < η) (room : g.ScoreRoom T η)
  (cost : Placements.Prices g i z T.limit)

include u room in
/-- The main banks fit on the prescribed grid (`Placements.Priced.fixedFits`). -/
theorem Priced.fixedFits (n j : ℕ) (hn : (g.issuedCounts P hi V T).start j ≤ n) (ν y t a) :
    (A.main n j hn ν y t a).Fits (P.two w.w) n j
      (g.cutoff + Placements.fixedMargin (r.round.k i) η j / (units (P.two w.w) n j).R)
        g.env := by
  apply enlarge (u.main n j hn ν y t a)
  rw [Placements.fixedMargin_units]
  exact room n j ν y t

include u room in
/-- The internal bank of the H program fits on the prescribed grid
(`HProgram.internal_fits`). -/
theorem Priced.internalFits (n j : ℕ) (hn : (g.issuedCounts P hi V T).start j ≤ n) (ν y a) :
    (A.program n j hn ν y a).internal.Fits (P.two w.w) n j
      (g.cutoff + Placements.fixedMargin (r.round.k i) η j / (units (P.two w.w) n j).R)
        g.env :=
  (A.program n j hn ν y a).internal_fits (A.lead n j hn ν y a ▸ u.fixedFits room n j hn ν y .H a)
    (u.depth n j hn ν y a) (u.pit n j hn ν y a) (u.motion n j hn ν y a)

/-- **The two unsigned operand blocks of the H program** on the prescribed grid, before the
choice of strike: the main pairs as in `Placements.Priced.fixedPairs`, the internal H pair from
the internal bank of the H program. -/
def Priced.fixedPairs :
    g.OperandPairs P hi V (T.terms (one_lt_two.trans_le (P.two w.w))) where
  margin _ j := Placements.fixedMargin (r.round.k i) η j
  positive _ j := Placements.fixedMargin_pos hη (P.two w.w) j
  main n j hn ν y t a := (u.fixedFits room n j hn ν y t a).registered T ν y t
  internal n j hn ν y a := (u.internalFits room n j hn ν y a).registered T ν y .H
  growth := cost.growth
  one := cost.one
  logarithm := cost.logarithm
  fee := cost.fee

attribute [local instance] Banks.finite Banks.ports Banks.field Banks.number

variable {n j : ℕ} (hn : (g.issuedCounts P hi V T).start j ≤ n)
  (ν : Request (2 * f.π.a) d) (y : g.Active) (a : P.Label)
  (q : Fin ((g.issuedCounts P hi V T).len n j ν y))

/-- The margin of the pairs is the prescribed one. -/
theorem Priced.fixedPairs_margin :
    (u.fixedPairs hη room cost).margin n j = Placements.fixedMargin (r.round.k i) η j := rfl

/-- The main sheet after installation. -/
theorem Priced.fixed_main_row (t : LogBound.Test) :
    ((u.fixedPairs hη room cost).main n j hn ν y t a).block.rows q =
      (((A.main n j hn ν y t a).row q).sheet (signal (r.round.k i) j) false).data := rfl

/-- The internal H sheet after installation: the sheet of the internal bank of the H program,
the common expansion with both last gates the identity. -/
theorem Priced.fixed_internal_row :
    ((u.fixedPairs hη room cost).internal n j hn ν y a).block.rows q =
      ((((A.program n j hn ν y a).internal).row q).sheet (signal (r.round.k i) j)
        false).data := rfl

/-- **The depth estimates of the pairs** of the H program, from the per-label estimates
(as `Placements.Priced.fixed_depths`; at H the internal block is the internal bank of the
program). -/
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
    exact ⟨lead_depths T ν y .H (u.fixedFits room n j hstart ν y .H a) hg (hn hstart).1,
      ordinary_depths T ν y .H (u.internalFits room n j hstart ν y a) hg hH (hn hstart).2⟩

end ProgramPlacements
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
