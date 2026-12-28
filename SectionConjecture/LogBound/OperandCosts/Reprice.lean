import SectionConjecture.LogBound.OperandCosts.ActiveGrid

/-!
# Changing the budget of an installed row

Proof-PrescribedRows §§3–4, 6–8. Replace the pole and coefficient
allowances after verifying that the new budget pays for the actual
matrices. This keeps the assigned depths, the rows at a mesh strike
and the complex readings of both signs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open PriceRows MarkedCatalogue CostedLists SignedSamples
open Scales PriceBounds OperandSheets ArchOutput RowLaws
open scoped Classical

variable {D : Design} {h o : ℕ} {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

private theorem smaller_pit {L K : Type} [Fintype L] [Field K] [NumberField K]
    {e : L → ℕ+} {s t : GrowthBudget K e} {S : L → ℝ}
    (hS : ∀ l, 0 < S l) (hs : s ≤ t)
    (hp : tick b * (5 * t.pit S) ≤ signal k j * E.F) :
    tick b * (5 * s.pit S) ≤ signal k j * E.F := by
  have h : s.pit S ≤ t.pit S :=
    depth_mono_right e (show 0 ≤ S from fun l => (hS l).le) hs.1
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (by norm_num : (0 : ℝ) ≤ 5)) (tick_pos b).le).trans hp

namespace OperandSheets.Banks

/-- Replace just the shared growth budget. -/
def reprice (A : Banks D h o) (s : GrowthBudget A.K A.e) : Banks D h o :=
  { A with s := s }

variable {A : Banks D h o} {s : GrowthBudget A.K A.e}

/-- The reduced allowance must still cover each motion and both
last gates. All the format and heat bounds are inherited. -/
theorem Fits.reprice (a : A.Fits hk b j M E) (hs : s ≤ A.s)
    (paid : ∀ i, (A.row i).Paid s) : (A.reprice s).Fits hk b j M E :=
  ⟨a.pos, a.depth, smaller_pit a.depth hs a.pit, a.letters, a.margin, a.heat, a.size, paid⟩

variable {c : Parameters} {δ q : ℝ} {ρ : Type}
    {A : Banks D h (c.ordinary + c.privateDim)} {s : GrowthBudget A.K A.e}
    (a : A.Fits hk b j (M + δ / (units hk b j).R) E)
    (a' : (A.reprice s).Fits hk b j (M + δ / (units hk b j).R) E)
    (f : Bool) (p : ℕ) [Fact p.Prime] (hδ : 0 < δ)
    (U V : ℝ) (hq : |q| ≤ M) (dir : Bool)
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

local notation "old₀" => gridRows (c := c) (a.price f) p hδ U V hq dir
local notation "new₀" => gridRows (c := c) (a'.price f) p hδ U V hq dir

/-- The underlying rounded rows agree for either order. -/
theorem Fits.reprice_rows : (new₀).rows = (old₀).rows := rfl

theorem Fits.reprice_port (x : Arch c b ρ) :
    issuedPort (new₀) x = issuedPort (old₀) x := rfl

/-- The complex readings on every marking are unchanged. This needs
only two valid budgets at the same depths, with no order hypothesis. -/
theorem Fits.reprice_values (ε : Bool) (x : Arch c b ρ) :
    ((new₀).source c ε).values x = ((old₀).source c ε).values x := rfl

end OperandSheets.Banks

namespace OperandCosts.Inside

variable {A : Banks D h o} {I : Inside A} {s t : GrowthBudget A.K A.e}

/-- Keep the internal depths while allowing independent changes to
the lead and the internal budgets. -/
def reprice (I : Inside A) (s t : GrowthBudget A.K A.e) : Inside (A.reprice s) :=
  ⟨I.S, t⟩

theorem banks_reprice (I : Inside A) (s t : GrowthBudget A.K A.e) :
    (I.reprice s t).banks = I.banks.reprice t := rfl

/-- Only the motions need be paid on the internal copy. -/
theorem Paid.reprice (a : I.Paid hk b j E) (s : GrowthBudget A.K A.e)
    (ht : t ≤ I.s) (hm : ∀ i l, t.Carries ((A.row i).placement.motion l)) :
    (I.reprice s t).Paid hk b j E :=
  ⟨a.depth, smaller_pit a.depth ht a.pit, hm⟩

end OperandCosts.Inside

end
end SectionConjecture.LogBound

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

namespace Placements
open ArchOutput OperandLetters

variable {g P hi V T} (u : Input g P hi V T)
    {n j : ℕ} (hn : (g.issuedCounts P hi V T).start j ≤ n)
    {ν : Request (2 * f.π.a) d} {y : g.Active} {a : P.Label}
    (q : (fill u).Priced) (cost : Prices g i z T.limit)
    {D₀ : Design}
    {A : Banks D₀ ((g.issuedCounts P hi V T).len n j ν y)
      ((g.params i P).ordinary + (g.params i P).privateDim)}
    (I : Inside A) {τ : LogBound.Test} (he : D₀ = T.design n j ν y τ)

open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
attribute [local instance] Banks.finite Banks.field Banks.number

variable (s₁ s₂ : GrowthBudget A.K A.e)
    (U₁ V₁ : ℝ) {x₀ : ℝ} (hx : |x₀| ≤ g.cutoff) (dir ε : Bool)
    {ι : Type} (x : Arch (g.params i P) n ι)
    (a₀ : A.Fits (P.two w.w) n j
      (g.cutoff + q.margin n j / (units (P.two w.w) n j).R) g.env)

set_option maxHeartbeats 400000 in
/-- An entry installed at a reduced price still reads the original
physical grid at the common margin. -/
theorem active_repriced_values
    (h : u n j hn ν y τ a = some ((I.reprice s₁ s₂).entry he)) :
    ((gridRows (c := g.params i P) ((q.pairs cost).main n j hn ν y τ a)
      p (q.positive n j) U₁ V₁ hx dir).source (g.params i P) ε).values x =
    ((gridRows (c := g.params i P) (a₀.price false)
      p (q.positive n j) U₁ V₁ hx dir).source (g.params i P) ε).values x := by
  rw [active_grid u hn q cost (I.reprice s₁ s₂) he U₁ V₁ hx dir h]
  rfl

set_option maxHeartbeats 400000 in
/-- The internal H comparison reads the original internal grid,
even when the two prices are reduced independently. -/
theorem active_internal_repriced_values (he : D₀ = T.design n j ν y .H)
    (h : u n j hn ν y .H a = some ((I.reprice s₁ s₂).entry he))
    (paid : I.Paid (P.two w.w) n j g.env)
    (paid' : (I.reprice s₁ s₂).Paid (P.two w.w) n j g.env) :
    ((gridRows (c := g.params i P) ((q.pairs cost).internal n j hn ν y a)
      p (q.positive n j) U₁ V₁ hx dir).source (g.params i P) ε).values x =
    ((gridRows (c := g.params i P) ((paid.fits a₀).price false)
      p (q.positive n j) U₁ V₁ hx dir).source (g.params i P) ε).values x := by
  rw [active_internal_grid u hn q cost (I.reprice s₁ s₂) U₁ V₁ hx dir he h paid']
  rfl

end Placements
end PricePlan

end
end SectionConjecture.LogBound.TorusLevels
