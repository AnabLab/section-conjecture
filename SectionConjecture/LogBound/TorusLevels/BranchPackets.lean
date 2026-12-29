import SectionConjecture.LogBound.TorusLevels.BranchPlans

/-!
# Assemble the charged gates of all conjugates

Proof-BranchPrograms §§3–6 and Proof-GroundFields §4. Each individual
copy uses the joint format and calendar. Its signed comparisons are
paid only at its own positions. At a joint H key take both the lead
and the negative internal block of the same copy, including that
copy's marked trace for all accepted complex embeddings.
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

variable {ι : Type} [Finite ι] (z₀ : Regime) (N : ℕ)

namespace register

variable (T : ι → ProgramTerms (2 * f.π.a) d (r.window.toBand.ProgramMode g.depth))
  (hT : ∀ y, (T y).limit ≤ N)
  (hi : g.threshold ≤ i) (V : Calendars r.window.toBand g.depth (r.round.k i) z₀)

/-- Before joining, each branch needs only a single refinement. -/
def single (y : ι) : ProgramTerms (2 * f.π.a) d (g.register Unit z₀ N).Active where
  delay := (T y).delay
  marks j ν x := (T y).marks j ν x.1
  pair n j ν x b := (T y).pair n j ν x.1 b
  limit := (T y).limit
  bound n j ν x b := (T y).bound n j ν x.1 b

variable {g P z₀ N T hT hi V} {j n : ℕ}

local notation "joint" => (packetCounts (register g ι z₀ N) P hi V (terms g z₀ N T hT))
local notation "component" => (packetCounts (register g Unit z₀ N) P hi V)

theorem start (hn : (joint).start j ≤ n) (y : ι) :
    (component (single g z₀ N T y)).start j ≤ n := by
  exact max_le ((delay g z₀ N T hT y j).trans (packetCounts.ready hn).1)
    ((le_max_right _ _).trans hn)

def tag (e : (joint).Key P j) : ι := (Finite.equivFin ι).symm e.alt.2

/-- Look up the intended copy at its registered mode. -/
theorem tag_index (x : r.window.toBand.ProgramMode g.depth) (y : ι)
    (e : (joint).Key P j) (he : e.alt = index g z₀ N (x, y)) : tag e = y := by
  unfold tag
  rw [he]
  exact (Finite.equivFin ι).symm_apply_apply y

/-- The exact entry in the separate table. -/
def project (e : (joint).Key P j) :
    (component (single g z₀ N T (tag e))).Key P j :=
  ⟨e.ν, e.test, (e.alt.1, Finite.equivFin Unit ()), e.strike, e.order⟩

variable (g P z₀ N T hi V) in
/-- Use the same polylogarithmic bound in all copies. There is no
multiplication of a gate price by the number of conjugates. -/
structure Copies where
  blocks : ∀ y, (g.register Unit z₀ N).PacketBlocks P hi V (single g z₀ N T y)
  growth : ℝ
  one : 1 ≤ growth
  logarithm : 5 * growth ≤ g.env.C * (1 + Real.log (r.round.k i)) ^ g.env.degree
  same : ∀ y, (blocks y).growth = growth

namespace Copies

variable (b : Copies g P z₀ N T hi V)

/-- Read both blocks of an H entry at the same address. -/
def packet (hT : ∀ y, (T y).limit ≤ N) :
    (g.register ι z₀ N).PacketBlocks P hi V (terms g z₀ N T hT) where
  main n j hn e := (b.blocks (tag e)).main n j (start hn _) (project e)
  internal n j hn e he := (b.blocks (tag e)).internal n j (start hn _) (project e) he
  growth := b.growth
  one := b.one
  logarithm := b.logarithm
  fee := register.fee g z₀ N ι

theorem covers {b₀ : TraceBounds f.π.a}
    (h : ∀ y, (b.blocks y).Covers Y b₀) : (b.packet hT).Covers Y b₀ :=
  fun n j hn e he => h (tag e) n j (start hn _) (project e) he

theorem depths (h : ∀ y, (b.blocks y).Depths) : (b.packet hT).Depths := by
  constructor
  · intro j e he
    obtain ⟨C₁, C₂, hc⟩ := (h (tag e)).common j (project e) he
    rw [b.same] at hc
    refine ⟨C₁, C₂, ?_⟩
    filter_upwards [hc] with n hn
    exact fun ht => hn (start ht _)
  · intro j e he
    obtain ⟨C₁, C₂, hc⟩ := (h (tag e)).arc j (project e) he
    rw [b.same] at hc
    refine ⟨C₁, C₂, ?_⟩
    filter_upwards [hc] with n hn
    exact fun ht => hn (start ht _)

/-- The same calendar, receiver levels and two raw price profiles
produce the full packet of signed gates. -/
def gates (hT : ∀ y, (T y).limit ≤ N) {b₀ : TraceBounds f.π.a}
    (hc : ∀ y, (b.blocks y).Covers Y b₀) (hd : ∀ y, (b.blocks y).Depths) :
    (g.register ι z₀ N).PacketGates P d Y b₀ :=
  (b.packet hT).packet (b.covers hc) (b.depths hd)

end Copies
end register
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
