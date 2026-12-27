import SectionConjecture.LogBound.TorusLevels.PacketBlocks

/-!
# Register a finite family of conjugate programs at every mode

Proof-GroundFields §4, Proof-BranchPrograms §§3–6, trchoice 378–421.
The geometric copies have their own terms and marking counts. Only
the uniform syntax bound is fixed before the packet. Use a single
start beyond all the delays and a different table position for each
copy, keeping the shared calendar and the exact individual prices.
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

/-- The format has room for every comparison's normalization
even though the window counts are only known on the packet. -/
def register (ι : Type) [Finite ι] (z₀ : Regime) (N : ℕ) : PricePlan r E B t w :=
  { g with
    extra := Nat.card ι
    env := { g.env with
      F := max g.env.F (5 * (N * (2 * z₀.lo / z₀.hi)) / g.allowance)
      one := g.env.one.trans (le_max_left _ _) } }

namespace register

theorem fee (ι : Type) [Finite ι] :
    5 * (N * (2 * z₀.lo / z₀.hi)) ≤
      (g.register ι z₀ N).allowance * (g.register ι z₀ N).env.F := by
  rw [mul_comm (g.register ι z₀ N).allowance]
  exact (div_le_iff₀ g.allowance_pos).mp (le_max_right _ _)

/-- All finite refinements appear once per mode. -/
def index : r.window.toBand.ProgramMode g.depth × ι ≃ (g.register ι z₀ N).Active :=
  Equiv.prodCongr (Equiv.refl _) (Finite.equivFin ι)

variable (T : ι → ProgramTerms (2 * f.π.a) d (r.window.toBand.ProgramMode g.depth))
  (hT : ∀ y, (T y).limit ≤ N)

/-- The uniform syntax bound is a price ceiling. Each alternative
keeps the two actual terms on the original alphabet. -/
def terms (hT : ∀ y, (T y).limit ≤ N) :
    ProgramTerms (2 * f.π.a) d (g.register ι z₀ N).Active :=
  letI := Fintype.ofFinite ι
  let key := (index g z₀ N (ι := ι)).symm
  { delay := fun j => Finset.univ.sup fun y => (T y).delay j
    marks := fun j ν x => (T (key x).2).marks j ν (key x).1
    pair := fun n j ν x b => (T (key x).2).pair n j ν (key x).1 b
    limit := N
    bound := fun n j ν x b => ((T (key x).2).bound n j ν (key x).1 b).trans (hT _) }

variable (x : r.window.toBand.ProgramMode g.depth) (y : ι)
  (ν : Request (2 * f.π.a) d) (b₀ : LogBound.Test) (n j : ℕ)

theorem delay : (T y).delay j ≤ (terms g z₀ N T hT).delay j := by
  let := Fintype.ofFinite ι
  exact Finset.le_sup (f := fun a => (T a).delay j) (Finset.mem_univ y)

theorem pair :
    (terms g z₀ N T hT).pair n j ν (index g z₀ N (x, y)) b₀ = (T y).pair n j ν x b₀ := by
  simp [terms]

theorem marks :
    (terms g z₀ N T hT).marks j ν (index g z₀ N (x, y)) = (T y).marks j ν x := by
  simp [terms]

theorem rows :
    (terms g z₀ N T hT).rows n j ν (index g z₀ N (x, y)) b₀ = (T y).rows n j ν x b₀ := by
  apply Subtype.ext
  exact congrArg (fun a => Fintype.card (FullRows.Rows a.2.1 a.2.2))
    (pair g z₀ N T hT x y ν b₀ n j)

variable (hi : g.threshold ≤ i)
  (V : Calendars r.window.toBand g.depth (r.round.k i) z₀)

/-- The common delay respects every physical program's raw start. -/
theorem started
    (hn : ((g.register ι z₀ N).packetCounts P hi V (terms g z₀ N T hT)).start j ≤ n) :
    (T y).delay j ≤ n :=
  (delay g z₀ N T hT y j).trans (packetCounts.ready hn).1

/-- The registered length counts the markings of this branch
and the windows of its mode. -/
theorem length :
    ((g.register ι z₀ N).packetCounts P hi V (terms g z₀ N T hT)).len n j ν
      (index g z₀ N (x, y)) =
      ((T y).marks j ν x : ℕ) * (((V x).raw j).window n : ℕ) :=
  congrArg (fun m : ℕ+ => (m : ℕ) * (((V x).raw j).window n : ℕ))
    (marks g z₀ N T hT x y ν j)

/-- The price at a branch position uses its own row count. -/
theorem price :
    ((g.register ι z₀ N).packetCounts P hi V (terms g z₀ N T hT)).price n j ν
      (index g z₀ N (x, y)) b₀ =
      ((T y).rows n j ν x b₀ : ℕ) * (((V x).raw j).window n : ℕ) :=
  congrArg (fun m : ℕ+ => (m : ℕ) * (((V x).raw j).window n : ℕ))
    (rows g z₀ N T hT x y ν b₀ n j)

end register
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
