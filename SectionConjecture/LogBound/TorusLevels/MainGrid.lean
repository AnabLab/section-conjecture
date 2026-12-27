import SectionConjecture.LogBound.TorusLevels.StableValues

/-!
# Main grids with independent internal banks

Trchoice 371–425. Only the unstruck lead block enters the complex
source comparison. The common H operand may therefore be built from
a different collection of point leaves with its own pumping data.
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

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance bankGridLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

open Construction ProductDisks PassiveWindows ArchOutput
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance bankGridDigit : Digit := ⟨2, Nat.prime_two⟩
local instance bankGridArena : Arena.Facts := Arena.Facts.holds

namespace PreparedPlan

variable {U : Opens D} {w : Working U} {z₀ : Regime} {a : PreparedPlan r E B t w z₀}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w.w.q}
  {n j : ℕ}

open PricePlan OperandLetters OperandSheets OperandCosts PricePlan.Placements
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

attribute [local instance] Banks.finite Banks.field Banks.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

theorem gridRows_eq_block {κ M δ δ' : ℝ} {hk : 2 ≤ κ} {N R R' : ℕ}
    {env : Envelope} {c : RowLaws.Parameters}
    (g : GateBlock.AtPrice hk n j N (c.ordinary + c.privateDim)
      (M + δ / (units hk n j).R) env R)
    (g' : GateBlock.AtPrice hk n j N (c.ordinary + c.privateDim)
      (M + δ' / (units hk n j).R) env R')
    (p : ℕ) [Fact p.Prime] (hδ : 0 < δ) (hδ' : 0 < δ') (U V : ℝ)
    {y : ℝ} (hy : |y| ≤ M) (dir : Bool) (e : δ = δ') (he : HEq g.block g'.block) :
    gridRows (c := c) g p hδ U V hy dir = gridRows (c := c) g' p hδ' U V hy dir := by
  subst δ'
  rcases g with ⟨a, ha, _⟩
  rcases g' with ⟨b, hb, _⟩
  have e : a = b := eq_of_heq he
  subst b
  rfl

variable {E₁ : Type} [CommRing E₁] [Nontrivial E₁] {lifts : ℕ+}
    (v : a.Framed E₁ lifts i hi P d Y)

variable {η : ℝ} (hη : 0 < η)
    (hn : v.issue.programs.start j ≤ n)
    (e : Presc (v.issue.programs.alts j) (a.plan.mesh P j).mesh.Q (2 * f.π.a) d)
    (ℓ : P.Label) {D₀ : Design} {N : ℕ}
    {A₀ : Banks D₀ N ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim)}
    (s₁ : GrowthBudget A₀.K A₀.e)
    (a₀ : A₀.Fits (P.two w.w) n j
      (a.plan.cutoff + fixedMargin (r.round.k i) η j / (units (P.two w.w) n j).R) a.plan.env)

/-- Only the exposed lead block at this label and the prescribed
grid step are needed. The number of internal rows is immaterial. -/
def Framed.MainBlock : Prop :=
  v.operands.margin n j = fixedMargin (r.round.k i) η j ∧
    ∃ a₁ : (A₀.reprice s₁).Fits (P.two w.w) n j
      (a.plan.cutoff + fixedMargin (r.round.k i) η j / (units (P.two w.w) n j).R) a.plan.env,
      HEq (v.operands.main n j hn e.ν e.alt e.test ℓ).block (a₁.price false).block

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
theorem Framed.main_grid
    (bank : v.MainBlock (η := η) hn e ℓ (A₀ := A₀) s₁)
    (len : v.issue.programs.len n j e.ν e.alt = N) {ρ : Type}
    (x : Arch (a.plan.params i P) n ρ) (ε : Bool) (f : Fin N) :
      ((v.issue.programs.sourceRows hn e ℓ).source (a.plan.params i P) ε).values x
          (Fin.cast len.symm f) =
        ((gridRows (c := a.plan.params i P) (a₀.price false) p (fixedMargin_pos hη (P.two w.w) j)
          a.plan.allowance (v.issue.programs.weight n j e.ν e.alt e.test)
          (a.plan.strike_bound P e.strike) e.order).source (a.plan.params i P) ε).values x f := by
  subst N
  obtain ⟨step, fit, eq⟩ := bank
  rw [v.grid_source hn e ℓ]
  erw [gridRows_eq_block (c := a.plan.params i P) _ (fit.price false) p
    (v.operands.positive n j) (fixedMargin_pos hη (P.two w.w) j) a.plan.allowance
    (v.issue.programs.weight n j e.ν e.alt e.test) (a.plan.strike_bound P e.strike)
    e.order step eq]
  rfl

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
