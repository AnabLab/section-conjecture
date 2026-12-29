import SectionConjecture.LogBound.MarkedCatalogue.ReceiverBounds
import SectionConjecture.LogBound.TorusLevels.IssuedCopies

/-!
# Internal receiver prices on the actual trials

Trmean 239–253. Pick the bound at a fixed replica, before the
choice of a successful sample. Lift each original window through the
issued copy order, including the arc where the receiver reads the
common internal row.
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
local instance trialFiniteLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

attribute [local instance] finite Parameters.finite

variable {g P} (a : g.WindowPrograms P d Y)

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

section Raw

variable {n : ℕ} (hn : a.start j ≤ n)
  (e : Presc (a.alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d)
  (z : (g.params i P).Point p P.Label (Request (2 * f.π.a) d) n)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Pull a bound on the actual table back through any original index. -/
theorem original_receiver_bound (hr : a.rows.LossReads pool cloud)
    (hz : Success cloud (a.rows.series pool) j (n := n) z)
    (hc : ∀ he, ((a.four n j hn e he).rows z.1.1.2.1).N ≤ g.env.F)
    (ha : ∀ he, ((a.five n j hn e he).internal z.1.1.2.1).N ≤ g.env.F)
    {m₀ : ℝ} (hw : ∀ t, (g.params i P).weight t ≤ m₀)
    (l : Fin (a.len n j e.ν e.alt)) :
    |(a.original hn e z pool).receiver.minus l| ≤
      |PeriodBounds.signal (r.round.k i) j| *
        (m₀ + 4 * g.env.F ^ 3 * (Real.log g.env.F + 1)) := by
  let c := WindowCopies.common (a.positive n j hn e.ν) e.alt
  let r₀ := (c.order ⟨0, c.pos⟩).2
  have h := a.rows.receiver_bound hr e hn hz hc ha hw (c.order.symm (l, r₀))
  rw [a.table_block hn e z hr hz] at h
  change |(a.original hn e z pool).receiver.minus (c.order (c.order.symm (l, r₀))).1| ≤ _ at h
  rwa [Equiv.apply_symm_apply] at h

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [HasFullValueGroup] in
private theorem receiver_sizes :
    ∀ᶠ n in atTop, ∀ hn : a.start j ≤ n, ∀ ℓ : P.Label,
      (∀ he, ((a.four n j hn e he).rows ℓ).N ≤ g.env.F) ∧
      (∀ he, ((a.five n j hn e he).internal ℓ).N ≤ g.env.F) := by
  by_cases he : e.test = .H
  · obtain ⟨M, budget⟩ := a.arc j e he
    filter_upwards [budget] with n h hn ℓ
    refine ⟨fun hn => (hn he).elim, fun _ => ?_⟩
    obtain ⟨_, _, _, _, bound, _⟩ := ((h hn).2.2.2.2.2 ℓ).2
    exact bound.bound
  · obtain ⟨M, budget⟩ := a.common j e he
    filter_upwards [budget] with n h hn ℓ
    refine ⟨fun _ => ?_, fun hh => (he hh).elim⟩
    obtain ⟨_, _, rows⟩ := h hn
    obtain ⟨_, _, _, _, bound, _⟩ := (rows ℓ).2
    exact bound.bound

end Raw

omit [HasFullValueGroup] in
private theorem move_bound {m m' : ℕ} (len : m = m') (B : Signed.Block m) (l : Fin m') :
    (len ▸ B : Signed.Block m').receiver.minus l = B.receiver.minus (Fin.cast len.symm l) := by
  subst m'
  rfl

open Flags RecoveredTables Prescribed.Strikes

variable {a}
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
  (e : (s₀.menu hr hsel hok hsq hf).Cell)

variable {L₀ : Request (2 * f.π.a) d → a.alts j → ℕ}
  (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Uniform boundedness before reordering the internal receiver at H. -/
theorem trial_finite (stable : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
    (dir : Bool) (q : (s₀.mesh ν k₀).mesh.Q) (l : Fin (L₀ ν (s₀.alt ν k₀))) :
    ValuedWindow.Limited u.cloud (fun i => (trial e ν k₀ L₀ dir q i).receiver.minus l) := by
  obtain ⟨m₀, hw⟩ := (Set.finite_range (g.params i P).weight).bddAbove
  refine ⟨|PeriodBounds.signal (r.round.k i) j| *
    (m₀ + 4 * g.env.F ^ 3 * (Real.log g.env.F + 1)), ?_⟩
  have ht : Tendsto (fun l => sel (u.index l)) u.cloud.toFilter atTop :=
    (hsel.comp u.asc).tendsto_atTop.mono_left u.free
  let x := s₀.presc ν k₀ dir q
  filter_upwards [show ∀ᶠ l in u.cloud, l ∈ e.S from e.mem, stable,
    ht.eventually (a.receiver_sizes x)] with l₁ hl len size
  let hn : a.start j ≤ sel (u.index l₁) := (e.live hl).2.choose
  let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l₁ j₀
  have hz : Success cloud (a.rows.series pool) j (n := sel (u.index l₁)) z :=
    success ((s₀.menu hr hsel hok hsq hf).ok l₁ (e.live hl))
  have live : l₁ ∈ e.S ∧ a.len (sel (u.index l₁)) j = L₀ := ⟨hl, len⟩
  rw [trial, dite_eq_left live]
  have eq := move_bound (congrFun (congrFun len ν) (s₀.alt ν k₀)) (a.original hn x z pool) l
  exact le_of_eq_of_le (congrArg abs eq)
    (a.original_receiver_bound hn x z hr hz (size hn z.1.1.2.1).1 (size hn z.1.1.2.1).2
      (m₀ := m₀) (fun t => hw (Set.mem_range_self t)) _)

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
