import SectionConjecture.LogBound.TorusLevels.ActualH
import SectionConjecture.LogBound.TorusLevels.InternalLists
import SectionConjecture.LogBound.TorusLevels.NegativeRows

/-!
# Negative H readings on the list of the successful sample

The witness supplies the permutation used to read the physical array. Both orders and
all mesh points use that permutation. The common internal receiver row uses the original
sample label and its original slots, so it is on the list before choosing the hub tuple.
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
local instance actualNegativeSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

attribute [local instance] finite

variable {g P} (a : g.WindowPrograms P d Y)

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

open Flags RecoveredTables Prescribed.Strikes

variable (φ : a.Matching pool cloud)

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
  (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
  (ν : Request (2 * f.π.a) d)

variable {widths : ℕ → Request (2 * f.π.a) d → ℕ}
  (hpos : ∀ l ν, 0 < widths l ν)
  (covers : ∀ j₀ l, u.ok j l j₀ → ∀ ν, LogBound.Test → a.alts j →
    Hubs.RootCover p ((g.params i P).ordinary + (g.params i P).privateDim) (widths l ν))
  (x₀ : ∀ l ν, UnitGrid.Torus p (widths l ν))
  (Live : ∀ j n, a.start j ≤ n → ∀ (_ : Request (2 * f.π.a) d) (_ : a.alts j) z,
    Success cloud (a.rows.series pool) j (n := n) z → Prop)
  (act : ∀ j n hn ν y z hz, Live j n hn ν y z hz → ActualH (a := a) j n hn ν y hz)
  (hφ : (actualLists Live act).Realizes φ)
  (actual : Bool → (s₀.mesh ν .H).mesh.Q → ℕ → Volume.Terms (L₀ ν (s₀.alt ν .H)))

omit [HasFullValueGroup] in
/-- Read the forward permutation after identifying the two list lengths. -/
theorem castForward_apply {m n : ℕ} (h : m = n) (π : Equiv.Perm (Fin m)) (i : Fin n) :
    (h ▸ π : Equiv.Perm (Fin n)) i = Fin.cast h (π (Fin.cast h.symm i)) := by
  subst n
  rfl

include hφ in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- The physical negative value at the matched arc is read on the common internal row.
The hypothesis is the pointwise conclusion of `ReceiverReading.minus_eq_frostRow`
at the observed label, before transporting the success order to the cell. -/
theorem reads_actual_negative
    (read : ∀ᶠ l in u.cloud, ∀ (hl : l ∈ e.S) (hfix : a.len (sel (u.index l)) j = L₀)
        (ho : u.ok j l j₀),
      let hn : a.start j ≤ sel (u.index l) := (e.live hl).2.choose
      let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l j₀
      let hz := success ((s₀.menu hr hsel hok hsq hf).ok l (e.live hl))
      let y := s₀.alt ν .H
      let len := congrFun (congrFun hfix ν) y
      ∃ h : Live j _ hn ν y z hz, ∀ dir (q : (s₀.mesh ν .H).mesh.Q)
          (v : Fin (a.len (sel (u.index l)) j ν y)),
        let key := s₀.presc ν .H dir q
        let rows := a.internalRows hn key z.1.1.2.1
        let F := rows.receiver (g.params i P) pool ((a.three j).trans hn)
          (a.internalLevel hn key) false
        letI : Nonempty ((rows.suite false).Q v) := ⟨Sum.inl none⟩
        (actual dir q l).minus (Fin.cast len ((act j _ hn ν y z hz h).wit.lists.forward v)) =
          (F.row v rows.slot (P.atReceiver w.w d (g.params i P) z ν)).limit
            ((covers j₀ l ho ν .H y).lower (x₀ l ν))) :
    ∀ dir q v, ReadsInternal covers x₀ e ν .H false dir q v
      (fun l => (actual dir q l).minus (physicalOrder φ e (L₀ := L₀) ν .H l v)) := by
  intro dir q v
  filter_upwards [read] with l hlive hl hfix ho
  obtain ⟨h, hread⟩ := hlive hl hfix ho
  have horder := (alignedTrial_of_lists (actualLists Live act) hφ e ν hl hfix h).1
  change (actual dir q l).minus (physicalOrder φ e (L₀ := L₀) ν .H l v) = _
  rw [horder, castForward_apply]
  exact hread dir q (Fin.cast (congrFun (congrFun hfix ν) (s₀.alt ν .H)).symm v)

include hL in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The negative clause of `aligned_rows_H` with the list and covering maps chosen
before evaluating at the tuple. The same list works for the other tests. -/
theorem matched_actual_negative
    (read : ∀ dir q v, ReadsInternal covers x₀ e ν .H false dir q v
      (fun l => (actual dir q l).minus (physicalOrder φ e (L₀ := L₀) ν .H l v))) :
    ∀ dir q v, Signed.Matched (internalLists u widths hpos covers) j₀ x₀ ν
      (fun l => (trial e ν .H L₀ dir q l).receiver.minus v)
      (fun l => (actual dir q l).minus (physicalOrder φ e (L₀ := L₀) ν .H l v)) :=
  fun dir q v => internal_match hpos covers x₀ e ν .H false dir q v _ hL
    (.inl rfl) (read dir q v)

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
