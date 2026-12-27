import SectionConjecture.LogBound.TorusLevels.IssuedCopies

/-!
# Both signs of the complex sample on the issued cell

Trmean 190–222 and trchoice 371–425. An ordinary comparison reads
both signs on its own rows. For H the negative list comes from the
arc part of the loss and thus reads the lead rows too. Retain the
physical order through the transport to the stable length.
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
local instance sourceRowsLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

attribute [local instance] finite

variable {g P} (a : g.WindowPrograms P d Y)

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

section Raw

variable {n : ℕ} (hn : a.start j ≤ n)
  (e : Presc (a.alts j) (g.mesh P j).mesh.Q (2 * f.π.a) d)
  (z : (g.params i P).Point p P.Label (Request (2 * f.π.a) d) n)

/-- The single marked block seen at infinity at this raw position. -/
def sourceRows (ℓ : P.Label) :
    MarkedRows (P.two w.w) n j (a.len n j e.ν e.alt)
      ((units (P.two w.w) n j).R * e.strike)
      ((g.params i P).ordinary + (g.params i P).privateDim) :=
  if he : e.test = .H then (a.five n j hn e he).lead ℓ else (a.four n j hn e he).rows ℓ

omit [HasFullValueGroup] in
private theorem arc_value {Ω : Type} {h m : ℕ}
    {x : ScoredTrace.Readings Ω h} {y : ScoredTrace.Readings Ω m}
    (he : m = h) (hy : HEq y x) (z : Ω) (l : Fin h) :
    y.arc z (finCongr he.symm l) = x.arc z l := by
  subst m
  rw [eq_of_heq hy]
  rfl

omit [HasFullValueGroup] in
private theorem cancel_scale {R : ℝ} (hr : 0 < R) (x : ℝ) :
    R * (x / R) = x := mul_div_cancel₀ _ hr.ne'

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- The negative arc is the negative sign on the lead block at H.
In particular the internal block never replaces it. -/
theorem original_source (pool : Fountain p) (l : Fin (a.len n j e.ν e.alt)) :
    let x := P.atArch w.w d (g.params i P) z
    let rows := a.sourceRows hn e z.1.1.2.1
    (a.original hn e z pool).source.minus l = (rows.source (g.params i P) false).values x l ∧
    (a.original hn e z pool).source.plus l = (rows.source (g.params i P) true).values x l := by
  have hr := (units (P.two w.w) n j).R_pos
  by_cases he : e.test = .H
  · have hl : a.sourceRows hn e z.1.1.2.1 = (a.five n j hn e he).lead z.1.1.2.1 := dite_eq_left he
    rw [hl]
    simp only [original, dite_eq_left he]
    refine ⟨?_, cancel_scale hr _⟩
    let b := a.five n j hn e he
    let x := P.atArch w.w d (g.params i P) z
    have ht := a.trace n j hn e he
    change (units (P.two w.w) n j).R *
      (b.loss.readings.arc x (finCongr b.loss_len.symm l) / b.loss.radius) = _
    rw [show b.loss.radius = _ from ht.1, cancel_scale hr]
    exact arc_value b.loss_len ht.2.2 x l
  · have hl : a.sourceRows hn e z.1.1.2.1 = (a.four n j hn e he).rows z.1.1.2.1 := dite_eq_right he
    rw [hl]
    simp only [original, dite_eq_right he]
    exact ⟨cancel_scale hr _, cancel_scale hr _⟩

end Raw

omit [HasFullValueGroup] in
private theorem move_source {m m' : ℕ} (len : m = m') (B : Signed.Block m) (l : Fin m') :
    (len ▸ B : Signed.Block m').source.minus l = B.source.minus (Fin.cast len.symm l) ∧
    (len ▸ B : Signed.Block m').source.plus l = B.source.plus (Fin.cast len.symm l) := by
  subst m'
  exact ⟨rfl, rfl⟩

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

variable {l₁ : ℕ} (hl : l₁ ∈ e.S)
  (hfix : a.len (sel (u.index l₁)) j = L₀)

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Input for both signed samples in `Installation.grid_samples` on
the original cloud. Pull both signs back to the unpadded row index.
This also works after changing the budget of the physical bank. -/
theorem trial_source (dir : Bool) (q : (s₀.mesh ν k₀).mesh.Q) :
    let hn : a.start j ≤ sel (u.index l₁) := (e.live hl).2.choose
    let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l₁ j₀
    let x := P.atArch w.w d (g.params i P) z
    let rows := a.sourceRows hn (s₀.presc ν k₀ dir q) z.1.1.2.1
    let len := congrFun (congrFun hfix ν) (s₀.alt ν k₀)
    ∀ l, (trial e ν k₀ L₀ dir q l₁).source.minus l =
      (rows.source (g.params i P) false).values x (Fin.cast len.symm l) ∧
      (trial e ν k₀ L₀ dir q l₁).source.plus l =
      (rows.source (g.params i P) true).values x (Fin.cast len.symm l) := by
  intro hn z x rows len l
  have live : l₁ ∈ e.S ∧ a.len (sel (u.index l₁)) j = L₀ := ⟨hl, hfix⟩
  rw [trial, dite_eq_left live]
  have h := move_source len (a.original hn (s₀.presc ν k₀ dir q) z pool) l
  have hr := a.original_source hn (s₀.presc ν k₀ dir q) z pool (Fin.cast len.symm l)
  exact ⟨h.1.trans hr.1, h.2.trans hr.2⟩

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
