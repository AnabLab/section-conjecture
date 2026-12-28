import SectionConjecture.LogBound.TorusLevels.IssuedCopies
import SectionConjecture.LogBound.ReceiverRows.Frost

/-!
# The matched receiver values on the issued cell

Trmean 190–205 and trchoice 321–349, 407–425. At H the receiver
reads the internal block, in its original order. The inverse matching
enters only when this list is placed in arc order. On an ordinary
comparison the two signs use the same block.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds
open PriceRows PadicSchanuel.LocalWeights VolumeComparison.PriceSelection

variable {κ q : ℝ} {hk : 2 ≤ κ} {b j h p : ℕ} [Fact p.Prime] [HasFullValueGroup]

/-- The receiver test used by `Match.ofRows`, with the slots and winds
of the marked block and the scores of the chosen sign. -/
def receiver (c : RowLaws.Parameters) (B : MarkedRows hk b j h q (c.ordinary + c.privateDim))
    (pool : Fountain p) (hb : 3 ≤ b) (u : {u : c.Λ // 1 ≤ c.weight u}) (sign : Bool) :
    FrostTest c (B.suite sign) pool u.val :=
  FrostTest.ofScores p hb u.property (B.slot.trans Fin.valEmbedding) B.wind

end
end SectionConjecture.LogBound.SignedSamples.MarkedRows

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
local instance internalRowsLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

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

/-- The marked block for the negative receiver test, before any matching. -/
def internalRows (ℓ : P.Label) :
    MarkedRows (P.two w.w) n j (a.len n j e.ν e.alt)
      ((units (P.two w.w) n j).R * e.strike)
      ((g.params i P).ordinary + (g.params i P).privateDim) :=
  if he : e.test = .H then (a.five n j hn e he).internal ℓ else (a.four n j hn e he).rows ℓ

/-- The temperature level of the matched test in the same program. -/
def internalLevel : {u : (g.params i P).Λ // 1 ≤ (g.params i P).weight u} :=
  if he : e.test = .H then
    let z := a.five n j hn e he
    ⟨z.u, z.one⟩
  else
    let z := a.four n j hn e he
    ⟨z.u, z.one⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Both ordinary receiver tests use the same block and temperature. -/
theorem original_receiver_common (pool : Fountain p) (he : e.test ≠ .H)
    (l : Fin (a.len n j e.ν e.alt)) :
    let x := P.atReceiver w.w d (g.params i P) z e.ν
    let rows := a.internalRows hn e z.1.1.2.1
    let test := rows.receiver (g.params i P) pool ((a.three j).trans hn) (a.internalLevel hn e)
    (a.original hn e z pool).receiver.minus l = (test false).values x l ∧
    (a.original hn e z pool).receiver.plus l = (test true).values x l := by
  have hr := (units (P.two w.w) n j).R_pos
  have hrows : a.internalRows hn e z.1.1.2.1 = (a.four n j hn e he).rows z.1.1.2.1 :=
    dite_eq_right he
  have hu : a.internalLevel hn e = ⟨(a.four n j hn e he).u, (a.four n j hn e he).one⟩ :=
    dite_eq_right he
  rw [hrows, hu]
  simp only [original, dite_eq_right he]
  exact ⟨mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne'⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- The signal scale cancels at the receiver. The negative observation
uses the internal test also at H, with the original physical index. -/
theorem original_receiver_minus (pool : Fountain p) (l : Fin (a.len n j e.ν e.alt)) :
    let x := P.atReceiver w.w d (g.params i P) z e.ν
    let rows := a.internalRows hn e z.1.1.2.1
    let test := rows.receiver (g.params i P) pool ((a.three j).trans hn)
      (a.internalLevel hn e) false
    (a.original hn e z pool).receiver.minus l = test.values x l := by
  have hr := (units (P.two w.w) n j).R_pos
  by_cases he : e.test = .H
  · have hrows : a.internalRows hn e z.1.1.2.1 = (a.five n j hn e he).internal z.1.1.2.1 :=
      dite_eq_left he
    have hu : a.internalLevel hn e = ⟨(a.five n j hn e he).u, (a.five n j hn e he).one⟩ :=
      dite_eq_left he
    rw [hrows, hu]
    simp only [original, dite_eq_left he]
    exact mul_div_cancel₀ _ hr.ne'
  · exact (a.original_receiver_common hn e z pool he l).1

end Raw

omit [HasFullValueGroup] in
private theorem move_receiver {m m' : ℕ} (len : m = m') (B : Signed.Block m) (l : Fin m') :
    (len ▸ B : Signed.Block m').receiver.minus l = B.receiver.minus (Fin.cast len.symm l) ∧
    (len ▸ B : Signed.Block m').receiver.plus l = B.receiver.plus (Fin.cast len.symm l) := by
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

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Pull a negative receiver entry on the live cell back to the
prescribed test at the actual sample. Only the length is transported. -/
theorem trial_receiver_minus (dir : Bool) (q : (s₀.mesh ν k₀).mesh.Q) :
    let hn : a.start j ≤ sel (u.index l₁) := (e.live hl).2.choose
    let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l₁ j₀
    let x := P.atReceiver w.w d (g.params i P) z ν
    let key := s₀.presc ν k₀ dir q
    let rows := a.internalRows hn key z.1.1.2.1
    let test := rows.receiver (g.params i P) pool ((a.three j).trans hn)
      (a.internalLevel hn key) false
    let len := congrFun (congrFun hfix ν) (s₀.alt ν k₀)
    ∀ l, (trial e ν k₀ L₀ dir q l₁).receiver.minus l = test.values x (Fin.cast len.symm l) := by
  intro hn z x key rows test len l
  have live : l₁ ∈ e.S ∧ a.len (sel (u.index l₁)) j = L₀ := ⟨hl, hfix⟩
  rw [trial, dite_eq_left live]
  exact (move_receiver len (a.original hn key z pool) l).1.trans
    (a.original_receiver_minus hn key z pool (Fin.cast len.symm l))

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- For an ordinary comparison the positive receiver entry pulls
back to the other sign of the same prescribed test. -/
theorem trial_receiver_plus (hk : k₀ ≠ .H) (dir : Bool) (q : (s₀.mesh ν k₀).mesh.Q) :
    let hn : a.start j ≤ sel (u.index l₁) := (e.live hl).2.choose
    let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l₁ j₀
    let x := P.atReceiver w.w d (g.params i P) z ν
    let key := s₀.presc ν k₀ dir q
    let rows := a.internalRows hn key z.1.1.2.1
    let test := rows.receiver (g.params i P) pool ((a.three j).trans hn)
      (a.internalLevel hn key) true
    let len := congrFun (congrFun hfix ν) (s₀.alt ν k₀)
    ∀ l, (trial e ν k₀ L₀ dir q l₁).receiver.plus l = test.values x (Fin.cast len.symm l) := by
  intro hn z x key rows test len l
  have live : l₁ ∈ e.S ∧ a.len (sel (u.index l₁)) j = L₀ := ⟨hl, hfix⟩
  rw [trial, dite_eq_left live]
  exact (move_receiver len (a.original hn key z pool) l).2.trans
    (a.original_receiver_common hn key z pool hk (Fin.cast len.symm l)).2

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- On any common torus giving distinct coordinates to this block's
variables, the negative entry is the best limit of its actual row.
In particular one may take `rows.slot` and `rows.slot.injective`. -/
theorem trial_receiver_minus_bestLimit (dir : Bool) (q : (s₀.mesh ν k₀).mesh.Q)
    (l : Fin (L₀ ν (s₀.alt ν k₀))) {N₀ : ℕ} :
    let hn : a.start j ≤ sel (u.index l₁) := (e.live hl).2.choose
    let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l₁ j₀
    let x := P.atReceiver w.w d (g.params i P) z ν
    let key := s₀.presc ν k₀ dir q
    let rows := a.internalRows hn key z.1.1.2.1
    let test := rows.receiver (g.params i P) pool ((a.three j).trans hn)
      (a.internalLevel hn key) false
    let len := congrFun (congrFun hfix ν) (s₀.alt ν k₀)
    let v := Fin.cast len.symm l
    letI : Nonempty ((rows.suite false).Q v) := ⟨Sum.inl none⟩
    ∀ slot : rows.L → Fin N₀, Function.Injective slot →
      (trial e ν k₀ L₀ dir q l₁).receiver.minus l = (test.row v slot x).bestLimit := by
  intro hn z x key rows test len v slot hs
  let _ : Nonempty ((rows.suite false).Q v) := ⟨Sum.inl none⟩
  exact (trial_receiver_minus e ν k₀ hl hfix dir q l).trans (test.values_eq v slot hs x)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The same slot assignment also gives the positive best limit
at an ordinary comparison. -/
theorem trial_receiver_plus_bestLimit (hk : k₀ ≠ .H) (dir : Bool)
    (q : (s₀.mesh ν k₀).mesh.Q)
    (l : Fin (L₀ ν (s₀.alt ν k₀))) {N₀ : ℕ} :
    let hn : a.start j ≤ sel (u.index l₁) := (e.live hl).2.choose
    let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l₁ j₀
    let x := P.atReceiver w.w d (g.params i P) z ν
    let key := s₀.presc ν k₀ dir q
    let rows := a.internalRows hn key z.1.1.2.1
    let test := rows.receiver (g.params i P) pool ((a.three j).trans hn)
      (a.internalLevel hn key) true
    let len := congrFun (congrFun hfix ν) (s₀.alt ν k₀)
    let v := Fin.cast len.symm l
    letI : Nonempty ((rows.suite true).Q v) := ⟨Sum.inl none⟩
    ∀ slot : rows.L → Fin N₀, Function.Injective slot →
      (trial e ν k₀ L₀ dir q l₁).receiver.plus l = (test.row v slot x).bestLimit := by
  intro hn z x key rows test len v slot hs
  let _ : Nonempty ((rows.suite true).Q v) := ⟨Sum.inl none⟩
  exact (trial_receiver_plus e ν k₀ hl hfix hk dir q l).trans (test.values_eq v slot hs x)

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
