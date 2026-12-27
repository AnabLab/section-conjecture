import SectionConjecture.LogBound.OperandCosts.Idle
import SectionConjecture.LogBound.TraceCharts.GraphCover
import SectionConjecture.LogBound.SignedSamples.CommonLifts
import SectionConjecture.LogBound.SignedSamples.GateSlices
import SectionConjecture.LogBound.InternalSheets.RowControl

/-!
# Constant sheets on unused days

Lemma 22.4 and trmean 190–222. Each row takes its own copy of
the torus. The gate data stay fixed on every sheet, while the two
terms, their floors and the strike use the actual raw grid.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit Pivot
open FullRows PriceRows SignedSamples RowLaws Trace TraceRows OperandSheets
open scoped Classical

variable {g n : ℕ} {α X : Type} [Fintype X] [DecidableEq X]
    {B : Scored.Bank X} {t : ℝ} {A C : Branch α}

/-- A product cover with its full list of sheets over each torus point.
The second component distinguishes even identical rows. -/
def Cover.constant (n : ℕ) (r : Region g) (L : ℝ) (T : Stack.Window B t A C) :
    Cover (UnitAddTorus (Fin (2 * g)) × Fin n) n r.B (r.domain L) B t A C where
  π := Prod.fst
  W _ := T
  openSet := r.open_domain L
  degree x _ := ⟨{
    toFun i := ⟨(TraceRows.project r.B x, i), rfl⟩
    invFun y := y.val.2
    left_inv _ := rfl
    right_inv y := Subtype.ext (Prod.ext y.property.symm rfl) }⟩
  through := by
    intro x _ y hy
    refine ⟨Set.univ, Filter.univ_mem, fun z => (TraceRows.project r.B z, y.2),
      Prod.ext hy.symm rfl, ?_, fun _ _ => rfl, ?_⟩
    · exact ((TraceCharts.continuous_project r.B).prodMk continuous_const).continuousAt
    · exact ⟨fun l i j => differentiableOn_const ((T.gates l).val i j),
        fun b i j => differentiableOn_const (T.P b i j),
        fun _ _ _ _ => rfl⟩

namespace Idle

variable {I J : Type} (u v : Term (Atom I J)) (C₁ C₂ : ℝ)

/-- Keep the true terms and fills and omit the two last actions.
The point permutation is written before evaluation as in `Banks.idle`. -/
def sheet (L K : Type) [Fintype L] [Field K] [NumberField K] :
    SheetRow Banks.idleWire u v L K where
  point _ := 1 * glPerm (Puiseux L K) 1
  perm _ := 1
  first := 1
  second := 1
  present := ∅
  future := ∅
  hY := ⟨Banks.idleWire.anchor, Banks.idleWire.anchor.property⟩
  C₁ := C₁
  C₂ := C₂

/-- Striking the second operand changes its shifts and its floor. -/
def window (t q : ℝ) : Stack.Window Banks.idleWire t (Branch.compile u)
    (SignalTerms.scores 1 (-q) (Branch.compile v)) where
  V _ := 1
  P _ := 0
  floor b := if b then C₂ - q else C₁

variable {L K : Type} [Fintype L] [Field K] [NumberField K]

theorem evaluates (i : K →+* qbar) (e : L → ℕ+) (S : L → ℝ)
    (z : Palette qbar t L) (q : ℝ) :
    (sheet u v C₁ C₂ L K).Evaluates (window u v C₁ C₂ t q) i e S z q := by
  refine ⟨rfl, rfl, ?_, Equiv.refl Unit, Scored.Wire.plain_atom 0 Unit, ?_, ?_, ?_⟩
  · intro a
    simp only [sheet, map_one, mul_one]
    exact AbsoluteGate.one
  · intro a
    cases a <;> simp [sheet, window, atomGate] <;>
      ext i j <;> simp [Matrix.submatrix_apply]
  · simp [window, sheet, proj]
  · simp [window, sheet, proj]

variable {k : ℝ} {hk : 2 ≤ k} {b j : ℕ} {q : ℝ} {c : Parameters} {ι : Type}

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

/-- The numbering of the actual marked rows supplies an injective
list in every fibre at every palette. -/
theorem assigned (r : Region g) (L₀ : ℝ)
    (m : MarkedRows hk b j n q (c.ordinary + c.privateDim))
    (hm : ∀ l, m.rows l = (sheet u v C₁ C₂ m.L m.K).data)
    (x : Arch c b ι) (y : Space g) :
    (Cover.constant n r L₀ (window u v C₁ C₂ (units hk b j).lam q)).Assigned m x v y := by
  refine ⟨fun l => (TraceRows.project r.B y, l), fun _ _ h => congrArg Prod.snd h,
    fun _ => rfl, fun l => ⟨_, hm l, ?_⟩⟩
  exact evaluates u v C₁ C₂ m.ι m.e m.S (palette m x) q

theorem shift_eq (t q : ℝ) (a : Stack.Window.Cols (Branch.compile u)
    (SignalTerms.scores 1 (-q) (Branch.compile v))) :
    shift (window u v C₁ C₂ t q) a = canonicalScore u v q C₁ C₂ a / t := by
  rcases a with (a | a) | (_ | _)
  · rfl
  · change 1 * (((Branch.compile v).label a).2 + -q) / t = _
    rw [one_mul, ← sub_eq_add_neg]
    rfl
  · rfl
  · rfl

/-- The gate and wire have norm one. The logarithmic scores use
the price allowance of the actual struck row. -/
theorem bounds {d : Level} {N M x : ℝ} {e : L → ℕ+} {s : GrowthBudget K e} {R : ℕ}
    (hm : (sheet u v C₁ C₂ L K).data.AtMesh d N M s R) (hx : |x| ≤ M) :
    Bounds (window u v C₁ C₂ d.lam (d.R * x)) 1 1 (N * d.R / d.lam) := by
  refine ⟨zero_le_one, fun _ => Op.one, fun _ => Op.one, fun _ => op_zero zero_le_one,
    Banks.idleWire.W.op, ?_⟩
  intro a
  rw [shift_eq, abs_div, abs_of_pos d.lam_pos]
  apply div_le_div_of_nonneg_right _ d.lam_pos.le
  refine (abs_canonicalScore_le (u := u) (v := v) (q := d.R * x) (C₁ := C₁) (C₂ := C₂)
    hm.first hm.second hm.fill₁ hm.fill₂ a).trans ?_
  rw [abs_mul, abs_of_pos d.R_pos]
  linarith only [mul_le_mul_of_nonneg_left hx d.R_pos.le]

theorem heat_size (hk : 2 ≤ k) (b j : ℕ) {N : ℝ} (hN : 2 ≤ N) :
    Banks.idleWire.Heated (units hk b j) N ∧ MarkedCatalogue.BankSize k b j 0 Unit := by
  have h₁ := one_le_two.trans hN
  constructor
  · refine ⟨0, {0}, by rw [abs_zero]; exact (units hk b j).lam_pos.le,
      by simpa using h₁, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx, abs_zero]
      exact mul_nonneg (units hk b j).k_pos.le (zero_le_one.trans h₁)
    · simp [Banks.idleWire]
  · refine ⟨1, 1, ?_, by simp, ?_⟩
    · simp
    · simp
      positivity

end Idle
end
end SectionConjecture.LogBound.InternalSheets

namespace SectionConjecture.LogBound

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows

open CostedLists Volume

namespace SignedSamples
variable {w P v R} {h : ℕ} {q : ℝ}
  (lead : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim))

open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot
open InternalSheets Scored Trace OperandSheets

attribute [local instance] TraceRows.Slots.outer_prob
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {I J : Type} (u v₀ : Term (FullRows.Atom I J)) (c₁ c₂ : ℝ)
    {ι : Type} [Fintype ι] (D₀ : Divisors f.π.A f.π.a ι)

set_option maxHeartbeats 400000 in
omit [NumberField f.π.F] in
/-- A constant sheet at every label gives the required geometric
slice with no moving variables. The two endpoints still use the
actual working lifts of this packet and its true complex price. -/
theorem covered_idle (slots : Slots v f.π.a) (hU : U₀ ⊆ TraceRows.good D₀.M)
    {K L M N A : ℝ} (hr : (D₀.sections w.c).region.ContainsBoth K L)
    {m₀ : ℕ} (hm : u.size + v₀.size ≤ m₀) (hn : (m₀ : ℝ) + 2 ≤ N) (hA : 0 ≤ A)
    (hcost : let b := rowControl N (rowRate m₀ A)
             3 * b + b ^ 3 ≤ M)
    (hb : let d := units (P.two w) n j
          Bounds (Idle.window u v₀ c₁ c₂ d.lam q) 1 1 (A * d.R / d.lam))
    (he : ∀ a l, (lead a).rows l = (Idle.sheet u v₀ c₁ c₂ (lead a).L (lead a).K).data) :
    Covered (R := R) (w := w) lead lead slots (D₀.sections w.c).region K L M := by
  let region := (D₀.sections w.c).region
  let d := units (P.two w) n j
  let F := Cover.constant h region L (Idle.window u v₀ c₁ c₂ d.lam q)
  let wind : Winding f.π.a := ⟨fun _ => 1, fun _ => 1⟩
  have hN : 2 ≤ N := (le_add_of_nonneg_left (Nat.cast_nonneg m₀)).trans hn
  obtain ⟨ht, hX⟩ := Idle.heat_size (P.two w) n j hN
  have h₁ : 1 ≤ Real.exp (A * d.R / d.lam) :=
    Real.one_le_exp (div_nonneg (mul_nonneg hA d.R_pos.le) d.lam_pos.le)
  refine Filter.Eventually.of_forall fun o₀ _ a ha => ?_
  obtain ⟨x, hx⟩ := exists_common_lifts w P D₀ hU a
  obtain ⟨hf, hs, hp, _⟩ := fit_of_heated region zero_lt_one zero_lt_one
    u v₀ q (Cover.outerPrice (P.two w) j slots o₀) rfl ht hX (by simpa using hN) hm hn
    hA zero_le_one zero_le_one h₁ h₁ le_rfl
  refine fibre_of_gates lead lead slots o₀ F rfl hr a ha x wind
    (.of_forall fun z hz => ?_) _ _ 1 1 _ hf (fun _ _ _ _ => hb) hs hp hcost
  refine ⟨(hx z.1 hz).1, ⟨region.nonempty.choose, region.nonempty.choose_spec, ?_⟩, ?_⟩
  · exact Idle.assigned u v₀ c₁ c₂ region L _ (he z.1) _ _
  · exact Idle.assigned u v₀ c₁ c₂ region L _ (he z.1) _ _

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

set_option maxHeartbeats 400000 in
omit [NumberField f.π.F] in
/-- The score bound at any one row of the table supplies the
uniform logarithmic bound for the fixed window over the torus. -/
theorem covered_idle_gates
    {cut strike : ℝ} (gates : P.Label → GateBlock (P.two w) n j h
      (v.ordinary + v.privateDim) cut)
    (allow W₀ : ℝ) (hx : |strike| ≤ cut)
    (slots : Slots v f.π.a) (hU : U₀ ⊆ TraceRows.good D₀.M)
    {K L M N A : ℝ} (hr : (D₀.sections w.c).region.ContainsBoth K L)
    {m₀ : ℕ} (hm : u.size + v₀.size ≤ m₀) (hn : (m₀ : ℝ) + 2 ≤ N)
    (hA : ∀ a, (gates a).N ≤ A)
    (hcost : let b := rowControl N (rowRate m₀ A)
             3 * b + b ^ 3 ≤ M)
    (he : ∀ a l, (gates a).rows l = (Idle.sheet u v₀ c₁ c₂ (gates a).L (gates a).K).data) :
    let rows := fun a => (gates a).marked allow W₀ hx
    Covered (R := R) (w := w) rows rows slots (D₀.sections w.c).region K L M := by
  let a : P.Label := Classical.arbitrary _
  have h₀ := zero_le_one.trans ((gates a).one.trans (hA a))
  intro rows
  refine covered_idle rows u v₀ c₁ c₂ D₀ slots hU hr hm hn h₀ hcost ?_ he
  let l := (⟨0, (gates a).pos⟩ : Fin h)
  have hb := (gates a).bound l
  rw [he a l] at hb
  have h := Idle.bounds u v₀ c₁ c₂ hb hx
  let d := units (P.two w) n j
  have hle := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hA a) d.R_pos.le) d.lam_pos.le
  exact { h with scores := fun z => (h.scores z).trans hle }

end SignedSamples
end
end SectionConjecture.LogBound

namespace SectionConjecture.LogBound.InternalSheets.Idle

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Pairing
open FullRows PriceRows SignedSamples RowLaws OperandSheets OperandLetters CostedLists
open scoped Classical

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {κ : ℝ} {hk : 2 ≤ κ} {n j h o : ℕ} {M δ : ℝ} {E : Envelope}
    {d₀ d : ℕ} {Y : Type} (T : Instructions d₀ d Y) (ν : Request d₀ d) (y : Y)
    (t : LogBound.Test) {A : Banks (T.design n j ν y t) h o}
    (p : ℕ) [Fact p.Prime] (hδ : 0 < δ)
    (ha : A.Fits hk n j (M + δ / (units hk n j).R) E)

/-- The alignment is applied to the shifts and fills of the same
ordered operands. It leaves the wire and all identity gates alone. -/
theorem compiled_rows (hA : A = Banks.idle _ _ _) (dir : Bool) (l : Fin h) :
    let G := (GateBlock.AtPrice.compile p hδ (ha.registered T ν y t) dir).gates
    let B := (T.design n j ν y t).pair
    let S := signal κ j
    G.rows l = (sheet (alignTerm p δ (B.term S (!dir))) (alignTerm p δ (B.term S dir))
      (align p δ (B.radius S (!dir))) (align p δ (B.radius S dir)) G.L G.K).data := by
  subst A
  cases dir <;> rfl

omit [Fact p.Prime] in
theorem size (hk : 2 ≤ κ) (n j : ℕ) (δ : ℝ) (dir : Bool) :
    let B := (T.design n j ν y t).pair
    let S := signal κ j
    (alignTerm p δ (B.term S (!dir))).size + (alignTerm p δ (B.term S dir)).size ≤
      T.limit := by
  intro B S
  rw [alignTerm_size, alignTerm_size]
  have hu := (B.row_format.choose_spec S (signal_pos (one_lt_two.trans_le hk) j) (!dir)).1
  rw [Bool.not_not] at hu
  exact hu.le.trans (T.bound n j ν y t)

end
end SectionConjecture.LogBound.InternalSheets.Idle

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

open InternalSheets PeriodBoxes

variable {g P hi V T} (u : Input g P hi V T)
    {n j : ℕ} (hn : (g.issuedCounts P hi V T).start j ≤ n)
    (q : (fill u).Priced) (cost : Prices g i z T.limit)
    {ι : Type} [Fintype ι] (D₀ : Divisors f.π.A f.π.a ι)
    (slots : TraceRows.Slots (g.params i P) f.π.a)
    (hU : w.U ⊆ TraceRows.good D₀.M)

include hU

set_option maxHeartbeats 400000 in
/-- The exact arc and internal lists on every label at an unused
address have a common degree-`h` cover at the actual rounded grid. -/
theorem fill_idle_covered (e : (g.issuedCounts P hi V T).Key P j) (he : e.test = .H)
    (hu : ∀ a, u n j hn e.ν e.alt .H a = none) (W₀ : ℝ)
    {K L M N A : ℝ} (hr : (D₀.sections w.w.c).region.ContainsBoth K L)
    {m₀ : ℕ} (hm : T.limit ≤ m₀) (hN : (m₀ : ℝ) + 2 ≤ N) (hA : g.env.F ≤ A)
    (hcost : let b := rowControl N (rowRate m₀ A)
             3 * b + b ^ 3 ≤ M) :
    let arc := (q.pairs cost).packet.arc hn e he
    Covered (R := Y) (w := w.w) (arc.lead W₀) (arc.internal W₀) slots
      (D₀.sections w.w.c).region K L M := by
  have heq := fill_idle_arc u hn q cost e he hu W₀
  dsimp only at heq ⊢
  rw [← heq]
  rcases e with ⟨ν, k₀, y, x, dir⟩
  change k₀ = .H at he
  subst k₀
  let B₀ := (T.design n j ν y .H).pair
  let S := signal (r.round.k i) j
  let δ := q.margin n j
  let blocks := fun a => (GateBlock.AtPrice.compile p (q.positive n j)
    ((q.fits n j hn ν y .H a).registered T ν y .H) dir).gates
  refine covered_idle_gates (R := Y)
    (alignTerm p δ (B₀.term S (!dir))) (alignTerm p δ (B₀.term S dir))
    (align p δ (B₀.radius S (!dir))) (align p δ (B₀.radius S dir))
    D₀ blocks g.allowance W₀ (g.strike_bound P x) slots hU hr
    ((Idle.size T ν y .H p (P.two w.w) n j δ dir).trans hm) hN (fun _ => hA) hcost ?_
  intro a l
  exact Idle.compiled_rows T ν y .H p (q.positive n j) (q.fits n j hn ν y .H a)
    (fill_idle u hn (hu a)) dir l

set_option maxHeartbeats 400000 in
include slots in
/-- It suffices to build a physical cover when some label was retained.
The other addresses use the product cover at the same raw day. -/
theorem fill_covers {b₀ : TraceBounds f.π.a}
    (hreg : b₀.region = (D₀.sections w.w.c).region)
    (hr : ∀ a σ, r.window.admits a σ →
      b₀.region.ContainsBoth (b₀.upper * r.round.k i) (b₀.lower * (r.round.k i : ℝ) ^ σ))
    {m₀ : ℕ} {N A : ℝ} (hm : T.limit ≤ m₀) (hN : (m₀ : ℝ) + 2 ≤ N) (hA : g.env.F ≤ A)
    (hcost : let b := rowControl N (rowRate m₀ A)
             3 * b + b ^ 3 ≤ b₀.cost)
    (active : ∀ n j (hn : (g.issuedCounts P hi V T).start j ≤ n)
      (e : (g.issuedCounts P hi V T).Key P j) (he : e.test = .H),
      (∃ a B, u n j hn e.ν e.alt .H a = some B) →
      let arc := (q.pairs cost).packet.arc hn e he
      let W := ((g.issuedCounts P hi V T).price n j e.ν e.alt e.test : ℝ)
      ∃ slots : TraceRows.Slots (g.params i P) f.π.a, Covered (w := w.w) (R := Y)
        (arc.lead W) (arc.internal W) slots b₀.region (b₀.upper * r.round.k i)
          (b₀.lower * (r.round.k i : ℝ) ^ e.alt.1.exponent) b₀.cost) :
    (q.pairs cost).packet.Covers Y b₀ := by
  intro n j hn e he
  by_cases h : ∃ a B, u n j hn e.ν e.alt .H a = some B
  · exact active n j hn e he h
  have hu : ∀ a, u n j hn e.ν e.alt .H a = none := by
    intro a
    cases ha : u n j hn e.ν e.alt .H a with
    | none => rfl
    | some A => exact (h ⟨a, A, ha⟩).elim
  have h₀ := hr _ _ e.alt.1.admitted
  intro arc W
  refine ⟨slots, ?_⟩
  rw [hreg] at h₀ ⊢
  exact fill_idle_covered u hn q cost D₀ slots hU e he hu W h₀ hm hN hA hcost

end Placements
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
