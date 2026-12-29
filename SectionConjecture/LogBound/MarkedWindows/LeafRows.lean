import SectionConjecture.LogBound.MarkedWindows.Relative
import SectionConjecture.LogBound.MarkedWindows.RelativeSteps
import SectionConjecture.LogBound.MarkedWindows.TemplateCosts
import SectionConjecture.LogBound.PassiveWindows.TemplateCosts
import SectionConjecture.LogBound.Realization.Replication

/-!
# The marked rows at a leaf

The contract of #2101 between the geometric construction of the marked rows at a leaf and the
statements that use them. There is one row for each marking over each lift (trmark.tex 188–212
and 269–273), with its paired paths (trmark.tex 163–186), its actual array (trwindow.tex 198–222)
and its final corrections (trwindow.tex 314–358; pocode.tex 1–25). The moving operand has the form
of `blueprint/Proof-TemplateProducts.md` §§2 and 6 (#2100, P7): one seed per marking, the common
reset of the internal array, and the internal array is the geodesic expression `E false` of the
gated templates, with one point for each leaf (W1 of the Addendum, line 1198, with `η₁ = 0`).

* `MarkedWindows.LeafRows`: the contract.
* `LeafRows.rows`, `LeafRows.order`, `LeafRows.calculation`, `LeafRows.split_rows`,
  `LeafRows.pages_rows`, `LeafRows.pos_card`: the inputs `a`, `o`, `c`, `hs`, `hc` and `hn` of
  `relReceive`, with the markings numbered by lift (`LeafRows.index`).
* `LeafRows.receive`: `relReceive` for these rows.
* `LeafRows.lift`, `LeafRows.lift_card`, `LeafRows.repetition`: the lift of each marking, the
  same number of markings over each lift, and the repetition of the law of the lifts over the
  markings and windows (`Realization.Lifts.Repetition.ofMarkings`).
* `LeafRows.left_eq`, `LeafRows.left_sum`: the left half of W1 at the receiver, for one marking,
  and as the hypothesis `hx` of `MarkedWindows.paid_of_template`.
* `LeafRows.paid`: `MarkedWindows.paid_of_template` for these rows, with `hx` from the contract.
* `PassiveWindows.moving_sum`: the left half of W1 at infinity, as the hypothesis `hx` of
  `PassiveWindows.full_costs_of_template`, from the identity of each moving operand with its
  gated template.

Three things of Proof-TemplateProducts are left to the construction of the rows, since none of
these consumers needs them: the port bijection from the padded register of
`ValuedProducts.templates_pair` to the register of a row (§5, last paragraph), through which
`templates_pair` gives the hypothesis `hT` of `paid_of_template`; the reserved leaf with the
identity gate, for the clipping letter of the codes; and the right half of W1 (§1), the
hypothesis `hy`.
-/

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec Lifts.finite

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

omit [OperatorBounds] in
private theorem catAt (V : ValuedEnvironment ℕ) (Y : Reg ℕ) :
    CAT.Space (ValuedOriginComponent V Y) := inferInstance

local instance {β : ChargeScale ℕ} {s : ℕ → Side} {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]
    (a : Row b K C i h d P (β.envₚ s p) X) :
    CAT.Space (ValuedOriginComponent (β.envₚ s p) ((belt P a.m).prod (active a.run))) :=
  catAt _ _

/-- **The marked rows at a leaf** (#2101: the contract for the geometric construction of the
rows; trmark.tex 163–336, trwindow.tex 198–222 and 314–358, pocode.tex 1–25;
`blueprint/Proof-TemplateProducts.md` §§2 and 6). At the level `i₀` of the lifts `D` every lift
carries the same number `c` of markings (trmark.tex 188–212 and 269–273: the markings form a finite
étale set, and every marking is kept), and each marking has a row over the cloud of `β`.
* Its paths split at the ingress `R` with `n` digit levels and one root (`hs` of `relReceive`),
  its positions are the pages of `τ` (`hc`), and its final corrections are aligned (`ha` of
  `Row.Calculation.ofAligned`).
* Its seed is the common reset of its internal array (one seed per marking,
  Proof-TemplateProducts §2), and the internal array is the gated template: the value of the
  leaf tree `E false`, the same for every marking (trmark.tex 299–301), at the frozen leaf gates
  `U` of the marking and at one point for each leaf (W1 with `η₁ = 0`; Proof-TemplateProducts
  §6; Addendum, lines 1198 and 1213).

The points lie in the register of the row. That they are products of templates, carried from the
padded register of `ValuedProducts.templates_pair` by one port bijection (Proof-TemplateProducts
§5), is used only to prove the hypothesis `hT` of `paid_of_template`, and is left to the
construction, as is the reserved leaf for the clipping letter of the codes. -/
structure LeafRows (D : Lifts h d) (i₀ : ℕ) (b : RegisterMatch.Layout Z S I d₀) (K : Region)
    (C : b.shape.Code) (i : S.Q) (P : ℕ) [NeZero P] (β : ChargeScale ℕ) (s : ℕ → Side)
    (p : ∀ j, NonarchimedeanPrice ℂ (β.t j)) (X : Type) [PseudoMetricSpace X]
    (R : Ingress Z K h d) (n l : ℕ) (τ : ℕ → ℕ) (L : Type) where
  /-- The number of markings over each lift. -/
  c : ℕ
  pos : 0 < c
  /-- The row of the marking `j` over the lift `γ`. -/
  row : D.Γ i₀ → Fin c → Row b K C i h d P (β.envₚ s p) X
  /-- The paths split at the ingress `R` with `n` digit levels and one root (trmark.tex 163–186):
  the hypothesis `hs` of `relReceive`. -/
  split : ∀ γ j, ∀ᶠ k in β.U, ((row γ j).paths k).R = R ∧ ((row γ j).paths k).s = n ∧
    ((row γ j).paths k).c.path.root = ((row γ j).paths k).r.path.root
  /-- The positions are the pages of `τ` at the level `l` (the page size of `ArcCharts.rate`):
  the hypothesis `hc` of `relReceive`. -/
  pages : ∀ γ j, ∀ᶠ k in β.U, Fintype.card ((row γ j).run.data k).positions.α =
    pageLen (fun y => (τ y).succ) l k
  /-- The final corrections are aligned (trwindow.tex 314–358; pocode.tex 1–25): the hypothesis
  `ha` of `Row.Calculation.ofAligned`. -/
  aligned : ∀ γ j, ∀ᶠ k in β.U, ((row γ j).run.data k).final.Aligned
  /-- The internal array of the marking (trwindow.tex 209–222). -/
  array : ∀ γ j, (row γ j).full
  /-- The common reset of the marking (trwindow.tex 114–116). -/
  reset : ∀ γ j, Gate (β.envₚ s p) (active (row γ j).run)
  /-- One seed per marking: the common reset of the internal array (Proof-TemplateProducts §2). -/
  seed_eq : ∀ γ j, (row γ j).seed =
    ((reset γ j).passive (belt P (row γ j).m)).act (array γ j)
  /-- The leaf tree of W1, the same for every marking (trmark.tex 299–301; Addendum, lines 1198
  and 1221). -/
  E : Bool → SignalTerms.Tree L
  /-- The frozen leaf gates of each marking, on its full register (trwindow.tex 209–213). -/
  U : ∀ γ j, L → Gate (β.envₚ s p) ((belt P (row γ j).m).prod (active (row γ j).run))
  /-- One point for each leaf of each marking (Proof-TemplateProducts §6). -/
  point : ∀ γ j, L → (row γ j).full
  /-- The internal array is the gated template: W1 with `η₁ = 0` (Proof-TemplateProducts §§2
  and 6; trwindow.tex 219–221; Addendum, line 1213). -/
  array_eq : ∀ γ j, array γ j = (E false).value fun ℓ => (U γ j ℓ).act (point γ j ℓ)

namespace LeafRows

variable {D : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {X : Type} [PseudoMetricSpace X]
    {R : Ingress Z K h d} {n l : ℕ} {τ : ℕ → ℕ} {L : Type}
    (F : LeafRows D i₀ b K C i P β s p X R n l τ L)

/-- The number of markings at the leaf: `c` over each lift. -/
abbrev M : ℕ := Fintype.card (D.Γ i₀) * F.c

/-- Number the markings: the lift, then the marking over it. -/
def index : Fin F.M ≃ D.Γ i₀ × Fin F.c :=
  finProdFinEquiv.symm.trans ((Fintype.equivFin (D.Γ i₀)).symm.prodCongr (Equiv.refl _))

/-- The rows in this numbering: the `a` of `relReceive`. -/
def rows (z : Fin F.M) : Row b K C i h d P (β.envₚ s p) X :=
  F.row (F.index z).1 (F.index z).2

/-- The order of the population, marking first and then window (trmark.tex 269–273): the `o`
of `relReceive` and of `Lifts.Repetition.ofMarkings`. -/
def order : Fin (F.M * P) ≃ Fin F.M × Fin P := finProdFinEquiv.symm

/-- The population is not empty: the law of the lifts has total mass one, so there is a lift.
The `hn` of `relReceive` and of `Lifts.Repetition.ofMarkings`. -/
theorem pos_card : 0 < F.M * P := by
  have : Nonempty (D.Γ i₀) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using D.law.total i₀
  exact Nat.mul_pos (Nat.mul_pos Fintype.card_pos F.pos) (NeZero.pos P)

/-- The hypothesis `hs` of `relReceive`. -/
theorem split_rows (z : Fin F.M) : ∀ᶠ k in β.U, ((F.rows z).paths k).R = R ∧
    ((F.rows z).paths k).s = n ∧
      ((F.rows z).paths k).c.path.root = ((F.rows z).paths k).r.path.root :=
  F.split _ _

/-- The hypothesis `hc` of `relReceive`. -/
theorem pages_rows (z : Fin F.M) : ∀ᶠ k in β.U,
    Fintype.card ((F.rows z).run.data k).positions.α = pageLen (fun y => (τ y).succ) l k :=
  F.pages _ _

/-- The hypothesis `ha` of `Row.Calculation.ofAligned`. -/
theorem aligned_rows (z : Fin F.M) :
    ∀ᶠ k in (β.envₚ s p).U, ((F.rows z).run.data k).final.Aligned :=
  F.aligned _ _

/-- The actual relative calculation of each row, from its aligned final corrections
(`Row.Calculation.ofAligned`; trwindow.tex 314–358): the `c` of `relReceive`. -/
def calculation (z : Fin F.M) : (F.rows z).Calculation :=
  Row.Calculation.ofAligned (F.rows z) (F.aligned_rows z)

/-- The lift of each marking: the `lift` of `Lifts.Repetition.ofMarkings`. -/
def lift (z : Fin F.M) : D.Γ i₀ := (F.index z).1

/-- Every lift carries `c` markings: the `hc` of `Lifts.Repetition.ofMarkings`. -/
theorem lift_card (γ : D.Γ i₀) : (Finset.univ.filter (F.lift · = γ)).card = F.c := by
  calc _ = (({γ} : Finset (D.Γ i₀)) ×ˢ (Finset.univ : Finset (Fin F.c))).card :=
        Finset.card_equiv F.index fun z => by
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
          simp only [Finset.mem_univ, true_and, and_true, lift]
    _ = F.c := by simp

/-- **The list of markings and windows repeats the law of the lifts**, when that law is uniform
(trlist.tex 45–63; `Lifts.Repetition.ofMarkings`). -/
def repetition (hu : ∀ a, D.law.weight i₀ a = (Fintype.card (D.Γ i₀) : ℝ)⁻¹) :
    D.Repetition i₀ (F.M * P) :=
  Lifts.Repetition.ofMarkings F.pos_card F.order F.lift hu F.lift_card

/-- The entry `x` of the repetition reads the lift of its marking. -/
@[simp]
theorem repetition_index (hu : ∀ a, D.law.weight i₀ a = (Fintype.card (D.Γ i₀) : ℝ)⁻¹)
    (x : Fin (F.M * P)) : (F.repetition hu).index x = F.lift (F.order x).1 :=
  rfl

/-- The resets in the numbering of the markings. -/
def resets (z : Fin F.M) : Gate (β.envₚ s p) (active (F.rows z).run) :=
  F.reset (F.index z).1 (F.index z).2

/-- The frozen leaf gates in the numbering of the markings. -/
def gates (z : Fin F.M) (ℓ : L) :
    Gate (β.envₚ s p) ((belt P (F.rows z).m).prod (active (F.rows z).run)) :=
  F.U (F.index z).1 (F.index z).2 ℓ

/-- The points of the leaves in the numbering of the markings. -/
def points (z : Fin F.M) (ℓ : L) : (F.rows z).full :=
  F.point (F.index z).1 (F.index z).2 ℓ

/-- **The left half of W1 at the receiver, for one marking** (Proof-TemplateProducts §2, first
bullet; #2100, P7, with `η₁ = 0`). For a program whose reset is the common reset of the marking,
the first input `Program.left = reset⁻¹ seed` is the internal array, so it is the value of the
leaf tree `E false` at the gated points of the leaves. -/
theorem left_eq {α : Type} {u v : Term α} (γ : D.Γ i₀) (j : Fin F.c)
    (A : (F.row γ j).Program u v) (hA : A.reset = F.reset γ j) :
    A.left = (F.E false).value fun ℓ => (F.U γ j ℓ).act (F.point γ j ℓ) := by
  rw [← F.array_eq, Row.Program.left, F.seed_eq γ j, hA]
  apply Component.ext
  rw [Gate.value, Gate.value, ValuedLattice.push_push]
  exact (ValuedLattice.push_congr _ (.of_forall (Gate.left _))).trans
    (F.array γ j).val.push_one

/-- `left_eq` in the numbering of the markings. -/
theorem left_rows {α : Type} {u v : Term α} (z : Fin F.M) (A : (F.rows z).Program u v)
    (hA : A.reset = F.resets z) :
    A.left = (F.E false).value fun ℓ => (F.gates z ℓ).act (F.points z ℓ) :=
  F.left_eq _ _ A hA

/-- **The left half of W1 at the receiver, in root mean square**: the hypothesis `hx` of
`MarkedWindows.paid_of_template`, for programs whose resets are the common resets. Every term
vanishes (`left_rows`), so it holds for every `η₁` and every scale. -/
theorem left_sum {α : Type} {u v : Term α} (A : ∀ z, (F.rows z).Program u v)
    (hA : ∀ z, (A z).reset = F.resets z) (η₁ ρ : ℝ) :
    ∑ z, dist (A z).left ((F.E false).value fun ℓ => (F.gates z ℓ).act (F.points z ℓ)) ^ 2 ≤
      F.M * (η₁ * ρ) ^ 2 := by
  rw [Finset.sum_eq_zero fun z _ => by rw [F.left_rows z (A z) (hA z), dist_self, sq, mul_zero]]
  positivity

/-- **The receiver programs of the leaf are paid for by gated templates** (P6 of #2100 for the
rows of the contract; trmean.tex 37–109; Addendum W1, lines 1198 and 1213; trchoice.tex 425–438).
This is `MarkedWindows.paid_of_template` with the leaf tree, the frozen leaf gates and the points
of the contract, for programs whose resets are the common resets: its hypothesis `hx` is
`left_sum`. The hypothesis `hT` comes from `ValuedProducts.templates_pair` (one point for each
leaf, Proof-TemplateProducts §5) through the port bijection to the register of the rows, and
`hy` from Proof-TemplateProducts §1. -/
theorem paid {c₀ κ ζ ρ η₁ ε σ : ℝ} {hc : 0 < c₀} {α : Type} (B : GatedTrees.Pair α hc κ ζ)
    (hρ : 0 < ρ) (j : Test) (δ : EndpointFlags.Profile (β.envₚ s p))
    (A : ∀ z, (F.rows z).Program (B.term ρ false) (B.term ρ true))
    (hreset : ∀ z, (A z).reset = F.resets z)
    (G : ∀ z, ValuedReading.Product (β.envₚ s p) (active (F.rows z).run))
    (hG : ∀ z, WireDecay.Rate (G z) (ρ * c₀))
    (V : ∀ z, α → Gate (β.envₚ s p) ((belt P (F.rows z).m).prod (active (F.rows z).run)))
    (ho : ∀ z, V z B.o = Gate.identity _ _) (hv : ∀ z a, WireDecay.Within (V z a) (ρ * κ))
    (hA : ∀ z, (A z).code = GatedTrees.localCode B hρ (hG z) (V z) (ho z))
    (hT : ∀ z e, dist ((B.tree e).value fun a =>
        (V z a).act (ValuedReading.Product.repeatOn (belt P (F.rows z).m) (hG z).plays))
      ((F.E e).value fun ℓ => (F.gates z ℓ).act (F.points z ℓ)) ≤ ε)
    (hη₁ : 0 ≤ η₁)
    (hy : ∑ z, dist ((A z).right ((F.rows z).target j δ))
        ((F.E true).value fun ℓ => (F.gates z ℓ).act (F.points z ℓ)) ^ 2 ≤
      F.M * (η₁ * ρ) ^ 2)
    (hσ : ζ + (η₁ + ε / ρ) ≤ σ) :
    Paid F.rows j A δ ρ σ :=
  paid_of_template B hρ F.rows j δ A G hG V ho hv hA F.E F.gates F.points hT hη₁
    (F.left_sum A hreset η₁ ρ) hy hσ

end LeafRows

section Receive

open ArcCharts
open Schanuel.Circuit FlagTests TapCoordinates
open PeriodBounds.ExactCosts VolumeComparison Arith
open scoped EmbeddingLaw
open TestedSelection
open Polylogarithm FinalReturns
open Volume SignalReadings

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {pr : ℕ} [Fact pr.Prime] {Dr : Roof qbar Set.univ}
    {β : ChargeScale ℕ} (g : PriceSelection.Fountain pr)
    (v : ∀ j, Warm (JointSampling.prime pr) (β.t j)) (s : ℕ → Side)
    {X : Type} [MetricSpace X] (R : Ingress Z K h d) (n : ℕ)

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

local instance : Finite (diagram R n).registers.AB := inferInstanceAs (Finite (Register Z K))

variable (q : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q) (r : Z.inputs.α → MonomialWeights S.Q)
    (hq : ∀ o z, Independent i (q o z)) (hw : ∀ o z, Independent i (w o z))
    (hi : ∀ z, S.sel z ≠ i) (hd : S.D - 1 ≤ d₀)

/-- **`relReceive` for the marked rows at a leaf** (#2101; Lemma 22.1, Sections 21.7 and 23.8).
The rows of the contract, numbered by lift and then by marking, in the population order
`LeafRows.order` and with the actual relative calculations `LeafRows.calculation`, give every
input of `relReceive` that concerns the rows (`a`, `c`, `o`, `hs`, `hc` and `hn`). The matching
`e`, the lease samples, the tape weights and the window parameters remain. -/
theorem LeafRows.receive {D : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {l : ℕ} {τ : ℕ → ℕ}
    {L : Type}
    (F : LeafRows D i₀ b K (tape b q w r) i P β s (fun j => g.deluge.lift.up (v j)) X R n l τ L)
    (e : Equiv.Perm (Fin (F.M * P))) (Ls : FlagTests.Lease Dr (JointSampling.prime pr) trivial)
    (hv : ∀ᶠ j in β.U, v j ∈ Ls.good (β.step j) (β.t j))
    {m k T t : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ k * T * t)
    (ht : ∀ j, β.step j = VolumeComparison.tick (τ j)) :
    ∃ (A : Fin (F.M * P) → Flags.Atlas (diagram R n).registers.AB X (2 * (n + 4)))
      (hA : ∀ j, j ≠ .H → ∀ x, (population F.rows F.order x).Tapped j
        ((A (e x)).ray ((diagram R n).registers.reference j))),
      let G := Position.relTransport q w r hq hw hi hd F.pos_card (diagram R n) e A
        (population F.rows F.order) (relGates F.rows F.order F.calculation) hA
      let δ := window (environment β g v s) (2 * (n + 4)) m (k * T * t) β.step
        (TapDistances.step s (fun z => g.deluge.lift.up (v z)))
      (∀ j x, ((F.rows x).target j δ).val = ValuedCenter.center
        (PhysicalWindows.repeated (F.rows x).m (F.rows x).paths j δ P).rep.lat) ∧
      (∀ j {α : Type} {u w : Term α} (B : ∀ z, (F.rows z).Program u w)
        {ρ σ : ℝ} (hρ : 0 < ρ), Paid F.rows j B δ ρ σ →
          Displays G j (relPair F.rows F.order e j B F.calculation F.pos_card hρ δ) ∧
          (relPair F.rows F.order e j B F.calculation F.pos_card hρ δ).Close
            (OperandTests.compiled _) σ) ∧
      ∀ j x, dist (G.arc.atlas x).cold (G.arc.reference j x) ^ 2 =
        RaySizes.raw k T t l * RaySizes.energy ((diagram R n).registers.reference j)
          (2 * (n + 4)) :=
  relReceive g v s R n q w r hq hw hi hd F.pos_card e F.rows F.calculation F.order F.split_rows
    Ls hv hm hu τ ht F.pages_rows

end Receive

end
end SectionConjecture.LogBound.MarkedWindows

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

open Schanuel.Pairing WindowErrors FinitePanels ArchDecay
open scoped Classical

variable {α : Type} {P d n : ℕ} {r : Regime} {k : ℝ}

attribute [local instance] Arch.nonzero

variable {q : ProductDisks.Grouped r k d} [NeZero q.P] {p : ∀ j, Factors (q.v j)}

/-- **The left half of W1 at infinity, in root mean square** (W1 with `η₁ = 0`; Addendum, lines
1198 and 1213; Proof-TemplateProducts §2, second bullet: with `Terms.x` the arithmetic array in
sample coordinates, `Terms.moving` is its Fourier transform, and the realization makes it the
gated template). If the moving operand of each chart is the value of the leaf tree `E false` at
the gated points of its leaves, then the hypothesis `hx` of `full_costs_of_template` holds for
every `η₁` and every scale. -/
theorem moving_sum {u v : Term α} (a : ∀ j, Terms u v (p j)) {γ : Type}
    (E : Bool → SignalTerms.Tree γ)
    (U : ∀ j, γ → (beltP q.P (q.v j).w.m ◇ (a j).X) ⇝ (beltP q.P (q.v j).w.m ◇ (a j).X))
    (x₀ : ∀ j, γ → Cell (q.v j).F.W (beltP q.P (q.v j).w.m ◇ (a j).X))
    (hm : ∀ j, (a j).moving = (E false).value fun l => (U j l).enter (x₀ j l)) (η₁ R : ℝ) :
    ∑ j, dist (a j).moving ((E false).value fun l => (U j l).enter (x₀ j l)) ^ 2 ≤
      q.m * (η₁ * R) ^ 2 := by
  rw [Finset.sum_eq_zero fun j _ => by rw [hm j, dist_self, sq, mul_zero]]
  positivity

end
end SectionConjecture.LogBound.PassiveWindows
