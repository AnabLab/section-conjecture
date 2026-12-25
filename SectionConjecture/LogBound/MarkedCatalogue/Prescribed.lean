import SectionConjecture.LogBound.FullRows.Marked
import SectionConjecture.LogBound.MarkedCatalogue.Checked
import SectionConjecture.LogBound.SignedSamples.MatchOf

/-!
# The series and the table of prescribed readings

§23.8 (trchoice.tex 371–421), `lem:compile5`, `eq:sign5` and `lem:fixed5` (trmean.tex 21–50,
135–188, 190–323); blueprint `Proof-PrescribedRows.md` §§4, 7. The programs of the series are
built from prescribed marked full rows, and the table has one reading for every prescribed
request, test, alternative, strike and order.

* `FullRows.RowData`: the data of one marked full row (`FullRows.marked`) without its sign and
  threshold; `RowData.mark` is the marked row.
* `SignedSamples.MarkedRows`: a block of `h` prescribed marked rows at one label, at the
  threshold `q`, with the slots, winds and shifts of its variables. `MarkedRows.suite ε` is the
  `PriceRows.Suite` of the marks with the sign `ε` (`FullRows.suite`), and `MarkedRows.source`
  its complex test (`archTestOf`).
* `SignedSamples.Four.ofRows`: the matched tests (`Match.ofRows`) of one block of marked rows with
  the signs `true` and `false`.
* `SignedSamples.Lead.ofRows`, `SignedSamples.Five.ofRows`: for `H`, the positive arc term of the
  lead rows, a trace loss, and the matched test of the internal rows with the sign `false`.
* `MarkedCatalogue.Presc`: a prescribed entry (request, test, alternative, strike, order).
* `MarkedCatalogue.FourData`, `MarkedCatalogue.FiveData`: the data of the program of one entry.
* `MarkedCatalogue.Prescribed`: the alternatives, meshes, lengths and programs of all entries.
  `Prescribed.series` is the series of `CatalogueLevels.Raw`, and `Prescribed.table` its table,
  given `Prescribed.LossReads`, the two conditions of the trace losses at success. The readings
  are `Reading.ofCommon` and `Reading.ofArc`, so `checked` holds by construction. The marks of an
  entry with strike `x` have the threshold `R x`, where `R = (units (P.two w) n j).R` is also the
  scale `Rp = Rc` of its reading (blueprint `Proof-PrescribedRows.md` §4).
-/

/-! ### The data of one marked row -/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing
open scoped Classical

variable (L K : Type) [Fintype L] [Field K] [NumberField K]

/-- **The data of one marked full row** (trmean.tex 21–50 and 135–180, `lem:compile5` and
`eq:sign5`): the arguments of `marked` other than the sign and the threshold. These are the port
layout `M` of the window, the placement and tree addresses `I`, `J` of the atoms, the instruction
`u`, `v` of `lem:compile5`, the point gates, the preparation permutations `τ` of the references,
the last gates `L₁`, `L₂`, the present and future ports of the window, the flags and the upper
bounds `C₁`, `C₂` of the two fills. -/
structure RowData where
  /-- The port layout of the window. -/
  M : PortLayout
  /-- The placement addresses of the gated copies. -/
  I : Type
  /-- The tree addresses of the references. -/
  J : Type
  /-- The first operand of the instruction. -/
  u : Term (Atom I J)
  /-- The second operand of the instruction. -/
  v : Term (Atom I J)
  /-- The point gates. -/
  point : I → (Block M L K)ˣ
  /-- The preparation permutations of the references. -/
  τ : J → Equiv.Perm M.port
  /-- The last gate on the first output. -/
  L₁ : (Block M L K)ˣ
  /-- The last gate on the second output. -/
  L₂ : (Block M L K)ˣ
  /-- The present ports of the window. -/
  present : Set M.port
  /-- The future ports of the window. -/
  future : Set M.port
  /-- The flags. -/
  Y : Finset ℝ
  hY : Y.Nonempty
  /-- The upper bound of the first fill. -/
  C₁ : ℝ
  /-- The upper bound of the second fill. -/
  C₂ : ℝ

variable {L K}

/-- The marked full row (`marked`) of the data `x` with the sign `ε` and the threshold `q`. -/
def RowData.mark (x : RowData L K) (ε : Bool) (q : ℝ) : Mark L K :=
  marked x.M x.u x.v x.point x.τ x.L₁ x.L₂ x.present x.future ε x.Y x.hY q x.C₁ x.C₂

end

end SectionConjecture.LogBound.FullRows

/-! ### A block of prescribed marked rows -/

namespace SectionConjecture.LogBound.SignedSamples

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation PriceRows FullRows

/-- **A block of prescribed marked rows** (trmean.tex 21–50, 135–180; trchoice.tex 407–421;
blueprint `Proof-PrescribedRows.md` §4): the `h` marked full rows of one comparison at one label,
one for each window, at the threshold `q`, before the sign is chosen. They share the number field
`K` with its embedding `ι`, the variables `L` with their root orders `e` and depths `S`, the size
`N`, the normalisation `Z`, the budgets `s`, `t` and the bound `R` on the stacked row blocks, so
that for each sign they form one `PriceRows.Suite` (`suite`). The variables carry the slots,
winds and shifts at which both places read them (`Match.ofRows`). -/
structure MarkedRows {κ : ℝ} (hk : 2 ≤ κ) (b j h : ℕ) (q : ℝ) (o : ℕ) where
  /-- The variables. -/
  L : Type
  [fintype : Fintype L]
  /-- The number field of the coefficients. -/
  K : Type
  [field : Field K]
  [number : NumberField K]
  /-- The root orders of the variables. -/
  e : L → ℕ+
  /-- The embedding of the coefficients. -/
  ι : K →+* qbar
  /-- The depths of the variables. -/
  S : L → ℝ
  /-- The size of the format. -/
  N : ℝ
  /-- The normalisation. -/
  Z : ℝ
  one : 1 ≤ Z
  /-- The budget of the point and last gates. -/
  s : GrowthBudget K e
  /-- The scalar budget. -/
  t : GrowthBudget K e
  /-- The bound on the number of stacked row blocks. -/
  R : ℕ
  pos : 0 < h
  /-- The data of the marked rows. -/
  rows : Fin h → RowData L K
  /-- Each marked row is bounded at the level of the block, for both signs. -/
  bounded : ∀ ε i, ((rows i).mark ε q).Bounded (units hk b j) N S s t R
  /-- The slots of the variables. -/
  slot : L ↪ Fin o
  /-- The winds of the variables. -/
  wind : L → ℕ+
  /-- The shifts of the variables. -/
  shift : L → Circle

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

namespace MarkedRows

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h : ℕ} {q : ℝ} {o : ℕ} (B : MarkedRows hk b j h q o)

/-- **The suite of a block of marked rows for the sign `ε`** (`FullRows.suite`): the marked rows
`(B.rows i).mark ε q` with the block budget of `s`, `t` and `R`. -/
def suite (ε : Bool) : PriceRows.Suite hk b j :=
  FullRows.suite hk b j B.ι B.S B.N B.Z B.one B.s B.t B.R B.pos (fun i => (B.rows i).mark ε q)
    (B.bounded ε)

/-- The suite of a block has one mark for each of its rows. -/
@[simp] theorem suite_n (ε : Bool) : (B.suite ε).n = h := rfl

/-- The size of the suite is that of the block. -/
@[simp] theorem suite_N (ε : Bool) : (B.suite ε).N = B.N := rfl

/-- The normalisation of the suite is that of the block. -/
@[simp] theorem suite_Z (ε : Bool) : (B.suite ε).Z = B.Z := rfl

/-- The depths of the suite are those of the block. -/
@[simp] theorem suite_S (ε : Bool) : (B.suite ε).S = B.S := rfl

/-- The root orders of the suite are those of the block. -/
@[simp] theorem suite_e (ε : Bool) : (B.suite ε).e = B.e := rfl

/-- The embedding of the suite is that of the block. -/
@[simp] theorem suite_ι (ε : Bool) : (B.suite ε).ι = B.ι := rfl

/-- The budget of the suite is the block budget (`FullRows.blockBudget`). -/
@[simp] theorem suite_s (ε : Bool) : (B.suite ε).s = blockBudget B.s B.t B.R := rfl

/-- The test of the `i`-th mark of the suite is the test of the marked row. -/
theorem suite_T (ε : Bool) (i : Fin h) : (B.suite ε).T i = ((B.rows i).mark ε q).test := rfl

/-- The variables of the suite are those of the block. -/
theorem suite_J (ε : Bool) : (B.suite ε).J = B.L := rfl

/-- The coefficient field of the suite is that of the block. -/
theorem suite_K (ε : Bool) : (B.suite ε).K = B.K := rfl

/-- **The complex test of a block of marked rows for the sign `ε`** (trmean.tex 190–200): the
complex test `archTestOf` of the suite at the slots, winds and shifts of the block. -/
def source (c : RowLaws.Parameters) (B : MarkedRows hk b j h q (c.ordinary + c.privateDim))
    (ε : Bool) : ArchTest c (B.suite ε) :=
  archTestOf c (B.suite ε) B.slot B.wind B.shift

end MarkedRows

end

end SectionConjecture.LogBound.SignedSamples

/-! ### The four and five comparisons of prescribed marked rows -/

namespace SectionConjecture.LogBound.SignedSamples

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
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags

variable {h : ℕ} {q : ℝ}

/-- **The positive arc term of a block of marked rows** (trchoice.tex 321–345; (23.3); §23.8): at
every label the marked rows with the sign `true` and their complex test (`MarkedRows.source`),
with the constants `Z`, `count` and `rate` of the pointwise charge. -/
def Lead.ofRows {α σ : ℝ}
    (rows : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim))
    (Z count rate : ℝ) (hZ : 0 ≤ Z) (hc : 1 ≤ count) : Lead w P v n j α σ where
  forms a := (rows a).suite true
  source a := (rows a).source v true
  Z := Z
  nonneg := hZ
  count := count
  one := hc
  rate := rate

section Lead

omit [NumberField f.π.F]

variable {w P v} {α σ : ℝ}
  {rows : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim)}
  {Z count rate : ℝ} {hZ : 0 ≤ Z} {hc : 1 ≤ count}

/-- The forms of the positive arc term are the suites of the rows with the sign `true`. -/
@[simp] theorem Lead.ofRows_forms :
    (Lead.ofRows (α := α) (σ := σ) w P v rows Z count rate hZ hc).forms =
      fun a => (rows a).suite true := rfl

/-- The complex test of the positive arc term is that of the rows with the sign `true`. -/
@[simp] theorem Lead.ofRows_source (a : P.Label) :
    (Lead.ofRows (α := α) (σ := σ) w P v rows Z count rate hZ hc).source a =
      (rows a).source v true := rfl

/-- The normalisation of the positive arc term. -/
@[simp] theorem Lead.ofRows_Z :
    (Lead.ofRows (α := α) (σ := σ) w P v rows Z count rate hZ hc).Z = Z := rfl

/-- The count of the positive arc term. -/
@[simp] theorem Lead.ofRows_count :
    (Lead.ofRows (α := α) (σ := σ) w P v rows Z count rate hZ hc).count = count := rfl

/-- The rate of the positive arc term. -/
@[simp] theorem Lead.ofRows_rate :
    (Lead.ofRows (α := α) (σ := σ) w P v rows Z count rate hZ hc).rate = rate := rfl

end Lead

variable [HasFullValueGroup] (pool : Fountain p)

namespace Match

omit [NumberField f.π.F]

variable {w P d v pool} {forms : P.Label → Suite (P.two w) n j} {u : v.Λ}
  {ν : Request (2 * f.π.a) d} {hb : 3 ≤ n} {one : 1 ≤ v.weight u}
  {slot : ∀ a, (forms a).J ↪ Fin (v.ordinary + v.privateDim)} {wind : ∀ a, (forms a).J → ℕ+}
  {shift : ∀ a, (forms a).J → Circle}

/-- The forms of `Match.ofRows`. -/
@[simp] theorem ofRows_forms :
    (Match.ofRows w P d v pool forms u ν hb one slot wind shift).forms = forms := rfl

/-- The temperature level of `Match.ofRows`. -/
@[simp] theorem ofRows_u : (Match.ofRows w P d v pool forms u ν hb one slot wind shift).u = u :=
  rfl

/-- The request of `Match.ofRows`. -/
@[simp] theorem ofRows_ν : (Match.ofRows w P d v pool forms u ν hb one slot wind shift).ν = ν :=
  rfl

/-- The complex test of `Match.ofRows` at a label: `archTestOf` at the slots, winds and shifts. -/
theorem ofRows_source (a : P.Label) :
    (Match.ofRows w P d v pool forms u ν hb one slot wind shift).source a =
      archTestOf v (forms a) (slot a) (wind a) (shift a) := rfl

/-- The receiver test of `Match.ofRows` at a label: `FrostTest.ofScores` at the same slots and
winds. -/
theorem ofRows_receiver (a : P.Label) :
    (Match.ofRows w P d v pool forms u ν hb one slot wind shift).receiver a =
      FrostTest.ofScores p hb one ((slot a).trans Fin.valEmbedding) (wind a) := rfl

end Match

/-- **The four comparisons of a block of marked rows** (trmean.tex 135–180, `eq:sign5`;
trchoice.tex 321–349; §23.8): at every label the matched test (`Match.ofRows`) of the marked rows
with the sign `true` and with the sign `false`, at the same threshold, temperature level `u` and
request `ν`. Both places read the variables at the slots, winds and shifts of the block. -/
def Four.ofRows (rows : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim))
    (u : v.Λ) (ν : Request (2 * f.π.a) d) (hb : 3 ≤ n) (one : 1 ≤ v.weight u) :
    Four w P d v pool n j where
  plus := Match.ofRows w P d v pool (fun a => (rows a).suite true) u ν hb one
    (fun a => (rows a).slot) (fun a => (rows a).wind) (fun a => (rows a).shift)
  minus := Match.ofRows w P d v pool (fun a => (rows a).suite false) u ν hb one
    (fun a => (rows a).slot) (fun a => (rows a).wind) (fun a => (rows a).shift)

section Four

omit [NumberField f.π.F]

variable {w P d v pool}
  {rows : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim)}
  {u : v.Λ} {ν : Request (2 * f.π.a) d} {hb : 3 ≤ n} {one : 1 ≤ v.weight u}

/-- The positive matched test reads the marked rows with the sign `true`. -/
@[simp] theorem Four.ofRows_plus :
    (Four.ofRows w P d v pool rows u ν hb one).plus =
      Match.ofRows w P d v pool (fun a => (rows a).suite true) u ν hb one
        (fun a => (rows a).slot) (fun a => (rows a).wind) (fun a => (rows a).shift) := rfl

/-- The negative matched test reads the marked rows with the sign `false`. -/
@[simp] theorem Four.ofRows_minus :
    (Four.ofRows w P d v pool rows u ν hb one).minus =
      Match.ofRows w P d v pool (fun a => (rows a).suite false) u ν hb one
        (fun a => (rows a).slot) (fun a => (rows a).wind) (fun a => (rows a).shift) := rfl

end Four

/-- **The five comparisons of `H` for prescribed marked rows** (trmean.tex 190–200; trchoice.tex
321–349; §23.8): the positive arc term of the lead rows (`Lead.ofRows`), the trace loss `loss`,
and the matched test (`Match.ofRows`) of the internal rows with the sign `false`, "the matched
internal test with the same instructions as that particular arc row", at the temperature level
`u` and the request `ν`. -/
def Five.ofRows {α σ : ℝ}
    (lead internal : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim))
    (Z count rate : ℝ) (hZ : 0 ≤ Z) (hc : 1 ≤ count) (loss : Loss w P v R n) (u : v.Λ)
    (ν : Request (2 * f.π.a) d) (hb : 3 ≤ n) (one : 1 ≤ v.weight u) :
    Five w P d v R pool n j α σ where
  lead := Lead.ofRows w P v lead Z count rate hZ hc
  loss := loss
  internal := Match.ofRows w P d v pool (fun a => (internal a).suite false) u ν hb one
    (fun a => (internal a).slot) (fun a => (internal a).wind) (fun a => (internal a).shift)

section Five

omit [NumberField f.π.F]

variable {w P d v R pool} {α σ : ℝ}
  {lead internal : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim)}
  {Z count rate : ℝ} {hZ : 0 ≤ Z} {hc : 1 ≤ count} {loss : Loss w P v R n} {u : v.Λ}
  {ν : Request (2 * f.π.a) d} {hb : 3 ≤ n} {one : 1 ≤ v.weight u}

/-- The positive arc term of `Five.ofRows`. -/
@[simp] theorem Five.ofRows_lead :
    (Five.ofRows (α := α) (σ := σ) w P d v R pool lead internal Z count rate hZ hc loss u ν hb
      one).lead = Lead.ofRows w P v lead Z count rate hZ hc := rfl

/-- The trace loss of `Five.ofRows`. -/
@[simp] theorem Five.ofRows_loss :
    (Five.ofRows (α := α) (σ := σ) w P d v R pool lead internal Z count rate hZ hc loss u ν hb
      one).loss = loss := rfl

/-- The internal matched test reads the internal rows with the sign `false`. -/
@[simp] theorem Five.ofRows_internal :
    (Five.ofRows (α := α) (σ := σ) w P d v R pool lead internal Z count rate hZ hc loss u ν hb
      one).internal =
      Match.ofRows w P d v pool (fun a => (internal a).suite false) u ν hb one
        (fun a => (internal a).slot) (fun a => (internal a).wind) (fun a => (internal a).shift) :=
  rfl

end Five

end

end SectionConjecture.LogBound.SignedSamples

/-! ### The prescribed series and table -/

namespace SectionConjecture.LogBound.MarkedCatalogue

noncomputable section

/-- **A prescribed entry** (trchoice.tex 371–421; blueprint `Proof-PrescribedRows.md` §§4, 7):
the request `ν`, the test, the alternative, the strike on the normalised mesh `Q` and the order. -/
structure Presc (A : Type) (Q : Finset ℝ) (h d : ℕ) where
  /-- The request. -/
  ν : Request h d
  /-- The test. -/
  test : LogBound.Test
  /-- The alternative. -/
  alt : A
  /-- The strike, a point of the normalised mesh. -/
  strike : Q
  /-- The order: `true` for the forward order, `false` for the reverse one. -/
  order : Bool

namespace Presc

variable {A : Type} {Q : Finset ℝ} {h d : ℕ}

/-- The entries are the tuples of a request, a test, an alternative, a strike and an order. -/
def equivProd : Presc A Q h d ≃ Request h d × LogBound.Test × A × Q × Bool where
  toFun e := (e.ν, e.test, e.alt, e.strike, e.order)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite A] : Finite (Presc A Q h d) := Finite.of_equiv _ equivProd.symm

end Presc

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
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags SignedSamples RowAssembly

/-- **The data of a prescribed four-term program** (trmean.tex 135–180, `eq:sign5`; §23.8): the
block of `h` marked rows at every label at the threshold `q`, read with both signs, the
temperature level `u` of the matched tests, and the allowance of the reading, with `5 W ≤ A Z`
at every label for the weight `W` of the reading. -/
structure FourData (n j h : ℕ) (q W : ℝ) where
  /-- The marked rows at each label. -/
  rows : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim)
  /-- The temperature level of the matched tests. -/
  u : v.Λ
  one : 1 ≤ v.weight u
  /-- The allowance of the reading. -/
  allowance : ℝ
  fee : ∀ ℓ, 5 * W ≤ allowance * (rows ℓ).Z

/-- **The data of a prescribed five-term program for `H`** (trmean.tex 190–200; trchoice.tex
321–349; §23.8): the lead rows (sign `true`) and the matched internal rows (sign `false`) at
every label at the threshold `q`, the exponents `α`, `σ` and the constants of the positive arc
term, the trace loss of length `h`, the temperature level `u` of the internal test, and the
allowance of the reading, with `5 W ≤ A Z` for every normalisation, for the weight `W` of the
reading. -/
structure FiveData (n j h : ℕ) (q W : ℝ) where
  /-- The lead rows at each label. -/
  lead : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim)
  /-- The matched internal rows at each label. -/
  internal : P.Label → MarkedRows (P.two w) n j h q (v.ordinary + v.privateDim)
  /-- The weight exponent of the arc program. -/
  α : ℝ
  /-- The precision exponent of the arc program. -/
  σ : ℝ
  /-- The normalisation of the positive arc term. -/
  Z : ℝ
  nonneg : 0 ≤ Z
  /-- The count of the pointwise charge. -/
  count : ℝ
  one_le_count : 1 ≤ count
  /-- The rate of the pointwise charge. -/
  rate : ℝ
  /-- The trace loss. -/
  loss : Loss w P v R n
  loss_len : loss.len = h
  /-- The temperature level of the internal test. -/
  u : v.Λ
  one : 1 ≤ v.weight u
  /-- The allowance of the reading. -/
  allowance : ℝ
  fee_lead : 5 * W ≤ allowance * Z
  fee_forms : ∀ ℓ, 5 * W ≤ allowance * (lead ℓ).Z
  fee_loss : 5 * W ≤ allowance * loss.Z
  fee_internal : ∀ ℓ, 5 * W ≤ allowance * (internal ℓ).Z

variable [HasFullValueGroup] (pool : Fountain p) {h : ℕ} {q W : ℝ}

variable {w P v R}

/-- The four comparisons of the data `x` for the request `ν` (`SignedSamples.Four.ofRows`). -/
def FourData.four (x : FourData w P v n j h q W) (ν : Request (2 * f.π.a) d) (hb : 3 ≤ n) :
    Four w P d v pool n j :=
  Four.ofRows w P d v pool x.rows x.u ν hb x.one

/-- The five comparisons of the data `x` for the request `ν` (`SignedSamples.Five.ofRows`). -/
def FiveData.five (x : FiveData w P v R n j h q W) (ν : Request (2 * f.π.a) d) (hb : 3 ≤ n) :
    Five w P d v R pool n j x.α x.σ :=
  Five.ofRows w P d v R pool x.lead x.internal x.Z x.count x.rate x.nonneg x.one_le_count x.loss
    x.u ν hb x.one

section Data

omit [NumberField f.π.F]

variable {d pool} {ν : Request (2 * f.π.a) d} {hb : 3 ≤ n}

/-- The positive forms of a prescribed four-term program: the rows with the sign `true`. -/
@[simp] theorem FourData.four_plus_forms (x : FourData w P v n j h q W) :
    (x.four d pool ν hb).plus.forms = fun a => (x.rows a).suite true := rfl

/-- The negative forms of a prescribed four-term program: the rows with the sign `false`. -/
@[simp] theorem FourData.four_minus_forms (x : FourData w P v n j h q W) :
    (x.four d pool ν hb).minus.forms = fun a => (x.rows a).suite false := rfl

/-- The positive complex test of a prescribed four-term program. -/
@[simp] theorem FourData.four_plus_source (x : FourData w P v n j h q W) (a : P.Label) :
    (x.four d pool ν hb).plus.source a = (x.rows a).source v true := rfl

/-- The negative complex test of a prescribed four-term program. -/
@[simp] theorem FourData.four_minus_source (x : FourData w P v n j h q W) (a : P.Label) :
    (x.four d pool ν hb).minus.source a = (x.rows a).source v false := rfl

/-- Both matched tests of a prescribed four-term program have the level of the data. -/
@[simp] theorem FourData.four_plus_u (x : FourData w P v n j h q W) :
    (x.four d pool ν hb).plus.u = x.u := rfl

/-- Both matched tests of a prescribed four-term program have the level of the data. -/
@[simp] theorem FourData.four_minus_u (x : FourData w P v n j h q W) :
    (x.four d pool ν hb).minus.u = x.u := rfl

/-- Both matched tests of a prescribed four-term program have the request of the entry. -/
@[simp] theorem FourData.four_plus_ν (x : FourData w P v n j h q W) :
    (x.four d pool ν hb).plus.ν = ν := rfl

/-- Both matched tests of a prescribed four-term program have the request of the entry. -/
@[simp] theorem FourData.four_minus_ν (x : FourData w P v n j h q W) :
    (x.four d pool ν hb).minus.ν = ν := rfl

/-- The lead forms of a prescribed five-term program: the lead rows with the sign `true`. -/
@[simp] theorem FiveData.five_lead_forms (x : FiveData w P v R n j h q W) :
    (x.five d pool ν hb).lead.forms = fun a => (x.lead a).suite true := rfl

/-- The complex test of the lead forms of a prescribed five-term program. -/
@[simp] theorem FiveData.five_lead_source (x : FiveData w P v R n j h q W) (a : P.Label) :
    (x.five d pool ν hb).lead.source a = (x.lead a).source v true := rfl

/-- The normalisation of the positive arc term of a prescribed five-term program. -/
@[simp] theorem FiveData.five_lead_Z (x : FiveData w P v R n j h q W) :
    (x.five d pool ν hb).lead.Z = x.Z := rfl

/-- The count of the positive arc term of a prescribed five-term program. -/
@[simp] theorem FiveData.five_lead_count (x : FiveData w P v R n j h q W) :
    (x.five d pool ν hb).lead.count = x.count := rfl

/-- The rate of the positive arc term of a prescribed five-term program. -/
@[simp] theorem FiveData.five_lead_rate (x : FiveData w P v R n j h q W) :
    (x.five d pool ν hb).lead.rate = x.rate := rfl

/-- The trace loss of a prescribed five-term program. -/
@[simp] theorem FiveData.five_loss (x : FiveData w P v R n j h q W) :
    (x.five d pool ν hb).loss = x.loss := rfl

/-- The internal forms of a prescribed five-term program: the internal rows with the sign
`false`. -/
@[simp] theorem FiveData.five_internal_forms (x : FiveData w P v R n j h q W) :
    (x.five d pool ν hb).internal.forms = fun a => (x.internal a).suite false := rfl

/-- The complex test of the internal forms of a prescribed five-term program. -/
@[simp] theorem FiveData.five_internal_source (x : FiveData w P v R n j h q W) (a : P.Label) :
    (x.five d pool ν hb).internal.source a = (x.internal a).source v false := rfl

/-- The internal test of a prescribed five-term program has the level of the data. -/
@[simp] theorem FiveData.five_internal_u (x : FiveData w P v R n j h q W) :
    (x.five d pool ν hb).internal.u = x.u := rfl

/-- The internal test of a prescribed five-term program has the request of the entry. -/
@[simp] theorem FiveData.five_internal_ν (x : FiveData w P v R n j h q W) :
    (x.five d pool ν hb).internal.ν = ν := rfl

end Data

variable (w P v R) in
/-- **The prescribed programs and readings** (§23.8; trchoice.tex 371–421; blueprint
`Proof-PrescribedRows.md` §§3, 4, 7): at each replica `j` the alternatives `A j` and the
normalised mesh `Q j`, the first cloud index `start j` (at least three), the common length of the
readings of each request, the positive weight of the readings of each request, alternative and
test, common to both orders and all strikes, and at every later cloud index the data of every
prescribed entry: a four-term program for the tests other than `H`, a five-term program for `H`.
The marked rows of an entry with strike `x` have the threshold `R x`, where
`R = (units (P.two w) n j).R` is also the scale of its reading. The capacity `D₀` bounds the
number of paid comparisons. -/
structure Prescribed (D₀ : ℕ) where
  /-- The alternatives at each replica. -/
  A : ℕ → Type
  [finite : ∀ j, Finite (A j)]
  /-- The normalised mesh of strikes at each replica. -/
  Q : ℕ → Finset ℝ
  /-- The first cloud index of each replica. -/
  start : ℕ → ℕ
  three : ∀ j, 3 ≤ start j
  /-- The common length of the readings of a request, at each cloud index and replica. -/
  len : ℕ → ℕ → Request (2 * f.π.a) d → ℕ
  /-- The weight of the readings of a request, alternative and test, at each cloud index and
  replica. -/
  weight : ℕ → ∀ j, Request (2 * f.π.a) d → A j → LogBound.Test → ℝ
  weight_pos : ∀ n j ν a k, 0 < weight n j ν a k
  /-- The four-term program of an entry other than `H`. -/
  four : ∀ n j, start j ≤ n → ∀ e : Presc (A j) (Q j) (2 * f.π.a) d, e.test ≠ .H →
    FourData w P v n j (len n j e.ν) ((units (P.two w) n j).R * e.strike)
      (weight n j e.ν e.alt e.test)
  /-- The five-term program of an entry for `H`. -/
  five : ∀ n j, start j ≤ n → ∀ e : Presc (A j) (Q j) (2 * f.π.a) d, e.test = .H →
    FiveData w P v R n j (len n j e.ν) ((units (P.two w) n j).R * e.strike)
      (weight n j e.ν e.alt e.test)
  count : ∀ j, Nat.card {e : Presc (A j) (Q j) (2 * f.π.a) d // e.test ≠ .H} * 4 +
    Nat.card {e : Presc (A j) (Q j) (2 * f.π.a) d // e.test = .H} * 5 ≤ D₀

attribute [local instance] Prescribed.finite

namespace Prescribed

variable {d} {D₀ : ℕ} (ρ : Prescribed w P d v R D₀)

/-- **The programs at a cloud index and replica** (§23.8): from the first cloud index of the
replica on, one four-term program for every prescribed entry other than `H` and one five-term
program for every prescribed entry for `H`; none before. -/
def programs (n j : ℕ) : Programs w P d v R pool D₀ n j where
  I := {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test ≠ .H}
  J := {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test = .H}
  fi := Subtype.finite
  fj := Subtype.finite
  common x := (ρ.four n j x.2.1 x.1 x.2.2).four d pool x.1.ν ((ρ.three j).trans x.2.1)
  α y := (ρ.five n j y.2.1 y.1 y.2.2).α
  σ y := (ρ.five n j y.2.1 y.1 y.2.2).σ
  arc y := (ρ.five n j y.2.1 y.1 y.2.2).five d pool y.1.ν ((ρ.three j).trans y.2.1)
  count := by
    have h₁ := Nat.card_le_card_of_injective
      (fun x : {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test ≠ .H} =>
        (⟨x.1, x.2.2⟩ : {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // e.test ≠ .H}))
      fun x y hxy => Subtype.ext (Subtype.mk.inj hxy)
    have h₂ := Nat.card_le_card_of_injective
      (fun x : {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test = .H} =>
        (⟨x.1, x.2.2⟩ : {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // e.test = .H}))
      fun x y hxy => Subtype.ext (Subtype.mk.inj hxy)
    have := ρ.count j
    omega

/-- **The prescribed series** (§23.8): the programs at every cloud index and replica. -/
def series : Series w P d v R pool D₀ := fun n j => ρ.programs pool n j

section Programs

omit [NumberField f.π.F]

variable {pool}

/-- The series at a cloud index and replica is the program there. -/
@[simp] theorem series_apply (n j : ℕ) : ρ.series pool n j = ρ.programs pool n j := rfl

/-- The common programs are indexed by the prescribed entries other than `H`, from the first
cloud index of the replica on. -/
theorem programs_I (n j : ℕ) : (ρ.programs pool n j).I =
    {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test ≠ .H} := rfl

/-- The arc programs are indexed by the prescribed entries for `H`, from the first cloud index
of the replica on. -/
theorem programs_J (n j : ℕ) : (ρ.programs pool n j).J =
    {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test = .H} := rfl

/-- The common program of an entry is the four-term program of its data, for its request. -/
theorem programs_common (n j : ℕ)
    (x : {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test ≠ .H}) :
    (ρ.programs pool n j).common x =
      (ρ.four n j x.2.1 x.1 x.2.2).four d pool x.1.ν ((ρ.three j).trans x.2.1) := rfl

/-- The arc program of an entry is the five-term program of its data, for its request. -/
theorem programs_arc (n j : ℕ)
    (y : {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test = .H}) :
    (ρ.programs pool n j).arc y =
      (ρ.five n j y.2.1 y.1 y.2.2).five d pool y.1.ν ((ρ.three j).trans y.2.1) := rfl

/-- The weight exponent of the arc program of an entry. -/
theorem programs_α (n j : ℕ)
    (y : {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test = .H}) :
    (ρ.programs pool n j).α y = (ρ.five n j y.2.1 y.1 y.2.2).α := rfl

/-- The precision exponent of the arc program of an entry. -/
theorem programs_σ (n j : ℕ)
    (y : {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test = .H}) :
    (ρ.programs pool n j).σ y = (ρ.five n j y.2.1 y.1 y.2.2).σ := rfl

end Programs

open Scales RowExtension

variable {N : ℕ} (a : Cloud w P d v R N)

/-- **The trace losses read the internal tests at success** (trmean.tex 239–323, `lem:fixed5`;
the hypotheses of `Reading.ofArc`): for every prescribed entry for `H`, at every sample where the
experiment succeeds, the arch point is active for the trace loss, and the common readings of the
loss are, up to the scales, the complex list of the internal rows. -/
def LossReads : Prop :=
  ∀ n j (hn : ρ.start j ≤ n) (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d) (he : e.test = .H)
    (z : v.Point p P.Label (Request (2 * f.π.a) d) n), Success a (ρ.series pool) j z →
    P.atArch w d v z ∈ (ρ.five n j hn e he).loss.readings.active ∧
      SignedSamples.Same (units (P.two w) n j).R (ρ.five n j hn e he).loss.radius
        ((((ρ.five n j hn e he).internal z.1.1.2.1).source v false).values (P.atArch w d v z))
        ((ρ.five n j hn e he).loss.readings.common (P.atArch w d v z))

/-- **The reading of a prescribed entry other than `H`** (§23.8; `Reading.ofCommon`): the block
read off its four-term program, at its test and strike, with both scales
`R = (units (P.two w) n j).R`, its weight and the allowance of its data. -/
def commonReading (n j : ℕ) (hn : ρ.start j ≤ n) (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d)
    (he : e.test ≠ .H) : Reading a (ρ.series pool) n j (ρ.len n j e.ν) :=
  Reading.ofCommon
    (⟨e, hn, he⟩ : {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test ≠ .H})
    e.test he e.strike (units (P.two w) n j).R (units (P.two w) n j).R
    (ρ.weight n j e.ν e.alt e.test) (ρ.four n j hn e he).allowance
    (units (P.two w) n j).R_pos.ne' (units (P.two w) n j).R_pos.ne' (fun _ => rfl)
    (fun _ => rfl) (ρ.four n j hn e he).fee (ρ.four n j hn e he).fee

/-- **The reading of a prescribed entry for `H`** (§23.8, `lem:fixed5`; `Reading.ofArc`): the
block read off its five-term program, at its strike, with both scales
`R = (units (P.two w) n j).R`, its weight and the allowance of its data. -/
def arcReading (hr : ρ.LossReads pool a) (n j : ℕ) (hn : ρ.start j ≤ n)
    (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d) (he : e.test = .H) :
    Reading a (ρ.series pool) n j (ρ.len n j e.ν) :=
  Reading.ofArc
    (⟨e, hn, he⟩ : {e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n ∧ e.test = .H})
    e.strike (units (P.two w) n j).R (units (P.two w) n j).R (ρ.weight n j e.ν e.alt e.test)
    (ρ.five n j hn e he).allowance (units (P.two w) n j).R_pos.ne'
    (units (P.two w) n j).R_pos.ne' (fun _ => rfl) (fun _ => rfl) (ρ.five n j hn e he).loss_len
    (fun z hz => (hr n j hn e he z hz).1) (fun z hz => (hr n j hn e he z hz).2)
    (ρ.weight_pos n j e.ν e.alt e.test) (ρ.five n j hn e he).fee_lead (ρ.five n j hn e he).fee_forms
    (ρ.five n j hn e he).fee_loss (ρ.five n j hn e he).fee_internal

/-- **The table of prescribed readings** (§23.8; blueprint `Proof-PrescribedRows.md` §7): at
each replica and cloud index, from the first cloud index of the replica on, one reading for every
prescribed entry (request, test, alternative, strike and order), of the common length of its
request. The readings are `commonReading` and `arcReading`, so `checked` holds by construction. -/
def table (hr : ρ.LossReads pool a) : Table a (ρ.series pool) where
  I j n := {_e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n}
  finite _ _ := Subtype.finite
  len j n e := ρ.len n j e.1.ν
  data j n e :=
    if he : e.1.test = .H then ρ.arcReading pool a hr n j e.2 e.1 he
    else ρ.commonReading pool a n j e.2 e.1 he

section Table

variable {pool a} (hr : ρ.LossReads pool a) {n j : ℕ}
  (e : {_e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n})

/-- The table is indexed by the prescribed entries, from the first cloud index of the replica
on. -/
theorem table_I (j n : ℕ) : (ρ.table pool a hr).I j n =
    {_e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n} := rfl

/-- The length of a reading is the common length of its request. -/
@[simp] theorem table_len : (ρ.table pool a hr).len j n e = ρ.len n j e.1.ν := rfl

/-- The reading of an entry for `H` is `arcReading`. -/
theorem table_data_of_eq (he : e.1.test = .H) :
    (ρ.table pool a hr).data j n e = ρ.arcReading pool a hr n j e.2 e.1 he := dite_eq_left he

/-- The reading of an entry other than `H` is `commonReading`. -/
theorem table_data_of_ne (he : e.1.test ≠ .H) :
    (ρ.table pool a hr).data j n e = ρ.commonReading pool a n j e.2 e.1 he := dite_eq_right he

/-- The test of a reading is that of its entry. -/
@[simp] theorem table_test : ((ρ.table pool a hr).data j n e).test = e.1.test := by
  by_cases he : e.1.test = .H
  · rw [table_data_of_eq ρ hr e he]
    exact he.symm
  · rw [table_data_of_ne ρ hr e he]
    rfl

/-- The strike of a reading is that of its entry, a point of the normalised mesh. -/
@[simp] theorem table_strike : ((ρ.table pool a hr).data j n e).strike = e.1.strike := by
  by_cases he : e.1.test = .H
  · rw [table_data_of_eq ρ hr e he]
    rfl
  · rw [table_data_of_ne ρ hr e he]
    rfl

/-- The receiver scale of a reading is `R = (units (P.two w) n j).R`. -/
@[simp] theorem table_Rp : ((ρ.table pool a hr).data j n e).Rp = (units (P.two w) n j).R := by
  by_cases he : e.1.test = .H
  · rw [table_data_of_eq ρ hr e he]
    rfl
  · rw [table_data_of_ne ρ hr e he]
    rfl

/-- The complex scale of a reading is `R = (units (P.two w) n j).R`. -/
@[simp] theorem table_Rc : ((ρ.table pool a hr).data j n e).Rc = (units (P.two w) n j).R := by
  by_cases he : e.1.test = .H
  · rw [table_data_of_eq ρ hr e he]
    rfl
  · rw [table_data_of_ne ρ hr e he]
    rfl

/-- The weight of a reading is the weight of the request, alternative and test of its entry. -/
@[simp] theorem table_weight :
    ((ρ.table pool a hr).data j n e).weight = ρ.weight n j e.1.ν e.1.alt e.1.test := by
  by_cases he : e.1.test = .H
  · rw [table_data_of_eq ρ hr e he]
    rfl
  · rw [table_data_of_ne ρ hr e he]
    rfl

/-- The allowance of the reading of an entry for `H` is the allowance of its data. -/
theorem table_allowance_of_eq (he : e.1.test = .H) :
    ((ρ.table pool a hr).data j n e).allowance = (ρ.five n j e.2 e.1 he).allowance := by
  rw [table_data_of_eq ρ hr e he]
  rfl

/-- The allowance of the reading of an entry other than `H` is the allowance of its data. -/
theorem table_allowance_of_ne (he : e.1.test ≠ .H) :
    ((ρ.table pool a hr).data j n e).allowance = (ρ.four n j e.2 e.1 he).allowance := by
  rw [table_data_of_ne ρ hr e he]
  rfl

end Table

end Prescribed

end

end SectionConjecture.LogBound.MarkedCatalogue
