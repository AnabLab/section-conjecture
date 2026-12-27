import SectionConjecture.LogBound.TorusLevels.AlignedRows
import SectionConjecture.LogBound.ReceiverRows.Frost
import SectionConjecture.LogBound.FullRows.ReceiverReading
import SectionConjecture.LogBound.MarkedCatalogue.Prescribed

/-!
# The negative clause of the aligned H rows

Doubt 4b in #3672; Proof-InternalSpecialization §§1, 6–8; trchoice.tex §23.4, (23.3). The
`negative` hypothesis of `aligned_rows_H` asks, at every mesh point and position, for one row of
the arithmetic list whose hub limit of suprema is the common internal value and whose hub limit
at the lowered unit is the actual arc value at the physical order.

* `negative_of_shared`: the clause from one shared receiver row per arc position and cloud index,
  constructed before the unit tuple;
* `trial_minus_eq_bestLimit`: the common side. At H the common internal value of the trial is the
  best value of `FrostTest.row` of the false internal suite (`FrostTest.values_eq`); the scale of
  the prescribed reading cancels.

* `FullRows.ReceiverReading.minus_eq_row`: the arc side. The negative price of an H receiver
  reading at a sample is the receiver limit of the common row with identity last gates, given
  the frozen leaf identities of `compiled_minus_eq_marked`;
* `FullRows.ReceiverReading.minus_eq_frostRow`: the same when that row is the row `i` of a block
  of marked rows with the sign `false`: the limit is that of `FrostTest.row`, the row of the
  common side.

The list side is supplied by the producer of the lists.
-/

set_option autoImplicit false


namespace SectionConjecture.LogBound.FullRows

noncomputable section

open Matrix OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open Schanuel.Pairing Pivot Filter Topology
open scoped Classical Kronecker

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {J K : Type} [Field K] [NumberField K]
  [Fintype J] {I R : Type} {u v : Term (Atom I R)} [Nonempty (Rows u v)] {N' : ℕ}
  {W : ValuedEnvironment ℕ} {P : ℕ} [NeZero P] {m : ℕ → ℕ} [∀ i, NeZero (m i)] {X : Reg ℕ}

namespace ReceiverReading

variable [ValuedLatticeLaws] {pp : Fin P} {Jₐ Kₐ : Type} [Fintype Jₐ] [Field Kₐ] [NumberField Kₐ]
  (A : ReceiverReading W P m X pp u v Jₐ Kₐ)

/-- **The negative price of the receiver at a sample, read on another row** (doubt 4b in #3672;
Proof-InternalSpecialization §8, Lemma 22.1, (23.3)). Let `D` be a common row on the bank of
the receiver at sample `l`, with the same instruction, preparations, ports, sites and floors.
It uses its own variables, coefficient field and point gates. Both last gates are identities.
If the leaf gates of the reading at `l` are the frozen units of the atom gates of `point`
(`hV`), then `minus q l` is the hub limit at `z` of the receiver row of the negative mark of `D`.
This is `compiled_minus_eq_marked` on the
compiled pair, with the identity transfer and the plain port equivalence `plain_bank`. -/
theorem minus_eq_row (q : ℝ) (l : ℕ) (box : DenseValueField) (E : LocalPriceExtension p)
    (σ : K →+* ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N')
    (z : UnitGrid.Torus p N') {θ : ℝ} (Pr : NonarchimedeanPrice ℂ_[p] θ)
    (point : I → (Block (A.code.bank l).W.gen.portLayout J K)ˣ) (D : RowData J K)
    (hD : D = ⟨(A.code.bank l).W.gen.portLayout, I, R, u, v, point, (A.rows l).perm,
      1, 1, (A.leg l).symm ⁻¹' presentSet pp m X l,
      (A.leg l).symm ⁻¹' futureSet pp m X l, (A.code.bank l).sites, (A.rows l).hY, A.r false,
      A.r true⟩)
    (hG : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (atomGate point (fun j => glPerm (Puiseux J K) ((A.rows l).perm j)) b).val)
    (hG' : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (atomGate point (fun j => glPerm (Puiseux J K) ((A.rows l).perm j)) b).inv)
    (hV : ∀ b, (A.V b).matrix l = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (A.leg l)
      (atomGate point (fun j => glPerm (Puiseux J K) ((A.rows l).perm j)) b) (hG b) (hG' b))
    (y : D.Y) (w : Cols D.u D.v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0) (charge : W.t l = θ)
    (bell : W.bell l = ⟨W.t l, E.up (RowLaws.Parameters.atCharge Pr charge.symm), .east⟩)
    (scored : (D.mark false q).test.Scored (.frost box) (W.t l) 0 (E.ι ∘ w)) :
    A.reading.minus q l =
      (ReceiverRows.row (D.mark false q).test y σ w x wind slot hw Pr).limit z := by
  subst hD charge
  exact compiled_minus_eq_marked A.code pp A.T (ValuedAction.Gate.identity W _) q (A.r false)
    (A.r true) l (W.t_pos l).ne' rfl rfl (A.rows l).hY σ x wind slot z point (A.rows l).perm
    1 1 hG hG' E (A.leg l) (A.plain_bank l) hV y w hw Pr bell
    scored

open RowLaws JointPlan PriceRows VolumeComparison.PriceSelection

attribute [local instance] SignedSamples.MarkedRows.fintype SignedSamples.MarkedRows.field
  SignedSamples.MarkedRows.number Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited

/-- **The negative price of the receiver as the limit of a common receiver row** (doubt 4b in
#3672; Proof-InternalSpecialization §§1, 8; trchoice.tex (23.3)). Let `C` be a block of marked
rows and `g` a scored receiver test on its suite with the sign `false`. Suppose the row `i` of `C`
has the same bank, instruction, preparations, ports, sites and floors as the receiver at the
sample `l`, with common point gates `point` and identity last gates (`hD`), and the
leaf gates of the reading at `l` are the frozen units of the atom gates of `point` at the tuple
of `g` read at the hub sample `zf` (`hV`). Then `minus q l` is the hub limit at `z` of
`FrostTest.row` of `g` at `i`: the same row whose best values are the receiver values of `g`
(`FrostTest.values_eq`). -/
theorem minus_eq_frostRow {κ : ℝ} {hk : 2 ≤ κ} {b j h : ℕ} {q : ℝ} {o : ℕ}
    (C : SignedSamples.MarkedRows hk b j h q o) {c : Parameters} {pool : Fountain p} {a : c.Λ}
    (g : FrostTest c (C.suite false) pool a) (i : Fin h) [Nonempty ((C.suite false).Q i)]
    (slot : C.L → Fin N') {I' : Type} (zf : Frost c b I' p)
    (A : ReceiverReading W P m X pp u v Jₐ Kₐ) (l : ℕ) (box : DenseValueField)
    (E : LocalPriceExtension p) (z : UnitGrid.Torus p N')
    (point : I → (Block (A.code.bank l).W.gen.portLayout C.L C.K)ˣ)
    (hD : C.rows i = ⟨(A.code.bank l).W.gen.portLayout, I, R, u, v, point, (A.rows l).perm,
      1, 1, (A.leg l).symm ⁻¹' presentSet pp m X l,
      (A.leg l).symm ⁻¹' futureSet pp m X l, (A.code.bank l).sites, (A.rows l).hY, A.r false,
      A.r true⟩)
    (hG : ∀ t, AbsoluteM ((price c b a zf).1.comp C.ι)
      (fun j => g.x j * ReceiverRows.restrict slot z j ^ (g.wind j : ℕ))
      (atomGate point (fun j => glPerm (Puiseux C.L C.K) ((A.rows l).perm j)) t).val)
    (hG' : ∀ t, AbsoluteM ((price c b a zf).1.comp C.ι)
      (fun j => g.x j * ReceiverRows.restrict slot z j ^ (g.wind j : ℕ))
      (atomGate point (fun j => glPerm (Puiseux C.L C.K) ((A.rows l).perm j)) t).inv)
    (hV : ∀ t, (A.V t).matrix l = frozenUnit E ((price c b a zf).1.comp C.ι)
      (fun j => g.x j * ReceiverRows.restrict slot z j ^ (g.wind j : ℕ)) (A.leg l)
      (atomGate point (fun j => glPerm (Puiseux C.L C.K) ((A.rows l).perm j)) t) (hG t) (hG' t))
    (charge : W.t l = c.charge b a)
    (bell : W.bell l = ⟨W.t l, E.up (Parameters.atCharge (price c b a zf).2 charge.symm), .east⟩)
    (scored : ((C.rows i).mark false q).test.Scored (.frost box) (W.t l) 0 (E.ι ∘ g.w i)) :
    A.reading.minus q l = (g.row i slot zf).limit z :=
  A.minus_eq_row q l box E _ g.x _ slot z (price c b a zf).2 point (C.rows i) hD hG hG' hV _
    (g.w i) (g.scalar_ne_zero i) charge bell scored

end ReceiverReading

end

end SectionConjecture.LogBound.FullRows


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
local instance negativeRowsSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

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
  (hp : ∀ ν y, 0 < L₀ ν y) (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
  (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test)

open Schanuel Schanuel.Presentation Schanuel.Pairing
local instance negativeRowsSound : Presentation.Sound := Presentation.Sound.holds
local instance negativeRowsLaws : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
  {w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)}
  {A₁ A₂ : Type} {f₁ f₂ : Term A₁} {x₁ x₂ : Term A₂} {p₁ p₂ : ℝ}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- **The negative clause from one shared row** (Proof-InternalSpecialization §§1, 6–8; doubt 4b
in #3672). Fix a mesh point `q`, a position `i` and an arc position `k`. Suppose that eventually,
at every successful cloud index `l` where the physical order sends `i` to `k`, there are one row
index `irow` of the arithmetic list and one receiver row `R` with a unit `z`, such that the list
row at `irow` has the hub limit of suprema of `R` and, at the lowered tuple `w₀ l ν`, the hub
limit of `R` at `z`; the common internal value at `i` is the hub limit of suprema of `R`
(`PriceRows.FrostTest.values_eq`); and the actual arc value at `k` is the hub limit of `R` at `z`
(`FullRows.compiled_minus_eq_marked`). Then the negative clause of `aligned_rows_H` holds. The
row and the unit are constructed before the unit tuple is chosen; nothing is asked off the
successful indices. -/
theorem negative_of_shared (dir : Bool)
    (actual : (s₀.mesh ν .H).mesh.Q → ℕ → Volume.Terms (L₀ ν (s₀.alt ν .H)))
    (shared : ∀ q i k, ∀ᶠ l in u.cloud, physicalOrder φ e (L₀ := L₀) ν .H l i = k →
      ∀ hj : u.ok j l j₀, ∃ (irow : Fin (G₀.family j₀ l ν hj).n) (N : ℕ) (R : Hubs.Row p N)
        (z : UnitGrid.Torus p N),
        ((G₀.family j₀ l ν hj).row irow).bestLimit = R.bestLimit ∧
        ((G₀.family j₀ l ν hj).row irow).limit
          (((G₀.family j₀ l ν hj).root irow).lower (w₀ l ν)) = R.limit z ∧
        (trial e ν .H L₀ dir q l).receiver.minus i = R.bestLimit ∧
        (actual q l).minus k = R.limit z) :
    ∀ q i, Signed.Matched G₀ j₀ w₀ ν
      (fun l => (trial e ν .H L₀ dir q l).receiver.minus i)
      (fun l => (actual q l).minus (physicalOrder φ e (L₀ := L₀) ν .H l i)) := by
  intro q i
  filter_upwards [Filter.eventually_all.mpr (shared q i)] with l hl hj
  obtain ⟨irow, N, R, z, hb, hlim, hc, ha⟩ := hl _ rfl hj
  exact ⟨irow, hc.trans hb.symm, ha.trans hlim.symm⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [HasFullValueGroup] in
/-- Transport of a signed block along an equality of lengths reads the receiver at the cast
position. -/
theorem block_cast_minus {m m' : ℕ} (h : m = m') (b : Signed.Block m) (ix : Fin m') :
    (h ▸ b : Signed.Block m').receiver.minus ix = b.receiver.minus (Fin.cast h.symm ix) := by
  subst h
  rfl

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- **The common value at H is a best value of the internal receiver row.** -/
theorem trial_minus_H (dir : Bool) (q : (s₀.mesh ν .H).mesh.Q) {l : ℕ}
    (h : l ∈ e.S ∧ a.len (sel (u.index l)) j = L₀) (ix : Fin (L₀ ν (s₀.alt ν .H))) :
    let hn : a.start j ≤ sel (u.index l) := (e.live h.1).2.choose
    let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l j₀
    let x := a.five _ j hn (s₀.presc ν .H dir q) rfl
    let T := x.five d pool ν ((a.three j).trans hn)
    let i' : Fin (a.len (sel (u.index l)) j ν (s₀.alt ν .H)) :=
      Fin.cast (congrFun (congrFun h.2 ν) (s₀.alt ν .H)).symm ix
    (trial e ν .H L₀ dir q l).receiver.minus ix =
      (units (P.two w.w) (sel (u.index l)) j).R *
        ((T.internal.receiver z.1.1.2.1).values (P.atReceiver w.w d (g.params i P) z ν) i' /
          (units (P.two w.w) (sel (u.index l)) j).R) := by
  intro hn z x T i'
  simp only [trial, dite_eq_left h]
  unfold physical
  dsimp only
  refine (block_cast_minus _ _ _).trans ?_
  rfl

attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited


set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- **The common value at H is the best value of the internal receiver row** (§23.4, (23.3);
doubt 4b in #3672). On a cell index where the lengths are fixed, the common internal value of
the trial at position `ix` is the hub limit of suprema of `FrostTest.row` of the false internal
suite at the sample's label, at the renumbered position, read at the slots of the internal rows.
The scale `Rp` of the prescribed reading is the unit of the replica, so it cancels. -/
theorem trial_minus_eq_bestLimit (dir : Bool) (q : (s₀.mesh ν .H).mesh.Q) {l : ℕ}
    (h : l ∈ e.S ∧ a.len (sel (u.index l)) j = L₀) (ix : Fin (L₀ ν (s₀.alt ν .H))) :
    let hn : a.start j ≤ sel (u.index l) := (e.live h.1).2.choose
    let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l j₀
    let x := a.five _ j hn (s₀.presc ν .H dir q) rfl
    let T := x.five d pool ν ((a.three j).trans hn)
    let i' : Fin (a.len (sel (u.index l)) j ν (s₀.alt ν .H)) :=
      Fin.cast (congrFun (congrFun h.2 ν) (s₀.alt ν .H)).symm ix
    haveI : Nonempty ((T.internal.forms z.1.1.2.1).Q i') := ⟨Sum.inl none⟩
    (trial e ν .H L₀ dir q l).receiver.minus ix =
      ((T.internal.receiver z.1.1.2.1).row i' (x.internal z.1.1.2.1).slot
        (P.atReceiver w.w d (g.params i P) z ν)).bestLimit := by
  intro hn z x T i'
  have h1 := trial_minus_H e ν dir q h ix
  simp only at h1
  rw [h1]
  have : Nonempty ((T.internal.forms z.1.1.2.1).Q i') := ⟨Sum.inl none⟩
  have hv := FrostTest.values_eq (T.internal.receiver z.1.1.2.1) i'
    (x.internal z.1.1.2.1).slot (x.internal z.1.1.2.1).slot.injective
    (P.atReceiver w.w d (g.params i P) z ν)
  rw [← hv]
  generalize (T.internal.receiver z.1.1.2.1).values (P.atReceiver w.w d (g.params i P) z ν) i' = V
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ V (units (P.two w.w) (sel (u.index l)) j).R_pos.ne'

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
