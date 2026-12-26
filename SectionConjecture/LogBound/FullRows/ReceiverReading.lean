import SectionConjecture.LogBound.MarkedCatalogue.PlusWindow
import SectionConjecture.LogBound.InternalSheets.GateEndpoints
import SectionConjecture.LogBound.WireScan.Interval
import SectionConjecture.LogBound.ValuedWindow.Samples

/-!
# The H receiver reading on the cloud

Lemma 22.1 (`lem:compile5`), (23.3), Proof-InternalSpecialization §8 ("Identify the reading")
and Proof-OrdinaryRun §14. The receiver reading of an H window is indexed by the cloud itself,
with the identity sample map. Its sample `l` is read on the bank of one physical product on
the active register, with the unused belt at temperature zero (`WireScan.compile`). The lead
row at `l` is a sheet row on that very bank (`InternalSheets.SheetRow`). So the port layout
and the sites of the row are those of the bank, by definition.

* `ReceiverReading`: the physical product, the two floors, the letters, the last gates and,
  at every sample, the lead row on the bank, with its present and future ports and its two
  fills read off the product.
* `ReceiverReading.code`, `ReceiverReading.reading`: the compiled pair and its reading, with
  the identity transfer.
* `ReceiverReading.plusWindow`: the bank identification, the identity transfer, the
  temperature and the sites hold by construction. With the gate convergences, `hV`, the plain
  port equivalence, the replicated last gates, the bell and the scores this gives
  `FullRows.PlusWindow` at every sample, hence `RowData.PositiveAt` of the lead row.
* `ReceiverReading.samples`: the actual terms read at the samples give
  `ValuedWindow.Samples` with the identity sample map, the field `receiver` of
  `ValuedWindow.Rows`.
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

/-- The physical product of the receiver: the unused belt at temperature zero and the product
`G` on the active register. -/
abbrev receiverProduct (G : ValuedReading.Product W X) :
    ValuedReading.Product W ((belt P m).prod X) :=
  (ValuedReading.Product.origin W (belt P m)).prod G

variable (W P m X) in
/-- **The H receiver reading on the cloud** (Proof-InternalSpecialization §8, Proof-OrdinaryRun
§14). One physical product `G` on the active register, which plays. Two floors sealing the
two terms at the base atom, the letters `V` with the identity at the base atom, and the two
last gates `T`. At every sample `l` the plain port equivalence `leg l` and the lead row on the
bank of the product, whose present and future ports are those of the window `pp` and whose
fills are the two floors. -/
structure ReceiverReading [ValuedLatticeLaws] (pp : Fin P) (u v : Term (Atom I R))
    (J K : Type) [Fintype J] [Field K] [NumberField K] where
  /-- The physical product on the active register. -/
  G : ValuedReading.Product W X
  /-- It plays. -/
  plays : G.Plays
  /-- The two floors. -/
  r : Bool → ℝ
  /-- The first term is sealed at the base atom. -/
  left : u.Sealed .base (r false)
  /-- The second term is sealed at the base atom. -/
  right : v.Sealed .base (r true)
  /-- The letters. -/
  V : Atom I R → ValuedAction.Gate W ((belt P m).prod X)
  /-- The base atom is ungated. -/
  base : V .base = ValuedAction.Gate.identity W _
  /-- The two last gates on the active register. -/
  T : Bool → ValuedAction.Gate W X
  /-- The port equivalence at every sample. -/
  leg : ∀ l, (belt P m) l × X l ≃ ((receiverProduct (P := P) (m := m) G).bank l).Leg
  /-- The lead row at every sample, on the bank of the product. -/
  rows : ∀ l, InternalSheets.SheetRow ((receiverProduct (P := P) (m := m) G).bank l) u v J K
  /-- Its present ports are those of the window. -/
  present : ∀ l, (rows l).present = (leg l).symm ⁻¹' presentSet pp m X l
  /-- Its future ports are those of the window. -/
  future : ∀ l, (rows l).future = (leg l).symm ⁻¹' futureSet pp m X l
  /-- Its first fill is the first floor. -/
  fill₁ : ∀ l, (rows l).C₁ = r false
  /-- Its second fill is the second floor. -/
  fill₂ : ∀ l, (rows l).C₂ = r true

namespace ReceiverReading

variable [ValuedLatticeLaws] {pp : Fin P} (A : ReceiverReading W P m X pp u v J K)

/-- The compiled pair of the receiver (`WireScan.compile`). -/
def code : ValuedReading.Compiled W ((belt P m).prod X) u v :=
  WireScan.compile A.plays A.left A.right A.base

/-- The receiver reading, with the identity transfer. -/
def reading : ValuedWindow.Reading u v P :=
  A.code.reading pp A.T (ValuedAction.Gate.identity W _)

omit [Nonempty (Rows u v)] in
/-- The bank of the compiled pair at a sample is the bank of the lead row there. -/
theorem code_bank (l : ℕ) : A.code.bank l = (receiverProduct (P := P) (m := m) A.G).bank l :=
  rfl

omit [Nonempty (Rows u v)] in
/-- **The lead row is the bank row of the compiled pair** (the field `row` of `PlusWindow`). -/
theorem data_eq (l : ℕ) : (A.rows l).data = ⟨(A.code.bank l).W.gen.portLayout, I, R, u, v,
    (A.rows l).point, (A.rows l).perm, (A.rows l).first, (A.rows l).second,
    (A.leg l).symm ⁻¹' presentSet pp m X l, (A.leg l).symm ⁻¹' futureSet pp m X l,
    (A.code.bank l).sites, (A.rows l).hY, A.r false, A.r true⟩ := by
  rw [InternalSheets.SheetRow.data, A.present, A.future, A.fill₁, A.fill₂]
  rfl

omit [Nonempty (Rows u v)] in
/-- **The positive window of the receiver at a sample** (§8 of Proof-InternalSpecialization,
"Identify the reading"; Lemma 22.1, (23.3)). The bank identification (`data_eq`), the identity
transfer, the temperature, the sites and the flag hold by construction. The other fields of
`PlusWindow` are the gate convergences at the tuple, the plain port equivalence, the leaf
identity `hV`, the two replicated last gates, the bell at the receiver charge and the scores. -/
theorem plusWindow (q : ℝ) (l : ℕ) (box : DenseValueField) (E : LocalPriceExtension p)
    (σ : K →+* ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N')
    (z : UnitGrid.Torus p N') {θ : ℝ} (Pr : NonarchimedeanPrice ℂ_[p] θ)
    (hG : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (atomGate (A.rows l).point (fun j => glPerm (Puiseux J K) ((A.rows l).perm j)) b).val)
    (hG' : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (atomGate (A.rows l).point (fun j => glPerm (Puiseux J K) ((A.rows l).perm j)) b).inv)
    (hA₁ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (A.rows l).first.val)
    (hA₁' : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (A.rows l).first.inv)
    (hA₂ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (A.rows l).second.val)
    (hA₂' : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
      (A.rows l).second.inv)
    (plain : (A.code.bank l).W.Plain (A.leg l))
    (hV : ∀ b, (A.V b).matrix l = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (A.leg l)
      (atomGate (A.rows l).point (fun j => glPerm (Puiseux J K) ((A.rows l).perm j)) b)
      (hG b) (hG' b))
    (hT₁ : ScanReading.replicate (P * m l) ((A.T false).matrix l) = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (A.leg l) (A.rows l).first
      hA₁ hA₁')
    (hT₂ : ScanReading.replicate (P * m l) ((A.T true).matrix l) = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (A.leg l) (A.rows l).second
      hA₂ hA₂')
    (w : Cols u v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0) (charge : W.t l = θ)
    (bell : W.bell l = ⟨W.t l, E.up (RowLaws.Parameters.atCharge Pr charge.symm), .east⟩)
    (scored : (marked (A.code.bank l).W.gen.portLayout u v (A.rows l).point (A.rows l).perm
      (A.rows l).first (A.rows l).second ((A.leg l).symm ⁻¹' presentSet pp m X l)
      ((A.leg l).symm ⁻¹' futureSet pp m X l) true (A.code.bank l).sites (A.rows l).hY q
      (A.r false) (A.r true)).test.Scored (.frost box) (W.t l) 0 (E.ι ∘ w)) :
    PlusWindow A.code pp A.T (ValuedAction.Gate.identity W _) q l (A.rows l).data box E σ x
      wind slot z Pr :=
  .intro (W.t_pos l).ne' rfl (A.rows l).hY (A.rows l).point (A.rows l).perm (A.rows l).first
    (A.rows l).second (A.leg l) (A.data_eq l) hG hG' hA₁ hA₁' hA₂ hA₂' plain hV hT₁ hT₂
    ⟨_, (A.rows l).hY.choose_spec⟩ w hw charge bell scored

/-- **The receiver lead row is positive at the value of the reading** (Lemma 22.1, (23.3)),
from `plusWindow` and `PlusWindow.positiveAt`. -/
theorem positiveAt {q : ℝ} {l : ℕ} {box : DenseValueField} {E : LocalPriceExtension p}
    {σ : K →+* ℂ_[p]} {x : J → ℂ_[p]} {wind : J → ℕ} {slot : J → Fin N'}
    {z : UnitGrid.Torus p N'} {θ : ℝ} {Pr : NonarchimedeanPrice ℂ_[p] θ}
    (h : PlusWindow A.code pp A.T (ValuedAction.Gate.identity W _) q l (A.rows l).data box E σ
      x wind slot z Pr) :
    (A.rows l).data.PositiveAt q box E σ x wind slot Pr z (A.reading.plus q l) :=
  h.positiveAt

end ReceiverReading

omit [Nonempty (Rows u v)] in
/-- **The receiver readings sample the actual terms** (`ValuedWindow.Samples`, the field
`receiver` of `ValuedWindow.Rows`). Each reading is indexed by the cloud `U` itself, so the
identity sample map tends to its cloud, and the actual terms at `l` are the two prices of the
readings at `l`. -/
theorem ReceiverReading.samples [ValuedLatticeLaws] {pp : Fin P} {n : ℕ} {U : Ultrafilter ℕ}
    {W : Fin n → ValuedEnvironment ℕ} {m : Fin n → ℕ → ℕ} [∀ f i, NeZero (m f i)]
    {X : Fin n → Reg ℕ} (A : ∀ f, ReceiverReading (W f) P (m f) (X f) pp u v J K)
    (hU : ∀ f, (W f).U = U) (t : ℝ) :
    ValuedWindow.Samples U (fun f => (A f).reading) t
      (fun l => ⟨fun f => (A f).reading.plus t l, fun f => (A f).reading.minus t l⟩) :=
  fun f => ⟨id, by
    change Tendsto id (U : Filter ℕ) ((W f).U : Filter ℕ)
    rw [hU f]
    exact tendsto_id, .of_forall fun _ => ⟨rfl, rfl⟩⟩

end

end SectionConjecture.LogBound.FullRows
