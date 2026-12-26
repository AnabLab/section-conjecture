import SectionConjecture.LogBound.MarkedCatalogue.PlusWindow
import SectionConjecture.LogBound.InternalSheets.GateEndpoints
import SectionConjecture.LogBound.WireScan.Interval
import SectionConjecture.LogBound.ValuedWindow.Samples
import SectionConjecture.LogBound.PriceRows.Scores
import SectionConjecture.LogBound.GatedTrees.Local

/-!
# The H receiver reading on the cloud

Lemma 22.1 (`lem:compile5`), (23.3), Proof-InternalSpecialization §8 ("Identify the reading")
and Proof-OrdinaryRun §14. The receiver reading of an H window is indexed by the cloud itself,
with the identity sample map. Its sample `l` is read on the bank of one physical product on
the active register, with the unused belt at temperature zero (`WireScan.compile`). The lead
row at `l` is a sheet row on that very bank (`InternalSheets.SheetRow`). So the port layout
and the sites of the row are those of the bank, by definition.

* `bellEnv`, `bellEnv_bell`: the environment with the price `E.up (Pr l)` on the east side at
  the receiver charge `θ l`, so the bell of `PlusWindow` holds by definition.
* `ReceiverReading`: the physical product with a plain port equivalence, the two floors, the
  letters, the last gates and, at every sample, the lead row on the bank, with its present and
  future ports and its two fills read off the product.
* `ReceiverReading.code`, `ReceiverReading.reading`: the compiled pair and its reading, with
  the identity transfer.
* `ReceiverReading.plusWindow`: the bank identification (`data_eq`), the identity transfer,
  the temperature, the sites and the plain port equivalence (`plain_bank`) hold by
  construction. With the gate convergences, `hV`, the replicated last gates, the bell and the
  scores this gives `FullRows.PlusWindow` at every sample, hence `RowData.PositiveAt` of the
  lead row (`ReceiverReading.positiveAt`).
* `ReceiverReading.replicate_eq`: the replicated last gates from the replicated form `1 ⊗ L'`
  of the last gates of the lead row; `scored_frost_exact`: exact column scalars at `p`.
* `ReceiverReading.ofPair`: the receiver of a pair of gated trees, with `Plays` from the rate
  witness; its code is `GatedTrees.localCode` and its reading is the forward reading of
  `GatedTrees.localRow` at the window, by definition (`code_ofPair`, `reading_ofPair`).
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

/-! ### Exact column scalars -/

/-- **Exact column scalars for a price extension** (`PriceRows.scored_frostScalars_exact` with
the embedding of a price extension `E`): if every score divided by the temperature `t > 0` lies
in `ℚ · log p`, the rounded scalars `PriceRows.frostScalars` are scored with tolerance `0`. -/
theorem scored_frost_exact (box : DenseValueField) (E : LocalPriceExtension p)
    {M : PortLayout} {Y : Finset ℝ} {Q C J' K' : Type} [Field K']
    (T : VolumeComparison.Test M Y Q C J' K') {t : ℝ} (ht : 0 < t)
    (hq : ∀ c, ∃ q : ℚ, T.score c / t = q * Real.log p) :
    T.Scored (.frost box) t 0 (E.ι ∘ PriceRows.frostScalars p T.score t) where
  nonzero c h := by
    have h' := E.norm (PriceRows.frostScalars p T.score t c)
    rw [show E.ι (PriceRows.frostScalars p T.score t c) = 0 from h, AbsoluteValue.map_zero] at h'
    exact PriceRows.padicRound_ne_zero p _ (norm_eq_zero.1 h'.symm)
  bound c := by
    change |t * Real.log (UltrametricAbsoluteValue.ν
      (E.ι (PriceRows.frostScalars p T.score t c))) - T.score c| ≤ 0
    rw [E.norm, PriceRows.frostScalars, PriceRows.norm_padicRound_of_mem p (hq c), Real.log_exp,
      mul_div_cancel₀ _ ht.ne', sub_self, abs_zero]

/-- The physical product of the receiver: the unused belt at temperature zero and the product
`G` on the active register. -/
abbrev receiverProduct (G : ValuedReading.Product W X) :
    ValuedReading.Product W ((belt P m).prod X) :=
  (ValuedReading.Product.origin W (belt P m)).prod G

/-- The port equivalence of the receiver bank: the identity on the unused belt times a port
equivalence `s l` of the product on the active register. -/
abbrev receiverLeg (G : ValuedReading.Product W X) (s : ∀ l, X l ≃ (G.wire l).gen.portLayout.port)
    (l : ℕ) : (belt P m) l × X l ≃ ((receiverProduct (P := P) (m := m) G).bank l).Leg :=
  (Equiv.refl _).prodCongr (s l)

/-- **The environment of the receiver** (Proof-InternalSpecialization §8, "Identify the
reading"): the pace `V` of the cloud, the temperature `θ l` at the sample `l` and the price
`E.up (Pr l)` on the east side. So the bell of `PlusWindow` holds by `bellEnv_bell`. -/
def bellEnv (V : Pace ℕ) (E : LocalPriceExtension p) {θ : ℕ → ℝ}
    (Pr : ∀ l, NonarchimedeanPrice ℂ_[p] (θ l)) (hθ : ∀ l, θ l ≤ V.eps l) :
    ValuedEnvironment ℕ where
  toPace := V
  t := θ
  price l := E.up (Pr l)
  side _ := .east
  t_le := hθ

/-- The bell of the receiver environment at the receiver charge `θ l` (the fields `charge`
and `bell` of `PlusWindow`, with `charge := rfl`). -/
theorem bellEnv_bell (V : Pace ℕ) (E : LocalPriceExtension p) {θ : ℕ → ℝ}
    (Pr : ∀ l, NonarchimedeanPrice ℂ_[p] (θ l)) (hθ : ∀ l, θ l ≤ V.eps l) (l : ℕ) :
    (bellEnv V E Pr hθ).bell l = ⟨(bellEnv V E Pr hθ).t l,
      E.up (RowLaws.Parameters.atCharge (Pr l) (rfl : (bellEnv V E Pr hθ).t l = θ l).symm),
      .east⟩ :=
  rfl

variable (W P m X) in
/-- **The H receiver reading on the cloud** (Proof-InternalSpecialization §8, Proof-OrdinaryRun
§14). One physical product `G` on the active register, which plays. Two floors sealing the
two terms at a clipping letter `o`, the letters `V` with the identity at `o`, and the two
last gates `T`. A plain port equivalence `port l` of the product at every sample `l`, and the
lead row on the bank of the receiver product, whose present and future ports are those of the
window `pp` and whose fills are the two floors. -/
structure ReceiverReading [ValuedLatticeLaws] (pp : Fin P) (u v : Term (Atom I R))
    (J K : Type) [Fintype J] [Field K] [NumberField K] where
  /-- The physical product on the active register. -/
  G : ValuedReading.Product W X
  /-- It plays. -/
  plays : G.Plays
  /-- The two floors. -/
  r : Bool → ℝ
  /-- The clipping letter. -/
  o : Atom I R
  /-- The first term is sealed at the clipping letter. -/
  left : u.Sealed o (r false)
  /-- The second term is sealed at the clipping letter. -/
  right : v.Sealed o (r true)
  /-- The letters. -/
  V : Atom I R → ValuedAction.Gate W ((belt P m).prod X)
  /-- The clipping letter is ungated. -/
  base : V o = ValuedAction.Gate.identity W _
  /-- The two last gates on the active register. -/
  T : Bool → ValuedAction.Gate W X
  /-- The port equivalence of the product at every sample. -/
  port : ∀ l, X l ≃ (G.wire l).gen.portLayout.port
  /-- It is plain: the wire matrix is the identity after relabelling. -/
  plain : ∀ l, (G.wire l).Plain (port l)
  /-- The lead row at every sample, on the bank of the product. -/
  rows : ∀ l, InternalSheets.SheetRow ((receiverProduct (P := P) (m := m) G).bank l) u v J K
  /-- Its present ports are those of the window. -/
  present : ∀ l, (rows l).present =
    (receiverLeg (P := P) (m := m) G port l).symm ⁻¹' presentSet pp m X l
  /-- Its future ports are those of the window. -/
  future : ∀ l, (rows l).future =
    (receiverLeg (P := P) (m := m) G port l).symm ⁻¹' futureSet pp m X l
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

/-- The port equivalence of the receiver bank at a sample. -/
abbrev leg (l : ℕ) : (belt P m) l × X l ≃ (A.code.bank l).Leg :=
  receiverLeg A.G A.port l

omit [Nonempty (Rows u v)] in
/-- **The receiver bank is plain** (`Scored.Wire.plain_atom`, `Scored.Wire.Plain.prod`): the
unused belt carries the one-leg identity. -/
theorem plain_bank (l : ℕ) : (A.code.bank l).W.Plain (A.leg l) :=
  (Scored.Wire.plain_atom _ _).prod (A.plain l)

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
transfer, the temperature, the sites, the flag and the plain port equivalence (`plain_bank`)
hold by construction. The other fields of `PlusWindow` are the gate convergences at the
tuple, the leaf identity `hV`, the two replicated last gates, the bell at the receiver charge
(see `bellEnv`) and the scores. -/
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
    (A.rows l).second (A.leg l) (A.data_eq l) hG hG' hA₁ hA₁' hA₂ hA₂' (A.plain_bank l) hV hT₁ hT₂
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

omit [Nonempty (Rows u v)] in
/-- **The replicated last gates** (Proof-InternalSpecialization §8; Lemma 22.1, (22.3)). If a
last gate `L` of the lead row has the replicated form `1 ⊗ L'` and the last gate `T b` of the
reading is the frozen unit of `L'` at the sample, then `1 ⊗ T b` is the frozen unit of `L`: the
fields `hT₁`, `hT₂` of `plusWindow`. -/
theorem replicate_eq (b : Bool) {l : ℕ} (E : LocalPriceExtension p) (σ : K →+* ℂ_[p])
    (y : J → ℂ_[p]) (L' : (Matrix (A.G.wire l).gen.portLayout.port
      (A.G.wire l).gen.portLayout.port (Puiseux J K))ˣ)
    (h : AbsoluteM σ y L'.val) (h' : AbsoluteM σ y L'.inv)
    (hT : (A.T b).matrix l = frozenUnit E σ y (A.port l) L' h h')
    (L : (Block (A.code.bank l).W.gen.portLayout J K)ˣ)
    (hL : L.val = (1 : Matrix (Fin (P * m l)) (Fin (P * m l)) (Puiseux J K)) ⊗ₖ L'.val)
    (hA : AbsoluteM σ y L.val) (hA' : AbsoluteM σ y L.inv) :
    ScanReading.replicate (P * m l) ((A.T b).matrix l) = frozenUnit E σ y (A.leg l) L hA hA' := by
  rw [hT]
  refine Units.ext ?_
  ext ⟨a, x⟩ ⟨c, z⟩
  change (1 : Matrix (Fin (P * m l)) (Fin (P * m l)) ℂ) a c *
      E.ι (eval σ y (L'.val (A.port l x) (A.port l z))) =
    E.ι (eval σ y (L.val (a, A.port l x) (c, A.port l z)))
  rw [hL]
  change _ = E.ι (eval σ y ((1 : Matrix (Fin (P * m l)) (Fin (P * m l)) (Puiseux J K)) a c *
    L'.val (A.port l x) (A.port l z)))
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

end ReceiverReading

/-! ### The receiver of a pair of gated trees -/

section Pair

variable [ValuedLatticeLaws] {pp : Fin P} {C K' ζ S : ℝ} {hC : 0 < C}
  (B : GatedTrees.Pair (Atom I R) hC K' ζ) (hS : 0 < S) {G : ValuedReading.Product W X}
  (h : WireDecay.Rate G (S * C)) (V : Atom I R → ValuedAction.Gate W ((belt P m).prod X))
  (ho : V B.o = ValuedAction.Gate.identity W _) (T : Bool → ValuedAction.Gate W X)
  (port : ∀ l, X l ≃ (G.wire l).gen.portLayout.port) (plain : ∀ l, (G.wire l).Plain (port l))
  (rows : ∀ l, InternalSheets.SheetRow ((receiverProduct (P := P) (m := m) G).bank l)
    (B.term S false) (B.term S true) J K)
  (present : ∀ l, (rows l).present =
    (receiverLeg (P := P) (m := m) G port l).symm ⁻¹' presentSet pp m X l)
  (future : ∀ l, (rows l).future =
    (receiverLeg (P := P) (m := m) G port l).symm ⁻¹' futureSet pp m X l)
  (fill₁ : ∀ l, (rows l).C₁ = B.radius S false) (fill₂ : ∀ l, (rows l).C₂ = B.radius S true)

/-- **The receiver reading of a pair of gated trees** (Lemma 22.1; `GatedTrees.localCode`).
The product is the one of the rate witness `h`, which also gives `Plays`; the floors are the
radii of the two trees and the clipping letter is the pair's. -/
def ofPair : ReceiverReading W P m X pp (B.term S false) (B.term S true) J K where
  G := G
  plays := h.plays
  r := B.radius S
  o := B.o
  left := B.sealed hS false
  right := B.sealed hS true
  V := V
  base := ho
  T := T
  port := port
  plain := plain
  rows := rows
  present := present
  future := future
  fill₁ := fill₁
  fill₂ := fill₂

omit [Nonempty (Rows u v)] in
/-- The compiled pair of the receiver is the local code of the pair of trees: no fresh
compilation after sampling. -/
theorem code_ofPair : (ofPair B hS h V ho T port plain rows present future fill₁ fill₂).code =
    GatedTrees.localCode B hS h V ho :=
  rfl

omit [Nonempty (Rows u v)] in
/-- The receiver reading is the forward reading of the local row of the pair at the window
`pp`, with the last gates `T` and the identity transfer. -/
theorem reading_ofPair :
    (ofPair B hS h V ho T port plain rows present future fill₁ fill₂).reading =
      ((GatedTrees.localRow B hS h V ho T fun _ => ValuedAction.Gate.identity W _).entry
        pp).forward :=
  rfl

end Pair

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
