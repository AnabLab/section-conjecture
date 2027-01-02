import SectionConjecture.LogBound.TorusSelection.GateGoals
import SectionConjecture.LogBound.TorusSelection.PanelRun
import SectionConjecture.LogBound.TorusSelection.BeltOffers

/-!
# The two banks at an admitted stage

Part of #5954, from #5759. See trmark 163–220, trchoice 371–416,
trsync 100–164 and Statement 9 of the addendum with erratum A-6.

At a fixed stage choose the calibration and schedule before pricing.
The two banks use the same menu and the same references over the chosen lift.
Their cutoffs can differ. Intersect their tails with the seed discs for
each fixed list before preparing any packet. The trial comparison uses
the chart for that calibration.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {ε : ℝ}

variable (S : SeedInput B ε) (σ : k →+* ℂ)
  (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
  (Y : SeedSystems S σ) (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
  (C : ArcChart l (fun g : e.Y => g.val)) (R : Y.Realization r)
  (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ)

variable {S σ i Y r C R}

attribute [local instance] SeedInput.seedFintype SeedInput.endFintype SeedInput.pathFintype
attribute [local instance] Classical.propDecidable

section SeedRules

open IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open Marking AffinePackets Fibres SmallDivision
open OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
open MarkedSelection MarkedTransfer Division
open SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer MarkedDraws CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite
attribute [local instance] TraceCharts.SpreadSheets.domain SeedRules.finite
attribute [local instance] Packet.ground Packet.tower

set_option quotPrecheck false in
/-- The level of the site and the menus. -/
local notation "C₁" => (SeedFrames.bottomProduct R.family.frames 1).val

set_option quotPrecheck false in
/-- The packet menus of all seeds. -/
local notation "Mn" => seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val

section Choices

variable [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]

/-- The priced inputs of a menu have the source terms of its frame pages: `BothLists` is indexed
by a certificate on those terms. -/
theorem pricedMenu_terms {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} {m : ModelCert r C R.lines R.family Mn C₁ q} {menu : PriceMenu q}
    {floor : menu.scalar.Z → ℝ} {probe : ℕ} {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} {ins : PriceInputs q cert}
    (h : m.PricedMenu menu floor probe ins) : st = SourceTerms.of_frames z menu.frames 6 := by
  unfold ModelCert.PricedMenu at h
  cases h
  rfl

/-- **Admission at the stage `a`**: the inputs of a model at the stage `a`, priced by the menus,
with the compact trace neighbourhood. The rules are total in the stage; off `a` nothing is
admitted, so every choice below is only needed at `a`. -/
def StageAdmitted (a : StageAt e) (menu : MenuChoice (r := r) (C := C) (R := R))
    (floor : FloorChoice (r := r) (C := C) (R := R) menu)
    (probe : ProbeChoice (r := r) (C := C) (R := R)) {a' : StageAt e} {u : RegisterAt a'}
    {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} (ins : PriceInputs q cert) : Prop :=
  a' = a ∧ m.PricedMenu (menu m) (floor m) (probe m) ins ∧ m.CompactAt

/-- The registered references of the H banks at admitted inputs. -/
abbrev RefChoice (a : StageAt e) (menu : MenuChoice (r := r) (C := C) (R := R))
    (floor : FloorChoice (r := r) (C := C) (R := R) menu)
    (probe : ProbeChoice (r := r) (C := C) (R := R)) :=
  ∀ {a' : StageAt e} {u : RegisterAt a'} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} (ins : PriceInputs q cert),
    StageAdmitted a menu floor probe m ins → HReading.References m ins

/-- The page test of the H banks at admitted inputs, at their references. -/
abbrev PageChoice (a : StageAt e) (menu : MenuChoice (r := r) (C := C) (R := R))
    (floor : FloorChoice (r := r) (C := C) (R := R) menu)
    (probe : ProbeChoice (r := r) (C := C) (R := R)) (ξc : r.P.Cover B.ring →+* ℂ)
    (refs : RefChoice a menu floor probe) :=
  ∀ {a' : StageAt e} {u : RegisterAt a'} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} (ins : PriceInputs q cert)
    (valid : StageAdmitted a menu floor probe m ins), HReading.PageTest m ins ξc (refs m ins valid)

/-- What the producer of the ordinary banks records at the seat of a packet (the type of
`SeedRules.ordOk` for `lifts` lifts). -/
abbrev OrdChoice (lifts : ℕ+) :=
  ∀ {a' : StageAt e} {u : RegisterAt a'} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf}, PriceInputs q cert →
    ∀ j (b : PreparedPlan a'.r q.E z.B q.t (q.w j) v.regime) i (hi : b.plan.threshold ≤ i)
      (P : Packet a'.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q), OrdinarySeat m.site st P →
      ∀ (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread B.ring)) lifts i hi P a'.d)
        (o : c.Ordinary), c.Origin o → Prop

/-- H offers at admitted inputs, the `make` of `HReading.banks_for_rules`.
In trchoice 407–416 the two lists use the same nomination. In the construction
of #5722 and #5760, use the scheduled page test at `refs` for the prototype
and all its restrictions. The prototype in `OffersAt` precedes the replica. -/
abbrev OffersChoice (a : StageAt e) (menu : MenuChoice (r := r) (C := C) (R := R))
    (floor : FloorChoice (r := r) (C := C) (R := R) menu)
    (probe : ProbeChoice (r := r) (C := C) (R := R)) (ξc : r.P.Cover B.ring →+* ℂ)
    (lifts : ℕ+) (refs : RefChoice a menu floor probe)
    (page : PageChoice a menu floor probe ξc refs) : Prop :=
  ∀ {a' : StageAt e} {u : RegisterAt a'} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} (ins : PriceInputs q cert)
    (valid : StageAdmitted a menu floor probe m ins) (j : ℕ),
    ∀ᶠ i in atTop, HReading.OffersAt m ins ξc (refs m ins valid) lifts (page m ins valid) j i

/-- Ordinary banks past a threshold for each list (trchoice 371–416).
The seat has the frame pages of the menu with the reservation of the quote.
For #5778 the record must keep the actual booked seats and their shifts at
the same references used by the H bank. A further restriction of the tail
is allowed so both banks can use the same packet. -/
abbrev OrdinaryChoice (a : StageAt e) (menu : MenuChoice (r := r) (C := C) (R := R))
    (floor : FloorChoice (r := r) (C := C) (R := R) menu)
    (probe : ProbeChoice (r := r) (C := C) (R := R)) (ξc : r.P.Cover B.ring →+* ℂ)
    (lifts : ℕ+) (ordRec : OrdChoice (r := r) (C := C) (R := R) lifts) : Prop :=
  ∀ {a' : StageAt e} {u : RegisterAt a'} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
    {cert : PriceCert v st tf} (ins : PriceInputs q cert)
    (hin : StageAdmitted a menu floor probe m ins),
    ∃ limit : ℕ → ℕ, ∀ extra : ℕ → ℕ → Prop, (∀ j i, extra j i → limit j ≤ i) →
      OrdinaryBanks m.site ins.books ins.Prepared ins.pick ins.top
        (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
        ξc lifts extra (fun j b i hi P Ce pts => ordRec m ins j b i hi P
          ⟨(menu m).frames, ⟨pricedMenu_terms hin.2.1⟩, Ce, pts⟩)

set_option maxHeartbeats 400000 in
/-- **The rules of the stage choices.** Admission is `StageAdmitted`; the pages are the frame
pages of the menu; the extra stage condition is the seed discs and both thresholds (of the
ordinary banks and of `HReading.banks_for_rules`), read at the admission witness; the H labels
lie in `⊥`; the ordinary record is `ordRec` and the H record is `HReading.recordedOrder` at the
references and page test of the admission. -/
def choiceRules (a : StageAt e) (menu : MenuChoice (r := r) (C := C) (R := R))
    (floor : FloorChoice (r := r) (C := C) (R := R) menu)
    (probe : ProbeChoice (r := r) (C := C) (R := R)) (ξc : r.P.Cover B.ring →+* ℂ)
    (lifts : ℕ+)
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away r.P.d) (r.P.Cover B.ring))
    (refs : RefChoice a menu floor probe) (page : PageChoice a menu floor probe ξc refs)
    (ordRec : OrdChoice (r := r) (C := C) (R := R) lifts) [∀ t, Nonempty (S.E t)]
    (offers : OffersChoice a menu floor probe ξc lifts refs page)
    (ordinary : OrdinaryChoice a menu floor probe ξc lifts ordRec) :
    SeedRules r C R.lines R.family Mn where
  ξc := ξc
  lifts := lifts
  hlifts := hlifts
  V₀ := ⊥
  inputs m ins := StageAdmitted a menu floor probe m ins
  extra m ins j i := ins.InDiscs m.seed_discs.choose i ∧
    ∀ h : StageAdmitted a menu floor probe m ins, (ordinary m ins h).choose j ≤ i ∧
      (HReading.banks_for_rules m ins ξc lifts ⊥ (menu m) (floor m) (probe m) h.2.1 h.2.2 h
        (refs m ins) (page m ins) (offers m ins h)).choose j ≤ i
  pages m := (menu m).frames
  terms _ _ hin := pricedMenu_terms hin.2.1
  ordOk := ordRec
  hOk m ins j b i hi P Ce pts c o h := ∀ valid : StageAdmitted a menu floor probe m ins,
    HReading.recordedOrder m ins ξc (refs m ins valid) (page m ins valid) lifts ⊥ j b i hi P Ce
      pts c o h

set_option maxHeartbeats 400000 in
/-- **The stage rules from the stage choices** (trchoice 371–416 and trsync 100–164).
The three hypotheses are dependent. Fix one `RefChoice`, its H page test and the
ordinary record at the actual seat. Supply `offers` and `ordinary` for those choices,
then `paid` on the resulting rules with the prefix chart of the same calibration.

For #5954, keep the geometric specification of the selected references (#5752).
The payment in #5746 uses the readings of those very records, with one book before
the registered designs and the receiver choices. Separate existence proofs for
unrelated tests would lose this information. -/
theorem stageRules_of_choices (a : StageAt e) (menu : MenuChoice (r := r) (C := C) (R := R))
    (floor : FloorChoice (r := r) (C := C) (R := R) menu)
    (probe : ProbeChoice (r := r) (C := C) (R := R)) (ξc : r.P.Cover B.ring →+* ℂ)
    (lifts : ℕ+)
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away r.P.d) (r.P.Cover B.ring))
    (refs : RefChoice a menu floor probe) (page : PageChoice a menu floor probe ξc refs)
    (ordRec : OrdChoice (r := r) (C := C) (R := R) lifts) [∀ t, Nonempty (S.E t)]
    (offers : OffersChoice a menu floor probe ξc lifts refs page)
    (ordinary : OrdinaryChoice a menu floor probe ξc lifts ordRec)
    (paid : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z},
      PrefixChart S σ i Y r C base P energy bound extra a u →
      ∀ (m : ModelCert r C R.lines R.family Mn C₁ q) {st : SourceTerms} {tf : ScalarFormats}
        {cert : PriceCert v st tf} (ins : PriceInputs q cert)
        (hin : StageAdmitted a menu floor probe m ins),
        (choiceRules a menu floor probe ξc lifts hlifts refs page ordRec offers ordinary).paid
          m ins hin) :
    StageRules (S := S) (σ := σ) (i := i) (Y := Y) (r := r) (C := C) (R := R) base P energy
      bound extra (choiceRules a menu floor probe ξc lifts hlifts refs page ordRec offers ordinary)
      menu floor probe a := by
  refine ⟨fun m ins => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩, fun m => rfl, fun m ins j i h => h.1,
    ?_, ?_, ?_, ?_⟩
  · intro u z q v m st tf cert ins hin j
    filter_upwards [hin.2.1.discs, eventually_ge_atTop ((ordinary m ins hin).choose j),
      eventually_ge_atTop ((HReading.banks_for_rules m ins ξc lifts ⊥ (menu m) (floor m)
        (probe m) hin.2.1 hin.2.2 hin (refs m ins) (page m ins) (offers m ins hin)).choose j)]
      with i h₁ h₂ h₃
    exact ⟨h₁, fun _ => ⟨h₂, h₃⟩⟩
  · intro u z q v m st tf cert ins hin
    exact (ordinary m ins hin).choose_spec _ fun j i h => (h.2 hin).1
  · intro u z q v m st tf cert ins hin
    exact (HReading.banks_for_rules m ins ξc lifts ⊥ (menu m) (floor m) (probe m) hin.2.1
      hin.2.2 hin (refs m ins) (page m ins) (offers m ins hin)).choose_spec _
      fun j i h => (h.2 hin).2
  · intro u z q v d chart ok φ x pin tests realizes
    exact SeedRules.trials _ (paid chart) d ok φ x pin tests realizes

end Choices

end SeedRules
end
end SectionConjecture.LogBound.TorusSelection.Coverage
