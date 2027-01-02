import SectionConjecture.LogBound.TorusSelection.GateStages
import SectionConjecture.LogBound.TorusSelection.PriceWithInk
import SectionConjecture.LogBound.TorusSelection.JointNonempty
import SectionConjecture.LogBound.TorusSelection.StagePlan
import SectionConjecture.LogBound.TorusSelection.StagePlanVertex
import SectionConjecture.LogBound.TorusSelection.StagePlanOK
import SectionConjecture.LogBound.TorusSelection.OriginalAt
import SectionConjecture.LogBound.TorusSelection.StageRegister
import SectionConjecture.LogBound.SeedBridge.MarkedOrigin
import SectionConjecture.LogBound.TorusSelection.TraceNeighbourhood

/-!
# The inputs of `gate_lists`, stage by stage

Sections 12–14 and 17–23.8; trmark 95–119 and 163–220 for the order of the choices. Part of
#2920, from the draft #5329. The setup `e` is fixed, and everything else comes after one stage
`a`: the displays, the middle systems, the seeds, the joint graph, the translation, the field
and the chart, and the rules, all before `Local` and the model.
`Certificates.target_of_stages` and `seed_gate_tasks_at` (`GateStages`) prove `Target l` from
`SeedGateInputsAt` at every stage. Here:

* `StageRules`: the rules at one stage, priced by the menus, with their banks and trials;
* `seed_gate_inputs_of_stage_rules` gives `SeedGateInputsAt` from `StageRules`, with
  `good := ModelCert.CompactAt`: the opens from `SeedSite.opens_compact`, `pay` from
  `ModelCert.price_with_ink`, the pairings from `seed_packet_pairing`;
* `Horizontal.Sources.RulesOn`: the register calibration and `StageRules` on every realization
  that `Horizontal.Sources.with_tables` can return, and `tasks_of_rulesOn`: the tasks at the
  stage from them;
* `StagePlan σ ε a n` (`StagePlan.lean`) records the plan data at the stage `a`, and
  `OriginalPlanOK` says that they are those of a stage order of the shared source whose own
  display has the jet equation and the rank tests (`OriginalAt`). `StagePlan.RulesWith` is
  `RulesOn` at those data, and `StagePlan.tasks_of_rules` gives the tasks at the stage from it;
* what remains open is the hypothesis `rules` of `stage_rules`: the rules hold for the plan of
  every stage order of the marked origin with `OriginalAt`, with the calibration of all its
  actual reference windows (`IssuedPrefix`). The results below take it as a hypothesis, and it
  is written out in their statements (`stage_rules` says why it is not a definition);
* `stage_rules` (from that hypothesis) and `stage_plan` (from `original_plan_ok`): the rules
  hold for plan data of the shared source, and there are such data at every stage;
* `target_of_plan_rules` proves `Target l` from plan data with their rules at every stage, and
  `target_of_stage_goals` from the hypothesis for one choice of sector inputs. `GateChoices`
  makes that choice.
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

/-! `seed_packet_pairing` and `seed_gate_inputs_of_stage_rules` are private: writing the
`.olean` scans the statement of every public theorem, and these two statements cost it more
than five minutes. `Horizontal.Sources.tasks_of_rulesOn` is the result to use. -/

set_option quotPrecheck false in
/-- The level of the site and the menus. -/
local notation "C₁" => (SeedFrames.bottomProduct R.family.frames 1).val

set_option quotPrecheck false in
/-- The packet menus of all seeds. -/
local notation "Mn" => seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val

/-- A price menu at every model certificate (the choice of `menu`). -/
abbrev MenuChoice
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)] :=
  ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z},
    ModelCert r C R.lines R.family Mn C₁ q → PriceMenu q

/-- The floor of the scalar menu at every model certificate. -/
abbrev FloorChoice
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (menu : MenuChoice (r := r) (C := C) (R := R)) :=
  ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q), (menu m).scalar.Z → ℝ

/-- The probe at every model certificate. -/
abbrev ProbeChoice
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)] :=
  ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z},
    ModelCert r C R.lines R.family Mn C₁ q → ℕ

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- **The lift pairing of every packet** (the input `pair` of `SeedGateInputs`). At each label
the pairing with common point the zero point of the cover at every index, read at index `0`:
the first identification is the identity, and the second is a bijection of the full fibres
of equal degree (`exists_lift_pairing`). -/
private theorem seed_packet_pairing
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)] :
    ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z) j i
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (hdv : ∀ l, IsUnit ((Ce l).g.q (a.r.level i) r.P.d)),
    Nonempty (PacketPairing P Ce hdv) := by
  intro a u z q j i P Ce hdv
  have h : ∀ l, Nonempty (Sol r.P.zeroPoint (r.P.Cover B.ring) ≃
      Sol (AlgHom.toRingHom (Fractions.lift r.P.d ((Ce l).g.q (a.r.level i)) (hdv l)))
        (r.P.Cover B.ring)) := fun l =>
    (exists_lift_pairing (E := r.P.Cover B.ring) (fun _ => r.P.zeroPoint)
      (fun _ => AlgHom.toRingHom (Fractions.lift r.P.d ((Ce l).g.q (a.r.level i)) (hdv l)))).map
      (· 0)
  exact ⟨⟨fun l => ⟨fun _ => r.P.zeroPoint,
      fun _ => AlgHom.toRingHom (Fractions.lift r.P.d ((Ce l).g.q (a.r.level i)) (hdv l)),
      fun _ => (h l).some⟩, fun _ => 0, fun _ => Equiv.refl _, fun l => (h l).some⟩⟩

set_option maxHeartbeats 400000 in
/-- **The rules at one stage** `a` (Sections 12–14 and 17–23.8; the conclusion of
`stage_rules`), in this order:
* `inputs`: the admitted inputs of a model are the priced menus at its `menu`, `floor` and
  `probe` with the compact trace neighbourhood (`ModelCert.CompactAt`);
* `pages`: the pages of the rules (the pages of the seat of the ordinary banks) are the frame
  pages of the menu;
* `extra`: the extra stage condition puts the inputs in the seed discs of the model, and it
  holds eventually for admitted inputs;
* `ordinary`, `hbanks`: the ordinary banks and both H banks with their slices, for what their
  producers record (`Ru.ordOk` at the seat of each packet, `Ru.hOk`);
* `run`: the trials on the registered designs satisfying `seedOk Ru`, on the chart.

All at the stage `a`. With `pay` from `ModelCert.price_with_ink`, the opens from
`SeedSite.opens_compact` and `pair` from `seed_packet_pairing`, these give
`SeedGateInputsAt` for `good := ModelCert.CompactAt` (`seed_gate_inputs_of_stage_rules`). -/
def StageRules [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (Ru : SeedRules r C R.lines R.family Mn) (menu : MenuChoice (r := r) (C := C) (R := R))
    (floor : FloorChoice (r := r) (C := C) (R := R) menu)
    (probe : ProbeChoice (r := r) (C := C) (R := R)) (a : StageAt e) : Prop :=
  (∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert),
    Ru.inputs m ins ↔ m.PricedMenu (menu m) (floor m) (probe m) ins ∧ m.CompactAt) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q), Ru.pages m = (menu m).frames) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert) (j i : ℕ),
    Ru.extra m ins j i → ins.InDiscs m.seed_discs.choose i) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert), Ru.inputs m ins → ∀ j, ∀ᶠ i in atTop, Ru.extra m ins j i) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert) (hin : Ru.inputs m ins),
    OrdinaryBanks m.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      Ru.ξc Ru.lifts (Ru.extra m ins) (Ru.seatedOk m ins hin)) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert), Ru.inputs m ins →
    HBanks m.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      Ru.ξc Ru.lifts ins.r₀ Ru.V₀ (Ru.extra m ins) (Ru.hOk m ins)) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u}
    {q : WorkingAt z} {v : BudgetAt z} (d : RegisteredDesign q v),
    PrefixChart S σ i Y r C base P energy bound extra a u →
    seedOk Ru d → ∀ (φ : Rule d.issue.1) (x : d.issue.1.EventChoices),
      x.Pinned → d.issue.2.tests.Holds x →
      (∀ n i hi ha P C,
        let _ := e.g.place.valuation
        (x.lists q.L z.hv e.g.place e.pair le_rfl n i hi ha P C).Realizes
          (φ n i hi ha P C)) →
      Trials d.issue.1 φ)

set_option maxHeartbeats 400000 in
/-- **The inputs of `gate_lists` at one stage from the rules.** From `StageRules`, with
`good := ModelCert.CompactAt`: the opens from `SeedSite.opens_compact`, `pay` from
`ModelCert.price_with_ink`, the coefficients, one lift `u₀` and the pairings
(`seed_packet_pairing`). -/
private theorem seed_gate_inputs_of_stage_rules
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (Ru : SeedRules r C R.lines R.family Mn) {menu : MenuChoice (r := r) (C := C) (R := R)}
    {floor : FloorChoice (r := r) (C := C) (R := R) menu}
    {probe : ProbeChoice (r := r) (C := C) (R := R)} {a : StageAt e}
    (u₀ : Sol r.P.zeroPoint (r.P.Cover B.ring))
    (h : StageRules (S := S) (σ := σ) (i := i) (Y := Y) (r := r) (C := C) (R := R) base P energy
      bound extra Ru menu floor probe a) :
    SeedGateInputsAt S σ i Y r C R base P energy bound extra (fun m => m.CompactAt) Ru a := by
  obtain ⟨hin, -, -, hextra, ordinary, hbanks, run⟩ := h
  refine ⟨fun z ⟨s⟩ => Opens.mono s.opens_compact fun q ⟨m, _, hm⟩ => ⟨m, hm⟩, ?_, hextra,
    nonempty_coefficients, ⟨u₀⟩, ordinary, hbanks, seed_packet_pairing (r := r), run⟩
  intro u z q ⟨m, hc⟩
  obtain ⟨v, st, tf, cert, ins, hp⟩ := m.price_with_ink (menu m) (floor m) (probe m)
  exact ⟨v, m, st, tf, cert, ins, (hin m ins).2 ⟨hp, hc⟩⟩

end SeedRules

section OnStage

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {Pd : MarkedSystems.Desk K₀ → Prop}
  {d : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [Tangent.Current] in
/-- The seeds of an input with desk copies have endpoints if the original seeds have: the
vertex of a copy, or an endpoint of the original seed. -/
theorem SeedInput.nonempty_ends_withDesks (S : SeedInput B ε) (H : Horizontal B) (ι : Type)
    [Finite ι] (hS : ∀ t, Nonempty (S.E t)) : ∀ t, Nonempty ((S.withDesks H ι).E t) := by
  rintro (_ | t)
  · exact ⟨()⟩
  · exact hS t

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Tangent.Current] in
/-- The seeds of a joined input have endpoints if those of both parts have. -/
theorem SeedInput.nonempty_ends_join (S T : SeedInput B ε) (hS : ∀ t, Nonempty (S.E t))
    (hT : ∀ t, Nonempty (T.E t)) : ∀ t, Nonempty ((S.join T).E t) := by
  rintro (t | t)
  · exact hS t
  · exact hT t

namespace Horizontal.Sources

variable {ok : Inputs Pd} {Dk : Subtype Pd} {ι : Type} [Finite ι] {μ : Type} [Finite μ]
  (A : Sources ok Dk ι) {H : Horizontal B} (E : H.Placement Dk.1)
  (Fm : μ → SeedFrames Dk.1) {S : SeedInput B ε} (Y : SeedSystems S H.emb)
  {S₀ : SeedBase B H.emb} (T : S₀.Tables e) (marks : B.Fibre → Dk.1.Mark)
  (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))

set_option maxHeartbeats 400000 in
/-- **The rules at one stage on the joined input** (trmark 163–220), at the binders of
`with_tables` (the generic form of `StagePlan.RulesWith`). On every translated graph `r` of
the slots `S`, the composites of `T` and the desk copies, with a realization `R` retaining the
composite records (`KeepsRecord`) and the composite tours on `r.P`, an arc chart `C` and the
reading property (all from `with_tables`), and with a lift `u₀`: there are the register
calibration at the stage (`base`, `P`, `energy`, `bound`, `extra` of `PrefixChart`, satisfying
`register`) and rules priced by the menus, with their banks and trials at `a`
(`StageRules`). -/
def RulesOn (a : StageAt e)
    (register : (StageAt e → FI) → (StageAt e → ℕ) → (StageAt e → ℝ) →
      (StageAt e → ℝ) → (StageAt e → ℝ) → Prop) : Prop :=
  ∀ r : ((S.join (T.pinned ε)).withDesks H (ι ⊕ μ)).joint.OnCover l.sectionAtZero
      (fun g : e.Y => g.val) H.emb,
    ((S.join (T.pinned ε)).withDesks H (ι ⊕ μ)).Translated H.emb n r →
    ∀ (R : (A.systemsWith E Fm (Y.join (T.systems ε))).Realization r)
      (C : ArcChart l (fun g : e.Y => g.val)),
    T.KeepsRecord (A.desksWith E Fm) Y r R →
    (∀ t, ∃ W : (T.D t).OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb,
      W.P = r.P ∧ W.w = (T.tour t).w) →
    (∀ g : k ≃+* k, A.FixedWith E Fm (Y.join (T.systems ε)) R g →
      ∃ φ : ℂ ≃+* ℂ, φ.toRingHom.comp H.emb = H.emb.comp g.toRingHom ∧
        A.ReadsWith E Fm (Y.join (T.systems ε)) R g marks φ) →
    ∀ [Nonempty ((S.join (T.pinned ε)).withDesks H (ι ⊕ μ)).Seed]
      (u₀ : Sol r.P.zeroPoint (r.P.Cover B.ring)),
    letI := e.g.number
    letI := e.g.arch
    letI : IsDomain B.ring := B.M.domain
    letI := r.P.finite B.ring
    letI := r.P.etale B.ring
    letI := TraceCharts.free_cover r
    letI : Nontrivial (r.P.Cover B.ring) := u₀.toRingHom.domain_nontrivial
    ∃ (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ)
      (Ru : SeedRules r C R.lines R.family
        (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val))
      (menu : MenuChoice (r := r) (C := C) (R := R))
      (floor : FloorChoice (r := r) (C := C) (R := R) menu)
      (probe : ProbeChoice (r := r) (C := C) (R := R)),
      StageRules (S := (S.join (T.pinned ε)).withDesks H (ι ⊕ μ)) (σ := H.emb) (i := n)
        (Y := A.systemsWith E Fm (Y.join (T.systems ε))) (r := r) (C := C) (R := R)
        base P energy bound extra Ru menu floor probe a ∧
        register base P energy bound extra

set_option maxHeartbeats 400000 in
/-- **The tasks at one stage from the rules on the joined input.** `with_tables` gives the
translated graph, the realization retaining the composite records, the arc chart and the
reading property; the rules give `SeedGateInputsAt` for `good := ModelCert.CompactAt`
(`seed_gate_inputs_of_stage_rules`), so the tasks hold at `a` (`seed_gate_tasks_at`). -/
theorem tasks_of_rulesOn [Nonempty μ] (hi : IsUnit ((B.chart.y n).val - 1))
    (hB : Nonempty B.Fibre) (δ : Dk.1.A →+* B.ring) (hd : H.spec.comp E.ψ = δ)
    (hm : ∀ u, Dk.1.eval (marks u) = H.emb.comp (u.toRingHom.comp δ))
    (hS : ∀ t, Nonempty (S.E t)) (hT : ∀ t, Nonempty (T.J t)) {a : StageAt e}
    {register : (StageAt e → FI) → (StageAt e → ℕ) → (StageAt e → ℝ) →
      (StageAt e → ℝ) → (StageAt e → ℝ) → Prop}
    (h : A.RulesOn E Fm Y T marks n a register) :
    letI := e.g.number
    letI := e.g.arch
    ∃ K : Certificates e, K.TasksAt a := by
  let := e.g.number
  let := e.g.arch
  obtain ⟨r, hr, R, C, keep, tours, -, hreads⟩ := A.with_tables E Fm Y T hi hB δ hd marks hm
  have := SeedInput.nonempty_ends_withDesks _ H (ι ⊕ μ)
    (SeedInput.nonempty_ends_join S (T.pinned ε) hS hT)
  have : Nonempty ((S.join (T.pinned ε)).withDesks H (ι ⊕ μ)).Seed :=
    SeedInput.nonempty_withDesks_of_copy _ _ _
  obtain ⟨u₀⟩ := SeedInput.nonempty_lift _ r hB
  obtain ⟨base, P, energy, bound, extra, Ru, menu, floor, probe, h, -⟩ :=
    h r hr R C keep tours hreads u₀
  let : IsDomain B.ring := B.M.domain
  let := r.P.finite B.ring
  let := r.P.etale B.ring
  let := TraceCharts.free_cover r
  let : Nontrivial (r.P.Cover B.ring) := u₀.toRingHom.domain_nontrivial
  exact ⟨_, seed_gate_tasks_at _ H.emb n _ r C R base P energy bound extra hr _ Ru a
    (seed_gate_inputs_of_stage_rules _ _ _ _ _ Ru u₀ h)⟩

variable {A E Fm Y T marks n} in
/-- The rules on the joined input, with a weaker condition on the register calibration. -/
theorem RulesOn.mono {a : StageAt e}
    {register register' : (StageAt e → FI) → (StageAt e → ℕ) → (StageAt e → ℝ) →
      (StageAt e → ℝ) → (StageAt e → ℝ) → Prop}
    (h : A.RulesOn E Fm Y T marks n a register)
    (weaker : ∀ base P energy bound extra, register base P energy bound extra →
      register' base P energy bound extra) :
    A.RulesOn E Fm Y T marks n a register' := by
  intro r hr R C keep tours readings inhabited u₀
  have rules := h r hr R C keep tours readings u₀
  obtain ⟨base, P, energy, bound, extra, Ru, menu, floor, probe, ok, calibrated⟩ := rules
  exact ⟨base, P, energy, bound, extra, Ru, menu, floor, probe, ok,
    weaker base P energy bound extra calibrated⟩

end Horizontal.Sources

variable [Algebra K ℂ]

/-- **The rules at the stage of the plan data** `D` (trmark 163–220): the rules on the joined
input of its slots, composites and desk copies, which is `Horizontal.Sources.RulesOn` at the
sources, the placement at the first point of the fibre, the middle frames, the slot systems,
the composite tables and the desk marks of `D`.

Three points of the form, all for the size of these terms (the parameters of the parts of
`D.table` have about 4000 distinct subterms and more than `10 ^ 9` nodes as a tree):
* The slots, the centre and the tables are written as the parts of `D.table`, not with the
  abbreviations `D.placement`, `D.slotSystems`, `D.T` and `D.m`, and the statement is the
  argument of a constructor, not the value of a definition. Both keep the parameters of these
  parts in the form that they have in the type of `D.table`. The value of a definition or of
  an abbreviation stores the proofs nested in it under names of its own, and two copies of
  these parameters that differ in such a name are not compared in reasonable time.
* It is an inductive proposition with one constructor, not a structure: the projection of a
  structure in `Prop` is a theorem with this statement, and writing the `.olean` scans the
  statement of every public theorem, which does not finish here (see `PlanArrows.lean`).
* Prove it with `⟨rules⟩`, and use it through `StagePlan.RulesWith.casesOn` with the motive
  given, as in `StagePlan.RulesWith.mono`: `obtain ⟨rules⟩ := h` does not return. -/
inductive StagePlan.RulesWith {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n)
    (register : (StageAt e → FI) → (StageAt e → ℕ) → (StageAt e → ℝ) →
      (StageAt e → ℝ) → (StageAt e → ℝ) → Prop) : Prop where
  /-- The rules on the joined input of the plan data. -/
  | intro (out : D.sources.RulesOn
      (D.table.slots.atLift D.table.towers.centres.fibre.down.some) D.middle
      D.table.slots.systems D.table.T D.table.slots.m n a register) : RulesWith D register

/-- The rules at the stage of the plan data, with no condition on the register calibration. -/
def StagePlan.Rules {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n) : Prop :=
  D.RulesWith (fun _ _ _ _ _ => True)

/-- The rules at the stage of plan data, with a weaker condition on the register
calibration. -/
theorem StagePlan.RulesWith.mono {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    {D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n}
    {register register' : (StageAt e → FI) → (StageAt e → ℕ) → (StageAt e → ℝ) →
      (StageAt e → ℝ) → (StageAt e → ℝ) → Prop}
    (h : D.RulesWith register)
    (weaker : ∀ base P energy bound extra, register base P energy bound extra →
      register' base P energy bound extra) : D.RulesWith register' := by
  refine StagePlan.RulesWith.casesOn (motive := fun _ => _) h fun rules => ?_
  exact ⟨Horizontal.Sources.RulesOn.mono rules weaker⟩

set_option maxHeartbeats 400000 in
/-- **The tasks at the stage of plan data from their rules** (trmark 163–220).
`Horizontal.Sources.tasks_of_rulesOn` at the parts of `D.table`: the unit and the point of the
fibre of its centre, the desk marks of its slots, and a vertex on every composite table
(`CodeSeed.TableAt.nonempty_vertex`, read from the agreement of the table with its frames).

The three statements are brought to the same form by `beta_reduce` before they meet: the
parameters of the parts of `D.table` contain redexes, and the statements that come out of
unification have them reduced. -/
theorem StagePlan.tasks_of_rules {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n)
    {register : (StageAt e → FI) → (StageAt e → ℕ) → (StageAt e → ℝ) →
      (StageAt e → ℝ) → (StageAt e → ℝ) → Prop}
    (h : D.RulesWith register) :
    letI := e.g.number
    letI := e.g.arch
    ∃ K : Certificates e, K.TasksAt a := by
  refine StagePlan.RulesWith.casesOn (motive := fun _ => _) h fun rules => ?_
  have vertex := descentTables.of_agrees D.table
    (fun _ _ _ _ A => ∀ j, Nonempty (SeedBase.Tables.J A j))
    fun _ _ _ _ _ _ h j => CodeSeed.TableAt.nonempty_vertex (h j)
  have middle : Nonempty ((D.s D.jH).plan.Node ⊕ Unit) := ⟨Sum.inr ()⟩
  have tasks := D.sources.tasks_of_rulesOn
    (D.table.slots.atLift D.table.towers.centres.fibre.down.some) D.middle
    D.table.slots.systems D.table.T D.table.slots.m n D.table.towers.centres.unit.down
    D.table.towers.centres.fibre.down D.table.towers.centres.δ
    (Horizontal.placement_spec _ _ _ _) D.table.slots.desk.down.1 (fun _ => ⟨none⟩)
  beta_reduce at rules vertex tasks
  exact tasks vertex rules

set_option maxHeartbeats 400000 in
/-- **`gate_lists` from plan data with their rules at every stage** (Sections 12–14 and
17–23.8). At each stage `a`, `Horizontal.Sources.with_tables` gives the translated graph, the
realization retaining the composite records, the arc chart and the reading property on the
plan data; their rules give `SeedGateInputsAt` for `good := ModelCert.CompactAt`
(`seed_gate_inputs_of_stage_rules`), so the tasks hold at `a` (`StagePlan.tasks_of_rules`).
`Certificates.target_of_stages` assembles the stages. -/
theorem target_of_plan_rules
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (h : ∀ a : StageAt e,
      ∃ D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n, D.Rules) :
    Target l := by
  let := e.g.number
  let := e.g.arch
  refine Certificates.target_of_stages e fun a => ?_
  obtain ⟨D, hD⟩ := h a
  exact D.tasks_of_rules hD

open SeedBridge

variable {L : Type} [Field L] [CharZero L] [Algebra k L]
    [Algebra L ℂ] [Algebra k ℂ] [IsScalarTower k L ℂ]
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) L]
    [IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra.IsAlgebraic (MvPolynomial (Fin f.π.a) U.C.R) L]
    {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin f.π.a) U.C.R) L)}
    {A : SectorInputs U hh hinj}

set_option maxHeartbeats 400000 in
/-- **The rules at plan data of the shared source, from the calibrated rules** (Sections 12–14
and 17–23.8; trmark 163–220 for the order of the choices). The hypothesis `rules` is what
`gate_lists` still needs at the stage `a`: for every stage order `w` of the shared source whose
own display has the jet equation and the rank tests (`w.OriginalAt`, needed for the
calibration at the original reference), the rules hold on the plan of `w`, with the register
calibrated on all its actual reference windows (`StageOrder.IssuedPrefix`). That is:
* the register calibration, from `StageOrder.prefix_at`;
* `menu`, `floor`, `probe` and the admitted inputs (`ModelCert.PricedMenu`,
  `ModelCert.CompactAt`);
* `Ru.ordOk` and the ordinary banks, read at the seat of each packet;
* `Ru.hOk` and the H banks, with the H diagram of the middle frames of the plan;
* `run`: the trials, which may use the chart and the reading property.

Plan data of the shared source are those of such a stage order (`OriginalPlanOK`), and the
witness of the register calibration is forgotten (`StagePlan.RulesWith.mono`).

The hypothesis is written out, not named by a definition: a definition would store the proof
`O.closed` in its value under a name of its own, and the stage order of `OriginalPlanOK` would
no longer have the type that the definition expects, syntactically. -/
theorem stage_rules {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (O : MarkedOrigin A)
    (rules : ∀ w : StageOrder (U := U) (K := K) (algebraMap k ℂ) ε O.tests O.source O.closed a n,
      w.OriginalAt → w.toPlan.RulesWith w.IssuedPrefix)
    (D : StagePlan (algebraMap k ℂ) ε (d := initialDesk O.D) (Bt := O.tests)
      (U := U) (K := K) a n) (hD : OriginalPlanOK O.source O.closed D) :
    D.Rules := by
  obtain ⟨w, rfl, original⟩ := hD
  have calibrated := rules w original
  exact calibrated.mono fun _ _ _ _ _ _ => trivial

/-! The generic field `K` as the fraction field of the chart, inside the field `L` of the
sector inputs. These instances come after the results above, which do not use them: with an
unused instance in scope, the linter for section variables does not finish on the results
about plan data. -/

variable [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
    [Algebra k K] [Algebra K L]
    [overK : IsScalarTower K L ℂ] [algK : Algebra.IsAlgebraic K L]
    [constK : IsScalarTower k K ℂ]
    [chartK : IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) K]

set_option maxHeartbeats 400000 in
/-- **Plan data of the shared source at every stage** (trmark 163–186), at this degree and
order. Algebraicity passes from the field of the marked source to the fraction field of the
chart. All stages use the same generators and the same initial desk. -/
theorem stage_plan (O : MarkedOrigin A) (a₀ : U.At 0)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) (hε : 0 < ε)
    (a : StageAt e) :
    ∃ D : StagePlan (algebraMap k ℂ) ε (d := initialDesk O.D) (Bt := O.tests)
      (U := U) (K := K) a n, OriginalPlanOK O.source O.closed D := by
  refine original_plan_ok O.offers O.closed O.fixed (fun w => (O.alg w).restrictScalars K) ?_ a₀ n
    hε a
  rw [← IsScalarTower.algebraMap_eq k _ K, ← IsScalarTower.algebraMap_eq k K ℂ]

set_option maxHeartbeats 400000 in
/-- **`gate_lists` from the calibrated rules of one choice of sector inputs** (Sections 12–14
and 17–23.8). Take the marked origin of the inputs `A` once (`SectorInputs.origin`), then its
own plan at each stage (`stage_plan`) with its rules (`stage_rules`). The hypothesis `rules`
is that of `stage_rules`, at every stage. -/
theorem target_of_stage_goals (e : Setup l) (A : SectorInputs U hh hinj) (a₀ : U.At 0)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) (hε : 0 < ε)
    (rules : ∀ (O : MarkedOrigin A) (a : StageAt e)
      (w : StageOrder (U := U) (K := K) (algebraMap k ℂ) ε O.tests O.source O.closed a n),
      w.OriginalAt → w.toPlan.RulesWith w.IssuedPrefix) :
    Target l := by
  obtain ⟨O⟩ := A.origin n.pos
  exact target_of_plan_rules (d := initialDesk O.D) (Bt := O.tests)
    (K := K) (U := U) (e := e) (σ := algebraMap k ℂ) (ε := ε) n fun a =>
    (stage_plan O a₀ n hε a).imp fun D hD => stage_rules O (rules O a) D hD

end OnStage

end
end SectionConjecture.LogBound.TorusSelection.Coverage
