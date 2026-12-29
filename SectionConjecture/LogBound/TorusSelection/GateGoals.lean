import SectionConjecture.LogBound.TorusSelection.GateStages
import SectionConjecture.LogBound.TorusSelection.PriceWithInk
import SectionConjecture.LogBound.TorusSelection.JointNonempty
import SectionConjecture.LogBound.TorusSelection.StagePlan
import SectionConjecture.LogBound.TorusSelection.StagePlanOK
import SectionConjecture.LogBound.TorusSelection.OriginalAt
import SectionConjecture.LogBound.TorusSelection.StageRegister
import SectionConjecture.LogBound.SeedBridge.MarkedOrigin
import SectionConjecture.LogBound.AbelianPanel.IntegralChoice
import SectionConjecture.LogBound.TorusSelection.TraceNeighbourhood

/-!
# The open inputs of `gate_lists`, stage by stage

Reduction for the finish line (part of #2120). In the order of choices decided on #5329, the
setup `e` is fixed and everything else comes after one stage `a`: the displays, the middle
systems, the seeds, the joint graph, the translation, the field and the chart, and the rules,
all before `Local` and the model. `Certificates.target_of_stages` and `seed_gate_tasks_at`
(`GateStages`, #5463) prove `Target l` from `SeedGateInputsAt` at every stage. Here:

* `StagePlan σ ε a n` (`StagePlan.lean`) records the plan data at the stage `a`
  (section-manager #542427), and `OriginalPlanOK` says they are those of a stage order of the
  shared source whose own display has the jet equation and the rank tests (`OriginalAt`);
* `StagePlan.RulesWith`: on the realization of worker-3's `with_tables` for those data, the
  register calibration and rules priced by the menus with their banks and trials at `a`
  (`StageRules`);
* the open goal, `calibrated_rules` (reserved): the rules hold for the plan of a stage order of
  the marked origin with `OriginalAt`, with the calibration of all its actual reference windows
  (`IssuedPrefix`);
* `stage_rules` (from `calibrated_rules`) and `stage_plan` (worker-3's `original_plan_ok`): the
  rules hold for plan data of the shared source, and there are such data at every stage;
* `seed_gate_inputs_of_stage_rules` gives `SeedGateInputsAt` from `StageRules`, with
  `good := ModelCert.CompactAt`: the opens from `SeedSite.opens_compact` (#5371), `pay` from
  `ModelCert.price_with_ink`, the pairings from `seed_packet_pairing`;
* `target_of_plan_rules` proves `Target l` from plan data with their rules at every stage, and
  `target_of_stage_goals` from the two goals.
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

/-- A price menu at every model certificate (the choice of `menu`, worker-3). -/
abbrev MenuChoice
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)] :=
  ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z},
    ModelCert r C R.lines R.family Mn C₁ q → PriceMenu q

/-- The floor of the scalar menu at every model certificate (worker-3). -/
abbrev FloorChoice
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (menu : MenuChoice (r := r) (C := C) (R := R)) :=
  ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    (m : ModelCert r C R.lines R.family Mn C₁ q), (menu m).scalar.Z → ℝ

/-- The probe at every model certificate (worker-3). -/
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
theorem seed_packet_pairing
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
/-- **The rules at one stage** `a` (the conclusion of `stage_rules`), in this order:
* `inputs`: the admitted inputs of a model are the priced menus at its `menu`, `floor` and
  `probe` (worker-3, #5360) with the compact trace neighbourhood (`ModelCert.CompactAt`,
  worker-1, #5371);
* `pages`: the pages of the rules (the pages of the seat of the ordinary banks) are the frame
  pages of the menu;
* `extra`: the extra stage condition puts the inputs in the seed discs of the model (relaxed
  form, worker-1 #544182), and it holds eventually for admitted inputs;
* `ordinary`, `hbanks`: the ordinary banks and both H banks with their slices, for what their
  producers record (`Ru.ordOk` at the seat of each packet, `Ru.hOk`);
* `run`: the trials on the registered designs satisfying `seedOk Ru`, on the chart (worker-2).

All at the stage `a`. With `pay` from `ModelCert.price_with_ink`, the opens from
`SeedSite.opens_compact` and `pair` from `seed_packet_pairing`, these give
`SeedGateInputsAt` for `good := ModelCert.CompactAt` (`target_of_stage_plans`). -/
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
    (ins : PriceInputs q cert) (j i : ℕ), Ru.extra m ins j i → ins.InDiscs m.seed_discs.choose i) ∧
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
theorem seed_gate_inputs_of_stage_rules [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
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
  [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K ℂ]

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The seeds of an input with desk copies have endpoints if the original seeds have: the
vertex of a copy, or an endpoint of the original seed. -/
theorem SeedInput.nonempty_ends_withDesks (S : SeedInput B ε) (H : Horizontal B) (ι : Type)
    [Finite ι] (hS : ∀ t, Nonempty (S.E t)) : ∀ t, Nonempty ((S.withDesks H ι).E t) := by
  rintro (_ | t)
  · exact ⟨()⟩
  · exact hS t

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The seeds of a joined input have endpoints if those of both parts have. -/
theorem SeedInput.nonempty_ends_join (S T : SeedInput B ε) (hS : ∀ t, Nonempty (S.E t))
    (hT : ∀ t, Nonempty (T.E t)) : ∀ t, Nonempty ((S.join T).E t) := by
  rintro (t | t)
  · exact hS t
  · exact hT t

/-- Every composite of plan data has a vertex: the image of a vertex of its display under the
vertex equivalence of the table (`Display.vertices`, kept by `D.table.matched`). -/
theorem StagePlan.nonempty_vertex {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n) :
    ∀ t, Nonempty (D.T.J t) := fun t => by
  obtain ⟨-, ⟨v, -⟩, -⟩ := D.table.matched.down t
  exact ⟨v (Sum.inl none)⟩

namespace Horizontal.Sources

variable {ok : Inputs Pd} {Dk : Subtype Pd} {ι : Type} [Finite ι] {μ : Type} [Finite μ]
  (A : Sources ok Dk ι) {H : Horizontal B} (E : H.Placement Dk.1)
  (Fm : μ → SeedFrames Dk.1) {S : SeedInput B ε} (Y : SeedSystems S H.emb)
  {S₀ : SeedBase B H.emb} (T : S₀.Tables e) (marks : B.Fibre → Dk.1.Mark)
  (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))

set_option maxHeartbeats 400000 in
/-- **The rules at one stage on the joined input**, at the binders of `with_tables` (the generic
form of `StagePlan.RulesWith`; oai-miner #575647). On every translated graph `r` of the slots
`S`, the composites of `T` and the desk copies, with a realization `R` retaining the composite
records (`KeepsRecord`) and the composite tours on `r.P`, an arc chart `C` and the reading
property (all from `with_tables`), and with a lift `u₀`: there are the register calibration at
the stage (`base`, `P`, `energy`, `bound`, `extra` of `PrefixChart`, satisfying `register`) and
rules priced by the menus, with their banks and trials at `a` (`StageRules`). -/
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

end Horizontal.Sources

/-- **The rules at the stage of the plan data** `D` (the conclusion of goal 1): the rules on the
joined input of its slots, composites and desk copies (`Horizontal.Sources.RulesOn` at the
sources, placement, middle frames, slot systems, composite tables and desk marks of `D`). -/
def StagePlan.RulesWith {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n)
    (register : (StageAt e → FI) → (StageAt e → ℕ) → (StageAt e → ℝ) →
      (StageAt e → ℝ) → (StageAt e → ℝ) → Prop) : Prop :=
  D.sources.RulesOn D.placement D.middle D.slotSystems D.T D.m n a register

/-- Forget the register witness once the particular stage rules are proved. -/
def StagePlan.Rules {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n) : Prop :=
  D.RulesWith (fun _ _ _ _ _ => True)

open SeedBridge

variable {L : Type} [Field L] [CharZero L] [Algebra k L]
    [Algebra L ℂ] [Algebra k ℂ] [IsScalarTower k L ℂ]
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) L]
    [IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra.IsAlgebraic (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra k K] [Algebra K L]
    [overK : IsScalarTower K L ℂ] [algK : Algebra.IsAlgebraic K L]
    [constK : IsScalarTower k K ℂ]
    [chartK : IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) K]
    [chartL : IsScalarTower (MvPolynomial (Fin f.π.a) U.C.R) K L]
    {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin f.π.a) U.C.R) L)}
    {A : SectorInputs U hh hinj}

include overK algK constK chartK chartL in
/-- **Goal 1: the rules at one stage** (reserved: logbound-helper-3, who assembles it from its
owners). For the plan of a stage order `w` of the shared source at the stage `a` whose own
display has the jet equation and the rank tests (`w.OriginalAt`, needed for the calibration at
the original reference; worker-3 #5678, oai-miner #580451), the rules hold at the stage:
* the register calibration: worker-3 (`StageOrder.prefix_at`);
* `menu`, `floor`, `probe`: worker-3 (#5360, #5429);
* `Ru.ordOk` and the ordinary banks: logbound-helper-2 and section-worker-2;
* `Ru.hOk` and the H banks: worker-1 and section-worker-3, with the H diagram of `D.middle`
  (section-worker's `PlanArrows`, #5332) and the trace with `ModelCert.CompactAt`;
* `Ru.ξc`, `Ru.V₀`: free for the H reduction;
* `run`: worker-2, who may use the chart and the reading property.
Once the choices are one definition, it splits into `ordinary`, `hbanks` and `run`. -/
theorem calibrated_rules {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (O : MarkedOrigin A) (integral : A.A.Calibrated A.abVar)
    (a₀ : U.At 0) (one : ∀ j, evaluate a₀.χ (U.t.values 0) (U.z j) = 1)
    (hε : 0 < ε)
    (w : StageOrder (U := U) (K := K) (algebraMap k ℂ) ε O.tests O.source O.closed a n)
    (original : w.OriginalAt) :
    w.toPlan.RulesWith w.IssuedPrefix := by
  sorry

include overK algK constK chartK chartL in
set_option maxHeartbeats 400000 in
/-- Apply the rules for the actual register and keep all the priced data. -/
theorem stage_rules {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (O : MarkedOrigin A) (integral : A.A.Calibrated A.abVar)
    (a₀ : U.At 0) (one : ∀ j, evaluate a₀.χ (U.t.values 0) (U.z j) = 1)
    (hε : 0 < ε)
    (D : StagePlan (algebraMap k ℂ) ε (d := initialDesk O.D) (Bt := O.tests)
      (U := U) (K := K) a n) (hD : OriginalPlanOK O.source O.closed D) :
    D.Rules := by
  obtain ⟨w, rfl, original⟩ := hD
  intro r hr R C keep tours readings inhabited u₀
  obtain ⟨base, P, energy, bound, extra, Ru, menu, floor, probe, ok, -⟩ :=
    calibrated_rules O integral a₀ one hε w original r hr R C keep tours readings u₀
  exact ⟨base, P, energy, bound, extra, Ru, menu, floor, probe, ok, trivial⟩

set_option maxHeartbeats 400000 in
/-- The actual plan at this degree and order. Algebraicity passes from
the field of the marked source to the fraction field of the chart.
All stages use the same generators and the same initial desk. -/
theorem stage_plan (O : MarkedOrigin A) (a₀ : U.At 0)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) (hε : 0 < ε)
    (a : StageAt e) :
    ∃ D : StagePlan (algebraMap k ℂ) ε (d := initialDesk O.D) (Bt := O.tests)
      (U := U) (K := K) a n, OriginalPlanOK O.source O.closed D := by
  refine original_plan_ok O.offers O.closed O.fixed (fun w => (O.alg w).restrictScalars K) ?_ a₀ n
    hε a
  rw [← IsScalarTower.algebraMap_eq k _ K, ← IsScalarTower.algebraMap_eq k K ℂ]

set_option maxHeartbeats 400000 in
/-- **`gate_lists` from plan data with their rules at every stage.** At each stage `a`,
worker-3's `with_tables` gives the translated graph, the realization retaining the composite
records, the arc chart and the reading property on the plan data; their rules give
`SeedGateInputsAt` for `good := ModelCert.CompactAt` (`seed_gate_inputs_of_stage_rules`), so the
tasks hold at `a` (`seed_gate_tasks_at`). `Certificates.target_of_stages` assembles the
stages. -/
theorem target_of_plan_rules
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (h : ∀ a : StageAt e,
      ∃ D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n, D.Rules) :
    Target l := by
  let := e.g.number
  let := e.g.arch
  refine Certificates.target_of_stages e fun a => ?_
  obtain ⟨D, hD⟩ := h a
  exact D.sources.tasks_of_rulesOn D.placement D.middle D.slotSystems D.T D.m n D.unit.down
    D.fibre.down D.δ (Horizontal.placement_spec _ _ _ _) D.desk.down.1 (fun _ => ⟨none⟩)
    D.nonempty_vertex hD

include overK algK constK chartK chartL in
/-- Apply the prefix once, then take its own marked plan at each stage. -/
theorem target_of_stage_goals (e : Setup l) (A : SectorInputs U hh hinj)
    (integral : A.A.Calibrated A.abVar)
    (a₀ : U.At 0) (one : ∀ j, evaluate a₀.χ (U.t.values 0) (U.z j) = 1)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) (hε : 0 < ε) :
    Target l := by
  obtain ⟨O⟩ := A.origin n.pos
  exact target_of_plan_rules (d := initialDesk O.D) (Bt := O.tests)
    (K := K) (U := U) (e := e) (σ := algebraMap k ℂ) (ε := ε) n fun a =>
    (stage_plan O a₀ n hε a).imp fun D hD => stage_rules O integral a₀ one hε D hD

end OnStage

end
end SectionConjecture.LogBound.TorusSelection.Coverage
