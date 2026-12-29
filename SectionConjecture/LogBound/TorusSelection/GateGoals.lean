import SectionConjecture.LogBound.TorusSelection.GateStages
import SectionConjecture.LogBound.TorusSelection.PriceWithInk
import SectionConjecture.LogBound.TorusSelection.JointNonempty
import SectionConjecture.LogBound.TorusSelection.JointPlacement
import SectionConjecture.LogBound.TorusSelection.CodeDisplay
import SectionConjecture.LogBound.TorusSelection.ShadowPlans
import SectionConjecture.LogBound.TorusSelection.TraceNeighbourhood

/-!
# The open inputs of `gate_lists`, stage by stage

Reduction for the finish line (part of #2120). In the order of choices decided on #5329, the
setup `e` is fixed and everything else comes after one stage `a`: the displays, the middle
systems, the seeds, the joint graph, the translation, the field and the chart, and the rules,
all before `Local` and the model. `Certificates.target_of_stages` and `seed_gate_tasks_at`
(`GateStages`, #5463) prove `Target l` from `SeedGateInputsAt` at every stage. Here:

* `StagePlan σ ε a n` records the plan data at the stage `a` (section-manager #542427);
* goal 2, `stage_plan` (reserved), gives plan data at every stage from the seed source;
* goal 1, `stage_rules` (reserved), gives rules priced by the menus with their banks and trials
  at `a` (`StageRules`) on the realization of worker-3's `with_tables` for those data;
* `seed_gate_inputs_of_stage_rules` gives `SeedGateInputsAt` from `StageRules`, with
  `good := ModelCert.CompactAt`: the opens from `SeedSite.opens_compact` (#5371), `pay` from
  `ModelCert.price_with_ink`, the pairings from `seed_packet_pairing`;
* `target_of_stage_plans` proves `Target l` from plan data at every stage.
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
* `extra`: the extra stage condition puts the inputs in the seed discs of the model (relaxed
  form, worker-1 #544182), and it holds eventually for admitted inputs;
* `ordinary`, `hbanks`: the ordinary banks and both H banks with their slices, for what their
  producers record (`Ru.ordOk`, `Ru.hOk`);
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
    (ins : PriceInputs q cert), Ru.inputs m ins →
    OrdinaryBanks m.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      Ru.ξc Ru.lifts (Ru.extra m ins) (Ru.ordOk m ins)) ∧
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
  obtain ⟨hin, -, hextra, ordinary, hbanks, run⟩ := h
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
/-- Every seed of a joint input with desk copies has an endpoint: the vertex of a copy, or the
added endpoint of an original seed. -/
theorem SeedInput.nonempty_ends_withDesks (S : SeedInput B ε) (H : Horizontal B) (ι : Type)
    [Finite ι] : ∀ t, Nonempty ((S.withDesks H ι).E t) := by
  rintro (_ | _)
  · exact ⟨()⟩
  · exact ⟨none⟩

/-- The request of a slot of the live plans `s`. -/
abbrev slotAsk {J : Type} {Ed : Subtype Pd}
    (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    (x : Σ j, Σ c, (Ordinary.requests.{0, 0} (s j).plan (s j).allowed c).Slot) :=
  (Ordinary.requests.{0, 0} (s x.1).plan (s x.1).allowed x.2.1).ask x.2.2

variable (σ ε) in
/-- **The plan data at one stage** `a` (section-manager #542427 and #543861, oai-miner's order of
choices): everything chosen after the stage and before `Local` and the model, as one record.
Goal 2 (`stage_plan`) produces it; goal 1 (`stage_rules`) takes it.
* the refined desk `Ed` and the live plans `s` on it;
* the common generic point `B₀` with `δ₀`, `e₁`, `hz`, and the centre `B` of the descent with
  `δ`, a point in its fibre and the unit coordinate `n` (`display_section_towers`, worker-3);
* the display towers `plans` with their shadows and sections (`HasSections`) and the
  comparison `cmp` (`display_section_towers`);
* the slot seeds: the spread `S` with the slots `occ` of the requests of `s`, the carriers, the
  desk marks `m` and their conditions (`display_section_towers`), with path boxes;
* the composites: code seeds `D₀` on the centre with displays `G₀` (`atDisplay`,
  `displays_at_centre`) and their tables `T` (`CodeSeed.tables`, worker-3, #5404, #5430);
* the H display at the stage: a central plan `pl` of `s jH` at the flags of degree `a.d` and
  order `a.R₀`, with its columns `cH`; the middle frames are `planFrames cH` (`middle`);
* the displays of the horizontal sources: central plans `dplan` of the `s (ds t)` with their
  columns `cols` (`Horizontal.Sources.ofColumns`, from `marked_sector_displays`);
* the register calibration at the stage: `base₀`, `P₀`, `energy₀`, `bound₀`, `extra₀`, the values
  at `a` of the parameters of `PrefixChart`.
What makes these the data of the shared source is `StagePlanOK`. The propositional fields
are wrapped in `PLift`, so that their projections are definitions. -/
structure StagePlan (a : StageAt e)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) where
  /-- The refined desk. -/
  Ed : Subtype Pd
  /-- The index of the live plans. -/
  J : Type
  [finJ : Finite J]
  /-- The live plans at the refined desk. -/
  s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed
  /-- The field of the common generic point. -/
  K₁ : Type
  [fieldK₁ : Field K₁]
  [algK₁ : Algebra K K₁]
  [finK₁ : FiniteDimensional K K₁]
  /-- The centre of the common generic point. -/
  B₀ : Centre U (2 * p) K (⊤ : IntermediateField K K₁)
  /-- Its desk evaluation. -/
  δ₀ : Ed.1.A →+* B₀.ring
  /-- The complex embedding of `K₁`. -/
  e₁ : K₁ →+* ℂ
  /-- It extends `σ` at the generic point. -/
  hz : PLift (∀ x : k, (e₁.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C x)) = σ x)
  /-- The field of the centre of the descent. -/
  L : IntermediateField K ℂ
  [algL : Algebra K₁ L]
  [towerL : IsScalarTower K K₁ L]
  /-- The centre of the descent. -/
  B : Centre U (2 * p) K L
  /-- Its desk evaluation. -/
  δ : Ed.1.A →+* B.ring
  /-- A point in the fibre of the centre. -/
  fibre : PLift (Nonempty B.Fibre)
  /-- The coordinate `n` minus one is a unit on the centre. -/
  unit : PLift (IsUnit ((B.chart.y n).val - 1))
  /-- The bound of the fees. -/
  M : ℕ
  /-- The display towers of the codes of `s`. -/
  plans : ∀ j, DisplayTower s B₀ δ₀ e₁ hz.down M j
  /-- The fees are bounded by `M`. -/
  fee : PLift (∀ j, (displayAssembly s j).fee ≤ M)
  /-- The towers are shadowed. -/
  shadow : PLift (∀ j, (plans j).Shadowed)
  /-- The towers keep their sections. -/
  sections : PLift (∀ j, (plans j).HasSections)
  /-- The comparison of the towers with the centre. -/
  cmp : TupleOrigin.Comparisons B₀ e₁ (fun j => (plans j).origin) B
  /-- It is the desk evaluation on the desk. -/
  hcmp : PLift (cmp.incl.comp δ₀ = δ)
  /-- The seed spread of the slots. -/
  S : SeedSpread B σ
  /-- The returns of the spread are the slots of the requests of `s`. -/
  occ : S.Λ ≃ Σ j, Σ c, (Ordinary.requests.{0, 0} (s j).plan (s j).allowed c).Slot
  /-- Each seed carries the paired system of the request of its return. -/
  carr : ∀ x, S.Carrying (S.kind x) (slotAsk s (occ x))
  /-- The desk marks of the fibre points. -/
  m : B.Fibre → (Ed.1 : Hall).Mark
  /-- The actual paths and markings of the seeds (`SeedSpread.Marked`). -/
  marked : PLift (letI : TopologicalSpace B.Fibre := ⊥
    ∃ (A : S.Actual) (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
      (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j)
        (slotAsk s (occ x)).Y.V (carr x).left (carr x).right),
      Function.Bijective S.kind ∧ S.Marked A (fun x => slotAsk s (occ x)) carr mk diag)
  /-- The central comparison with the requests (`SeedSpread.Central`). -/
  central : PLift (S.Central (fun x => slotAsk s (occ x)) carr δ)
  /-- The desk marks (`SeedBase.DeskMarked`). -/
  desk : PLift (S.DeskMarked (fun x => slotAsk s (occ x)) carr δ m)
  /-- The depths of the slot seeds. -/
  depth : S.Seed → ℕ
  /-- Their path boxes. -/
  boxes : ∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2)
  /-- The index of the composites (the display codes of `s`). -/
  Λ : Type
  [finΛ : Finite Λ]
  /-- The variation tuples of the composites. -/
  O : Λ → VariationTuple
  /-- The tensor indices of the composites. -/
  I : Λ → Type
  [fintypeI : ∀ j, Fintype (I j)]
  [decI : ∀ j, DecidableEq (I j)]
  /-- The tensors of the composites. -/
  V : ∀ j, TensorPresentation (O j) (I j)
  /-- The precisions of the displays. -/
  N₀ : Λ → ℕ
  /-- The determinants of the displays. -/
  det₀ : Λ → ℕ
  /-- The code seeds on the centre (`atDisplay plans cmp`, pinned by `StagePlanOK`). -/
  D₀ : ∀ j, CodeSeed σ B.spreadChart (V j)
  /-- Their displays (`displays_at_centre`). -/
  G₀ : ∀ j, (D₀ j).Display e (N₀ j) (det₀ j)
  /-- The tables of the composites (`CodeSeed.tables`). -/
  T : (CodeSeed.base D₀).Tables e
  /-- The live plan of the H diagram. -/
  jH : J
  /-- The height of the H display. -/
  h : ℕ
  /-- The flag of the H display, at the degree and order of the stage. -/
  Fl : ModuleFlag K₀ (PeriodFlags.Ix h a.d a.R₀)
  /-- Its panel. -/
  Yp : Panel 2 Ed.1 (PeriodFlags.Ix h a.d a.R₀)
  /-- The central plan of the H display. -/
  pl : Ordinary.CentralPlan (Ordinary.admissible d Bt.selection) Ed Yp Fl (s jH)
  /-- Its columns. -/
  cH : Ordinary.DisplayColumns pl
  /-- The index of the displays of the horizontal sources. -/
  ι : Type
  [finι : Finite ι]
  /-- Their heights. -/
  dh : ι → ℕ
  /-- Their degrees. -/
  dd : ι → ℕ
  /-- Their orders. -/
  dr : ι → ℕ
  /-- Their live plans. -/
  ds : ι → J
  /-- Their panels. -/
  dZ : ∀ t, Panel 2 Ed.1 (PeriodFlags.Ix (dh t) (dd t) (dr t))
  /-- Their flags. -/
  dF : ∀ t, ModuleFlag K₀ (PeriodFlags.Ix (dh t) (dd t) (dr t))
  /-- Their central plans. -/
  dplan : ∀ t, Ordinary.CentralPlan (Ordinary.admissible d Bt.selection) Ed (dZ t) (dF t) (s (ds t))
  /-- Their columns. -/
  cols : ∀ t, Ordinary.DisplayColumns (dplan t)
  /-- The base of the register at the stage (`base a` of `PrefixChart`), from the display. -/
  base₀ : FI
  /-- The budget of the register at the stage (`P a` of `PrefixChart`). -/
  P₀ : ℕ
  /-- The energy at the stage. -/
  energy₀ : ℝ
  /-- The bound at the stage. -/
  bound₀ : ℝ
  /-- The extra term at the stage. -/
  extra₀ : ℝ

attribute [instance] StagePlan.finJ StagePlan.fieldK₁ StagePlan.algK₁ StagePlan.finK₁
  StagePlan.algL StagePlan.towerL StagePlan.finι StagePlan.finΛ StagePlan.fintypeI
  StagePlan.decI

namespace StagePlan

variable {a : StageAt e}
  {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
  (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n)

/-- The horizontal line at the desk. -/
abbrev horizontal : Horizontal D.B := Horizontal.atDesk σ D.Ed.1 D.δ

/-- The placement at the desk, at the first point of the fibre. -/
abbrev placement : D.horizontal.Placement D.Ed.1 :=
  Horizontal.placement D.δ D.fibre.down.some (D.Ed.1.loc (D.m D.fibre.down.some))
    (D.desk.down.1 _)

/-- The horizontal sources of the displays. -/
abbrev sources : Horizontal.Sources (Ordinary.admissible d Bt.selection) D.Ed D.ι :=
  Horizontal.Sources.ofColumns D.cols

/-- The middle frames of the H diagram (`planFrames` of the H display, #5332): one integral
vertex at each vertex of the plan, then the output. -/
abbrev middle : (D.s D.jH).plan.Node ⊕ Unit → SeedFrames D.Ed.1 :=
  Sum.elim (fun x => ((D.s D.jH).plan.nodeVertex
    (fun t ht => Ordinary.onDesk_of_admissible ((D.s D.jH).allowed t ht)) x).frames)
    (fun _ => D.cH.outputVertex.frames)

/-- The slot input. -/
abbrev slots : SeedInput D.B ε := D.S.input D.depth D.boxes

/-- The systems of the slots. -/
abbrev slotSystems : SeedSystems D.slots σ := D.S.systems D.depth D.boxes

/-- The joint input of the stage: slots, composites, and the desk copies of the displays and
the middle systems. -/
abbrev input : SeedInput D.B ε :=
  (D.slots.join (D.T.pinned ε)).withDesks D.horizontal (D.ι ⊕ ((D.s D.jH).plan.Node ⊕ Unit))

/-- The systems of the joint input (`Horizontal.Sources.systemsWith`). -/
abbrev systems : SeedSystems D.input σ :=
  D.sources.systemsWith D.placement D.middle (D.slotSystems.join (D.T.systems ε))

/-- The prefix chart of the stage, with the register calibration of the plan data. -/
abbrev prefixChart (r : D.input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    (C : ArcChart l (fun g : e.Y => g.val)) (u : RegisterAt a) : Prop :=
  PrefixChart D.input σ n D.systems r C (fun _ => D.base₀) (fun _ => D.P₀) (fun _ => D.energy₀)
    (fun _ => D.bound₀) (fun _ => D.extra₀) a u

end StagePlan

/-- **The plan data are those of the shared source** (oai-miner #557574 point 3 and #557586,
section-manager #557574): one explicit predicate, so that both goals speak only about the actual
plan data. Being completed with worker-3, from `marked_sector_displays` and #5430:
* the dependent witness of `marked_sector_displays` for the displays (`Exhibits`,
  `IdentityDisplay`, `JetChart`, the particular `shiftedFlag`, `PreparedTilt.hn`, onto), with
  the actual indices of the displays used and the same `s` and `cH` for H;
* the composites are those of the display codes: `Λ = DisplayCode s`, `D₀ = atDisplay plans cmp`,
  and the conclusion of `CodeSeed.tables` for `T` and `G₀` (names, vertex bijection, records,
  coordinates, readings);
* the register calibration: `base₀`, `P₀`, `energy₀`, `bound₀`, `extra₀` are those of the
  actual display;
* worker-1's common arc order (#5391), as a named hypothesis until its form is there.
For now it says that there is a display. -/
def StagePlanOK {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n) : Prop :=
  Nonempty D.ι

set_option maxHeartbeats 400000 in
/-- **Goal 1: the rules at one stage** (reserved: logbound-helper-3, who assembles it from its
owners). For plan data `D` of the shared source at the stage `a` (`StagePlanOK`), on every
translated graph `r` of its joint input with a realization `R` retaining the composite records
(`KeepsRecord`) and the composite tours on `r.P`, an arc chart `C` and the reading property (all
from `with_tables`), with the register calibration of `D`, there are rules priced by the menus
with their banks and trials at `a` (`StageRules`):
* `menu`, `floor`, `probe`: worker-3 (#5360, #5429);
* `Ru.ordOk` and the ordinary banks: logbound-helper-2 and section-worker-2;
* `Ru.hOk` and the H banks: worker-1 and section-worker-3, with the H diagram of `D.middle`
  (section-worker's `PlanArrows`, #5332) and the trace with `ModelCert.CompactAt`;
* `Ru.ξc`, `Ru.V₀`: free for the H reduction;
* `run`: worker-2, who may use the chart and the reading property.
Once the choices are one definition, it splits into `ordinary`, `hbanks` and `run`. -/
theorem stage_rules {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n) (hD : StagePlanOK D) :
    ∀ r : D.input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ,
    D.input.Translated σ n r →
    ∀ (R : D.systems.Realization r) (C : ArcChart l (fun g : e.Y => g.val)),
    D.T.KeepsRecord (D.sources.desksWith D.placement D.middle) D.slotSystems r R →
    (∀ t, ∃ W : (D.T.D t).OnCover l.sectionAtZero (fun g : e.Y => g.val) σ,
      W.P = r.P ∧ W.w = (D.T.tour t).w) →
    (∀ g : k ≃+* k,
      D.sources.FixedWith D.placement D.middle (D.slotSystems.join (D.T.systems ε)) R g →
      ∃ φ : ℂ ≃+* ℂ, φ.toRingHom.comp σ = σ.comp g.toRingHom ∧
        D.sources.ReadsWith D.placement D.middle (D.slotSystems.join (D.T.systems ε)) R g D.m
          φ) →
    ∀ [Nonempty D.input.Seed] (u₀ : Sol r.P.zeroPoint (r.P.Cover D.B.ring)),
    letI := e.g.number
    letI := e.g.arch
    letI : IsDomain D.B.ring := D.B.M.domain
    letI := r.P.finite D.B.ring
    letI := r.P.etale D.B.ring
    letI := TraceCharts.free_cover r
    letI : Nontrivial (r.P.Cover D.B.ring) := u₀.toRingHom.domain_nontrivial
    ∃ (Ru : SeedRules r C R.lines R.family
        (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val))
      (menu : MenuChoice (r := r) (C := C) (R := R))
      (floor : FloorChoice (r := r) (C := C) (R := R) menu)
      (probe : ProbeChoice (r := r) (C := C) (R := R)),
      StageRules (S := D.input) (σ := σ) (i := n) (Y := D.systems) (r := r) (C := C) (R := R)
        (fun _ => D.base₀) (fun _ => D.P₀) (fun _ => D.energy₀) (fun _ => D.bound₀)
        (fun _ => D.extra₀) Ru menu floor probe a := by
  sorry

set_option maxHeartbeats 400000 in
/-- **Goal 2: the plan data at every stage** (reserved: logbound-helper-3, glue). From the inputs
of the seed source on the centre, for every stage `a` there are plan data `StagePlan` at `a`
of the shared source (`StagePlanOK`):
the live plans and the H display at the degree and order of `a`, the horizontal displays
(`marked_sector_displays`, logbound-helper's pieces I–IV), the display towers with sections, the
centre and the slot seeds (`display_section_towers`), and the composites
(`displays_at_centre`, `CodeSeed.tables`). -/
theorem stage_plan (alg : ∀ w : K₀, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (a₀ : U.At 0) (one : ∀ j, evaluate a₀.χ (U.t.values 0) (U.z j) = 1)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)) (hε : 0 < ε)
    (a : StageAt e) :
    ∃ D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n, StagePlanOK D := by
  sorry

set_option maxHeartbeats 400000 in
/-- **`gate_lists` from the plan data at every stage.** At each stage `a`, worker-3's
`with_tables` gives the translated graph, the realization retaining the composite records, the
arc chart and the reading property on the plan data; goal 1 gives the rules; their inputs at
`a` are `SeedGateInputsAt` for `good := ModelCert.CompactAt`
(`seed_gate_inputs_of_stage_rules`), so the tasks hold at `a` (`seed_gate_tasks_at`).
`Certificates.target_of_stages` assembles the stages. -/
theorem target_of_stage_plans
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (plans : ∀ a : StageAt e,
      ∃ D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n, StagePlanOK D) :
    Target l := by
  let := e.g.number
  let := e.g.arch
  refine Certificates.target_of_stages e fun a => ?_
  obtain ⟨D, hD⟩ := plans a
  obtain ⟨r, hr, R, C, keep, tours, -, hreads⟩ :=
    D.sources.with_tables D.placement D.middle D.slotSystems D.T D.unit.down D.fibre.down D.δ
      (Horizontal.placement_spec _ _ _ _) D.m D.desk.down.1
  have := SeedInput.nonempty_ends_withDesks (D.slots.join (D.T.pinned ε)) D.horizontal
    (D.ι ⊕ ((D.s D.jH).plan.Node ⊕ Unit))
  have : Nonempty D.input.Seed := SeedInput.nonempty_withDesks_of_copy _ _ _
  obtain ⟨u₀⟩ := SeedInput.nonempty_lift _ r D.fibre.down
  obtain ⟨Ru, menu, floor, probe, h⟩ := stage_rules D hD r hr R C keep tours hreads u₀
  let : IsDomain D.B.ring := D.B.M.domain
  let := r.P.finite D.B.ring
  let := r.P.etale D.B.ring
  let := TraceCharts.free_cover r
  let : Nontrivial (r.P.Cover D.B.ring) := u₀.toRingHom.domain_nontrivial
  exact ⟨_, seed_gate_tasks_at _ σ n _ r C R _ _ _ _ _ hr _ Ru a
    (seed_gate_inputs_of_stage_rules _ _ _ _ _ Ru u₀ h)⟩

end OnStage

end
end SectionConjecture.LogBound.TorusSelection.Coverage
