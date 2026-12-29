import SectionConjecture.LogBound.TorusSelection.GateCertificates
import SectionConjecture.LogBound.TorusSelection.PriceWithInk
import SectionConjecture.LogBound.TorusSelection.JointNonempty
import SectionConjecture.LogBound.TorusSelection.PointedSource

/-!
# The open inputs of `gate_lists` on the seed source

Reduction for the finish line (part of #2120; section-manager #538763 and #541551, board
#538415). `gate_lists_on_spread` (GateCertificates) proves `Target l` from the inputs
`SeedGateInputs` for some rules `Ru`. Here those inputs are proved or stated as goals, on the
realization of `Horizontal.Sources.on_spread`:

* `pay` and `extra` follow from worker-3's priced menus (`ModelCert.price_with_ink`,
  `ModelCert.PricedMenu.discs`, #5293) for rules whose admitted inputs are the priced menus
  (`PricedRules`);
* `coefficients` is `nonempty_coefficients`, `lift` is `SeedInput.nonempty_lift`, and the
  seeds and endpoints are nonempty by `SeedSpread.nonempty_ends` and
  `SeedInput.nonempty_withDesks_of_seed`;
* `pair` is proved (`seed_packet_pairing`);
* the rules themselves with `ordinary`, `hbanks` and `run` are one goal,
  `seed_rules_on_spread` (reserved), while the records `ordOk`, `hOk`, the embedding `ξc`, the
  field `V₀` and the menus are not fixed yet. Once they are one definition, it splits into
  three goals.

The seed data at the refined desk are one record, `DeskSeeds` (from the seed source,
`nonempty_deskSeeds`), so that further entries of the seed source change only that structure.
The glue from the seed source is one goal, `seed_source_sources` (reserved), which also chooses
the centre. `target_of_desk` proves `Target l` from the two goals and the inputs of the seed
source.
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

set_option maxHeartbeats 400000 in
/-- **Rules priced by the menus** (worker-3, #539174): the admitted inputs of a model are the
priced menus at its `menu`, `floor` and `probe`, and the extra stage condition is that the
inputs lie in the seed discs of the model. -/
def PricedRules
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (Ru : SeedRules r C R.lines R.family Mn) (menu : MenuChoice (r := r) (C := C) (R := R))
    (floor : FloorChoice (r := r) (C := C) (R := R) menu)
    (probe : ProbeChoice (r := r) (C := C) (R := R)) : Prop :=
  (∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert), Ru.inputs m ins ↔ m.PricedMenu (menu m) (floor m) (probe m) ins) ∧
  ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert) (j i : ℕ), Ru.extra m ins j i ↔ ins.InDiscs m.seed_discs.choose i

set_option maxHeartbeats 400000 in
/-- **The banks and the trials of the rules** `Ru`: the inputs `ordinary`, `hbanks` and `run`
of `SeedGateInputs`, in this order. They depend on what the producers of the banks record
(`Ru.ordOk`, `Ru.hOk`). -/
def SeedRuleBanks
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (Ru : SeedRules r C R.lines R.family Mn) : Prop :=
  (∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert), Ru.inputs m ins →
    OrdinaryBanks m.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      Ru.ξc Ru.lifts (Ru.extra m ins) (Ru.ordOk m ins)) ∧
  (∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert), Ru.inputs m ins →
    HBanks m.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      Ru.ξc Ru.lifts ins.r₀ Ru.V₀ (Ru.extra m ins) (Ru.hOk m ins)) ∧
  (∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
    {q : WorkingAt z} {v : BudgetAt z} (d : RegisteredDesign q v),
    seedOk Ru d → ∀ (φ : Rule d.issue.1) (x : d.issue.1.EventChoices),
      x.Pinned → d.issue.2.tests.Holds x →
      (∀ n i hi ha P C,
        let _ := e.g.place.valuation
        (x.lists q.L z.hv e.g.place e.pair le_rfl n i hi ha P C).Realizes
          (φ n i hi ha P C)) →
      Trials d.issue.1 φ)

set_option maxHeartbeats 400000 in
/-- **`pay` for priced rules.** Every model has a priced menu input at some budget
(`ModelCert.price_with_ink`), and it is admitted. -/
theorem seed_pay
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (Ru : SeedRules r C R.lines R.family Mn) {menu : MenuChoice (r := r) (C := C) (R := R)}
    {floor : FloorChoice (r := r) (C := C) (R := R) menu}
    {probe : ProbeChoice (r := r) (C := C) (R := R)}
    (h : PricedRules (r := r) (C := C) (R := R) Ru menu floor probe) :
    (seedCertificates S σ i Y r C R base P energy bound extra (seedPrice Ru)
    (seedOk Ru)).budgetTask := by
  intro a u z q hm
  obtain ⟨m⟩ := hm
  obtain ⟨v, st, tf, cert, ins, hin⟩ := m.price_with_ink (menu m) (floor m) (probe m)
  exact ⟨v, m, st, tf, cert, ins, (h.1 m ins).2 hin⟩

set_option maxHeartbeats 400000 in
/-- **`extra` for priced rules**: admitted inputs lie in the seed discs from some stage on
(`ModelCert.PricedMenu.discs`). -/
theorem seed_extra
    [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (Ru : SeedRules r C R.lines R.family Mn) {menu : MenuChoice (r := r) (C := C) (R := R)}
    {floor : FloorChoice (r := r) (C := C) (R := R) menu}
    {probe : ProbeChoice (r := r) (C := C) (R := R)}
    (h : PricedRules (r := r) (C := C) (R := R) Ru menu floor probe) :
    ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert), Ru.inputs m ins → ∀ j, ∀ᶠ i in atTop, Ru.extra m ins j i :=
  by
  intro a u z q v m st tf cert ins hin j
  exact (ModelCert.PricedMenu.discs (h := (h.1 m ins).1 hin)).mono fun i hi =>
    (h.2 m ins j i).2 hi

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

end SeedRules

section OnSpread

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {Pd : MarkedSystems.Desk K₀ → Prop}
  {ι : Type} [Finite ι] {d Ed : Subtype Pd} {Nd : Ordinary.Generators d}
  {Bt : Ordinary.Tests Nd}

/-- **The seed data at the refined desk** for the live plan `s`, as one record: the centre `B`
on a finite extension of `K`, with a point in its fibre and the unit coordinate `n`, the seed
spread `S` with the slots `occ` of the requests of `s`, the carriers, the central desk
evaluation `δ` and the desk marks `m`, with the conditions of the seed source
(`ordinary_seed_at_desk`). Further entries of the seed source (the composite line of each
moving code, oai-miner #544567, worker-3) change only this structure. The propositional fields
are wrapped in `PLift` so that their projections are definitions. -/
structure DeskSeeds (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed) where
  /-- The field of the centre. -/
  L : Type
  [field : Field L]
  [algebra : Algebra K L]
  /-- The centre. -/
  B : Centre U (2 * p) K L
  /-- A point in the fibre of the centre. -/
  fibre : PLift (Nonempty B.Fibre)
  /-- The coordinate `n` minus one is a unit on the centre. -/
  unit : PLift (IsUnit ((B.chart.y n).val - 1))
  /-- The seed spread. -/
  S : SeedSpread B σ
  /-- The returns of the spread are the slots of the requests of `s`. -/
  occ : S.Λ ≃ Σ c, (Ordinary.requests.{0, 0} s.plan s.allowed c).Slot
  /-- Each seed carries the paired system of the request of its return. -/
  carr : ∀ x, S.Carrying (S.kind x)
    ((Ordinary.requests.{0, 0} s.plan s.allowed (occ x).1).ask (occ x).2)
  /-- The central desk evaluation. -/
  δ : Ed.1.A →+* B.ring
  /-- The desk marks of the fibre points. -/
  m : B.Fibre → (Ed.1 : Hall).Mark
  /-- The actual paths and markings of the seeds (`SeedSpread.Marked`). -/
  marked : PLift (letI : TopologicalSpace B.Fibre := ⊥
    ∃ (A : S.Actual) (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
      (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j)
        ((Ordinary.requests.{0, 0} s.plan s.allowed (occ x).1).ask (occ x).2).Y.V
        (carr x).left (carr x).right),
      S.Marked A (fun x => (Ordinary.requests.{0, 0} s.plan s.allowed (occ x).1).ask (occ x).2)
        carr mk diag)
  /-- The central comparison with the requests (`SeedSpread.Central`). -/
  central : PLift (S.Central
    (fun x => (Ordinary.requests.{0, 0} s.plan s.allowed (occ x).1).ask (occ x).2) carr δ)
  /-- The desk marks (`SeedBase.DeskMarked`). -/
  desk : PLift (S.DeskMarked
    (fun x => (Ordinary.requests.{0, 0} s.plan s.allowed (occ x).1).ask (occ x).2) carr δ m)

attribute [instance] DeskSeeds.field DeskSeeds.algebra


set_option maxHeartbeats 400000 in
/-- **Goal: the seed rules with their banks and trials**, on the realization of `on_spread`
for the seed data `Dk` (reserved: logbound-helper-3, who assembles it from its owners). Rules
priced by the menus (`PricedRules`) whose banks and trials hold (`SeedRuleBanks`):
* `menu`, `floor`, `probe`: worker-3;
* `Ru.ordOk` and the ordinary banks: logbound-helper-2, with the panel-from-issue form of the
  schedule agreements (section-manager #539122), and section-worker-2;
* `Ru.hOk` and the H banks: worker-1 and section-worker-3;
* `Ru.ξc` and `Ru.V₀`: free for the H reduction (section-worker-3, #541624); worker-1 decides
  whether its cusp ticket must lie over `ξc` and whether the H labels need a particular field;
* `run`, the trials on the registered designs: worker-2, who may use the reading property
  `hreads` of `on_spread`.
One goal while these choices are open (section-manager #541551), since for choices nobody has
fixed the three inputs could be false. Once the choices are one definition, it splits into
`ordinary`, `hbanks` and `run`. What the owners need of the seeds is added to `DeskSeeds`.

**Open point** (section-manager #542229): the goal is stated for every family `A` of horizontal
sources. section-worker (#543027): the H arrows need the middle frames `planFrames a` over
`s.plan.Node ⊕ Unit` as further factors of the joint input (`systemsWith`, `exists_jointWith`,
draft #5332). Once that lands, this goal moves to that realization, with the plan data as
hypotheses. -/
theorem seed_rules_on_spread (A : Horizontal.Sources (Ordinary.admissible d Bt.selection) Ed ι)
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    {s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed}
    (Dk : DeskSeeds (U := U) (K := K) (σ := σ) n s)
    (depth : Dk.S.Seed → ℕ)
    (boxes : ∀ t, PathBoxes (Dk.S.routes t).path (Dk.S.routes t).patches ε (depth t + 2)) :
    let input := (Dk.S.input depth boxes).withDesks (Horizontal.atDesk σ Ed.1 Dk.δ) ι
    let place := Horizontal.placement (J := Ed.1) Dk.δ Dk.fibre.down.some
      (Ed.1.loc (Dk.m Dk.fibre.down.some)) (Dk.desk.down.1 _)
    let baseSystems := Dk.S.systems depth boxes
    ∀ r : input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ, input.Translated σ n r →
    ∀ (R : (A.systems place baseSystems).Realization r) (C : ArcChart l (fun g : e.Y => g.val)),
    (∀ g : k ≃+* k, A.Fixed place baseSystems R g →
      ∃ φ : ℂ ≃+* ℂ, φ.toRingHom.comp σ = σ.comp g.toRingHom ∧
        A.Reads place baseSystems R g Dk.m φ) →
    ∀ [∀ t, Nonempty (input.E t)] [Nonempty input.Seed]
      (u₀ : Sol r.P.zeroPoint (r.P.Cover Dk.B.ring)),
    letI := e.g.number
    letI := e.g.arch
    letI : IsDomain Dk.B.ring := Dk.B.M.domain
    letI := r.P.finite Dk.B.ring
    letI := r.P.etale Dk.B.ring
    letI := TraceCharts.free_cover r
    letI : Nontrivial (r.P.Cover Dk.B.ring) := u₀.toRingHom.domain_nontrivial
    ∃ (Ru : SeedRules r C R.lines R.family
        (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val))
      (menu : MenuChoice (r := r) (C := C) (R := R))
      (floor : FloorChoice (r := r) (C := C) (R := R) menu)
      (probe : ProbeChoice (r := r) (C := C) (R := R)),
      PricedRules (r := r) (C := C) (R := R) Ru menu floor probe ∧
        SeedRuleBanks (r := r) (C := C) (R := R) Ru := by
  sorry

omit [Tangent.Current] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- A slot of the requests gives a seed: the kind of its return (`occ` as in
`ordinary_seed_at_desk`). For the seed part of `seed_source_sources`. -/
theorem SeedSpread.nonempty_seed_of_slot (S : SeedSpread B σ) {T : Type} (occ : S.Λ ≃ T)
    (x : T) : Nonempty S.Seed :=
  ⟨S.kind (occ.symm x)⟩

variable [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]

set_option maxHeartbeats 400000 in
/-- The seed source gives the seed data at the refined desk (`ordinary_seed_at_desk`, with no
further units). -/
theorem nonempty_deskSeeds [Algebra K ℂ] (alg : ∀ w : K₀, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (a : U.At 0) (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed) :
    Nonempty (DeskSeeds (U := U) (K := K) (σ := σ) n s) := by
  obtain ⟨_, _, _, -, -, -, h⟩ := ordinary_seed_at_desk (Ed := Ed) (Bt := Bt) alg he
  obtain ⟨L, _, _, _, _, B, hB, -, hi, S, A, occ, carr, δ, mk, diag, m, -, -, -, marked, central,
    desk⟩ := h a one n s ∅ (fun _ h => absurd h (Finset.notMem_empty _))
  exact ⟨⟨L, B, ⟨hB⟩, ⟨hi⟩, S, occ, carr, δ, m, ⟨A, mk, diag, marked⟩, ⟨central⟩, ⟨desk⟩⟩⟩

set_option maxHeartbeats 400000 in
/-- **Goal (e): the seed data, the horizontal sources and a seed at the refined desk**
(reserved: logbound-helper-3). From the inputs of the seed source: seed data `Dk` for the live
plan `s` (`DeskSeeds`), a finite family of horizontal sources on the same desk and condition,
and either a seed of `Dk.S` or a horizontal copy, so that the joint input of `on_spread` has a
seed. The choice of the centre stays inside this goal, so that it can follow the towers chosen
per order (worker-3, section-manager #544076); `nonempty_deskSeeds` gives seed data from the
present seed source. Nothing on main builds `Horizontal.Sources` yet.

**Open point** (section-manager #542229): do not prove this with `ι = Empty`. section-worker
(#543027): the H arrows need further factors (the middle frames over `s.plan.Node ⊕ Unit`,
draft #5332), and their output factor is then a seed of the joint input. Without them the seed
comes from a slot of a request of `s` (`SeedSpread.nonempty_seed_of_slot`), a property of `s`:
a live plan whose inputs are all units has no slots. -/
theorem seed_source_sources [Algebra K ℂ] (alg : ∀ w : K₀, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (a : U.At 0) (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed) :
    ∃ (Dk : DeskSeeds (U := U) (K := K) (σ := σ) n s) (ι : Type) (_ : Finite ι),
      Nonempty (Horizontal.Sources (Ordinary.admissible d Bt.selection) Ed ι) ∧
        (Nonempty Dk.S.Seed ∨ Nonempty ι) := by
  sorry

include base P energy bound extra in
set_option maxHeartbeats 400000 in
/-- **`gate_lists` from the seed source** on the field of the refined desk, from the goals
`seed_source_sources` and `seed_rules_on_spread`. The seed data give the inputs of
`gate_lists_on_spread` (the first condition of `DeskMarked` is the evaluation of the marks, and
the parameter of the path boxes is `1`). The endpoints, lift and coefficients are nonempty
(`JointNonempty`), and so are the seeds of the joint input. The inputs of
`gate_lists_on_spread` are those of the goals, with `pay` and `extra` from the priced menus. -/
theorem target_of_desk [Algebra K ℂ] (alg : ∀ w : K₀, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ)
    (a : U.At 0) (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed) : Target l := by
  obtain ⟨Dk, ι, _, ⟨A⟩, hseed⟩ := seed_source_sources alg he a one n s
  obtain ⟨depth, boxes, r, hr, R, C, hreads, h⟩ := gate_lists_on_spread (σ := σ) (ε := 1)
    (base := base) (P := P) (energy := energy) (bound := bound) (extra := extra) A Dk.S
    Dk.unit.down Dk.fibre.down one_pos Dk.δ Dk.m Dk.desk.down.1
  have := Dk.S.nonempty_ends depth boxes (Horizontal.atDesk σ Ed.1 Dk.δ) ι
  have : Nonempty ((Dk.S.input depth boxes).withDesks (Horizontal.atDesk σ Ed.1 Dk.δ) ι).Seed := by
    rcases hseed with hs | hs
    · have : Nonempty (Dk.S.input depth boxes).Seed := hs
      exact SeedInput.nonempty_withDesks_of_seed _ _ ι
    · exact SeedInput.nonempty_withDesks_of_copy _ _ ι
  obtain ⟨u₀⟩ := SeedInput.nonempty_lift _ r Dk.fibre.down
  obtain ⟨Ru, menu, floor, probe, hpr, ho, hh, hrun⟩ :=
    seed_rules_on_spread A Dk depth boxes r hr R C hreads u₀
  let := e.g.number
  let := e.g.arch
  let : IsDomain Dk.B.ring := Dk.B.M.domain
  let := r.P.finite Dk.B.ring
  let := r.P.etale Dk.B.ring
  let := TraceCharts.free_cover r
  let : Nontrivial (r.P.Cover Dk.B.ring) := u₀.toRingHom.domain_nontrivial
  exact h u₀ Ru ⟨seed_pay (r := r) (C := C) (R := R) (i := n) (base := base) (P := P)
    (energy := energy) (bound := bound) (extra := extra) Ru hpr,
    seed_extra (r := r) (C := C) (R := R) Ru hpr, nonempty_coefficients, ⟨u₀⟩, ho, hh,
    seed_packet_pairing (r := r), hrun⟩

end OnSpread

end
end SectionConjecture.LogBound.TorusSelection.Coverage
