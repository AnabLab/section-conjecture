import SectionConjecture.LogBound.TorusSelection.GateCertificates

/-!
# `gate_lists` stage by stage

In the order of choices for `gate_lists` (oai-miner, on #5329) the setup `e` is fixed outside,
and everything else comes after one stage `a : StageAt e`, that is after `d` and `R₀`: the
displays, the middle systems, the seeds, the joint graph, the translation, the field and the
chart, and the rules, all before `Local` and the model. So the certificates may depend on the
stage. `Coverage.assemble` takes one `K : Certificates e`; here it is the diagonal of a family.

* `Certificates.TasksAt K a`: the seven inputs of `assemble` at the one stage `a`.
* `Certificates.diagonal K` reads every certificate at the stage `a` from `K a`.
  `assemble_diagonal` and `target_of_stages` prove `Target l` from `TasksAt` at every stage.
* `seedCertificatesWith` is `seedCertificates` with a condition `good` on the model
  certificates (for example worker-1's `ModelCert.CompactAt`); `seed_tasks_at` proves its
  `TasksAt a` from the opens, the budget, `make` and `run` at `a`. `run` may use the chart.
* `SeedGateInputsAt` is `SeedGateInputs` at one stage, for one choice of rules `Ru`, with the
  opens for `good` and the chart in `run`; `seed_gate_tasks_at` gives `TasksAt a` from
  `SeedGateInputsAt`, with `make` from `seed_make_at` (`seed_make` at one stage).

So `Target l` follows once, for every stage `a`, there are seed data, a condition `good` and
rules `Ru` with `SeedGateInputsAt` at `a` (`target_of_stages` with `seed_gate_tasks_at`).
`gate_lists_of_seeds` and `SeedGateInputs` (all stages over one choice) stay until nothing
uses them.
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

namespace Certificates

section Stage

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

/-- **The seven tasks at one stage.** The inputs of `Coverage.assemble` for the one stage `a`:
a register on the chart, `Local` on the chart, a model on every permitted shrinking family,
prices, packets, the matching and the experiment. A conjunction, not a structure, so that the
`.olean` does not carry one theorem per field with the whole parameter list. -/
def TasksAt (K : Certificates e) (a : StageAt e) : Prop :=
  (∃ u, K.chart a u) ∧
  (∀ u : RegisterAt a, K.chart a u → Local u K.site) ∧
  (∀ {u : RegisterAt a} (z : LocalAt u), K.site z → Opens z K.model) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z), K.model q → ∃ v, K.prices q v) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z) (v : BudgetAt z),
    K.prices q v → Packets q v K.blocks) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
    (b : SequenceAt q v), K.Issued b → ∃ φ : Rule b, K.realized b φ) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
    (b : SequenceAt q v) (φ : Rule b), K.receiver b φ → Trials b φ)

/-- **The diagonal of a family of certificates.** At the stage `a`, every certificate is that
of `K a`. -/
def diagonal (K : StageAt e → Certificates e) : Certificates e where
  chart a u := (K a).chart a u
  site := fun {a} {_} z => (K a).site z
  model := fun {a} {_} {_} q => (K a).model q
  prices := fun {a} {_} {_} q v => (K a).prices q v
  blocks := fun {a} {_} {_} {_} {_} b => (K a).blocks b
  accepted := fun {a} {_} {_} {_} {_} b φ R => (K a).accepted b φ R

omit [IsAlgClosed k] in
/-- An issued sequence of the diagonal at the stage `a` is one of `K a`. -/
theorem diagonal_issued {K : StageAt e → Certificates e} {a : StageAt e} {u : RegisterAt a}
    {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z} {b : SequenceAt q v}
    (h : (diagonal K).Issued b) : (K a).Issued b :=
  ⟨h.chart, h.site, h.model, h.prices, h.blocks, h.frame⟩

end Stage

omit [IsAlgClosed k] in
/-- **`gate_lists` from the tasks at every stage.** For a family `K` of certificates with the
tasks of `K a` at every stage `a`, `Coverage.assemble` applies to the diagonal. -/
theorem assemble_diagonal (e : Setup l) :
    letI := e.g.number
    letI := e.g.arch
    ∀ K : StageAt e → Certificates e, (∀ a, (K a).TasksAt a) → Target l := by
  let := e.g.number
  let := e.g.arch
  intro K h
  refine assemble e (diagonal K) (fun a => (h a).1) ?_ ?_ ?_ ?_ ?_ ?_
  · intro a u hu
    exact (h a).2.1 u hu
  · intro a u z hz
    exact (h a).2.2.1 z hz
  · intro a u z q hq
    exact (h a).2.2.2.1 q hq
  · intro a u z q v hp
    exact (h a).2.2.2.2.1 q v hp
  · intro a u z q v b hb
    exact (h a).2.2.2.2.2.1 b (diagonal_issued hb)
  · intro a u z q v b φ hr
    exact (h a).2.2.2.2.2.2 b φ ⟨diagonal_issued hr.1, hr.2⟩

omit [IsAlgClosed k] in
/-- **`gate_lists` stage by stage.** If at every stage `a` some certificates have their tasks at
`a`, then `Target l`. -/
theorem target_of_stages (e : Setup l) :
    letI := e.g.number
    letI := e.g.arch
    (∀ a : StageAt e, ∃ K : Certificates e, K.TasksAt a) → Target l := by
  let := e.g.number
  let := e.g.arch
  intro h
  choose K hK using h
  exact assemble_diagonal e K hK

end Certificates

variable {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {ε : ℝ}

variable (S : SeedInput B ε) (σ : k →+* ℂ)
  (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
  (Y : SeedSystems S σ) (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
  (C : ArcChart l (fun g : e.Y => g.val)) (R : Y.Realization r)
  (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ)

attribute [local instance] SeedInput.seedFintype SeedInput.endFintype SeedInput.pathFintype
attribute [local instance] Classical.propDecidable

set_option quotPrecheck false in
/-- The level of the site and the menus. -/
local notation "C₁" => (SeedFrames.bottomProduct R.family.frames 1).val

set_option quotPrecheck false in
/-- The packet menus of all seeds. -/
local notation "Mn" => seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val

/-- **The certificates of the seeds, with a condition on the model.** As `seedCertificates`,
except that the model of `q` is a model certificate `m` of `q` with `good m` (for example
`ModelCert.CompactAt`), so that the budget sees it. -/
def seedCertificatesWith [NumberField f.π.F] [Algebra f.π.F ℂ]
    (good : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z},
      ModelCert r C R.lines R.family Mn C₁ q → Prop)
    (price : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z),
      ModelCert r C R.lines R.family Mn C₁ q → BudgetAt z → Prop)
    (ok : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z}, RegisteredDesign q v → Prop) :
    Certificates e :=
  Certificates.withDesigns
    { chart := PrefixChart S σ i Y r C base P energy bound extra
      site := fun z => Nonempty (SeedSite r C R.lines R.family Mn C₁ z)
      model := fun q => ∃ m : ModelCert r C R.lines R.family Mn C₁ q, good m
      prices := fun q v => ∃ m, price q m v
      blocks := RegisteredDesign.issued ok
      accepted := onEvents (seedTests (RegisteredDesign.keep ok)) } ok

set_option maxHeartbeats 400000 in
/-- **The tasks of the seed certificates at one stage.** At the stage `a`, the prefix, `Local`,
the packets and the matching hold for `seedCertificatesWith` as for `seedCertificates`
(`prefix_chart`, `local_task_seed_menus`, `make`, `registered_match`). The remaining inputs are
those at `a`: the opens for `good`, the budget, `make` and `run`, which may use the chart. -/
theorem seed_tasks_at [NumberField f.π.F] [Algebra f.π.F ℂ] [∀ t, Nonempty (S.E t)]
    (hr : S.Translated σ i r)
    (good : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z},
      ModelCert r C R.lines R.family Mn C₁ q → Prop)
    (price : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z),
      ModelCert r C R.lines R.family Mn C₁ q → BudgetAt z → Prop)
    (ok : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z}, RegisteredDesign q v → Prop) (a : StageAt e)
    (hopens : ∀ {u : RegisterAt a} (z : LocalAt u),
      Nonempty (SeedSite r C R.lines R.family Mn C₁ z) →
      Opens z (fun q => ∃ m : ModelCert r C R.lines R.family Mn C₁ q, good m))
    (pay : ∀ {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z),
      (∃ m : ModelCert r C R.lines R.family Mn C₁ q, good m) → ∃ v, ∃ m, price q m v)
    (make : ∀ {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z) (v : BudgetAt z),
      (∃ m, price q m v) → ∃ d : RegisteredDesign q v, ok d)
    (run : ∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z}
      (d : RegisteredDesign q v), PrefixChart S σ i Y r C base P energy bound extra a u →
      ok d → ∀ (φ : Rule d.issue.1) (x : d.issue.1.EventChoices),
        x.Pinned → d.issue.2.tests.Holds x →
        (∀ n i hi ha P C,
          let _ := e.g.place.valuation
          (x.lists q.L z.hv e.g.place e.pair le_rfl n i hi ha P C).Realizes
            (φ n i hi ha P C)) →
        Trials d.issue.1 φ) :
    (seedCertificatesWith S σ i Y r C R base P energy bound extra good price ok).TasksAt a := by
  refine ⟨prefix_chart S σ i Y r C hr ⟨R⟩ base P energy bound extra a, ?_,
    fun z hz => hopens z hz, fun q hq => pay q hq, ?_, ?_, ?_⟩
  · intro u hu
    exact local_task_seed_menus R.lines R.family _
      (SeedFrames.bottomProduct R.family.frames 1).pos (fun _ h => h) a u hu
  · intro u z q v hp
    obtain ⟨d, hd⟩ := make q v hp
    exact RegisteredDesign.packets ok d hd
  · intro u z q v b hb
    exact Certificates.registered_match _ ok b hb
  · intro u z q v b φ h
    have hc : PrefixChart S σ i Y r C base P energy bound extra a u := h.1.chart
    obtain ⟨d, r', x, hd, eq, pin, tests, realized⟩ := Certificates.registered_receiver _ ok h
    have eb : d.issue.1 = b := congrArg Sigma.fst eq
    subst b
    have er : d.issue.2 = r' := eq_of_heq (Sigma.mk.inj eq).2
    subst r'
    exact run d hc hd φ x pin tests realized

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

set_option maxHeartbeats 400000 in
/-- **The remaining inputs of `gate_lists` at one stage** on the seed data, for the condition
`good` on the model certificates and the rules `Ru` (`price := seedPrice Ru`,
`ok := seedOk Ru`), in this order:
* `opens`: a model certificate with `good` on every permitted shrinking family of the site;
* `pay`: admitted price inputs at every model with `good` (the budget);
* `extra`: the extra stage condition of the rules, eventually true for admitted inputs;
* `coefficients`, `lift`: one coefficient embedding `χ₀` and one lift `u₀` of the origin;
* `ordinary`, `hbanks`: the ordinary banks and both H banks with their slices;
* `pair`: the lift pairing of every packet;
* `run`: the trials on the registered designs satisfying `seedOk Ru`, on the chart.

All at the stage `a`; one conjunction, not a structure, as `SeedGateInputs`. -/
def SeedGateInputsAt [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (good : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z},
      ModelCert r C R.lines R.family Mn C₁ q → Prop)
    (Ru : SeedRules r C R.lines R.family Mn) (a : StageAt e) : Prop :=
  (∀ {u : RegisterAt a} (z : LocalAt u),
    Nonempty (SeedSite r C R.lines R.family Mn C₁ z) →
    Opens z (fun q => ∃ m : ModelCert r C R.lines R.family Mn C₁ q, good m)) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z),
    (∃ m : ModelCert r C R.lines R.family Mn C₁ q, good m) → ∃ v, ∃ m, seedPrice Ru q m v) ∧
  (∀ {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert), Ru.inputs m ins → ∀ j, ∀ᶠ i in atTop, Ru.extra m ins j i) ∧
  (Nonempty (k →+* qbar)) ∧
  (Nonempty (Sol r.P.zeroPoint (r.P.Cover B.ring))) ∧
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
  (∀ {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z) j i
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (hdv : ∀ l, IsUnit ((Ce l).g.q (a.r.level i) r.P.d)),
    Nonempty (PacketPairing P Ce hdv)) ∧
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
/-- **The tasks at one stage from the seed rules.** With `ok := seedOk Ru` and
`price := seedPrice Ru`, `make` at `a` is `seed_make_at`. So the tasks of
`seedCertificatesWith` at `a` follow from `SeedGateInputsAt` at `a`, given nonempty seeds and
endpoints and the instances of the translated cover. With `Certificates.target_of_stages`,
`Target l` follows once there are such data at every stage. -/
theorem seed_gate_tasks_at [NumberField f.π.F] [Algebra f.π.F ℂ] [∀ t, Nonempty (S.E t)]
    [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (hr : S.Translated σ i r)
    (good : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z},
      ModelCert r C R.lines R.family Mn C₁ q → Prop)
    (Ru : SeedRules r C R.lines R.family Mn) (a : StageAt e)
    (h : SeedGateInputsAt S σ i Y r C R base P energy bound extra good Ru a) :
    (seedCertificatesWith S σ i Y r C R base P energy bound extra good (seedPrice Ru)
      (seedOk Ru)).TasksAt a := by
  obtain ⟨hopens, pay, hextra, ⟨χ₀⟩, ⟨u₀⟩, ordinary, hbanks, pair, run⟩ := h
  exact seed_tasks_at S σ i Y r C R base P energy bound extra hr good (seedPrice Ru)
    (seedOk Ru) a hopens pay
    (fun q v ⟨m, hm⟩ =>
      seed_make_at Ru a hextra χ₀ u₀ ordinary hbanks pair q m v hm)
    run

end SeedRules

end
end SectionConjecture.LogBound.TorusSelection.Coverage
