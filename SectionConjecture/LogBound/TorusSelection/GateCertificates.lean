import SectionConjecture.LogBound.TorusSelection.SeedPacketMenus
import SectionConjecture.LogBound.TorusSelection.PrefixCharts
import SectionConjecture.LogBound.TorusSelection.RegisteredDesign
import SectionConjecture.LogBound.TorusSelection.MakeDesign
import SectionConjecture.LogBound.TorusSelection.JointDesks

/-!
# The one family of certificates for `gate_lists`

`Coverage.assemble` proves `Target l` from seven inputs over one `K : Certificates e`. Here is
that `K` for the seeds, and the inputs that are proved already.

The seed data are fixed before the stages (`PrefixChart`): the seed input `S`, its systems `Y`,
one translated cover `r` with a realization `R` of `Y` on it, and one arc chart `C`. The level
of the site and of the menus is `(SeedFrames.bottomProduct R.family.frames 1).val`, the one at
which `SeedSite.receivers` applies.
* `chart` is `PrefixChart` on `r` and `C`.
* `site` is the seed site on `R.lines` and `R.family` with the packet menus of all seeds
  (`seedMenus`).
* `model` is the model certificate of that site.
* `prices q v` says that some model certificate `m` of `q` has price `v` in the sense of the
  owner of the prices: `∃ m, price q m v`, with `price` a parameter here. So `make` sees the
  site `m.site`.
* `blocks` and `accepted` are those of the registered designs for a condition `ok`
  (`Certificates.withDesigns`).

Prefix (`prefix_chart`), Local (`local_task_seed_menus`), Opens (`opens_seeds`), the packets
(`registered_packets`) and the matching (`registered_match`) are proved for this `K`, the packets
from `make`: every price gives a registered design satisfying `ok`. The experiment
(`registered_experiment`) follows from `run`: the trials for the order read on the design and
registration it was issued from. So `gate_lists_of_seeds` needs the budget, `make` and `run`.

`gate_lists_of_seed_rules` takes `ok := seedOk Ru` and `price := seedPrice Ru` for one choice of
rules `Ru` (`MakeDesign`), with `make` from `seed_make`. Its remaining inputs are named: the
budget, the extra stage condition, the ordinary and H banks, the lift pairings and `run`.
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

/-- The seeds as a finite type, for the packet menus of all seeds. -/
abbrev SeedInput.seedFintype (S : SeedInput B ε) : Fintype S.Seed := Fintype.ofFinite _

/-- The endpoint names of a seed as a finite type. -/
abbrev SeedInput.endFintype (S : SeedInput B ε) (t : S.Seed) : Fintype (S.E t) :=
  Fintype.ofFinite _

/-- The paths of a seed as a finite type. -/
abbrev SeedInput.pathFintype (S : SeedInput B ε) (t : S.Seed) : Fintype (S.A t) :=
  Fintype.ofFinite _

attribute [local instance] SeedInput.seedFintype SeedInput.endFintype SeedInput.pathFintype
attribute [local instance] Classical.propDecidable

namespace Certificates

/-- **The experiment from the registered designs.** To run the trials of `K.withDesigns ok` it
suffices to run them for the accepted physical order read on the very design and registration
from which it was issued (`registered_receiver`). From worker-1's register draft. -/
theorem registered_experiment [NumberField f.π.F] [Algebra f.π.F ℂ] (K : Certificates e)
    (ok : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z}, RegisteredDesign q v → Prop)
    (run : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z} (d : RegisteredDesign q v),
      ok d → ∀ (φ : Rule d.issue.1) (x : d.issue.1.EventChoices),
        x.Pinned → d.issue.2.tests.Holds x →
        (∀ n i hi ha P C,
          let _ := e.g.place.valuation
          (x.lists q.L z.hv e.g.place e.pair le_rfl n i hi ha P C).Realizes
            (φ n i hi ha P C)) →
        Trials d.issue.1 φ) : (K.withDesigns ok).experimentTask := by
  intro a u z q v b φ h
  obtain ⟨d, r, x, hd, eq, pin, tests, realized⟩ := K.registered_receiver ok h
  have eb : d.issue.1 = b := congrArg Sigma.fst eq
  subst b
  have er : d.issue.2 = r := eq_of_heq (Sigma.mk.inj eq).2
  subst r
  exact run d hd φ x pin tests realized

end Certificates

/-- **The certificates of the seeds.** The chart is `PrefixChart` on `r` and `C`, the site the
seed site of the realization `R` at the level `bottomProduct R.family.frames 1` with the menus of
all seeds, the model its model certificate. A price of `q` is one of some model certificate `m`
of `q`, in the sense of `price`. The blocks and accepted lists are those of the registered
designs satisfying `ok` (`Certificates.withDesigns`). -/
def seedCertificates [NumberField f.π.F] [Algebra f.π.F ℂ]
    (price : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z),
      ModelCert r C R.lines R.family
        (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val)
        (SeedFrames.bottomProduct R.family.frames 1).val q → BudgetAt z → Prop)
    (ok : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z}, RegisteredDesign q v → Prop) :
    Certificates e :=
  Certificates.withDesigns
    { chart := PrefixChart S σ i Y r C base P energy bound extra
      site := fun z => Nonempty (SeedSite r C R.lines R.family
        (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val)
        (SeedFrames.bottomProduct R.family.frames 1).val z)
      model := fun q => Nonempty (ModelCert r C R.lines R.family
        (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val)
        (SeedFrames.bottomProduct R.family.frames 1).val q)
      prices := fun q v => ∃ m, price q m v
      blocks := RegisteredDesign.issued ok
      accepted := onEvents (seedTests (RegisteredDesign.keep ok)) } ok

/-- **`gate_lists` from the three remaining inputs.** On the seed data with a translated cover
`r`, Prefix, Local, Opens, the packets, the matching and the experiment hold for
`seedCertificates`: the packets and the matching from `make`, the experiment from `run` on the
registered designs. So `Target l` follows from the budget task, `make` and `run`. -/
theorem gate_lists_of_seeds [∀ t, Nonempty (S.E t)] (hr : S.Translated σ i r) :
    letI := e.g.number
    letI := e.g.arch
    ∀ (price : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z),
        ModelCert r C R.lines R.family
          (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val)
          (SeedFrames.bottomProduct R.family.frames 1).val q → BudgetAt z → Prop)
      (ok : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
        {q : WorkingAt z} {v : BudgetAt z}, RegisteredDesign q v → Prop),
      let K := seedCertificates S σ i Y r C R base P energy bound extra price ok
      K.budgetTask →
      (∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z) (v : BudgetAt z),
        K.prices q v → ∃ d : RegisteredDesign q v, ok d) →
      (∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
        {q : WorkingAt z} {v : BudgetAt z} (d : RegisteredDesign q v),
        ok d → ∀ (φ : Rule d.issue.1) (x : d.issue.1.EventChoices),
          x.Pinned → d.issue.2.tests.Holds x →
          (∀ n i hi ha P C,
            let _ := e.g.place.valuation
            (x.lists q.L z.hv e.g.place e.pair le_rfl n i hi ha P C).Realizes
              (φ n i hi ha P C)) →
          Trials d.issue.1 φ) →
      Target l := by
  let := e.g.number
  let := e.g.arch
  intro price ok K pay make run
  exact assemble e K (prefix_chart S σ i Y r C hr ⟨R⟩ base P energy bound extra)
    (local_task_seed_menus R.lines R.family K (SeedFrames.bottomProduct R.family.frames 1).pos
      fun _ h => h)
    (opens_seeds K (fun _ h => h) (fun _ h => h)) pay
    (Certificates.registered_packets _ ok make) (Certificates.registered_match _ ok)
    (Certificates.registered_experiment _ ok run)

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

set_option maxHeartbeats 400000 in
/-- **The remaining inputs of `gate_lists`** on the seed data, for the rules `Ru`
(`price := seedPrice Ru`, `ok := seedOk Ru`), each with its owner:
* `pay`: the budget task, admitted price inputs at every model (worker-3);
* `extra`: the extra stage condition of the rules, eventually true for admitted inputs;
* `coefficients`, `lift`: one coefficient embedding `χ₀` and one lift `u₀` of the origin, for
  the auxiliary chart centres of the receipts;
* `ordinary`: the ordinary banks with their origin (`OrdinaryBanks`, section-worker-2 and
  logbound-helper-2);
* `hbanks`: both H banks with their slices (`HBanks`, worker-1 and section-worker-3);
* `pair`: the lift pairing of every packet;
* `run`: the trials on the registered designs satisfying `seedOk Ru` (worker-2).

The inputs are one conjunction in this order, not a structure: as theorems, the projections
of a structure would each carry the whole parameter list in their statements, and writing
the `.olean` scans every theorem statement. -/
def SeedGateInputs [NumberField f.π.F] [Algebra f.π.F ℂ] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (Ru : SeedRules r C R.lines R.family Mn) : Prop :=
  ((seedCertificates S σ i Y r C R base P energy bound extra (seedPrice Ru)
    (seedOk Ru)).budgetTask) ∧
  (∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert), Ru.inputs m ins → ∀ j, ∀ᶠ i in atTop, Ru.extra m ins j i) ∧
  (Nonempty (k →+* qbar)) ∧
  (Nonempty (Sol r.P.zeroPoint (r.P.Cover B.ring))) ∧
  (∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert) (hin : Ru.inputs m ins),
    OrdinaryBanks m.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      Ru.ξc Ru.lifts (Ru.extra m ins) (Ru.seatedOk m ins hin)) ∧
  (∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (m : ModelCert r C R.lines R.family Mn C₁ q)
    {st : SourceTerms} {tf : ScalarFormats} {cert : PriceCert v st tf}
    (ins : PriceInputs q cert), Ru.inputs m ins →
    HBanks m.site ins.books ins.Prepared ins.pick ins.top
      (fun _ _ i _ _ _ _ _ => ins.top i) (fun _ _ i _ _ _ _ _ => ⟨ins.top_pos i, le_rfl⟩)
      Ru.ξc Ru.lifts ins.r₀ Ru.V₀ (Ru.extra m ins) (Ru.hOk m ins)) ∧
  (∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z) j i
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (hdv : ∀ l, IsUnit ((Ce l).g.q (a.r.level i) r.P.d)),
    Nonempty (PacketPairing P Ce hdv)) ∧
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
/-- **`gate_lists` from the seed rules.** With `ok := seedOk Ru` and `price := seedPrice Ru`
for one choice of rules `Ru`, `make` is `seed_make`. So `Target l` follows from the remaining
inputs `SeedGateInputs`, given nonempty seeds and endpoints and the instances of the translated
cover. -/
theorem gate_lists_of_seed_rules [∀ t, Nonempty (S.E t)] [Nonempty S.Seed]
    [IsDomain B.ring] [Module.Finite (Localization.Away r.P.d) (r.P.Cover B.ring)]
    [Module.Free (Localization.Away r.P.d) (r.P.Cover B.ring)] [Nontrivial (r.P.Cover B.ring)]
    [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover B.ring)]
    (hr : S.Translated σ i r) :
    letI := e.g.number
    letI := e.g.arch
    ∀ Ru : SeedRules r C R.lines R.family Mn,
      SeedGateInputs S σ i Y r C R base P energy bound extra Ru → Target l := by
  let := e.g.number
  let := e.g.arch
  intro Ru h
  obtain ⟨pay, hextra, ⟨χ₀⟩, ⟨u₀⟩, ordinary, hbanks, pair, run⟩ := h
  exact gate_lists_of_seeds S σ i Y r C R base P energy bound extra hr (seedPrice Ru)
    (seedOk Ru) pay
    (fun q v ⟨m, hm⟩ => seed_make Ru (seedPrice Ru) (fun _ _ _ h => h) hextra χ₀ u₀ ordinary
      hbanks pair q m v hm) run

end SeedRules

section OnSpread

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {Pd : MarkedSystems.Desk K₀ → Prop}
  {ok : Inputs Pd} {D : Subtype Pd} {ι : Type} [Finite ι]

set_option maxHeartbeats 400000 in
/-- **`gate_lists` on the realization of `Horizontal.Sources.on_spread`.** The seed spread
`seeds` with the desk marks of `SeedBase.DeskMarked` gives one translated cover `r`, one
realization `R` of all systems and one arc chart `C` (`on_spread`). On exactly these, with
their reading property, `Target l` follows from `SeedGateInputs` for some rules, given nonempty
seeds and endpoints and one lift `u₀` of the origin (which makes the cover nontrivial). The
other instances of the cover are those of the translation (`Pullback.finite`,
`Pullback.etale`, `free_cover`) and of the centre (`B.M.domain`). -/
theorem gate_lists_on_spread (A : Horizontal.Sources ok D ι)
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (seeds : SeedSpread B σ) (hi : IsUnit ((B.chart.y n).val - 1)) (hB : Nonempty B.Fibre)
    (hε : 0 < ε) (δ : D.1.A →+* B.ring) (marks : B.Fibre → D.1.Mark)
    (hm : ∀ u, D.1.eval (marks u) = σ.comp (u.toRingHom.comp δ)) :
    let line := Horizontal.atDesk σ D.1 δ
    let place := Horizontal.placement (J := D.1) δ hB.some (D.1.loc (marks hB.some)) (hm _)
    ∃ (depth : seeds.Seed → ℕ)
      (boxes : ∀ t, PathBoxes (seeds.routes t).path (seeds.routes t).patches ε (depth t + 2)),
      let input := (seeds.input depth boxes).withDesks line ι
      let baseSystems := seeds.systems depth boxes
      let allSystems := A.systems place baseSystems
      ∃ r : input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ,
        input.Translated σ n r ∧
        ∃ (R : allSystems.Realization r) (C : ArcChart l (fun g : e.Y => g.val)),
          (∀ g : k ≃+* k, A.Fixed place baseSystems R g →
            ∃ φ : ℂ ≃+* ℂ, φ.toRingHom.comp σ = σ.comp g.toRingHom ∧
              A.Reads place baseSystems R g marks φ) ∧
          ∀ [∀ t, Nonempty (input.E t)] [Nonempty input.Seed]
            (u₀ : Sol r.P.zeroPoint (r.P.Cover B.ring)),
            letI := e.g.number
            letI := e.g.arch
            letI : IsDomain B.ring := B.M.domain
            letI := r.P.finite B.ring
            letI := r.P.etale B.ring
            letI := TraceCharts.free_cover r
            letI : Nontrivial (r.P.Cover B.ring) := u₀.toRingHom.domain_nontrivial
            ∀ Ru : SeedRules r C R.lines R.family
                (seedMenus R.lines R.family (SeedFrames.bottomProduct R.family.frames 1).val),
              SeedGateInputs input σ n allSystems r C R base P energy bound extra Ru →
                Target l := by
  intro line place
  obtain ⟨depth, boxes, r, hr, R, C, -, hreads⟩ := A.on_spread seeds hi hB hε δ marks hm
  refine ⟨depth, boxes, r, hr, R, C, hreads, ?_⟩
  intro _ _ u₀ Ru h
  let : IsDomain B.ring := B.M.domain
  let := r.P.finite B.ring
  let := r.P.etale B.ring
  let := TraceCharts.free_cover r
  let : Nontrivial (r.P.Cover B.ring) := u₀.toRingHom.domain_nontrivial
  exact gate_lists_of_seed_rules _ σ n _ r C R base P energy bound extra hr Ru h

end OnSpread

end
end SectionConjecture.LogBound.TorusSelection.Coverage
