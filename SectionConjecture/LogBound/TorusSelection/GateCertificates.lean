import SectionConjecture.LogBound.TorusSelection.SeedPacketMenus
import SectionConjecture.LogBound.TorusSelection.PrefixCharts
import SectionConjecture.LogBound.TorusSelection.RegisteredDesign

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
theorem gate_lists_of_seeds (hr : S.Translated σ i r) :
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
  letI := e.g.number
  letI := e.g.arch
  intro price ok K pay make run
  exact assemble e K (prefix_chart S σ i Y r C hr ⟨R⟩ base P energy bound extra)
    (local_task_seed_menus K (SeedFrames.bottomProduct R.family.frames 1).pos fun _ h => h)
    (opens_seeds K (fun _ h => h) (fun _ h => h)) pay
    (Certificates.registered_packets _ ok make) (Certificates.registered_match _ ok)
    (Certificates.registered_experiment _ ok run)

end
end SectionConjecture.LogBound.TorusSelection.Coverage
