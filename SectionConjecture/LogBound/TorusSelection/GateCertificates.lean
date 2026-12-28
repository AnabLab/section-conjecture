import SectionConjecture.LogBound.TorusSelection.SeedPacketMenus
import SectionConjecture.LogBound.TorusSelection.PrefixCharts
import SectionConjecture.LogBound.TorusSelection.SeedMatch

/-!
# The one family of certificates for `gate_lists`

`Coverage.assemble` proves `Target l` from seven inputs over one `K : Certificates e`. Here is
that `K` for the seeds, and the inputs proved from main.

The seed data are fixed before the stages (`PrefixChart`): the seed input `S`, its systems `Y`,
one translated cover `r` with a realization `R` of `Y` on it, and one arc chart `C`.
* `chart` is `PrefixChart` on `r` and `C`.
* `site` is the seed site on `R.lines` and `R.family` with the packet menus of all seeds
  (`seedMenus`).
* `model` is the model certificate of that site.
* `prices`, `blocks` and the registration test `keep` are the predicates of their owners, taken
  here as parameters.
* `accepted` is `onEvents (seedTests keep)`.

Prefix (`prefix_chart`), Local (`local_task_seed_menus`) and Opens (`opens_seeds`) are proved for
this `K`. The remaining four inputs are hypotheses of `gate_lists_of_seeds`.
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
  (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ) (C₀ : ℕ)

/-- **The certificates of the seeds.** The chart is `PrefixChart` on `r` and `C`, the site the
seed site of the realization `R` with the menus of all seeds, the model its model certificate.
The prices, blocks and registration test are those of their owners. The accepted lists are the
event lists of registrations that pass `keep`. -/
def seedCertificates [NumberField f.π.F] [Algebra f.π.F ℂ]
    (prices : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u},
      WorkingAt z → BudgetAt z → Prop)
    (blocks : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z}, SequenceAt q v → Prop)
    (keep : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v), Registration b → Prop) :
    Certificates e where
  chart := PrefixChart S σ i Y r C base P energy bound extra
  site z := Nonempty (SeedSite r C R.lines R.family (seedMenus R.lines R.family C₀) C₀ z)
  model q := Nonempty (ModelCert r C R.lines R.family (seedMenus R.lines R.family C₀) C₀ q)
  prices := prices
  blocks := blocks
  accepted := onEvents (seedTests keep)

/-- **`gate_lists` from the four remaining inputs.** On the seed data with a translated cover
`r`, Prefix, Local and Opens hold for `seedCertificates`. So `Target l` follows from the budget,
packets, match and experiment tasks of the same `K`. -/
theorem gate_lists_of_seeds (hr : S.Translated σ i r) (hC₀ : 0 < C₀) :
    letI := e.g.number
    letI := e.g.arch
    ∀ (prices : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u},
        WorkingAt z → BudgetAt z → Prop)
      (blocks : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
        {q : WorkingAt z} {v : BudgetAt z}, SequenceAt q v → Prop)
      (keep : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
        {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v), Registration b → Prop),
      let K := seedCertificates S σ i Y r C R base P energy bound extra C₀ prices blocks keep
      K.budgetTask → K.packetsTask → K.matchTask → K.experimentTask → Target l := by
  letI := e.g.number
  letI := e.g.arch
  intro prices blocks keep K pay packets order trials
  exact assemble e K (prefix_chart S σ i Y r C hr ⟨R⟩ base P energy bound extra)
    (local_task_seed_menus K hC₀ id) (opens_seeds K id id) pay packets order trials

end
end SectionConjecture.LogBound.TorusSelection.Coverage
