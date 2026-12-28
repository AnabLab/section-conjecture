import SectionConjecture.LogBound.TorusSelection.SeedRealization
import SectionConjecture.LogBound.TorusSelection.ArcCharts

/-!
# The prefix chart with its arc chart

Doubt 13 (#3672), the Prefix input of `Coverage.assemble`, with step 4 of its construction
order: the inverse chart and the order of the two blocks are selected before the flag
(TorusExpansion/TapeLieFrame, InverseChart/Chart). One translated cover `r` of all the seeds
with its realization (`SeedSystems.exists_translated_realized`) and one arc chart `C`
(`ArcChart.exists_at_origin`) are chosen before the stages. Both are parameters of the chart
family (`PrefixChart`), so every stage uses the same cover and the same chart. On `r`, the
chart gives one Lie frame and one embedding of its slots, and for the source of every scale the
formal logarithm on the actual register of `r` (`actual_log_chart`, recorded as `ArcLog`).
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
  {B : Centre U N K L'} {ε : ℝ} {S : SeedInput B ε} {σ : k →+* ℂ}

/-- **The arc chart on the cover.** One Lie frame `D₀` and one embedding `lie` of its slots,
matching the inverse, the order and the primitive of `C`, and for every scale `a` the formal
logarithm of the source `C.source a ha` on the actual register of `r`
(`actual_log_chart`). -/
def ArcLog (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    (C : ArcChart l (fun g : e.Y => g.val)) : Prop :=
  type_of% (actual_log_chart r C)

omit [Algebra.IsAlgebraic ℚ k] in
/-- Every arc chart satisfies `ArcLog` on every cover. -/
theorem arcLog (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    (C : ArcChart l (fun g : e.Y => g.val)) : ArcLog r C :=
  actual_log_chart r C

/-- **The prefix chart.** `SeedChart` on the cover `r` with the realization of the seed systems
`Y` as `good r`, and the arc chart `C` with its Lie frame on `r`. The cover and the chart are
parameters, chosen once before the stages. -/
def PrefixChart (S : SeedInput B ε) (σ : k →+* ℂ)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (Y : SeedSystems S σ) (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    (C : ArcChart l (fun g : e.Y => g.val))
    (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ)
    (a : StageAt e) (u : RegisterAt a) : Prop :=
  SeedChart S σ i (fun r => Nonempty (Y.Realization r)) r base P energy bound extra a u ∧
    ArcLog r C

omit [Algebra.IsAlgebraic ℚ k] in
/-- **Prefix with the arc chart.** A translated, realized cover and any arc chart give the
register of every stage on that cover, with the same chart. -/
theorem prefix_chart (S : SeedInput B ε) (σ : k →+* ℂ)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (Y : SeedSystems S σ) (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    (C : ArcChart l (fun g : e.Y => g.val))
    (hr : S.Translated σ i r) (hY : Nonempty (Y.Realization r))
    (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ) :
    Prefix (PrefixChart S σ i Y r C base P energy bound extra) := fun a =>
  let ⟨u, hu⟩ := seed_prefix S σ i (fun r => Nonempty (Y.Realization r)) r hr hY
    base P energy bound extra a
  ⟨u, hu, arcLog r C⟩

/-- **One cover and one arc chart before the stages.** On a centre with a separated unit
coordinate and a point of the fibre, the seed systems give a translated, realized cover and an
arc chart at the origin; the prefix holds for every choice of the per-stage data. -/
theorem SeedSystems.exists_prefix_chart (Y : SeedSystems S σ)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (hi : IsUnit ((B.chart.y i).val - 1)) (hB : Nonempty B.Fibre) :
    ∃ (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
      (C : ArcChart l (fun g : e.Y => g.val)),
      ∀ (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ),
        Prefix (PrefixChart S σ i Y r C base P energy bound extra) := by
  obtain ⟨r, hr, hY⟩ := Y.exists_translated_realized i hi hB
  obtain ⟨C⟩ := ArcChart.exists_at_origin (l := l) e.gen
  exact ⟨r, C, fun base P energy bound extra =>
    prefix_chart S σ i Y r C hr hY base P energy bound extra⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
