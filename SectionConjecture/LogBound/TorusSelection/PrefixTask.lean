import SectionConjecture.LogBound.TorusSelection.PrefixCharts
import SectionConjecture.LogBound.TorusSelection.SeedSource

/-!
# The prefix task from the seed source

Doubt 13 (#3672), the Prefix input of `Coverage.assemble` (#4317) as one theorem whose only
geometric input is the seed source: the ordinary seeds spread to a centre `B`
(`SeedSpread B σ`), on a centre with a point of its fibre and a separated unit coordinate.
For a prescribed box size `ε`, the seed input at `ε` and its systems are those of the spread
(`SeedSpread.input`, `SeedSpread.systems`); one translated, realized cover `r` and one arc chart
`C` are chosen before the stages (`SeedSystems.exists_prefix_chart`), and the prefix holds on
them for every choice of the per-stage data of the register.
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
  {B : Centre U N K L'} {σ : k →+* ℂ}

/-- **The prefix task.** From the seed source on a centre with a point of its fibre and a
separated unit coordinate, at any box size `ε > 0`: boxes for the routes of every seed, one
translated cover `r` of the seed input with the realization of the seed systems, and one arc
chart `C`, such that the prefix of `gate_lists` holds on `r` and `C` for every choice of the
per-stage data. -/
theorem SeedSpread.exists_prefix_chart (Sp : SeedSpread B σ)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (hi : IsUnit ((B.chart.y i).val - 1)) (hB : Nonempty B.Fibre) {ε : ℝ} (hε : 0 < ε) :
    ∃ (depth : Sp.Seed → ℕ)
      (boxes : ∀ t, PathBoxes (Sp.routes t).path (Sp.routes t).patches ε (depth t + 2))
      (r : (Sp.input depth boxes).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
      (C : ArcChart l (fun g : e.Y => g.val)),
      ∀ (base : StageAt e → FI) (P : StageAt e → ℕ) (energy bound extra : StageAt e → ℝ),
        Prefix (PrefixChart (Sp.input depth boxes) σ i (Sp.systems depth boxes) r C
          base P energy bound extra) := by
  obtain ⟨depth, ⟨boxes⟩⟩ := Sp.exists_boxes hε
  obtain ⟨r, C, h⟩ := (Sp.systems depth boxes).exists_prefix_chart i hi hB
  exact ⟨depth, boxes, r, C, h⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
