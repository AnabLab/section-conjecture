import SectionConjecture.LogBound.TorusSelection.SeedSource

/-!
# A common working radius for the seeds

Trmark 163–186, [M] 7145–7148. The seeds and the lifts are finitely many and the holes of each
line are separated, so there is one radius `0 < r < 1` such that, at every seed and every lift,
the punctured disc of radius `r` about the cusp lies on the punctured line. This gives the
working parameter and the radius of `SeedSpread.Actual` before any path is chosen.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage.SeedBase

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Filter Topology

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

/-- **A common working radius.** There is one `0 < r < 1` such that adding `w` with
`0 < |w| ≤ r` to the cusp of any seed at any lift avoids all its holes. -/
theorem exists_radius (S : SeedBase B σ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ t (x : B.Fibre) (w : ℂ), w ≠ 0 → ‖w‖ ≤ r →
      ∀ q ∈ (S.line t).holes, σ (x (S.cusp t)) + w ≠ σ (x q) := by
  have : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  let ι := Σ t, B.Fibre × (S.line t).holes
  have hι : ∀ i : ι, ∀ᶠ r : ℝ in 𝓝[>] 0,
      i.2.2.val ≠ S.cusp i.1 → r < ‖σ (i.2.1 i.2.2.val) - σ (i.2.1 (S.cusp i.1))‖ := by
    intro i
    by_cases h : i.2.2.val = S.cusp i.1
    · exact Eventually.of_forall fun r hr => absurd h hr
    · have hu : IsUnit (i.2.2.val - S.cusp i.1) :=
        (S.line i.1).sep _ i.2.2.2 _ (S.cusp_mem i.1) h
      have hne : σ (i.2.1 i.2.2.val) - σ (i.2.1 (S.cusp i.1)) ≠ 0 := by
        rw [← map_sub, ← map_sub]
        exact ((hu.map i.2.1).map σ).ne_zero
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (norm_pos_iff.mpr hne))] with r hr _
      exact hr
  obtain ⟨r, ⟨hr, hr1⟩, hr0⟩ := (((eventually_all.mpr hι).and
    (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))).and self_mem_nhdsWithin).exists
  refine ⟨r, hr0, hr1, fun t x w hw hwr q hq he => ?_⟩
  have hd : σ (x q) - σ (x (S.cusp t)) = w := by rw [← he]; ring
  by_cases h : q = S.cusp t
  · rw [h, sub_self] at hd
    exact hw hd.symm
  · have := hr ⟨t, x, q, hq⟩ h
    rw [hd] at this
    exact absurd hwr (not_le.mpr this)

end SectionConjecture.LogBound.TorusSelection.Coverage.SeedBase
