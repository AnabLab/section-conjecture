import SectionConjecture.LogBound.LegendreBlock.Common
import SectionConjecture.LogBound.TorusCharts.AuxiliaryGeneration

/-!
# Auxiliary routes on the common marked Legendre cover

For the auxiliary paths of `trmark.tex`, lines 163–186, start at every lift of the centre
above the prescribed working point and use the integral generators of the same marked block.
The routes keep the literal cusp and auxiliary sections from the spread.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence Filter Topology

namespace SectionConjecture.LogBound.TorusCharts.Centre

open Vertical AV

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L}

/-- Every sufficiently small positive parameter avoids the
punctures on every lift of the centre at once. -/
theorem eventually_avoids_holes (C : PeriodBounds.MarkedSystems.PuncturedLineData B.ring)
    (σ : k →+* ℂ) :
    ∀ᶠ (w : ℝ) in 𝓝[>] (0 : ℝ), ∀ x : B.Fibre, ∀ h : C.holes, (w : ℂ) ≠ σ (x h) := by
  let : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  refine eventually_all.mpr fun x => eventually_all.mpr fun h => ?_
  have hne : ∀ᶠ (w : ℝ) in 𝓝[>] (0 : ℝ), w ≠ (σ (x h)).re := by
    by_cases hz : (σ (x h)).re = 0
    · rw [hz]
      have hp : ∀ᶠ (w : ℝ) in 𝓝[>] (0 : ℝ), 0 < w := self_mem_nhdsWithin
      exact hp.mono fun _ hw => ne_of_gt hw
    · exact eventually_ne_nhdsWithin (Ne.symm hz)
  exact hne.mono fun _ hw he => hw (by simpa only [Complex.ofReal_re] using congrArg Complex.re he)

end SectionConjecture.LogBound.TorusCharts.Centre

namespace SectionConjecture.LogBound.LegendreBlock.Common

noncomputable section

open PeriodBounds MarkedSystems HodgeBounds
open TorusCharts TorusCharts.Centre Vertical AV

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} [TopologicalSpace B.Fibre]
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}
  {I : Type} [Finite I] {C : PuncturedLineData B.ring} {y : I → B.ring}

/-- The actual Legendre generators give routes with (R1)–(R4), keeping the
starting marks over the prescribed working point and the fixed endpoint sections `0` and `1`. -/
theorem exists_auxiliary_routes (d : Common C c y) (σ : k →+* ℂ)
    (hcont : ∀ r : B.ring, Continuous (fun x : B.Fibre ↦ σ (x r)))
    (a : Pair c) (i : I) (w : ℂ) (hw : ∀ x : B.Fibre, ∀ q : ↥C.holes, w ≠ σ (x q)) :
    let F : B.Fibre → B.ring →+* ℂ := fun x ↦ σ.comp x.toRingHom
    let P := d.lines F hcont
    let gen := ((d.block F hcont a i).marked (fun _ ↦ rfl)).gen
    let D := LineData.ofPunctured (B := B) C d.cusp
    ∃ (y₀ : B.Fibre → P.Y)
      (paths : D.Paths σ w (fun _ : Fin (Fintype.card (Fin 2 × Fin 2)) × gen.Name ↦ ())),
      let r := paths.routes
      (∀ x, P.co (y₀ x) = (x, w)) ∧ Nonempty (r.Auxiliary σ) ∧
      r.fixed none = 0 ∧ r.fixed (some ()) = 1 ∧
      (∀ x, r.atC x none = w) ∧ (∀ x, r.atC x (some ()) = 1) ∧
      (∀ j, r.start j = none ∧ r.finish j = some ()) ∧ (∀ q, r.puncture q = (q : B.ring)) ∧
      LineData.Generates (LineData.noteTransport P gen y₀) r.path := by
  let F : B.Fibre → B.ring →+* ℂ := fun x ↦ σ.comp x.toRingHom
  let P := d.lines F hcont
  let mb := (d.block F hcont a i).marked (fun _ ↦ rfl)
  let D := LineData.ofPunctured (B := B) C d.cusp
  have hmark (x : B.Fibre) : ∃ t : P.Y, P.co t = (x, w) :=
    P.exists_over (P.mem_U.mp ((d.mem F hcont x w).mpr (hw x)))
  choose y₀ hy₀ using hmark
  have hline (x : B.Fibre) : (P.U x : Set ℂ) = D.line σ x :=
    Set.ext fun z ↦ d.mem F hcont x z
  have haux (x : B.Fibre) : P.aux x = σ (x (D.aux ())) := by
    change 1 = σ (x C.aux)
    simp only [d.aux, map_one]
  have hbase (x : B.Fibre) : D.basePoint σ w x = w := by
    change σ (x (0 : B.ring)) + w = w
    simp only [map_zero, zero_add]
  have htwo : ∃ q q' : ↥C.holes, q ≠ q' := by
    have : Nontrivial ↥C.holes :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; exact d.large)
    exact exists_pair_ne _
  obtain ⟨paths, hgen⟩ := LineData.exists_generates (D := D) (P := P)
    (gen := mb.gen) (y₀ := y₀) (σ := σ) (c := w) () hline haux mb.spans
    (fun x ↦ (hy₀ x).trans (congrArg (Prod.mk x) (hbase x).symm))
  exact ⟨y₀, paths, hy₀, ⟨paths.auxiliary htwo⟩, rfl, d.aux, hbase,
    fun x ↦ (haux x).symm, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl, hgen⟩

end
end SectionConjecture.LogBound.LegendreBlock.Common
