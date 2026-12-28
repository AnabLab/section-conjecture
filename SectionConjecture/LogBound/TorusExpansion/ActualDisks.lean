import SectionConjecture.LogBound.TorusExpansion.SeparatingDisks

/-!
# The disk of the actual receiver row

Doubt 4b in #3672; part of #2130 (F7) and #2098, the inputs of `Interpolation.actual_pairing`
that concern the disk `B₀`.

Trperiod 779–815 and 982–1013. Choose the disks of `separating_disks` with the value `d` of the
fixed doubling denominator among the prescribed functions and with radius below `‖d‖` at the
origin. The ultrametric norm of `d` is then constant on the disk, so the norm at the origin is a
positive lower bound for the denominator at every point of the disk (`hκ`, `hden` of
`actual_pairing`). The disk also lies inside the uniform separation radius of the inverse chart
(`hr`) and contains the generators (`hu`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV AV SmallDivision Vertical Division Counterexample
open Counterexample.Coordinates TorusCharts Counterexample.Original.Charts InverseChart
attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {σ τ : Type} {u : σ → l.T.R}
  [Finite σ] [Algebra.IsAlgebraic ℚ k]

/-- **The disk of the actual receiver row**, chosen before any multiple or marked packet: the
disks of `separating_disks`, on which moreover the fixed doubling denominator is bounded below
by a positive constant `κ`. -/
theorem actual_disks (T : Tower l.sectionAtZero u) (V : Values l.T τ)
    (ν : Parameters l.T.origin u) (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (S : Finset l.T.R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (B : Disk l.T ℂ_[p]) (A : Patch T (PadicAlgCl p)),
      S ⊆ B.s ∧ B.r < δ ∧ V.Fits B ∧ Nested A B ∧
      (∀ i, u i ∈ B.s) ∧ B.r ≤ (ν.uniform_eq hu ℂ_[p]).choose ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ z : B.Point, κ ≤ ‖MvPolynomial.aeval (z.val ∘ u) T.law.den‖ := by
  classical
  let d := MvPolynomial.aeval u T.law.den
  have h : l.T.origin d ≠ 0 := by
    unfold d
    rw [MvPolynomial.comp_aeval_apply]
    exact T.computes.zero
  have hd : 0 < ‖l.T.atZero ℂ_[p] d‖ := by
    rw [OriginChart.atZero, AlgHom.comp_apply, norm_pos_iff, ne_eq,
      map_eq_zero_iff (Algebra.ofId k ℂ_[p]) (Algebra.ofId k ℂ_[p]).injective]
    exact h
  obtain ⟨B, A, hS, hr, hV, hA, hu', hε⟩ :=
    separating_disks T V ν hu (insert d S) (lt_min hδ hd)
  refine ⟨B, A, (Finset.subset_insert _ _).trans hS, hr.trans_le (min_le_left _ _), hV, hA, hu',
    hε, _, hd, fun z => ?_⟩
  have he : z.val d = MvPolynomial.aeval (z.val ∘ u) T.law.den := by
    unfold d
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rw [← he]
  have hm : ‖l.T.atZero ℂ_[p] d - z.val d‖ < ‖l.T.atZero ℂ_[p] d‖ := by
    rw [norm_sub_rev]
    exact (z.property d (hS (Finset.mem_insert_self _ _))).trans_lt
      (hr.trans_le (min_le_right _ _))
  have hmax := IsUltrametricDist.norm_add_le_max (z.val d) (l.T.atZero ℂ_[p] d - z.val d)
  rw [add_sub_cancel] at hmax
  rcases le_max_iff.mp hmax with h₁ | h₁
  · exact h₁
  · exact absurd h₁ (not_le.mpr hm)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
