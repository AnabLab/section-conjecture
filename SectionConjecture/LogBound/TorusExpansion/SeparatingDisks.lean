import SectionConjecture.LogBound.InverseChart.UniformGerm
import SectionConjecture.LogBound.TorusExpansion.OnTower

/-!
# One pair of disks for the parameter and division comparisons

Trperiod 779–815 and 982–1013. Keep any prescribed finite list and
radius bound. The same disk accommodates the torus denominators
and separates the ordinary points at every embedding.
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

/-- Choose the two disks before any multiple or marked packet. -/
theorem separating_disks (T : Tower l.sectionAtZero u) (V : Values l.T τ)
    (ν : Parameters l.T.origin u) (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (S : Finset l.T.R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (B : Disk l.T ℂ_[p]) (A : Patch T (PadicAlgCl p)),
      S ⊆ B.s ∧ B.r < δ ∧ V.Fits B ∧ Nested A B ∧
      (∀ i, u i ∈ B.s) ∧ B.r ≤ (ν.uniform_eq hu ℂ_[p]).choose := by
  classical
  let := Fintype.ofFinite σ
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    simpa using (PadicComplex.norm_extends p (p : PadicAlgCl p)).trans_lt (prime_small p)
  obtain ⟨B, hS, hr⟩ := Disk.exists_for l.T (Fact.out : p.Prime) hp
    (insert V.den (S ∪ Finset.univ.image u))
    (lt_min hδ (lt_min (V.positive ℂ_[p]) (ν.uniform_eq hu ℂ_[p]).choose_spec.1))
  obtain ⟨A, hA⟩ := nested T B
  obtain ⟨hδ', hV⟩ := lt_min_iff.mp hr
  obtain ⟨hV, hν⟩ := lt_min_iff.mp hV
  refine ⟨B, A, fun j hj => hS (by simp [hj]), hδ', ⟨hS (by simp), hV⟩, hA,
    fun i => hS ?_, hν.le⟩
  exact Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
