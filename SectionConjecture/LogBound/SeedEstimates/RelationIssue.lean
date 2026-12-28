import SectionConjecture.LogBound.SeedEstimates.IssuedCharts

/-!
# The issued charts of a finite relation

Trmark 298–318 and basischange 70–105. Fix the graph of the finite
instruction before choosing the two cyclic presentations. The graph
need only give a partially defined map, but it must cover the output.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5.IssuedCharts

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open DigitWindows
open scoped Grid Alphabet

/-- Quotient the product by the graph. Use the negative inclusion on the
right so that membership in the graph is exactly equality of the images.
No coordinates of the observation enter either map or chart. -/
theorem of_relation (A B : PairedData) (R : AddSubgroup (A.W × B.W))
    (total : ∀ y, ∃ x, (x, y) ∈ R) (unique : ∀ y, (0, y) ∈ R → y = 0) :
    ∃ (C : PairedData) (q : A.W →+ C.W) (j : B.W →+ C.W) (φ : DigitWindows.Pattern A.X B.X),
      Function.Surjective q ∧ Function.Injective j ∧
        (∀ x y, (x, y) ∈ R ↔ q x = j y) ∧ Presents A B C q j φ := by
  let p := QuotientAddGroup.mk' R
  let q := p.comp (AddMonoidHom.inl A.W B.W)
  let j := -(p.comp (AddMonoidHom.inr A.W B.W))
  have rel (x y) : (x, y) ∈ R ↔ q x = j y := by
    change (x, y) ∈ R ↔ p (x, 0) = -p (0, y)
    rw [← add_eq_zero_iff_eq_neg, ← map_add]
    simp [p]
  have onto : Function.Surjective q := by
    intro z
    obtain ⟨⟨x, y⟩, rfl⟩ := QuotientAddGroup.mk'_surjective R z
    obtain ⟨u, hu⟩ := total y
    refine ⟨x - u, ?_⟩
    rw [map_sub, (rel u y).mp hu]
    change p (x, 0) - -p (0, y) = p (x, y)
    rw [sub_neg_eq_add, ← map_add]
    simp
  have inj : Function.Injective j := by
    intro y z h
    exact sub_eq_zero.mp (unique _ ((rel 0 (y - z)).mpr (by rw [map_zero, map_sub, h, sub_self])))
  let C := PairedData.ofW ((A.W × B.W) ⧸ R)
  obtain ⟨φ, hφ⟩ := issue A B C q j onto inj
  exact ⟨C, q, j, φ, onto, inj, rel, hφ⟩

end SectionConjecture.LogBound.SeedEstimates.M5.IssuedCharts
