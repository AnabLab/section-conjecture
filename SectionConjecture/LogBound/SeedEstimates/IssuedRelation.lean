import SectionConjecture.LogBound.SeedEstimates.IssuedCharts

/-!
# Comparing the relations of two finite instructions

Trmark 298–318 and basischange 70–105. Flattening a sequence of
subquotients can change the quotient used in its presentation.
The relation on the two ends determines both comparison squares.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5.IssuedCharts

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open Nonstandard Grid Wire

variable [M : World] [ExactWireKit M] {U V C C' : Wire}

/-- The map on the common quotient is forced by the source. Surjectivity
also determines its action on the target, using the same relation. -/
theorem comparison (q : Hom U C) (j : Hom V C) (q' : Hom U C') (j' : Hom V C')
    (hq : q.Surj) (rel : ∀ x y, q x = j y ↔ q' x = j' y) :
    ∃ h : Hom C C', h.Inj ∧ h.comp q = q' ∧ h.comp j = j' := by
  have zero (x) : q x = 0 ↔ q' x = 0 := by simpa using rel x 0
  obtain ⟨h, hq'⟩ := Hom.descend q' hq fun x => (zero x).mp
  have inj : h.Inj := by
    intro a b hab
    obtain ⟨x, hx⟩ := hq (a - b)
    have hz : q' x = 0 := by rw [← hq', Hom.comp_apply, hx, Hom.map_sub, hab, sub_self]
    exact sub_eq_zero.mp (hx.symm.trans ((zero x).mpr hz))
  refine ⟨h, inj, hq', ?_⟩
  ext y
  obtain ⟨x, hx⟩ := hq (j y)
  rw [Hom.comp_apply, ← hx, ← Hom.comp_apply, hq']
  exact (rel x y).mp hx

end SectionConjecture.LogBound.SeedEstimates.M5.IssuedCharts
