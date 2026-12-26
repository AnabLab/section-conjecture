import SectionConjecture.LogBound.JointPlan.Centres.Retention
import SectionConjecture.LogBound.OrdinaryLevels.Present
import SectionConjecture.LogBound.Division.Realize

/-!
# The smooth chart on the selected ordinary tuple

Lemma 12.2 and trrank 7–38, 207–227. Keep the smooth target of
the division together with the list of cleared generators. The
denominator used on the ordinary row is a unit after embedding in
the complex numbers, so the division pullback supplies the change
of coordinates for these very generators at every jet order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open SAV MvPolynomial AV Vertical Equations Equations.Jet
open Division Clearing

namespace Equations.Jet.Ambient

variable {σ ι τ : Type} {h i : ℕ} {E : Relations.System ℂ ι h}
    {c : σ → ℂ} {a : ι → ℂ} {g g' : τ → MvPolynomial σ ℂ}

/-- Clearing does not change the ideal in the ambient jet algebra.
The argument works for a different nonzero scalar on each row. -/
theorem ideal_of_clear (i : ℕ) (c : σ → ℂ)
    (hc : ∀ j, ∃ b : ℂ, b ≠ 0 ∧ g' j = C b * g j) :
    Ideal.span (Set.range (taylor i c ∘ g')) = Ideal.span (Set.range (taylor i c ∘ g)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨b, _, hb⟩ := hc j
    rw [Function.comp_apply, hb, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  obtain ⟨b, h, hb⟩ := hc j
  have eq : g j = C b⁻¹ * g' j := by
    rw [hb, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one, one_mul]
  rw [Function.comp_apply, eq, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- The local inverse and its derivative are unchanged by clearing. -/
def clearChange (F : Change i c g E a)
    (hc : ∀ j, ∃ b : ℂ, b ≠ 0 ∧ g' j = C b * g j) : Change i c g' E a where
  value := F.value
  at_centre := F.at_centre
  vanish j := by rw [ideal_of_clear i c hc]; exact F.vanish j
  recover j := by rw [ideal_of_clear i c hc]; exact F.recover j

end Equations.Jet.Ambient

namespace Division.Tower

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
    {σ ρ : Type} {n h : ℕ} {V : Family G n} {s : V.Normalized O}
    {u : σ → O.R} (T : Tower s u)
    {E : Relations.System k (Slots σ ρ n) h} (H : Forms E.poly)
    {X Y : Tuple O ρ n k} {r : ℕ}

/-- Change of variables on the actual divided point, with the target
at the original point. The only denominator test is at the source. -/
theorem complex_change (hm : Maps s (2 ^ r) X Y) (hb : T.Allowed r X.q)
    (hy : E.At (Y.entries u)) (v : k →+* ℂ) (i : ℕ) :
    Nonempty (Ambient.Change (i + 1) (v ∘ X.entries u)
      (MvPolynomial.map v ∘ (T.level r).equations H T.chart (2 ^ r))
      (E.baseChange v) (v ∘ Y.entries u)) := by
  let := v.toAlgebra
  let f : k →ₐ[k] ℂ := { v with commutes' := fun _ => rfl }
  have ht : IsUnit (aeval ((X.map f).entries u) ((T.level r).bottom ρ)) := by
    rw [Formula.bottom_eval]
    exact (T.unit_iff r (f.comp X.q)).mpr ((T.extension f r _).mpr hb)
  have he := map_minor hy f
  obtain ⟨graph⟩ := Formula.graph H T.chart (T.works r) (hm.map f) ht he i
  have hchange := graph.change T.chart.generators (by positivity)
  rw [Tuple.map_entries, Tuple.map_entries] at hchange
  exact hchange

end Division.Tower

end

end SectionConjecture.LogBound
