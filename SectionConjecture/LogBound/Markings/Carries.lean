import SectionConjecture.LogBound.Markings.Cyclic
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicCharts

/-!
# Cyclic sections and their entropy cost

Lemma 20.1 and addendum Proposition 33(a,c). Use the cyclic chart
theorem at the digit prime, with exactly the chosen lifts. In
particular the correction bound is uniform in the orders of the
cyclic factors and the index of the replica.
-/

open OAI.NumberTheory.Transcendence.PeriodBounds
open Function

namespace SectionConjecture.LogBound.Cyclic

noncomputable section

variable [Digit] {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
  (D : CyclicCoordinates Q) (ι : K →+ X) (π : X →+ Q) (u : D.Ix → X)

/-- A chart written with the section of the marked generators. -/
structure Chart (e : X ≃ Q × K) : Prop where
  forward : ∀ x, split π D.roll u x = ((e x).1, ι (e x).2)
  inverse : ∀ q k, e.symm (q, k) = ι k + D.sumUp u q
  addition : ∀ x y, e (x+y) - e x - e y = e (D.tip u (D.bits (π x) (π y)))
  subtraction : ∀ x y, e y - e x - e (y-x) = e (D.tip u (D.bits (π (y-x)) (π x)))
  count : (carrySet e).ncard ≤ 2 ^ D.size

/-- Lemma 20.1(2), addendum Proposition 33(a,c). Start with any
chart on the extension, then use the cyclic chart for the given
lifts. The digits use least representatives in the marked basis. -/
theorem chart (hi : Injective ι) (hp : Surjective π) (he : Exact ι π)
    (hu : D.Lifts u π) : ∃ e, Chart D ι π u e := by
  obtain ⟨e₀, g₀, hi₀, hp₀⟩ := exists_goodChart_of_exact ι π hi hp he
  have hu₀ : D.Lifts u g₀.proj := hp₀.symm ▸ hu
  obtain ⟨e, g, hi', hp', hr⟩ :=
    CyclicCoordinates.Claims.of_prerequisites.forms D g₀ u hu₀
  have hc := CyclicCoordinates.Claims.of_prerequisites.formula D g u hr
  have hι := hi'.trans hi₀
  have hπ := hp'.trans hp₀
  have hsymm (q : Q) (k : K) : e.symm (q, k) = ι k + D.sumUp u q := by
    rw [g.split q k, hr q, ← g.incl_apply, hι, add_comm]
  refine ⟨e, ?_, hsymm, ?_, ?_, hc.byte⟩
  · intro x
    have hx : π x = (e x).1 := by rw [← hπ, g.proj_apply]
    have hy := hsymm (e x).1 (e x).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at hy
    rw [split, hx, Prod.mk.injEq]
    exact ⟨rfl, sub_eq_iff_eq_add.mpr hy⟩
  · intro x y
    rw [← hπ]
    exact hc.add x y
  · intro x y
    rw [← hπ]
    exact hc.sub x y

/-- The change of subtraction law at fixed temperature costs at
most one bit per generator under the square root (Lemma 20.1).
The estimate applies to the very same chart as the transport. -/
theorem Chart.cost [Finite X] {e : X ≃ Q × K} (c : Chart D ι π u e)
    {T : ℝ} (hT : 0 ≤ T) :
    carryCost e T ≤ 2 * T * √(D.size * Real.log 2) :=
  carryCost_le c.count hT

/-- Each term used for correction is in the kernel of the extension. -/
theorem step_kernel (hu : D.Lifts u π) (i : D.Ix) :
    π ((Digit.val ^ D.n i) • u i) = 0 := by
  rw [map_nsmul, hu i]
  apply D.roll.injective
  rw [map_nsmul, CyclicCoordinates.gen, AddEquiv.apply_symm_apply, map_zero]
  funext j
  rw [Pi.smul_apply, Pi.zero_apply]
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · rw [Pi.single_eq_of_ne h, smul_zero]

/-- The bit recorded by OAI's formula is precisely the overflow test
of addendum Proposition 33(c) (`prop:cyclic`). -/
theorem overflow (x y : Q) (i : D.Ix) :
    D.bits x y i = true ↔ Digit.val ^ D.n i ≤ (D.roll x i).val + (D.roll y i).val := by
  rw [CyclicCoordinates.bits, decide_eq_true_eq, map_add, Pi.add_apply, ZMod.val_add]
  exact ⟨fun he => le_of_not_gt fun h => he (Nat.mod_eq_of_lt h),
    fun h he => (not_lt_of_ge h) (he ▸ Nat.mod_lt _ (NeZero.pos _))⟩

open CyclicCoordinates in
/-- Both conditional entropy costs of changing the subtraction rule
are bounded by the *number* of cyclic factors, even for unrelated lifts.
This is the uniformity used in §21. -/
theorem Chart.entropy [Alphabet X] {e : X ≃ Q × K} (c : Chart D ι π u e) :
    shannon (joint e) - shannon (left e) ≤ D.size * Real.log 2 ∧
    shannon (joint e) - shannon (right e) ≤ D.size * Real.log 2 := by
  have h := Claims.of_prerequisites.spill e
  have hb := h.correction.trans (Claims.of_prerequisites.size_bound e c.count)
  exact ⟨h.first.trans hb, h.second.trans hb⟩

end
end SectionConjecture.LogBound.Cyclic
