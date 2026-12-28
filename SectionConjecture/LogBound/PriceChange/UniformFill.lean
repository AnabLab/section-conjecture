import SectionConjecture.LogBound.PriceChange.UniformDisplay

/-!
# Reference fillers with fixed arithmetic registers

Proof-TemplateProducts §§3–4 and trmean 53–88. Give every spare
width a singleton digit and keep the whole reference register as
the trailing origin. Neither the registers nor the permutation
depends on the price system.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation FlagTests
open TapTemplates ValuedProducts
open AdmissibleGate
open scoped Classical

variable [OperatorBounds] {ι : Type} {X : Reg ι}

namespace UniformDisplay

private theorem singleton_digits (C : PriceSystem ι) (h : FlagTemplateLaws C)
    {n : ℕ} (t : Fin n → ℝ) (ht : ∀ j, 0 ≤ t j) :
    templates C (fun _ : Fin n => unitR) t = hallO C (row (fun _ : Fin n => unitR)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : C.ghz unitR 0 (t 0) = hallO C unitR := by
      have hd := h.dist_ghz_sq Safe.warm_unit (ht 0) (le_refl 0)
      rw [h.ghz_zero, Safe.hasRate_unit.rate, zero_div, zero_mul] at hd
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp hd)
    rw [templates]
    have htail := ih (Fin.tail t) (fun j => ht j.succ)
    erw [he, htail, ← Hall.hallO_pair, run_perm_hallO]

/-- One permutation removes all singleton digit factors at once.
The common width list may have any finite length. -/
theorem origin_of_nonneg (X : Reg ι) {u : List ℝ} (hu : ∀ w ∈ u, 0 ≤ w) :
    UniformDisplay (UniformPoint.origin X) u := by
  let π (i : ι) : (Fin u.length → Unit) × X i ≃ X i :=
    ((Equiv.ofUnique _ PUnit.{1}).prodCongr (Equiv.refl _)).trans (Equiv.punitProd _)
  refine ⟨fun _ => Reg.const ι Unit, X, π, fun C h => ?_⟩
  have ht := singleton_digits C h u.get (fun j => hu _ (List.get_mem u j))
  unfold UniformPoint.permute UniformPoint.pair UniformPoint.digits UniformPoint.origin
  erw [ht, ← Hall.hallO_pair, run_perm_hallO]

/-- Fill all other leaves at the origin while preserving the
entire selected family, including its value at each price. -/
theorem fill {R : Type} (u : R → List ℝ) (r : R)
    {x : UniformPoint X}
    (h : UniformDisplay x (u r)) (hu : ∀ i, ∀ w ∈ u i, 0 ≤ w) :
    ∃ y : R → UniformPoint X, y r = x ∧ ∀ i, UniformDisplay (y i) (u i) := by
  let y := Function.update (fun _ : R => UniformPoint.origin X) r x
  refine ⟨y, Function.update_self .., fun i => ?_⟩
  by_cases hi : i = r
  · subst i
    simpa only [y, Function.update_self] using h
  · simpa only [y, Function.update_of_ne hi] using origin_of_nonneg X (hu i)

end UniformDisplay

end
end SectionConjecture.LogBound.PriceChange
