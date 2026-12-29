import SectionConjecture.LogBound.AbelianPanel.Cone

/-!
# Prescribed lifts in a cone basis
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell Module
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

variable {R L M N D ι : Type} [CommRing R] [AddCommGroup L] [AddCommGroup M]
  [AddCommGroup N] [AddCommGroup D] [Module R L] [Module R M] [Module R N] [Module R D]

/-- The lifts of the quotient basis can be prescribed individually. -/
lemma specified_basis (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f)
    (h : Function.Exact f g) (b : Basis Unit R L) (d : Basis ι R N)
    (x : ι → M) (hx : ∀ i, g (x i) = d i) :
    ∃ c : Basis (Unit ⊕ ι) R M, c (.inl ()) = f (b ()) ∧ ∀ i, c (.inr i) = x i := by
  let l := d.constr R x
  have hl : g.comp l = LinearMap.id := d.ext (by intro i; simp [l, hx])
  let e := (h.splitSurjectiveEquiv hf ⟨l, hl⟩).1
  refine ⟨(b.prod d).map e.symm, ?_, fun i => ?_⟩
  · rw [Basis.map_apply]
    change f (b.prod d (.inl ())).1 + l (b.prod d (.inl ())).2 = _
    rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, map_zero l, add_zero]
  · rw [Basis.map_apply]
    change f (b.prod d (.inr i)).1 + l (b.prod d (.inr i)).2 = _
    rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, map_zero, zero_add]
    exact d.constr_basis R x i

/-- Prescribe the image after pullback by correcting along the common boundary. -/
lemma adjust_lift {T : Type} [AddCommGroup T] [Module R T]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (f' : L →ₗ[R] D) (g' : D →ₗ[R] T)
    (p : M →ₗ[R] D) (q : N →ₗ[R] T)
    (h : Function.Exact f g) (h' : Function.Exact f' g') (hg : Function.Surjective g)
    (hf : ∀ x, p (f x) = f' x) (hc : ∀ x, g' (p x) = q (g x))
    (v : N) (w : D) (hw : g' w = q v) :
    ∃ x, g x = v ∧ p x = w := by
  obtain ⟨x, rfl⟩ := hg v
  obtain ⟨y, hy⟩ := (h' (w - p x)).mp (by rw [map_sub, hw, hc, sub_self])
  exact ⟨f y + x, by rw [map_add, h.apply_apply_eq_zero, zero_add],
    by rw [map_add, hf, hy, sub_add_cancel]⟩

end SectionConjecture.LogBound.AbelianPanel
