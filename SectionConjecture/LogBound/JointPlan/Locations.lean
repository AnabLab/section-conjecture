import SectionConjecture.LogBound.JointPlan.Grid

/-!
# Period coordinates of the division labels

Proposition 12.1(1) (`prop:two`). Only surjectivity onto
the fibre and the count of labels are used. In particular
one need not coordinate the ordering of the divisions over
different embeddings.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section


variable {D h : ℕ} {I : Type} [Fintype I] {x : I → UnitAddTorus (Fin h)}

/-- The complex conclusion of the marked sample in period coordinates.
Only the given fibre has to be covered. -/
def Fibre (D : ℕ) (x : I → UnitAddTorus (Fin h)) : Prop :=
  Fintype.card I = D ^ h ∧ ∃ a : UnitAddTorus (Fin h),
    ∀ y, D • y = D • a → ∃ i, x i = y

/-- Transfer the enumeration of `Points.complex` at a single
embedding by any choice of real period coordinates. -/
theorem Fibre.transport {A : Type} [AddCommGroup A] (b : A ≃+ UnitAddTorus (Fin h))
    (a : A) (v : I → A) (hi : Fintype.card I = D ^ h)
    (he : ∀ y, D • y = D • a ↔ ∃! i, v i = y) :
    Fibre D (b ∘ v) := by
  refine ⟨hi, b a, fun y hy => ?_⟩
  have hh := congrArg b.symm hy
  rw [map_nsmul, map_nsmul, b.symm_apply_apply] at hh
  obtain ⟨i, hi, -⟩ := (he _).mp hh
  exact ⟨i, (congrArg b hi).trans (b.apply_symm_apply y)⟩

/-- A single coordinate step has exact additive order D.
Translate all tuples of such steps and choose a label for each.
The count makes the resulting injection a bijection. -/
theorem Fibre.grid (hd : 0 < D) (hx : Fibre D x) : Grid D x := by
  obtain ⟨hi, a, ha⟩ := hx
  let s : AddCircle (1 : ℝ) := ↑((1 : ℝ) / D)
  have hs : addOrderOf s = D := AddCircle.addOrderOf_period_div hd
  have hz : D • s = 0 := hs ▸ addOrderOf_nsmul_eq_zero s
  let y (u : Fin h → Fin D) : UnitAddTorus (Fin h) := fun j => a j + (u j).val • s
  have hf (u : Fin h → Fin D) : D • y u = D • a := by
    funext j
    simp only [Pi.smul_apply, y, smul_add, smul_comm D (u j).val s, hz, smul_zero, add_zero]
  choose f hfx using fun u => ha (y u) (hf u)
  have inj : Function.Injective f := by
    intro u v e
    have he : y u = y v := (hfx u).symm.trans (e ▸ hfx v)
    funext j
    apply Fin.ext
    refine nsmul_injOn_Iio_addOrderOf (x := s) ?_ ?_ (add_left_cancel (congrFun he j))
    · rw [Set.mem_Iio, hs]
      exact (u j).isLt
    · rw [Set.mem_Iio, hs]
      exact (v j).isLt
  have bij := (Fintype.bijective_iff_injective_and_card f).2
    ⟨inj, by rw [hi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]⟩
  let e := Equiv.ofBijective f bij
  refine ⟨a, e.symm, fun i j => ?_⟩
  have he : x i = y (e.symm i) := (congrArg x (e.apply_symm_apply i)).symm.trans (hfx _)
  rw [he]
  simpa only [mul_one] using congrArg (a j + ·)
    (AddCircle.natCast_div_mul_eq_nsmul (1 : ℝ) D 1 (e.symm i j).val).symm

end
end SectionConjecture.LogBound.JointPlan
