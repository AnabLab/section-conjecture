import SectionConjecture.AbelianVarieties.Points

/-!
# Algebraic homomorphisms acting on geometric points

All order and projection calculations for Proposition 11.1 are
calculations with actual homomorphisms on points. Retain the
representing morphism to control the dimension of the image.
-/

open SAV CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace SectionConjecture.AV

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {A B G : AbVar k}

/-- Action on K-points given by a morphism over k. -/
def Represented (f : A.Point K →+ B.Point K) : Prop :=
  ∃ g : A.sch ⟶ B.sch, ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ g

namespace Represented

variable {f g : A.Point K →+ B.Point K}

theorem zero : Represented (0 : A.Point K →+ B.Point K) :=
  ⟨1, fun x => (MonObj.comp_one (Additive.toMul x)).symm⟩

theorem id : Represented (AddMonoidHom.id (A.Point K)) :=
  ⟨𝟙 _, fun _ => (Category.comp_id _).symm⟩

theorem comp {h : B.Point K →+ G.Point K} (hh : Represented h) (hf : Represented f) :
    Represented (h.comp f) := by
  obtain ⟨u, hu⟩ := hh
  obtain ⟨v, hv⟩ := hf
  refine ⟨v ≫ u, fun x => ?_⟩
  rw [AddMonoidHom.comp_apply, hu, hv, Category.assoc]

theorem add (hf : Represented f) (hg : Represented g) : Represented (f + g) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨u * v, fun x => ?_⟩
  change Additive.toMul (f x) * Additive.toMul (g x) = _
  rw [hu, hv, MonObj.comp_mul]

theorem neg (hf : Represented f) : Represented (-f) := by
  obtain ⟨u, hu⟩ := hf
  refine ⟨u⁻¹, fun x => ?_⟩
  change (Additive.toMul (f x))⁻¹ = _
  rw [hu, GrpObj.comp_inv]

theorem sub (hf : Represented f) (hg : Represented g) : Represented (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem nsmul (hf : Represented f) (n : ℕ) : Represented (n • f) := by
  obtain ⟨u, hu⟩ := hf
  refine ⟨u ^ n, fun x => ?_⟩
  change Additive.toMul (f x) ^ n = _
  rw [hu, MonObj.comp_pow]

theorem sum {I : Type} (s : Finset I) {f : I → A.Point K →+ B.Point K}
    (hf : ∀ i ∈ s, Represented (f i)) : Represented (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Represented

/-- Image of the integral geometric endomorphisms on K-points. -/
def endos (A : AbVar k) (K : Type) [Field K] [Algebra k K] :
    AddSubgroup (A.Point K →+ A.Point K) where
  carrier := { f | Represented f }
  zero_mem' := Represented.zero
  add_mem' := fun hf hg => Represented.add hf hg
  neg_mem' := fun hf => Represented.neg hf

end
end SectionConjecture.AV
