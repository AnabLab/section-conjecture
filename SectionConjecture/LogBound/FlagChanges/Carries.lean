import SectionConjecture.LogBound.Flags.Slots

/-!
# Exact correspondence of subgroup tests

Section 21.7 (`sec:fivechecks`). Work before taking the dual label partitions.
-/

namespace SectionConjecture.LogBound.FlagChanges

noncomputable section

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]

/-- Exact correspondence under a change of the ambient register.
It allows different source and target groups. -/
def Carries (e : A ≃+ B) (U : AddSubgroup A) (V : AddSubgroup B) : Prop :=
  ∀ x, e x ∈ V ↔ x ∈ U

namespace Carries

variable {e : A ≃+ B} {f : C ≃+ D} {U : AddSubgroup A} {V : AddSubgroup B}
  {S : AddSubgroup C} {T : AddSubgroup D}

/-- The full input is carried without a condition. -/
theorem top (e : A ≃+ B) : Carries e ⊤ ⊤ := fun _ => iff_of_true trivial trivial

/-- The literal zero in either raw register is respected. -/
theorem bot (e : A ≃+ B) : Carries e ⊥ ⊥ := by
  intro x
  simp

/-- Independent changes of two factors. -/
theorem prod (hu : Carries e U V) (hs : Carries f S T) :
    Carries (e.prodCongr f) (U.prod S) (V.prod T) :=
  fun x => and_congr (hu x.1) (hs x.2)

/-- Commuting maps take corresponding subgroups to
corresponding images, also for noninjective maps. -/
theorem image (hu : Carries e U V) (p : A →+ C) (q : B →+ D)
    (he : ∀ x, f (p x) = q (e x)) : Carries f (U.map p) (V.map q) := by
  intro x
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ⟨z, (hu z).mp hy, f.injective ((he z).trans hx)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e z, (hu z).mpr hz, (he z).symm⟩

/-- Convert exact correspondence into equality on subgroups. -/
theorem eq (hu : Carries e U V) : U.map e.toAddMonoidHom = V := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [hu]
  constructor
  · rintro ⟨z, hz, he⟩
    exact e.injective he ▸ hz
  · exact fun hy => ⟨y, hy, rfl⟩

end Carries

open Flags

/-- The change of both raw groups with the same scalar
inclusion. The equivalence Q retains the full polynomial
preimage on both sides. -/
structure Change (r t : Registers) where
  left : r.A ≃+ t.A
  right : r.B ≃+ t.B
  middle : r.Q ≃+ t.Q
  commutes : ∀ x y, left (r.inc (x,y)) = t.inc (middle x, right y)
  c : Carries right r.c t.c
  cx : Carries right r.cx t.cx
  cxo : Carries right r.cxo t.cxo

namespace Change

variable {r t : Registers} (a : Change r t)

/-- Both registers at the same time. -/
def both : r.AB ≃+ t.AB := a.left.prodCongr a.right

/-- The shear uses the same transformed scalar on both sides. -/
theorem inclusion (y : r.B) : a.left (r.f y) = t.f (a.right y) := by
  have h := a.commutes 0 y
  rw [map_zero] at h
  exact h

/-- Independent conditions on the presented subgroup are
transported without choosing a section of the polynomial map. -/
theorem present {I : AddSubgroup r.Q} {J : AddSubgroup t.Q}
    {U : AddSubgroup r.B} {V : AddSubgroup t.B}
    (hi : Carries a.middle I J) (hu : Carries a.right U V) :
    Carries a.left (r.present I U) (t.present J V) :=
  (hi.prod hu).image r.inc t.inc fun x => a.commutes x.1 x.2

/-- The shear on an entire pair commutes with the change. -/
theorem pair {I : AddSubgroup r.A} {J : AddSubgroup t.A}
    {U : AddSubgroup r.B} {V : AddSubgroup t.B}
    (hi : Carries a.left I J) (hu : Carries a.right U V) :
    Carries a.both (r.pair I U) (t.pair J V) := by
  apply (hi.prod hu).image r.shear t.shear
  rintro ⟨x, y⟩
  exact Prod.ext ((map_add a.left _ _).trans (congrArg (a.left x + ·) (a.inclusion y))) rfl

end Change

end
end SectionConjecture.LogBound.FlagChanges
