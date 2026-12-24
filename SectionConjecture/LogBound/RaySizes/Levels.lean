import SectionConjecture.LogBound.RaySizes.Digits

/-!
# The common flag at each family of taps

Sections 15 and 21.4. Retain just the partition at every site,
including level zero. In a common chart this records precisely the
coordinates whose tops have not yet been passed.
-/

namespace SectionConjecture.LogBound.RaySizes

noncomputable section
open Flags
open scoped Classical

variable {A : Type} [AddCommGroup A] {n cap : ℕ} {D : Chain A}
    {c : Chart A n} {p q : Profile}

/-- The partitions seen at a fixed list of tap sites. -/
abbrev Sites (A : Type) [AddCommGroup A] (cap : ℕ) :=
  Fin (cap + 1) → Setoid (AddChar A ℂ)

/-- The actual restrictions used for a subgroup flag. -/
@[instance_reducible] def levels (D : Chain A) (cap : ℕ) : Sites A cap :=
  fun i => Setoid.ker (QuotientAddGroup.mk' (ann (D i)))

/-- Equality of all coordinates lying above the tap. -/
@[instance_reducible] def slots (c : Chart A n) (p : Profile) (cap : ℕ) : Sites A cap :=
  fun i => Setoid.ker (digits c p i)

/-- Evaluation by adapted coordinates is independent of the
chart as a family of partitions, including at both extremes. -/
theorem same (h : c.Reads D p) : slots c p cap = levels D cap := by
  funext i
  refine Setoid.ext fun x y => ?_
  exact (fibres h i x y).trans QuotientAddGroup.eq_iff_sub_mem.symm

/-- At time zero the whole group occurs at the first tap and
all further taps are singletons. -/
theorem cold (c : Chart A n) : c.Reads (single ⊥) Profile.zero := by
  intro i x y
  cases i with
  | zero =>
    simp only [single, ann_top, AddSubgroup.mem_bot, sub_eq_zero]
    refine ⟨by rintro rfl; exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
    rintro ⟨hu, hv⟩
    exact c.inj x y (fun j _ hj => hu j hj (Nat.zero_le _))
      (fun j _ hj => hv j hj (Nat.zero_le _))
  | succ i =>
    have hb : single (⊥ : AddSubgroup A) (i + 1) = ⊥ := by cases i <;> rfl
    simp [hb, ann_bot, Profile.zero]

end
end SectionConjecture.LogBound.RaySizes
