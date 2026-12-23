import SectionConjecture.LogBound.Shear.Arrows

/-!
# The paired shear diagram

Lemma 17.3 (`lem:inclusion`), keeping the two real copies
of each label on the same side of the measured product.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Shear

noncomputable section

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- The shear of §16 before a choice of ambient presentations. -/
def move (f : B →+ A) : A × B →+ A × B where
  toFun x := (x.1 + f x.2, x.2)
  map_zero' := by simp
  map_add' := by
    intro x y
    ext <;> simp [add_add_add_comm]

theorem move_injective (f : B →+ A) : Function.Injective (move f) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  change (x + f y, y) = (z + f w, w) at h
  rw [Prod.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  exact Prod.ext (add_right_cancel h) rfl

/-- Put the two A slots together, and likewise for B. -/
def separate (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    (A × B) × (A × B) →+ (A × A) × (B × B) where
  toFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The subgroup test after changing coordinates. -/
def mixed (f : B →+ A) (S : AddSubgroup A) (T : AddSubgroup B) :=
  (S.prod T).map (move f)

/-- The map on the individual paired subgroups. -/
def join (f : B →+ A) (S : AddSubgroup A) (T : AddSubgroup B) :
    (S.prod S) × (T.prod T) →+ (mixed f S T).prod (mixed f S T) where
  toFun z := ⟨(move f (z.1.1.1, z.2.1.1), move f (z.1.1.2, z.2.1.2)),
    ⟨⟨_, ⟨z.1.2.1, z.2.2.1⟩, rfl⟩, ⟨_, ⟨z.1.2.2, z.2.2.2⟩, rfl⟩⟩⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero (move f)) (map_zero (move f)))
  map_add' x y := Subtype.ext (Prod.ext (map_add (move f) (x.1.1.1,x.2.1.1) (y.1.1.1,y.2.1.1))
    (map_add (move f) (x.1.1.2,x.2.1.2) (y.1.1.2,y.2.1.2)))

/-- Exact identification of the two copies, also valid when
either subgroup is trivial. -/
theorem join_bijective (f : B →+ A) (S : AddSubgroup A) (T : AddSubgroup B) :
    Function.Bijective (join f S T) := by
  constructor
  · intro x y h
    have h₁ : (x.1.1.1, x.2.1.1) = (y.1.1.1, y.2.1.1) :=
      move_injective f (congrArg (fun z => z.1.1) h)
    have h₂ : (x.1.1.2, x.2.1.2) = (y.1.1.2, y.2.1.2) :=
      move_injective f (congrArg (fun z => z.1.2) h)
    rw [Prod.mk.injEq] at h₁ h₂
    exact Prod.ext (Subtype.ext (Prod.ext h₁.1 h₂.1)) (Subtype.ext (Prod.ext h₁.2 h₂.2))
  · rintro ⟨⟨p,q⟩, hp, hq⟩
    obtain ⟨⟨a,b⟩, ⟨ha,hb⟩, ep⟩ := hp
    obtain ⟨⟨c,d⟩, ⟨hc,hd⟩, eq⟩ := hq
    exact ⟨(⟨(a,c),ha,hc⟩, ⟨(b,d),hb,hd⟩), Subtype.ext (Prod.ext ep eq)⟩

end
end SectionConjecture.LogBound.Shear
