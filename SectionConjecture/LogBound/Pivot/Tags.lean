import SectionConjecture.LogBound.Pivot.Solutions
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

/-!
# Pointwise solutions of the tagged presentations

Lemma 22.2 (`lem:pivot`), under the presentation operations of [S].
Use the actual tagged coordinates of the two branches.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Tags

/-- The left coordinates of a tagged sum, before the output operation. -/
abbrev left (p q : PP X) : p.portLayout.port → (p.sum q).portLayout.port :=
  PortLayout.tag (fun b => (p.sides q b).portLayout) false

/-- The right coordinates of the same sum. -/
abbrev right (p q : PP X) : q.portLayout.port → (p.sum q).portLayout.port :=
  PortLayout.tag (fun b => (p.sides q b).portLayout) true

/-- Pointwise solution rule for [S]'s presentation of a join. -/
theorem merge (p q : PP X) (v : (p.sum q).portLayout.port → ℂ) (z : X → ℂ) :
    (p.merge q 1).Sol v z ↔ ∃ a b, p.Sol (v ∘ left p q) a ∧
      q.Sol (v ∘ right p q) b ∧ a + b = z := by
  unfold PP.merge
  rw [PP.sol_push]
  constructor
  · rintro ⟨x, h, e⟩
    obtain ⟨h₁, h₂⟩ := (p.sol_sum q v x).mp h
    rw [fromCols_mulVec, one_mulVec, one_mulVec] at e
    exact ⟨_, _, h₁, h₂, e⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨Sum.elim a b, (p.sol_sum q v _).mpr ⟨ha, hb⟩, by
      rw [fromCols_mulVec_sumElim, one_mulVec, one_mulVec]⟩

/-- Pullback along the diagonal imposes equality, independently of
the auxiliary splitting chosen inside [S]. -/
theorem guard (p q : PP X) (v : (p.sum q).portLayout.port → ℂ) (z : X → ℂ) :
    (p.guardAlong q 1).Sol v z ↔
      p.Sol (v ∘ left p q) z ∧ q.Sol (v ∘ right p q) z := by
  unfold PP.guardAlong
  rw [PP.sol_pull, PP.sol_sum, fromRows_mulVec, one_mulVec]
  rfl

omit [Fintype X] [DecidableEq X] in
/-- Distinct branches of a tagged sum use disjoint port coordinates. -/
theorem disjoint (p q : PP X) (a : p.portLayout.port) (b : q.portLayout.port) :
    left p q a ≠ right p q b := by
  let m := fun i => (p.sides q i).portLayout
  intro h
  have e := PortLayout.tag_sigma_injective m (a₁ := ⟨false, a⟩) (a₂ := ⟨true, b⟩) h
  exact Bool.false_ne_true (congrArg Sigma.fst e)

end Tags

/-- One local injection for each leaf, with pairwise disjoint images. -/
structure Slots (M N : PortLayout) (J : Type) where
  pick : J → M.port → N.port
  inj : Function.Injective (Function.uncurry pick)
  loc : ∀ j, M.net.Local N.net (pick j)

namespace Slots

variable {M N : PortLayout} {J K : Type}

/-- The projection to an individual leaf uses an injective port map. -/
theorem injective (F : Slots M N J) (j : J) : Function.Injective (F.pick j) :=
  fun a b e => congrArg Prod.snd (F.inj (a₁ := (j, a)) (a₂ := (j, b)) e)

/-- A single port space at the starting leaf. -/
def single (M : PortLayout) : Slots M M Unit where
  pick _ := id
  inj := by
    rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ e
    exact congrArg (Prod.mk ()) e
  loc _ := M.net.local_id

/-- Combine the injections through exactly the tags used by [S]. -/
def append (p q : PP X) (F : Slots M p.portLayout J) (G : Slots M q.portLayout K) :
    Slots M (p.sum q).portLayout (J ⊕ K) where
  pick := Sum.elim (fun j => Tags.left p q ∘ F.pick j) (fun k => Tags.right p q ∘ G.pick k)
  inj := by
    let m := fun i => (p.sides q i).portLayout
    rintro ⟨j|k, x⟩ ⟨i|l, y⟩ h
    · have h₁ := PortLayout.tag_injective m false (a₁ := F.pick j x) (a₂ := F.pick i y) h
      have h₂ := F.inj (a₁ := (j, x)) (a₂ := (i, y)) h₁
      exact congrArg (Prod.map (Sum.inl : J → J ⊕ K) id) h₂
    · exact (Tags.disjoint p q (F.pick j x) (G.pick l y) h).elim
    · exact (Tags.disjoint p q (F.pick i y) (G.pick k x) h.symm).elim
    · have h₁ := PortLayout.tag_injective m true (a₁ := G.pick k x) (a₂ := G.pick l y) h
      have h₂ := G.inj (a₁ := (k, x)) (a₂ := (l, y)) h₁
      exact congrArg (Prod.map (Sum.inr : K → J ⊕ K) id) h₂
  loc := by
    let m := fun i => (p.sides q i).portLayout
    rintro (j|k)
    · exact (PortLayout.tag_local m false).comp (F.loc j)
    · exact (PortLayout.tag_local m true).comp (G.loc k)

end Slots

end
end SectionConjecture.LogBound.Pivot
