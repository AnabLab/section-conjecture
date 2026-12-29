import SectionConjecture.LogBound.SeedEstimates.WireGraph
import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Relabel

/-!
# Identifying the input action of a measured page

Trmark 298–318. When the action agrees on each of two lists, it
agrees on their ordered join. The action on the wire is determined
by the change of labels on the original page.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.SameHom

open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid

/-- Pair two endomorphisms in the original left and right orders. -/
theorem join : ∀ᵂ M, ∀ {A B X Y : Wire} {f : Hom A A} {g : Hom B B}
    {u : Hom X X} {v : Hom Y Y}, A = X → B = Y → SameHom f u → SameHom g v →
    SameHom (f.prodMap g) (u.prodMap v) := by
  eventually M =>
  intro A B X Y f g u v ha hb hf hg
  unfold SameHom at *
  unfold Hom.prodMap
  transfer +merge [ha, hb, hf, hg]
  cases ha
  cases hb
  cases hf
  cases hg
  rfl

/-- The specified relabelling determines its action even if the two wire presentations differ. -/
theorem input : ∀ᵂ M, ∀ {A X : Wire} {f s : Hom A A} {u : Hom X X}
    {π : Relabel A A} {δ : Relabel X X},
    A = X → SameHom f u → ☆(HEq π δ) → δ.Mirrors u → π.Mirrors s → s = f := by
  eventually M =>
  intro A X f s u π δ ha hf hp hu hs
  unfold Relabel.Mirrors at hu hs
  unfold SameHom at hf
  transfer +merge [ha, hf, hp, hu, hs]
  cases ha
  cases hf
  cases hp
  exact (A.trEquiv A).injective (hs.trans hu.symm)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.SameHom
