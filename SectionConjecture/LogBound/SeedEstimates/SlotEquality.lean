import SectionConjecture.LogBound.SeedEstimates.GeometricLeaves

/-!
# Ordered notes in composite slots

The identification keeps the entire smooth sample, including its dyadic
marking, and the order of the index. Both factors use the same lift of
the same centre at the same phase.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid Transport

universe z v
variable {Ctr : Type z} {L : Ctr → Type v}

namespace LeafData

/-- Comparison before the order of the chosen slot is forgotten. -/
def RealizesAt [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
    (a : LeafData S Ctr L) (c : Ctr) (l : L c) {β : ★ℝ} (h : S.Phase β)
    {n : FI} (Y : ★(Smooth n.α)) : Prop :=
  let i := ixOf a.ν.J
  let y : Scale.Sm i := a.note c l h
  ☆((⟨i, y⟩ : Σ k : FI, Smooth k.α) = ⟨n, Y⟩)

theorem RealizesAt.congr [M : World] [Arith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {a : LeafData S Ctr L} {c : Ctr} {l : L c} {β : ★ℝ} {h : S.Phase β}
    {n : FI} {Y Z : ★(Smooth n.α)} (r : a.RealizesAt c l h (n := n) Y) (e : Y = Z) :
    a.RealizesAt c l h (n := n) Z := e ▸ r

theorem RealizesAt.dual {n : FI} :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M] {S : Transport.Scale}
      {Ctr : Type z} {L : Ctr → Type v}
      {a : LeafData S Ctr L} {c : Ctr} {l : L c} {β : ★ℝ} {h : S.Phase β}
      {Y : ★(Smooth n.α)}, a.RealizesAt c l h (n := n) Y →
      a.dual.RealizesAt c l h (n := n) ☆(Y.dual) := by
  eventually M =>
  intro _ _ _ S Ctr L a c l β h Y r
  let i := ixOf a.ν.J
  let y : Scale.Sm i := a.note c l h
  change ☆((⟨i, y⟩ : Σ k : FI, Smooth k.α) = ⟨n, Y⟩) at r
  change ☆((⟨i, ⬡(☆(Smooth.dual y))⟩ : Σ k : FI, Smooth k.α) = ⟨n, ⬡(☆(Y.dual))⟩)
  transfer +merge [r]
  cases r
  rfl

theorem RealizesAt.tensor {n n' : FI} :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M] {S : Transport.Scale}
      {Ctr : Type z} {L : Ctr → Type v}
      {a b : LeafData S Ctr L} {c : Ctr} {l : L c} {β : ★ℝ} {h : S.Phase β}
      {Y : ★(Smooth n.α)} {Z : ★(Smooth n'.α)},
      a.RealizesAt c l h (n := n) Y → b.RealizesAt c l h (n := n') Z →
      (a.tensor b).RealizesAt c l h (n := FI.of (n.α × n'.α)) ☆(Y.tensor Z) := by
  eventually M =>
  intro _ _ _ S Ctr L a b c l β h Y Z r s
  let i := ixOf a.ν.J
  let j := ixOf b.ν.J
  let y : Scale.Sm i := a.note c l h
  let z : Scale.Sm j := b.note c l h
  change ☆((⟨i, y⟩ : Σ k : FI, Smooth k.α) = ⟨n, Y⟩) at r
  change ☆((⟨j, z⟩ : Σ k : FI, Smooth k.α) = ⟨n', Z⟩) at s
  let k := i.prod j
  let t : Scale.Sm k := Displaced.tensSeed (i := a.ν.J) (j := b.ν.J) y z
  change ☆((⟨k, t⟩ : Σ q : FI, Smooth q.α) = ⟨FI.of (n.α × n'.α), ⬡(☆(Y.tensor Z))⟩)
  dsimp only [t, k, Displaced.tensSeed, Ix.prod]
  transfer +merge [r, s]
  cases r
  cases s
  rfl

theorem RealizesAt.unit :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M] {S : Transport.Scale}
      {Ctr : Type z} {L : Ctr → Type v}
      (c : Ctr) (l : L c) {β : ★ℝ} (h : S.Phase β),
      (LeafData.unit S L).RealizesAt c l h (n := FI.of Unit) ☆(Smooth.unit Unit) := by
  eventually M =>
  intro _ _ _ S Ctr L c l β h
  dsimp only [RealizesAt, LeafData.unit]
  transfer +merge
  rfl

end LeafData
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
