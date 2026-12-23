import SectionConjecture.LogBound.AffinePackets.Receivers

/-!
# A closed marked sample realizing a prescribed unmarked branch

Proposition 12.1. Impose any further principal open before choosing
the point. The same point satisfies the height estimate, the complete
fibre count and the unmarked local conditions on the selected lifts.
-/

open SAV IntermediateField
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets.Graph

open Marking Fibres

noncomputable section

variable {F ι : Type} [Field F] {p : ℕ} [Fact p.Prime] [Algebra F ℂ_[p]]
  {A : AbVar F} {L E : IntermediateField F ℂ_[p]}
  {x : ι → ℂ_[p]} {G : Graph E x L} {h : ℕ}
  {N : ℕ} [NeZero N] {D : Generic A L h N} {B : D.Charts}

/-- The unmarked condition to be enforced separately over each
parameter value in the disk. -/
def HasBranches (G : Graph E x L) (disk : Set (ι → ℂ_[p]))
    (ok : (G.ring →ₐ[E] ℂ_[p]) → Prop) : Prop :=
  ∀ z ∈ disk, ∃ u : G.ring →ₐ[E] ℂ_[p], u ∘ G.parameters = z ∧ ok u

/-- The actual unmarked coordinate map associated to a labelled lift. -/
def Extensions.ground {Y : Auxiliary G B} {s : Sample E (G.model B)}
    {disk : Set (ι → ℂ_[p])} {R : Representatives s disk (G.coord B) E.val.toRingHom}
    (X : Extensions Y R) (i : R.reps) : G.ring →ₐ[E] ℂ_[p] :=
  (X.eval i).comp (Subalgebra.inclusion Y.incl)

/-- A point, distinct parameter values and compatible lifts to the
algebra separating all labels. -/
structure Chosen (Y : Auxiliary G B) (disk : Set (ι → ℂ_[p]))
    (ok : (G.ring →ₐ[E] ℂ_[p]) → Prop) (H ρ : ℝ) (a : G.model B) where
  s : Sample E (G.model B)
  avoids : s.point a ≠ 0
  gives : s.Gives disk (G.coord B) H ρ
  R : Representatives s disk (G.coord B) E.val.toRingHom
  mass : ρ / sheetDegree E (G.coord B) ≤ (R.reps.ncard : ℝ) / Module.finrank E s.L
  X : Extensions Y R
  branch : ∀ i, ok (X.ground i)

variable [CharZero F] [NumberField E] {disk : Set (ι → ℂ_[p])} {H ρ : ℝ}
  {ok : (G.ring →ₐ[E] ℂ_[p]) → Prop}

/-- This choice precedes all local comparison roots and all requests. -/
theorem choose (Y : Auxiliary G B) (hx : AlgebraicIndependent E x)
    (hd : 0 < (E ⊔ adjoin F (Set.range x)).relfinrank L)
    (hp : Packets disk H ρ) (hb : G.HasBranches disk ok)
    (a : G.model B) (ha : a ≠ 0) : Nonempty (Chosen Y disk ok H ρ a) := by
  obtain ⟨b, hn, h⟩ := Y.extend_all hx hd
  obtain ⟨s,hs,hne⟩ := hp E (G.model B) (G.coord B) (G.positive B hx hd) (a*b)
    (mul_ne_zero ha hn)
  rw [map_mul, mul_ne_zero_iff] at hne
  obtain ⟨R,hR⟩ := representatives hs E.val.toRingHom
  choose u hu hok using fun i : R.reps => hb _ (R.inside i.val i.property)
  obtain ⟨X,hX⟩ := h s hne.2 R u hu
  refine ⟨s, hne.1, hs, R, hR, X, fun i => ?_⟩
  have eq : X.ground i = u i := AlgHom.ext (hX i)
  exact eq.symm ▸ hok i

end
end SectionConjecture.LogBound.AffinePackets.Graph
