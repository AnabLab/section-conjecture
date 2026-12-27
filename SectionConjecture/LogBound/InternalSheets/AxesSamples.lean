import SectionConjecture.LogBound.InternalSheets.CommonAxes
import SectionConjecture.LogBound.InternalSheets.SharedSlot
import SectionConjecture.LogBound.MovingGates.ChartChange

/-!
# Sample and cusp slots of the two lists

Trmean 190–237 and 316–323. The internal blocks prescribe the partition into
inner and outer slots. The two axes of the fitted chart belong to the outer
slots, so their values agree with those of either block at every other label.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets.CommonAxes

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PriceRows RowLaws SignedSamples TraceRows MovingGates

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n g : ℕ} {q : ℝ} {c : Parameters} {A : Type}
  {m : A → MarkedRows hk b j n q (c.ordinary + c.privateDim)} {K : ℝ}

/-- Construct the common axes from the positions assigned before the draw.
The slot prescription proves injectivity even if the roots are named differently
in each block. Only the induced winding of the free variables needs to agree. -/
def ofPositions (ref : A) (axis : ∀ a, Fin g → (m a).L)
    (pos : Fin g ↪ Fin c.ordinary) (w : Winding g)
    (hpos : ∀ a i, (m a).slot (axis a i) = finSumFinEquiv (.inl (pos i)))
    (hK : ∀ a i, (m a).S (axis a i) = K)
    (hw : ∀ a i, (m a).wind (axis a i) * (m a).e (axis a i) = w.powers i)
    (hs : ∀ a i, (m a).shift (axis a i) ^ ((m a).e (axis a i) : ℕ) = w.shift i) :
    CommonAxes m g K where
  ref := ref
  axis a := ⟨axis a, by
    intro i i' he
    apply pos.injective
    apply Sum.inl.inj (β := Fin c.privateDim)
    apply finSumFinEquiv.injective
    rw [← hpos a i, ← hpos a i', he]⟩
  ordinary i := ⟨pos i, hpos ref i⟩
  slot a i := (hpos a i).trans (hpos ref i).symm
  depth := hK
  power a i := (hw a i).trans (hw ref i).symm
  phase a i := (hs a i).trans (hs ref i).symm

variable (p : CommonAxes m g K) (a : A)
  {J : Type} [Fintype J] (d : Axes J) (ψ : J ↪ (m a).L)
  (δ : Fin g → J) (hd : ∀ i, δ i ∈ d.free) (hδ : ∀ i, ψ (δ i) = p.axis a i)

include hd hδ in
/-- Use the actual axes of one internal chart to compare either list at any label.
The slot equalities also give distinctness in the target block. -/
theorem shared_samples (r : MarkedRows hk b j n q (c.ordinary + c.privateDim))
    (js jc : r.L)
    (hs : let i := ψ d.sigma
          ((m a).slot i, (m a).wind i, (m a).shift i, (m a).e i, (m a).S i) =
          (r.slot js, r.wind js, r.shift js, r.e js, r.S js))
    (hc : let i := ψ d.cusp
          ((m a).slot i, (m a).wind i, (m a).shift i, (m a).e i, (m a).S i) =
          (r.slot jc, r.wind jc, r.shift jc, r.e jc, r.S jc)) :
    ψ d.sigma ≠ ψ d.cusp ∧ js ≠ jc ∧
      SharedSlot p.slots (m a) r (ψ d.cusp) jc ∧ SharedSlot p.slots (m a) r (ψ d.sigma) js := by
  simp only [Prod.mk.injEq] at hs hc
  have hne := ψ.injective.ne d.ne.symm
  refine ⟨hne, fun h => hne ((m a).slot.injective ?_), ⟨?_, hc⟩, ⟨?_, hs⟩⟩
  · rw [hs.1, hc.1, h]
  · intro i he
    rw [← p.position a i, ← hδ] at he
    exact ((d.mem_free _).mp (hd i)).1 (ψ.injective ((m a).slot.injective he.symm))
  · intro i he
    rw [← p.position a i, ← hδ] at he
    exact ((d.mem_free _).mp (hd i)).2 (ψ.injective ((m a).slot.injective he.symm))

end
end SectionConjecture.LogBound.InternalSheets.CommonAxes
