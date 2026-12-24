import SectionConjecture.LogBound.ShortTranslations.Evaluation

/-!
# The preimage of a constant test after moving the centre

Lemma 20.2 (`lem:nominated`) and Addendum `lem:digits`. Only the width of the tested interval is needed.
-/

namespace SectionConjecture.LogBound.ShortTranslations

noncomputable section

open Ranks DigitBlocks
variable {h d b l w : ℕ}

variable {m : ℕ}

/-- Displacement and request have the same first m binary digits.
The displacement is in the common basis of cycles. -/
def Agrees (m : ℕ) (ν : Request h d) (z : Fin h → ZMod (2 ^ b)) : Prop :=
  ∀ i, z i - ν.exp i ∈ deep _ m

/-- Displacements agreeing on the supplied digits can be used on
every shorter interval in the band, including an empty interval. -/
theorem Agrees.read {ν : Request h d} {z : Fin h → ZMod (2 ^ b)}
    (hz : Agrees m ν z) (hw : w ≤ b) (hm : w ≤ m) (i : Fin h) :
    lower hw (z i) = (ν.exp i : ZMod (2 ^ w)) := by
  have h₁ := (lower_zero hw _).mpr (DigitBlocks.antitone _ hm (hz i))
  rwa [map_sub, map_natCast, sub_eq_zero] at h₁

/-- After imposing divisibility by 2^l we need only w digits of
the argument to test divisibility by 2^(l+w). A common unit has
no effect, even for the ring of the empty interval. -/
theorem interval {ν : Request h d} {z : Fin h → ZMod (2 ^ b)}
    (hz : Agrees m ν z) (hw : l + w ≤ b) (hm : w ≤ m)
    {u : ZMod (2 ^ b)} (hu : IsUnit u) {x : Block h d b} (hx : x ∈ deep _ l) :
    u * value z x ∈ deep _ (l + w) ↔ row ν b x ∈ deep _ (l + w) := by
  obtain ⟨y, rfl⟩ := hx
  rw [map_nsmul, map_nsmul, mul_smul_comm, ← shifted_zero hw,
    ← shifted_zero hw, map_mul, (hu.map _).mul_right_eq_zero]
  rw [reduce _ ν z (hz.read _ hm) y]

/-- Every additive equivalence preserves coefficient divisibility
in both directions. -/
theorem depth {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (x : A) (l : ℕ) : e x ∈ deep B l ↔ x ∈ deep A l := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨e.symm y, by rw [← map_nsmul, hy, e.symm_apply_apply]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e y, (map_nsmul e _ _).symm⟩

/-- Preimage of the two conditions defining D. The constant
entry in the arc frame is evaluated in the common polynomial
basis, and the divisibility of the rest of the vector is preserved. -/
theorem transfer {ν : Request h d} {z : Fin h → ZMod (2 ^ b)}
    (hz : Agrees m ν z) {n : ℕ} (hl : l ≤ n) (hn : n ≤ b) (hm : n - l ≤ m)
    {u : ZMod (2 ^ b)} (hu : IsUnit u) (e : Block h d b ≃+ Block h d b)
    (x : Block h d b) (he : e x (origin h d) = u * value z x) :
    e x ∈ deep _ l ∧ e x (origin h d) ∈ deep _ n ↔
      x ∈ deep _ l ∧ row ν b x ∈ deep _ n := by
  rw [depth, he]
  refine and_congr_right fun hx => ?_
  have h₁ : l + (n - l) ≤ b := by omega
  simpa only [Nat.add_sub_of_le hl] using interval hz h₁ hm hu hx

end
end SectionConjecture.LogBound.ShortTranslations
