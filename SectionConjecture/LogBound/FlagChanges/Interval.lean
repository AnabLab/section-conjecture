import SectionConjecture.LogBound.FlagChanges.Carries
import SectionConjecture.LogBound.ShortTranslations.Frame

/-!
# An affine change of a presented polynomial block

Lemma 20.2 (`lem:nominated`). No splitting of the equation variables is needed.
-/

namespace SectionConjecture.LogBound.FlagChanges

noncomputable section

open Ranks DigitBlocks ShortTranslations
variable {h d b l n m : ℕ}
  {Q Q' : Type} [AddCommGroup Q] [AddCommGroup Q']
  {p : Q →+ Ranks.Block h d b} {q : Q' →+ Ranks.Block h d b}
  {e : Q ≃+ Q'} {f : ShortTranslations.Frame h b}

/-- The full coefficient preimage at a given depth, over an
arbitrary kernel. -/
theorem divisible (he : ∀ x, q (e x) = f.act d (p x)) (l : ℕ) :
    Carries e ((deep _ l).comap p) ((deep _ l).comap q) := by
  intro x
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_comap, he]
  exact depth _ _ _

/-- The constant test between consecutive depths, after allowing
all higher digits. -/
def slice (p : Q →+ Ranks.Block h d b) (ν : Request h d) (l n : ℕ) : AddSubgroup Q :=
  (((row ν b).comp p).ker ⊓ (deep _ l).comap p) ⊔ (deep _ n).comap p

/-- Surjectivity on both presentations identifies the subgroup
sum with the two congruences. The affine pullback then uses
only the short displacement on this interval. -/
theorem slice_change (hp : Function.Surjective p) (hq : Function.Surjective q)
    (he : ∀ x, q (e x) = f.act d (p x)) {ν : Request h d} (hc : Agrees m ν f.c)
    (hl : l ≤ n) (hn : n ≤ b) (hm : n - l ≤ m) :
    Carries e (slice p ν l n) (slice q (origin h d) l n) := by
  rw [slice, slice, congruence hp ν hl, congruence hq (origin h d) hl]
  intro x
  change q (e x) ∈ deep _ l ∧ row (origin h d) b (q (e x)) ∈ deep _ n ↔
    p x ∈ deep _ l ∧ row ν b (p x) ∈ deep _ n
  rw [he]
  exact f.preimage ν hc hl hn hm _

end
end SectionConjecture.LogBound.FlagChanges
