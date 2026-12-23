import SectionConjecture.LogBound.DigitBlocks.Display

/-!
# The consecutive and evaluation subgroups of §16

Both identifications are equalities inside the original register.
They use one coefficient map per interval for every request.
-/

namespace SectionConjecture.LogBound.DigitBlocks

open Ranks

noncomputable section

variable {h d b l w : ℕ}

variable {A : Type} [AddCommGroup A] {s j : ℕ}

namespace Display

variable (p : Display A h d s)

private theorem image {B T : AddSubgroup A} {S : AddSubgroup B} (hle : T ≤ B)
    (he : ∀ x : B, x ∈ S ↔ x.val ∈ T) : S.map B.subtype = T := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (he y).mp hy
  · exact fun h => ⟨⟨x, hle h⟩, (he _).mpr h, rfl⟩

/-- The same extraction serves all rows of the evaluation matrix. -/
def digits (hj : j < s + 1) : Extraction (p.coefficients j) (p.cut j) (p.width j) :=
  Classical.choice (extract (p.fits hj) (p.divisible j))

theorem next (hj : j < s + 1) :
    (p.digits hj).hom.ker.map (p.U j).subtype = p.U (j+1) := by
  apply image (p.down (Nat.le_succ j))
  intro x
  rw [(p.digits hj).ker (p.fits hj) (p.divisible j), p.end_cut]
  exact (p.mem_U _ (AddSubgroup.inclusion (p.le_PI j) x)).symm

theorem evaluate (hj : j < s + 1) (ν : Request h d) :
    ((test ν (p.width j)).comap (p.digits hj).hom).map (p.U j).subtype =
      p.D j ν := by
  apply image (show p.D j ν ≤ p.U j from inf_le_left)
  intro x
  rw [(p.digits hj).evaluation (p.fits hj) (p.divisible j), p.end_cut]
  let y := AddSubgroup.inclusion (p.le_PI j) x
  change row ν p.bits (p.poly y) ∈ _ ↔ _
  constructor
  · exact fun h => ⟨x.property, y, h, rfl⟩
  · rintro ⟨_, z, h, he⟩
    have eq : z = y := Subtype.ext he
    subst z
    exact h

end Display

end

end SectionConjecture.LogBound.DigitBlocks
