import SectionConjecture.LogBound.DigitBlocks.Display

/-!
# A row condition on the presented coefficient group

Section 16, Lemma 16.1 (`lem:slot`). The intermediate polynomial
can be lifted through any surjective coefficient map, even with a
nontrivial kernel. Only this lifting, not a group section, is used.
-/

namespace SectionConjecture.LogBound.DigitBlocks

open Ranks

noncomputable section

variable {h d b l w : ℕ}

/-- The constant column in the falling factorial basis. -/
def origin (h d : ℕ) : Request h d := ⟨fun _ => 0, by simp⟩

theorem onto (ν : Request h d) (b : ℕ) : Function.Surjective (row ν b) := by
  classical
  intro x
  refine ⟨Pi.single (origin h d) x, ?_⟩
  simp [row, Matrix.mulVec, dotProduct, Pi.single_apply, evaluation, origin]

variable {Q : Type} [AddCommGroup Q] {p : Q →+ Block h d b}

/-- The unrestricted terms above the interval allow the kernel
of an exact row to produce a row congruence. -/
theorem congruence (hp : Function.Surjective p) (ν : Request h d) {l n : ℕ} (hle : l ≤ n) :
    (((row ν b).comp p).ker ⊓ (deep _ l).comap p) ⊔ (deep _ n).comap p =
      (deep _ l).comap p ⊓ (deep _ n).comap ((row ν b).comp p) := by
  have hd := AddSubgroup.comap_mono (f := p) (antitone _ hle)
  apply le_antisymm
  · refine sup_le (le_inf inf_le_right ?_) (le_inf hd ?_)
    · rintro x ⟨hx, _⟩
      rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker.mp hx]
      exact AddSubgroup.zero_mem _
    · intro x hx
      obtain ⟨y, hy⟩ := (show p x ∈ deep _ n from hx)
      exact ⟨row ν b y, by rw [← map_nsmul, hy]; rfl⟩
  · rintro x ⟨hx, y, hy⟩
    obtain ⟨a, ha⟩ := ((onto ν b).comp hp) y
    let z := (2 ^ n : ℕ) • a
    have hz : z ∈ (deep _ n).comap p := ⟨p a, (map_nsmul p _ _).symm⟩
    refine AddSubgroup.mem_sup.mpr
      ⟨x - z, ⟨?_, AddSubgroup.sub_mem _ hx (hd hz)⟩, z, hz, sub_add_cancel x z⟩
    change ((row ν b).comp p) (x - (2 ^ n : ℕ) • a) = 0
    change ((row ν b).comp p) a = y at ha
    rw [map_sub, map_nsmul, ha, hy, sub_self]

end

end SectionConjecture.LogBound.DigitBlocks
