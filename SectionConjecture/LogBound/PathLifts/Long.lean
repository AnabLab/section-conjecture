import SectionConjecture.LogBound.PathLifts.Cut
import SectionConjecture.LogBound.PathLifts.Extend

/-!
# The two widths of a change of marking

Proposition 12.1, Lemma 20.2 and Addendum `prop:L202`.
The displacement is computed on the marked short level while
its pullback may act on a different interval of digits.
-/

namespace SectionConjecture.LogBound.PathLifts

noncomputable section

open Marking PathCoordinates
variable {h n N M : ℕ} {A : Type} [AddCommGroup A]

variable {y : A} {m k : ℕ}

/-- Extend a prescribed path root and all the cycles through
arbitrarily many binary levels. No choice of test polynomial or
receiver is involved. -/
theorem longer (a : Mark h (2 ^ m) y)
    (hs : Function.Surjective fun x : A => (2 ^ k : ℕ) • x)
    (h₀ : m = 0 → Nonempty (Marking.Basis h (2 ^ (k + m)) A)) :
    ∃ r : Mark h (2 ^ (k + m)) y,
      (2 ^ k : ℕ) • r.root = a.root ∧
        ∀ v : Fin h → ℤ, (2 ^ k : ℕ) • r.basis.map (reduce (2 ^ (k + m)) v) =
          a.basis.map (reduce (2 ^ m) v) := by
  obtain ⟨x, hx⟩ := hs a.root
  change (2 ^ k : ℕ) • x = a.root at hx
  obtain ⟨B, hB⟩ := all_depths hs h₀ a.basis
  have he : (2 ^ (k + m) : ℕ) • x = y := by
    rw [pow_add, mul_comm, mul_smul, hx, a.projects]
  refine ⟨⟨x, he, B⟩, hx, fun v => ?_⟩
  have h := hB (reduce (2 ^ m) v)
  rw [up_reduce, map_nsmul] at h
  exact h

variable {G : Type} [AddCommGroup G] {b W : ℕ}

/-- Compute the relative shift on any band cut from a higher
marking. The two division points can have a common summand,
for example the compatible odd-order division of the torsion
translate. The short level need not contain the band. -/
theorem projected (a r : Mark h n y) (e : n = W * 2 ^ b) (hw : W ≠ 0)
    (π : A →+ G) (B : Marking.Basis h N G) (common split z : G)
    (ha : M • π a.root = common + z) (hr : M • π r.root = split + z)
    (hb : ∀ v : Fin h → ℤ, M • π (a.basis.map (reduce n v)) = B.map (reduce N v)) :
    FlagChanges.Offset B common split
      ((cut a e hw (by positivity)).shift (cut r e hw (by positivity))) := by
  let v := reps (a.shift r)
  have hv : a.shift r = reduce n v := (reduce_reps _).symm
  refine ⟨v, shift a r e hw (by positivity) hv, ?_⟩
  have h := congrArg (fun x => M • π x) (a.shift_eq r)
  change M • π (r.root + a.basis.map (a.shift r)) = M • π a.root at h
  rw [map_add, smul_add, hv, ha, hr, hb, add_right_comm] at h
  exact add_right_cancel h.symm

end
end SectionConjecture.LogBound.PathLifts
