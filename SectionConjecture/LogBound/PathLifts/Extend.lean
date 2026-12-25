import SectionConjecture.LogBound.PathLifts.Torsion

/-!
# Extension of an arbitrary marking to longer dyadic levels

Lemma 20.2. The extension is chosen before the path polynomial
and before any test of its digits.
-/

namespace SectionConjecture.LogBound.PathLifts

noncomputable section

open Marking PathCoordinates
variable {h n N M : ℕ} {A : Type} [AddCommGroup A]

/-- Lift any prescribed short basis through multiplication by
M. Every prime dividing the full modulus must already occur
in the short modulus. -/
theorem extend (e : n = M * N) (hm : M ≠ 0) (hn : N ≠ 0)
    {t : ℕ} (ht : n ∣ N ^ t)
    (hs : Function.Surjective fun x : A => M • x) (B : Marking.Basis h N A) :
    ∃ C : Marking.Basis h n A, ∀ z, C.map (up e z) = B.map z := by
  choose y hy using fun i : Fin h => hs (B.map (Pi.single i 1))
  change ∀ i, M • y i = B.map (Pi.single i 1) at hy
  have hz : ∀ i, n • y i = 0 := by
    intro i
    rw [e, mul_comm, mul_smul, hy, B.annihilate]
  let f := columns y hz
  have h : ∀ z, f (up e z) = B.map z := by
    intro z
    nth_rw 1 [← reduce_reps z]
    rw [up_reduce, map_nsmul]
    exact (columns_reduce B y hz hy (reps z)).trans (congrArg B.map (reduce_reps z))
  have hi := injective e f B h hn ht
  refine ⟨⟨f, hi, fun y ha => covers e f B h hm hi (t := t) ?_ ha⟩, h⟩
  obtain ⟨u, hu⟩ := ht
  rw [hu, mul_comm, mul_smul, ha, smul_zero]

/-- Dyadic extension above every positive bit depth, with
arbitrarily many further bits. -/
theorem dyadic {m k : ℕ} (hm : 0 < m)
    (hs : Function.Surjective fun x : A => (2 ^ k : ℕ) • x)
    (B : Marking.Basis h (2 ^ m) A) :
    ∃ C : Marking.Basis h (2 ^ (k + m)) A, ∀ z,
      C.map (up (pow_add 2 k m) z) = B.map z := by
  apply extend (pow_add 2 k m) (by positivity) (by positivity) (t := k + m) _ hs B
  rw [← pow_mul]
  exact pow_dvd_pow _ (Nat.le_mul_of_pos_left _ hm)

/-- Include the level with no prescribed bits. In this case
the supplied full marking may be used without modification. -/
theorem all_depths {m k : ℕ}
    (hs : Function.Surjective fun x : A => (2 ^ k : ℕ) • x)
    (h₀ : m = 0 → Nonempty (Marking.Basis h (2 ^ (k + m)) A))
    (B : Marking.Basis h (2 ^ m) A) :
    ∃ C : Marking.Basis h (2 ^ (k + m)) A, ∀ z,
      C.map (up (pow_add 2 k m) z) = B.map z := by
  by_cases hm : m = 0
  · obtain ⟨C⟩ := h₀ hm
    refine ⟨C, fun z => ?_⟩
    have hz : z = 0 := by simpa only [hm, pow_zero, one_smul] using killed z
    rw [hz, map_zero, map_zero, map_zero]
  · exact dyadic (Nat.pos_of_ne_zero hm) hs B

end
end SectionConjecture.LogBound.PathLifts
