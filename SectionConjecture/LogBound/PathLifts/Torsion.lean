import SectionConjecture.LogBound.PathLifts.Columns

/-!
# From a prescribed short basis to full torsion

Lemma 20.2. Restriction detects injectivity and surjectivity
when the two moduli have the same prime divisors.
-/

namespace SectionConjecture.LogBound.PathLifts

noncomputable section

open Marking PathCoordinates
variable {h n N M : ℕ} {A : Type} [AddCommGroup A]

variable (e : n = M * N) (f : Records h n →+ A) (B : Marking.Basis h N A)
  (hf : ∀ z, f (up e z) = B.map z)

include hf

/-- The restriction to short torsion detects the entire
kernel killed by any power of the short modulus. -/
theorem kernel (hn : N ≠ 0) {t : ℕ} {x : Records h n}
    (hx : N ^ t • x = 0) (hz : f x = 0) : x = 0 := by
  induction t generalizing x with
  | zero => simpa using hx
  | succ t ih =>
    rw [pow_succ, mul_smul] at hx
    have h := ih hx (by rw [map_nsmul, hz, smul_zero])
    obtain ⟨z, rfl⟩ := up_covers e hn x h
    have h0 := B.inj ((hf z).symm.trans (hz.trans (map_zero _).symm))
    rw [h0, map_zero]

/-- If the long modulus divides a power of the short one,
injectivity follows from the short restriction. -/
theorem injective (hn : N ≠ 0) {t : ℕ} (ht : n ∣ N ^ t) :
    Function.Injective f := by
  intro x y hxy
  apply sub_eq_zero.mp
  refine kernel e f B hf hn (t := t) ?_ (by rw [map_sub, hxy, sub_self])
  obtain ⟨u, hu⟩ := ht
  rw [hu, mul_comm, mul_smul, killed, smul_zero]

/-- Surjectivity on successive layers of the long torsion,
using injectivity to descend one level in the record module. -/
theorem covers (hm : M ≠ 0) (hi : Function.Injective f) {t : ℕ} {y : A}
    (hy : N ^ t • y = 0) (ha : n • y = 0) : ∃ x, f x = y := by
  induction t generalizing y with
  | zero =>
    rw [pow_zero, one_smul] at hy
    exact ⟨0, (map_zero f).trans hy.symm⟩
  | succ t ih =>
    rw [pow_succ, mul_smul] at hy
    obtain ⟨x, hx⟩ := ih hy (by rw [smul_comm, ha, smul_zero])
    have hk : M • x = 0 := hi (by rw [map_nsmul, hx, ← mul_smul, ← e, ha, map_zero])
    have e' : n = N * M := e.trans (mul_comm _ _)
    obtain ⟨v, hv⟩ := up_covers e' hm x hk
    let w := reduce n (reps v)
    have hw : N • w = x := by
      rw [show w = reduce n (reps v) from rfl, ← up_reduce e', reduce_reps, hv]
    obtain ⟨z, hz⟩ := B.onto (y - f w) (by rw [smul_sub, ← map_nsmul, hw, hx, sub_self])
    exact ⟨up e z + w, by rw [map_add, hf, hz, sub_add_cancel]⟩

end
end SectionConjecture.LogBound.PathLifts
