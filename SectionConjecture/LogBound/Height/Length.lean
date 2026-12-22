import SectionConjecture.LogBound.Kummer.Packing
import Mathlib.Algebra.BigOperators.Fin

/-!
# Combining the two terms of (11.2) (`eq:qform6`)

Use the sum of the two normalized square roots. Only the geometric
term needs to separate nonconstant maps. Only the arithmetic term
needs to separate nontorsion constants. The fixed subgroup need not
be finitely generated.
-/

namespace SectionConjecture.LogBound.Kummer

noncomputable section

variable {Γ M : Type} [Group Γ] [AddCommGroup M]

/-- Seminorm on the subgroup of fixed points of the action. -/
structure SemiLength (ρ : Γ →* AddMonoid.End M) where
  val : M → ℝ
  zero : val 0 = 0
  nonneg : ∀ x, (∀ g, ρ g x = x) → 0 ≤ val x
  add : ∀ x y, (∀ g, ρ g x = x) → (∀ g, ρ g y = y) → val (x + y) ≤ val x + val y
  scale : ∀ x, (∀ g, ρ g x = x) → ∀ m : ℤ, val (m • x) = |(m : ℝ)| * val x

variable {ρ : Γ →* AddMonoid.End M}

/-- Length with a separation implication on a prescribed class. -/
structure Separates (ρ : Γ →* AddMonoid.End M) (P Q : M → Prop) extends SemiLength ρ where
  short : ∀ x, (∀ g, ρ g x = x) → P x → val x < 1 → Q x

def torsion (x : M) : Prop := ∃ l : ℕ, 0 < l ∧ l • x = 0

/-- Proposition 11.1 (`prop:kummer2`), combining the two normalized
square roots in (11.2). Use H.val + J.val and the two implications at
length less than one. Only the individual summands need be nonnegative
on fixed points. -/
theorem length_sum {P : M → Prop}
    (H : Separates ρ (fun _ => True) P) (J : Separates ρ P torsion) :
    ∃ L : Length ρ, ∀ x, L.val x = H.val x + J.val x := by
  refine ⟨⟨fun x => H.val x + J.val x, by simp [H.zero, J.zero], fun x y hx hy => ?_,
    fun x hx m => by rw [H.scale x hx, J.scale x hx, mul_add], fun x hx h => ?_⟩, fun _ => rfl⟩
  · linarith [H.add x y hx hy, J.add x y hx hy]
  · have hH := H.nonneg x hx
    have hJ := J.nonneg x hx
    exact J.short x hx (H.short x hx trivial (by linarith)) (by linarith)

/-- Proposition 11.1 (`prop:kummer2`), pad a set of endomorphism
generators by zeros to a common size for all the targets. This
must also cover t = 0. -/
theorem Order.HeightBound.mono {E : Order ρ} {x : M} {t t' a a' : ℕ}
    (h : E.HeightBound x t a) (ht : t ≤ t') (ha : a ≤ a') : E.HeightBound x t' a' := by
  obtain ⟨H, u, hu, hs, hb⟩ := h
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨H, Fin.append u 0, fun i => ?_, fun φ hφ => ?_, fun i => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hu i
    · rw [Fin.append_right]
      exact E.lattice.zero_mem
  · obtain ⟨w, rfl⟩ := hs φ hφ
    exact ⟨Fin.append w 0, by simp [Fin.sum_univ_add]⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact (hb i).trans (pow_le_pow_right₀ one_le_two ha)
    · rw [Fin.append_right, Pi.zero_apply, AddMonoidHom.zero_apply, H.zero]
      positivity

end
end SectionConjecture.LogBound.Kummer
