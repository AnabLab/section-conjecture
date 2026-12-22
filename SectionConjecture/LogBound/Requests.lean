import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Monomial requests in §§14, 16 and 17

We use a box contained in the simplex to bound the number of requests from below.
This avoids estimating a floor with a fractional exponent in §24.
-/

namespace SectionConjecture.LogBound

/-- The exponents indexing both polynomials and evaluation requests in §16
(`sec:merge`). The inequality is on total degree. -/
structure Request (h d : ℕ) where
  exp : Fin h → ℕ
  bound : ∑ j, exp j ≤ d
  deriving DecidableEq

namespace Request

variable {h d : ℕ}

def degree (ν : Request h d) : ℕ := ∑ j, ν.exp j

theorem degree_le (ν : Request h d) : ν.degree ≤ d := ν.bound

theorem exp_le (ν : Request h d) (i : Fin h) : ν.exp i ≤ d :=
  (Finset.single_le_sum (f := ν.exp) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ν.bound

@[ext] theorem ext {ν μ : Request h d} (H : ∀ i, ν.exp i = μ.exp i) : ν = μ := by
  cases ν
  cases μ
  congr 1
  exact funext H

noncomputable instance : Fintype (Request h d) :=
  Fintype.ofInjective (fun ν : Request h d => fun i => (⟨ν.exp i, Nat.lt_succ_of_le (ν.exp_le i)⟩ :
    Fin (d + 1))) (by
      intro ν μ he
      exact ext fun i => congrArg Fin.val (congrFun he i))

instance : Inhabited (Request h d) := ⟨⟨fun _ => 0, by simp⟩⟩

/-- Size `q` of the table in §17. -/
noncomputable def count (h d : ℕ) : ℕ := Fintype.card (Request h d)

/-- Total weight `W_d` of the monomial basis before the twist in Lemma 14.3
(`lem:coefs`). -/
noncomputable def weight (h d : ℕ) : ℕ := ∑ ν : Request h d, ν.degree

theorem count_pos (h d : ℕ) : 0 < count h d := Fintype.card_pos

theorem weight_le (h d : ℕ) : weight h d ≤ count h d * d := by
  simpa [weight, count] using
    (Finset.sum_le_card_nsmul Finset.univ degree d fun (ν : Request h d) _ => ν.degree_le)

/-- The simplex contains every exponent vector in the box of side length `n`
when the degree bound is at least `h * n`. -/
theorem box_le_count {n : ℕ} (hd : h * n ≤ d) : n ^ h ≤ count h d := by
  let box : (Fin h → Fin n) → Request h d := fun a =>
    ⟨fun i => a i, by
      apply le_trans _ hd
      simpa using (Finset.sum_le_card_nsmul Finset.univ (fun i => (a i).val) n
        fun i _ => (a i).isLt.le)⟩
  have hinj : Function.Injective box := by
    intro a b he
    exact funext fun i => Fin.ext (congrArg (fun ν => ν.exp i) he)
  simpa [count, Fintype.card_fun] using Fintype.card_le_of_injective box hinj

end Request

end SectionConjecture.LogBound
