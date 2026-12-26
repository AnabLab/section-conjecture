import SectionConjecture.LogBound.ScalarGates.MixedEval

/-!
# One-sided prices for stationary monomials

Pocode 148–193 and Proof-OrdinaryRun §3. Stationary exponents
are nonnegative. One may therefore bound the norm of a marked
constant by a larger norm when computing the slope. In particular
a root of the lattice factorial can be priced at one at the
selected finite place, without changing the actual marked root.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open ArcGates

variable {K : Type} [Field K] {s : Shape} {c : s.Code} {i : s.Q}
  {v : Option Nat.Primes} {σ : K →+* completedAt v}

theorem norm_constCoef_mono {x y : s.Q → K} (h : ∀ j ≠ i, ‖σ (x j)‖ ≤ ‖σ (y j)‖)
    (m : s.active c i) : ‖σ (constCoef x m)‖ ≤ ‖σ (constCoef y m)‖ := by
  rw [constCoef, constCoef, Finsupp.prod, Finsupp.prod, map_prod, map_prod,
    norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
  rw [map_pow, map_pow, norm_pow, norm_pow]
  rw [Finsupp.support_erase] at hj
  exact pow_le_pow_left₀ (norm_nonneg _) (h j (Finset.ne_of_mem_erase hj)) _

variable {L : Type} [Fintype L] [DecidableEq L] [CharZero K] {e : L → ℕ+}
  {ρ : L → ℝ} {N : ℕ} [NeZero N] {B : s.Q → ℝ}
  {var t : L} {k kt : ℤ} {x y : s.Q → K} {f : s.Q → Puiseux L K}

theorem pert_upper (hB0 : 0 ≤ B)
    (hB : ∀ m : s.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j)
    (hx : ∀ j ≠ i, ‖σ (x j)‖ ≤ ‖σ (y j)‖)
    (hf : ∀ j ≠ i, Based (f j))
    (H : ∀ j ≠ i, Bill e v σ ρ 0 (-10 * wild v N) (f j)) (m : s.active c i) :
    Bill e v σ ρ 0 ((m.val i : ℝ) * (envelope i B y σ + radEnvelope i B v N))
      (stationaryPart (pertRoots N i var k x f) m) := by
  rw [stationaryPart_pertRoots, mul_add]
  have hcoef := (norm_constCoef_mono hx m).trans (norm_constCoef_le hB0 hB y σ m)
  simpa only [add_zero] using
    (bill_C (h := ρ) hcoef).mul (bill_pertUnit N hB0 hB hf H m)

theorem mixed_upper {jt : s.Q} (hjt : jt ≠ i) (hkt : 0 ≤ kt) (hρ : 0 ≤ ρ)
    (hB0 : 0 ≤ B) (hB : ∀ m : s.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j)
    (hx : ∀ j ≠ i, j ≠ jt → ‖σ (x j)‖ ≤ ‖σ (y j)‖)
    (hf : ∀ j ≠ i, j ≠ jt → Based (f j))
    (H : ∀ j ≠ i, j ≠ jt → Bill e v σ ρ 0 (-10 * wild v N) (f j)) (m : s.active c i) :
    Bill e v σ ρ 0 ((m.val i : ℝ) * (envelope i B (Function.update y jt 1) σ +
      radEnvelope i B v N)) (stationaryPart (mixedRoots N i var k x f jt t kt) m) := by
  apply bill_stationaryPart_mixed hρ hjt hkt
  refine pert_upper hB0 hB ?_ (based_placeholder hf) (bill_placeholder H) m
  · intro j hj
    by_cases he : j = jt
    · simp [he]
    · simpa only [Function.update_of_ne he] using hx j hj he

end
end SectionConjecture.LogBound.ScalarGates
