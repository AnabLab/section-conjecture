import SectionConjecture.LogBound.TapCharts.Partitions
import SectionConjecture.LogBound.TapTemplates.Copies

/-!
# The distance formula on the repeated character register

Sections 15–16. Apply the independent product and change the
rows once by the chart bijection. The five flags may require
different charts. All points retain their original partitions,
so a comparison made in one chart applies on any other chart.
-/

namespace SectionConjecture.LogBound.TapCharts

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice FlagTests
open Matrix Filter
open scoped Classical

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι}

open scoped Topology
variable (J : ι → Type) [∀ i, Fintype (J i)] {m u v : ℝ}

open TapTemplates Flags RaySizes
variable {A : Type} [AddCommGroup A] [Finite A] {n cap : ℕ}
  (c : Chart A n) {p q : Flags.Profile}


/-- The two independent alphabets in column j, with the
specified number of copies of each. -/
abbrev column (b : ValuedScale ι) (j : Fin n) :=
  copies J b (Set.range (c.u j)) ◇ copies J b (Set.range (c.v j))

/-- The two heights belonging to that column in the profile. -/
def columnTests (b : ValuedScale ι) (m u : ℝ) (p : Flags.Profile)
    (j : Fin n) (i : ι) : Tests (column J c b j i) :=
  fun a x y => digit m u (p.u j) (b.step i) a x.1 y.1 ∧
    digit m u (p.v j) (b.step i) a x.2 y.2

/-- Squared speed in the raw metric of a chart. -/
def square (p q : Flags.Profile) (j : ℕ) : ℝ :=
  weight (c.u j) * ((p.u j : ℝ) - q.u j) ^ 2 +
  weight (c.v j) * ((p.v j : ℝ) - q.v j) ^ 2

variable {J} (l : Laced C) (w : FlagTemplateLaws C)
  (hm : 0 ≤ m) (hu : 0 ≤ u)
  (hr : Tendsto (fun i => C.step i ^ 2 * Fintype.card (J i)) C.U (𝓝 v))
  (hN : C.fire.Allows (Nat.card A))

include l w hm hu hr hN

/-- The two alphabets contribute their individual logarithmic sizes. -/
theorem pair (p q : Flags.Profile) (j : Fin n) :
    Pair C (column J c C.mood j)
      (columnTests J c C.mood m u p j) (columnTests J c C.mood m u q j)
      (v * u ^ 2 / 2 * square c p q j) := by
  have hx := repeated J l w hm hu hr hN _ (divides c j).1 (p.u j) (q.u j)
  have hy := repeated J l w hm hu hr hN _ (divides c j).2 (p.v j) (q.v j)
  convert hx.prod l hy using 1 <;> try rfl
  unfold square weight
  ring

/-- The measured pair of tapped words on the full string. -/
theorem characters (hp : p.Fits n cap) (hq : q.Fits n cap) :
    Pair C (copies J C.mood (AddChar A ℂ))
      (fun i => seen m u (C.step i) (slots c p cap))
      (fun i => seen m u (C.step i) (slots c q cap))
      (v * u ^ 2 / 2 * ∑ j ∈ Finset.range n, square c p q j) := by
  have h := many l _ _ _ _ (pair c l w hm hu hr hN p q)
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range] at h
  exact h.rows l (fun i => split c (J i))
    (fun _ => tests c hp m u _) (fun _ => tests c hq m u _)

end
end SectionConjecture.LogBound.TapCharts
