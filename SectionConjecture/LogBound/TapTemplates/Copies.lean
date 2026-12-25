import SectionConjecture.LogBound.TapTemplates.Arrays

/-!
# Temperature law for the actual replica count

Section 20 (trmark.tex, lines 73–83). Use only that the number
of labels times the square of the placement step tends to v.
The active alphabet size need only divide the register order.
-/

namespace SectionConjecture.LogBound.TapTemplates

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice FlagTests
open Matrix Filter
open scoped Classical

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {X Y : Safe C.mood}

open scoped Topology
variable (J : ι → Type) [∀ i, Fintype (J i)] {m u v : ℝ} {N : ℕ}


/-- One alphabet in each of the original label positions. -/
def copies (b : ValuedScale ι) (E : Type) [Finite E] [Nonempty E] : Safe b :=
  letI := Fintype.ofFinite E
  Safe.mkOf b (fun i => J i → E)

/-- The log of the alphabet size is exactly the rate per replica. -/
theorem repeated (l : Laced C) (w : FlagTemplateLaws C)
    (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hr : Tendsto (fun i => C.step i ^ 2 * Fintype.card (J i)) C.U (𝓝 v))
    (hN : C.fire.Allows N)
    (E : Type) [Finite E] [Nonempty E] (hd : Nat.card E ∣ N) (r s : ℕ) :
    Pair C (copies J C.mood E) (fun i => digit m u r (C.step i))
      (fun i => digit m u s (C.step i))
      (v * Real.log (Nat.card E) / 2 * u ^ 2 * ((r : ℝ) - s) ^ 2) := by
  have he (i : ι) :
      Fintype.card (copies J C.mood E i) = Nat.card E ^ Fintype.card (J i) := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (J i → E) = _
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := J i)]
  have hc := Safe.hasRate_pow (X := copies J C.mood E) he hr
  have hx := hc.warm hN fun i => ⟨_, (he i).dvd.trans (pow_dvd_pow_of_dvd hd _)⟩
  rw [← hc.rate]
  exact one l w hm hu hx r s

end
end SectionConjecture.LogBound.TapTemplates
