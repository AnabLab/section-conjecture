import SectionConjecture.LogBound.CatalogueLevels.PlantedReplica
import SectionConjecture.LogBound.OperandLetters.FinitePlans

/-!
# The order on the original physical positions

Proof-PrescribedRows §§3 and 8. The order in `Plant.Readings.Compare`
is lift, then marking, then window. Check its length before any padding
of alternatives. The arc matching at the receiver acts separately.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Plant.Readings

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds Schanuel.ThermalPrice
open Construction PriceBounds ThermalSamples

variable {h d : ℕ} (Γ : Type) [Fintype Γ] (n : Request h d → Test → ℕ+)

local notation "A" => Request h d × Test

section Order

variable [Nonempty Γ]

/-- The ordinary product order itself aligns the lifts, even when
the two factorizations of the block over a lift are different. -/
theorem physicalOrder_lift {c c' : A} {N P Q : ℕ}
    (hp : N = count Γ n c * P) (hq : N = count Γ n c' * Q) (l : Fin N) :
    (entry Γ n c (physicalOrder Γ n c hp l).1).1 =
      (entry Γ n c' (physicalOrder Γ n c' hq l).1).1 := by
  have block : P * (n c.1 c.2 : ℕ) = Q * (n c'.1 c'.2 : ℕ) := by
    rw [mul_comm P, mul_comm Q]
    apply Nat.mul_left_cancel (Fintype.card_pos (α := Γ))
    rw [← mul_assoc, ← mul_assoc]
    exact hp.symm.trans hq
  simp only [entry, Plant.index]
  apply congrArg (Fintype.equivFin Γ).symm
  apply Fin.ext
  change l.val / P / (n c.1 c.2 : ℕ) = l.val / Q / (n c'.1 c'.2 : ℕ)
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, block]

/-- All five orders can be chosen at once, with the same first
coordinate before the arc permutation, exactly at the raw lengths.
Use `physicalOrder Γ n c (hl c)` for the particular order in the reverse direction. -/
theorem physicalOrders_iff (N : Request h d → ℕ) (P : A → ℕ) :
    (∃ o : ∀ c : A, Fin (N c.1) ≃ Fin (count Γ n c) × Fin (P c),
      ∀ ν j l, (entry Γ n (ν, j) (o (ν, j) l).1).1 =
        (entry Γ n (ν, .F) (o (ν, .F) l).1).1) ↔
    ∀ c : A, N c.1 = count Γ n c * P c := by
  constructor
  · rintro ⟨o, _⟩ c
    simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr (o c)
  · intro hl
    exact ⟨fun c => physicalOrder Γ n c (hl c),
      fun ν j l => physicalOrder_lift Γ n (hl (ν, j)) (hl (ν, .F)) l⟩

end Order

variable {k k' : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  (a : Sample k U τ T) (b : Sample k' U τ T) (m : ℕ)

/-- Allow the packet and chart to use different names for the scale
and independently chosen calendars on the same cloud. -/
private theorem same_windows {s t : ℝ}
    (v : WindowCalendar w k s) (v' : WindowCalendar w k' t) (hk : k = k') (he : s = t) :
    (a.priceBoard v m).board.P = (b.priceBoard v' m).board.P := by
  subst k'
  subst t
  obtain ⟨_, hi, hi'⟩ := ((a.exact_counts v m).and (b.exact_counts v' m)).exists
  exact (hi'.2 _ _ hi.1).1

/-- On a packet with one chosen alternative for the five tests,
the length equality reduces to the exact number of seeds. The last
hypothesis is the length component of `PricePlan.packetCounts.issued`.
Here `a` is the packet sample, `b` the chart sample. -/
theorem issued_products_iff {Y : Type} (t : PriceRows.ProgramTerms h d Y)
    {s : Y → ℝ} {e : Request h d → Test → ℝ}
    (V : ∀ y, WindowCalendar w k (s y)) (W : ∀ c : A, WindowCalendar w k' (e c.1 c.2))
    (alt : Request h d → Y) (hk : k = k') (he : ∀ c : A, s (alt c.1) = e c.1 c.2)
    {len : ℕ → Request h d → Y → ℕ} {L : Request h d → Y → ℕ}
    (hf : ∀ᶠ i in U, len i = L)
    (hi : ∀ᶠ i in U, ∀ ν y, len i ν y = (t.marks m ν y : ℕ) * (a.priceBoard (V y) m).board.P) :
    (∀ c : A, L c.1 (alt c.1) = count Γ n c * (b.priceBoard (W c) m).board.P) ↔
      ∀ c : A, (t.marks m c.1 (alt c.1) : ℕ) = count Γ n c := by
  obtain ⟨i, hf, hi⟩ := (hf.and hi).exists
  apply forall_congr'
  intro c
  have hw := same_windows a b m (V (alt c.1)) (W c) hk (he c)
  rw [← hf, hi, hw]
  exact ⟨Nat.mul_right_cancel (b.priceBoard (W c) m).count.pos,
    fun h => congrArg (· * (b.priceBoard (W c) m).board.P) h⟩

/-- The prescription counts one joint marking fibre per lift in each
active alternative. The four common tests and the arc test can use
different enumerations. The fibre degree at the chosen alternative
is fixed before the replica, and the selected order preserves the
same lift in all five tests. -/
theorem orders_of_prescription [Nonempty Γ] {Y : Type} [Fintype Y]
    (p : OperandLetters.Prescriptions h d Y) (delay : ℕ → ℕ) (hk : 1 < k)
    {s : Y → ℝ} {e : Request h d → Test → ℝ}
    (V : ∀ y, WindowCalendar w k (s y)) (W : ∀ c : A, WindowCalendar w k' (e c.1 c.2))
    (alt : Request h d → Y) (hk' : k = k') (he : ∀ c : A, s (alt c.1) = e c.1 c.2)
    (hlifts : (p.lifts : ℕ) = Fintype.card Γ)
    (hcopies : ∀ c : A, p.copies m c.1 (alt c.1) = n c.1 c.2)
    {len : ℕ → Request h d → Y → ℕ} {L : Request h d → Y → ℕ}
    (hf : ∀ᶠ i in U, len i = L)
    (hi : ∀ᶠ i in U, ∀ ν y, len i ν y =
      (((p.instructions delay).terms hk).marks m ν y : ℕ) * (a.priceBoard (V y) m).board.P) :
    ∃ o : ∀ c : A, Fin (L c.1 (alt c.1)) ≃ Fin (count Γ n c) × Fin (b.priceBoard (W c) m).board.P,
      ∀ ν j l, (entry Γ n (ν, j) (o (ν, j) l).1).1 =
        (entry Γ n (ν, .F) (o (ν, .F) l).1).1 := by
  apply (physicalOrders_iff Γ n (fun ν => L ν (alt ν)) (fun c => (b.priceBoard (W c) m).board.P)).2
  apply (issued_products_iff Γ n a b m ((p.instructions delay).terms hk) V W alt hk' he hf hi).2
  intro c
  rw [p.marks, hlifts, hcopies c]
  rfl

end
end SectionConjecture.LogBound.Plant.Readings
