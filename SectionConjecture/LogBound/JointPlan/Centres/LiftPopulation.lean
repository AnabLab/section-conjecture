import SectionConjecture.LogBound.MarkedWindows.LiftOrder

/-!
# Loss on the common population of lifts

Trmark 137–160 and trsync 179–186, Proof-PrescribedRows §8.1.
A lift must pass the tests at both centres. Estimate the loss on
the original uniform population, before repeating any markings
or windows. For fixed covering degree a vanishing loss forces
every lift to be good eventually.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MeasuredFlags.Population

noncomputable section

open Filter Topology
open scoped Classical

variable {Γ Δ : ℕ → Type} [∀ i, Fintype (Γ i)] [∀ i, Fintype (Δ i)]

/-- A single failed test costs at least the weight of that lift. -/
theorem weight_le_loss (w : Population Γ) (G : ∀ i, Set (Γ i))
    {i : ℕ} {x : Γ i} (hx : x ∉ G i) : w.weight i x ≤ w.loss G i := by
  unfold loss
  calc
    _ = (if x ∈ G i then 0 else w.weight i x) := (ite_eq_right hx).symm
    _ ≤ _ := Finset.single_le_sum (f := fun y : Γ i => if y ∈ G i then 0 else w.weight i y)
      (fun y _ => by split <;> first | exact le_rfl | exact w.nonneg i y)
      (Finset.mem_univ x)

/-- Intersecting two lift tests charges a failed lift at most once. -/
theorem loss_inter_le (w : Population Γ) (G H : ∀ i, Set (Γ i)) (i : ℕ) :
    w.loss (fun i => G i ∩ H i) i ≤ w.loss G i + w.loss H i := by
  unfold loss
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hg : x ∈ G i <;> by_cases hh : x ∈ H i <;>
    simp [hg, hh, w.nonneg i x]

variable [∀ i, Nonempty (Γ i)] [∀ i, Nonempty (Δ i)]

/-- Transport all lift tests to a different numbering without changing the loss. -/
theorem uniform_loss_preimage (e : ∀ i, Γ i ≃ Δ i) (H : ∀ i, Set (Δ i)) (i : ℕ) :
    (uniform Γ).loss (fun j => e j ⁻¹' H j) i = (uniform Δ).loss H i := by
  unfold loss
  rw [← Equiv.sum_comp (e i)]
  simp only [Set.mem_preimage, uniform_weight, Fintype.card_congr (e i)]

/-- Use the prescribed geometric pairing to charge the bad lifts at each
centre in its own original numbering. -/
theorem uniform_loss_pair_le (e : ∀ i, Γ i ≃ Δ i) (G : ∀ i, Set (Γ i))
    (H : ∀ i, Set (Δ i)) (i : ℕ) :
    (uniform Γ).loss (fun j => G j ∩ e j ⁻¹' H j) i ≤
      (uniform Γ).loss G i + (uniform Δ).loss H i := by
  rw [← uniform_loss_preimage e H i]
  exact loss_inter_le _ _ _ _

/-- Simultaneous goodness at the two centres from vanishing marginal
losses. No uniform bound on the degrees is needed in this direction. -/
theorem uniform_loss_pair {l : Filter ℕ} (e : ∀ i, Γ i ≃ Δ i)
    {G : ∀ i, Set (Γ i)} {H : ∀ i, Set (Δ i)}
    (hg : Tendsto ((uniform Γ).loss G) l (𝓝 0))
    (hh : Tendsto ((uniform Δ).loss H) l (𝓝 0)) :
    Tendsto ((uniform Γ).loss (fun j => G j ∩ e j ⁻¹' H j)) l (𝓝 0) := by
  apply squeeze_zero' _ (Eventually.of_forall (uniform_loss_pair_le e G H))
  · simpa using hg.add hh
  · exact Eventually.of_forall fun i => Finset.sum_nonneg fun x _ =>
      by split <;> first | exact le_rfl | exact (uniform Γ).nonneg i x

/-- For the fixed finite cover, vanishing loss is equivalent to retaining
the complete fibre eventually. The bound is on the number of lifts alone. -/
theorem uniform_loss_tendsto_iff {l : Filter ℕ} (G : ∀ i, Set (Γ i))
    {d₀ : ℕ} (hd : 0 < d₀) (hcard : ∀ᶠ i in l, Fintype.card (Γ i) ≤ d₀) :
    Tendsto ((uniform Γ).loss G) l (𝓝 0) ↔ ∀ᶠ i in l, G i = Set.univ := by
  constructor
  · intro h
    filter_upwards [hcard, h.eventually_lt_const (show 0 < (d₀ : ℝ)⁻¹ by positivity)]
      with i hi hl
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    have := weight_le_loss (uniform Γ) G hx
    rw [uniform_weight] at this
    apply hl.not_ge
    refine le_trans ?_ this
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hi)
  · intro h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with i hi
    simp [loss, hi]

end
end SectionConjecture.LogBound.MeasuredFlags.Population
