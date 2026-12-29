import SectionConjecture.LogBound.PriceRows.ProgramModes

/-!
# Paired tests at the retained dyadic mode

Trwindow 73–90, Proof-Selection §4 and Proof-PrescribedRows §§1 and 5.4.
Only modes from two onwards are used for paired orders. Both tests are
made at the same rational pair, and on one and the same finite list.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

open Filter Scales RowLaws

namespace PriceRows.ProgramModes

variable {v : Parameters} {B : Band} {N k : ℕ} {M : ProgramModes v B N k}

/-- Reading a programme entry recovers its membership in the original power
list and the depth restriction for this level, even for a varying mode. -/
theorem Uses.on_list {a s : ℚ} {m : ℕ} (h : M.Uses a s m) :
    v.HasMode B N k a s m ∧ 2 ≤ m ∧ m ≤ N := by
  obtain ⟨x, ⟨hx, _⟩, _⟩ := h
  have hp : v.ListsPowers B N k := ⟨M.levels, M.weight⟩
  have h₂ := x.property
  have hN := depth x
  rw [hx] at h₂ hN
  exact ⟨hp.hasMode (hx ▸ x.val.property), h₂, hN⟩

end PriceRows.ProgramModes

namespace CatalogueLevels

variable (common arc : ℕ → ℚ → ℚ → ℕ → Prop)

/-- The extra availability test for retention. Both early modes remain on
the power list, without requiring the orders used for paired comparisons. -/
def PairedReady (i : ℕ) (a s : ℚ) (n : ℕ) : Prop :=
  2 ≤ n → common i a s n ∧ arc i a s n

/-- Only fixed pairs and fixed modes have to pass before retention. -/
theorem paired_ready {l : Filter ℕ} {B : Band}
    (hc : ∀ a s : ℚ, B.admits a s → ∀ n ≥ 2, ∀ᶠ i in l, common i a s n)
    (ha : ∀ a s : ℚ, B.admits a s → ∀ n ≥ 2, ∀ᶠ i in l, arc i a s n)
    (a s : ℚ) (h : B.admits a s) (n : ℕ) : ∀ᶠ i in l, PairedReady common arc i a s n := by
  by_cases hn : 2 ≤ n
  · exact ((hc a s h n hn).and (ha a s h n hn)).mono fun _ hi _ => hi
  · exact Eventually.of_forall fun _ h' => (hn h').elim

end CatalogueLevels
end SectionConjecture.LogBound
