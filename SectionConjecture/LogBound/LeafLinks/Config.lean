import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Walsh

/-!
# Binary coordinates for a template display

The equivalence exhibiting a display also splits its cardinality. Hence
each digit and the spectator have binary coordinates if the target does.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

open OAI.NumberTheory.Transcendence.Schanuel Presentation

variable {ι : Type} {g : ℕ} {X : Reg ι}

/-- Every digit and the spectator of a dyadic display are themselves dyadic. -/
theorem dyadic_factors (hX : X.Dyadic) (D : Fin g → Reg ι) (B : Reg ι)
    (π : ∀ i, (∀ j, D j i) × B i ≃ X i) :
    (∀ j, (D j).Dyadic) ∧ B.Dyadic := by
  have hfactor (i : ι) (d : ℕ)
      (hd : d ∣ (∏ j, Fintype.card (D j i)) * Fintype.card (B i)) :
      ∃ n : ℕ, d = 2 ^ n := by
    obtain ⟨n, hn⟩ := hX i
    have he := Fintype.card_congr (π i)
    rw [Fintype.card_prod, Fintype.card_pi, hn] at he
    rw [he] at hd
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨m, hm⟩
  refine ⟨fun j i => hfactor i _ ?_, fun i => hfactor i _ (dvd_mul_left _ _)⟩
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

end SectionConjecture.LogBound.LeafLinks
