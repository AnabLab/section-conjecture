import SectionConjecture.LogBound.MarkedCatalogue.Prescribed
import SectionConjecture.LogBound.PriceRows.StrikeMesh

/-!
# A common capacity for prescribed readings at every replica

Section 23.8 and trchoice 371–421. The book counts all requests, all five
tests and the two orders. The alternatives can change with the replica.
The capacity only sees their uniform bound and the normalized cutoff and
accuracy. In particular it can be fixed before the signal of a replica.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCatalogue.Presc

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open PriceRows Volume

variable {p h d C : ℕ} {A : Type} [Finite A] {Q : Finset ℝ} {M ε R : ℝ}

/-- Reserve room for the largest (five-term) comparison at every key. -/
def capacity (h d C : ℕ) (M ε : ℝ) :=
  Nat.card (Request h d) * (Nat.card Test * (C * (meshSize M ε * 2))) * 5

/-- The count field of `Prescribed` for one replica. -/
theorem count_le (h d : ℕ) (hc : Nat.card A ≤ C) (hq : Q.card ≤ meshSize M ε) :
    Nat.card {e : Presc A Q h d // e.test ≠ .H} * 4 +
      Nat.card {e : Presc A Q h d // e.test = .H} * 5 ≤ capacity h d C M ε := by
  have ht := Nat.card_congr (Equiv.sumCompl fun e : Presc A Q h d => e.test = .H)
  rw [Nat.card_sum] at ht
  have hb : Nat.card (Presc A Q h d) * 5 ≤ capacity h d C M ε := by
    rw [Nat.card_congr equivProd]
    simp only [capacity, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_eq_fintype_card (α := ↥Q), Fintype.card_coe]
    gcongr
  simp only [ne_eq]
  omega

omit [Finite A] in
/-- Fix the levels of the table before drawing samples. The normalized
meshes recover the same tail allowance for every replica, while all their
raw points are admissible at every integral receiver weight. -/
theorem all_replicas (p h d C : ℕ) [Fact p.Prime] {k σ : ℝ} (hk : 2 ≤ k)
    {I : Type*} {F : I → Decay} (t : Thresholds F σ)
    {alts : ℕ → Type} [∀ j, Finite (alts j)] (hc : ∀ j, Nat.card (alts j) ≤ C) :
    ∃ T : ℕ → Thresholds F σ, ∀ j, (T j).allowance = t.allowance ∧ 0 ∈ (T j).mesh.Q ∧
      (∀ q ∈ (T j).mesh.Q, ∀ w : ℝ, 0 < w → (∃ n : ℕ, w = n) →
        signal k j * q ∈ scoreGrid p w) ∧
      Nat.card {e : Presc (alts j) (T j).mesh.Q h d // e.test ≠ .H} * 4 +
        Nat.card {e : Presc (alts j) (T j).mesh.Q h d // e.test = .H} * 5 ≤
          capacity h d C t.mesh.M (σ ^ 2 / 12) := by
  have he : 0 < σ ^ 2 / 12 := by have := t.positive; positivity
  have hs (j) := StrikeMesh.exists_mesh p t.mesh.pos he (units hk 0 j).R_pos
  let s := fun j => Classical.choice (hs j)
  refine ⟨fun j => StrikeMesh.thresholds t (s j), fun j => ?_⟩
  refine ⟨?_, (s j).zero, fun q hq _ => scoreGrid_of_integral ((s j).exact q hq),
    count_le h d (hc j) (s j).size⟩
  unfold Thresholds.allowance
  exact congrArg (fun M => σ ^ 2 / 12 / (1 + M)) (s j).cutoff

end
end SectionConjecture.LogBound.MarkedCatalogue.Presc
