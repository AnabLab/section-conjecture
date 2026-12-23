import SectionConjecture.LogBound.Hubs.Range
import SectionConjecture.LogBound.UnitGrid.Units

/-!
# A common choice for all positions of finitely many rows

Corollary 23.5 (`cor:orduse`). A fixed-depth test must have a
quota bounded independently of depth. Its degree and the power
used to obtain it may depend on depth.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open UnitGrid

variable {p b L K : ℕ} [Fact p.Prime] {C ε : ℝ}

/-- At every fixed position there is a test using strictly
less than one share of the grid, when it is split into `K`
shares. The depth may be chosen after fixing the grid. -/
def Fixed (g : Grid p b L) (f : Reading (Torus p b) C) (ε : ℝ) (K : ℕ) : Prop :=
  ∀ h : ℝ, 0 ≤ h → ∃ t : UnitGrid.Test g, K * t.quota < L ^ b ∧
    ∀ z, z ∉ t.bad → f.target h ≤ f.value (g.tuple z) h + ε

private theorem total {g : Grid p b L} (q : Fin K → UnitGrid.Test g)
    (hq : ∀ i, K * (q i).quota < L ^ b) : ∑ i, (q i).quota < L ^ b := by
  classical
  cases isEmpty_or_nonempty (Fin K) with
  | inl h =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact pow_pos g.size _
  | inr h =>
    obtain ⟨u, _, hu⟩ := Finset.univ.exists_max_image (fun i => (q i).quota)
      Finset.univ_nonempty
    calc
      _ ≤ ∑ _ : Fin K, (q u).quota := Finset.sum_le_sum hu
      _ = K * (q u).quota := by simp
      _ < _ := hq u

/-- Derive simultaneous coverage directly in the form needed by
the receiver. Each row gets its own finite list of depths.
The arrays and multiplicities may vary between those tests. -/
theorem covered {I : Type} [Fintype I] (f : I → Reading (Torus p b) C)
    (hε : 0 < ε) (hl : ∀ K : ℕ, ∃ (L : ℕ) (g : Grid p b L), ∀ i, Fixed g (f i) ε K) :
    Covered (fun x => ∀ i, (f i).Good (2 * ε) x) := by
  classical
  let J := I × Fin (Reading.levels C ε)
  let N := Fintype.card J
  let e : Fin N ≃ J := (Fintype.equivFin J).symm
  obtain ⟨L, g, hf⟩ := hl N
  choose t ht hd using fun i => (f i).select g.tuple hε
  choose q hq hr using fun j : Fin N => hf (e j).1 (t (e j).1 (e j).2) (ht _ _)
  refine ⟨L, g, ⟨N, q, total q hq⟩, ?_⟩
  intro z hz i
  apply hd i z
  intro j
  obtain ⟨u, he⟩ := e.surjective (i, j)
  simpa only [he] using hr u z (hz u)

end
end SectionConjecture.LogBound.Hubs
