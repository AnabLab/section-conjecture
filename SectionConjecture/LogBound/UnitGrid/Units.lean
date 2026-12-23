import SectionConjecture.LogBound.UnitGrid.Count
import SectionConjecture.LogBound.Flags.Selection

/-!
# One tuple of units for all the tests on a receiver

Corollary 23.5 (`cor:orduse`). The grid is chosen for a
fixed cloud index and receiver, and may incorporate a finite
partition of the hub parameter for each matched row.
-/

open Filter Topology MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

variable {p b L : ℕ} [Fact p.Prime]

open Flags

/-- A finite list of polynomial tests on one product grid.
The quota sum is taken before selecting a tuple. -/
structure ListOn (g : Grid p b L) where
  n : ℕ
  row : Fin n → Test g
  budget : ∑ j, (row j).quota < L ^ b

/-- A cell which is good for every polynomial in the list. -/
theorem ListOn.choose {g : Grid p b L} (t : ListOn g) :
    ∃ z, ∀ j, z ∉ (t.row j).bad := by
  classical
  let B := Finset.univ.biUnion fun j => (t.row j).bad
  have h : B.card < (Finset.univ : Finset (Cell b L)).card := calc
    B.card ≤ ∑ j, (t.row j).bad.card := Finset.card_biUnion_le
    _ ≤ ∑ j, (t.row j).quota := Finset.sum_le_sum fun _ _ => Test.card_le _
    _ < L ^ b := t.budget
    _ = _ := by simp [Cell]
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨z, fun j hj => hz (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)⟩

/-- Tuples on the common root cover at one receiver. -/
abbrev Torus (p b : ℕ) [Fact p.Prime] := Fin b → {x : ℂ_[p] // ‖x‖ = 1}

/-- Read the actual units at the prescribed cell. -/
def Grid.tuple (g : Grid p b L) (z : Cell b L) : Torus p b :=
  fun i => ⟨g.axes i (z i), g.unit _ _⟩

/-- One tuple, obtained from the selected grid point using the
common root cover, must work at all hub positions of the receiver. -/
def Covered (valid : Torus p b → Prop) : Prop :=
  ∃ (L : ℕ) (g : Grid p b L) (t : ListOn g),
    ∀ z, (∀ j, z ∉ (t.row j).bad) → valid (g.tuple z)

variable {h d : ℕ} {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}

/-- Before invoking the simultaneous specialization on each
successful index. The tests cover all shared variables at once. -/
structure Receivers (p : ℕ) [Fact p.Prime] (h d : ℕ) (U : Ultrafilter ℕ)
    (ok : ℕ → ℕ → Prop) where
  dim : ℕ → Request h d → ℕ
  valid : ℕ → ∀ i ν, Torus p (dim i ν) → Prop
  covered : ∀ j ν, ∀ᶠ i in U, ok i j → Covered (valid j i ν)

/-- No measurable selection, and no change of phase or of the cloud
ultrafilter, is needed when choosing the units. -/
def Receivers.units (r : Receivers p h d U ok) : Flags.Units h d U ok where
  tuples i ν := Torus p (r.dim i ν)
  inhabited _ _ := ⟨fun _ => ⟨1, norm_one⟩⟩
  valid := r.valid
  possible j ν := by
    filter_upwards [r.covered j ν] with i hi
    intro h
    obtain ⟨_, g, t, hu⟩ := hi h
    obtain ⟨z, hz⟩ := t.choose
    exact ⟨g.tuple z, hu z hz⟩

end
end SectionConjecture.LogBound.UnitGrid
