import SectionConjecture.LogBound.Hubs.RootCover
import SectionConjecture.LogBound.UnitGrid.Replica

/-!
# Finite lists on a shared cover at an arithmetic receiver

Ordinary-unit step of Theorem 19.1 (`thm:pair5`), §23.7.
Receivers are indexed by the request, cloud index and rotation
index. Every row on a given list must be read at a lower level
of the *same* tuple.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open UnitGrid Flags

variable {p b h d : ℕ} [Fact p.Prime] {ε : ℝ}

/-- A finite list on one common root cover. Individual rows can
have fewer variables than the common cover. -/
structure Family (p b : ℕ) [Fact p.Prime] where
  n : ℕ
  arity : Fin n → ℕ
  row : ∀ i, Row p (arity i)
  root : ∀ i, RootCover p (arity i) b

namespace Family

variable (f : Family p b)

/-- All the demands at one receiver, before choosing the tuple. -/
def Good (ε : ℝ) (x : Torus p b) : Prop :=
  ∀ i, (f.row i).Good ε ((f.root i).lower x)

/-- Produce one feasible grid budget for every finite list. -/
theorem covered (hb : 0 < b) (he : 0 < ε) : Covered (f.Good ε) := by
  obtain ⟨L, g, t, ht⟩ := Row.covered (fun i => (f.row i).pull (f.root i)) hb he
  exact ⟨L, g, t, fun _ hz i => ((f.row i).pull_good _ _ _).mp (ht _ hz i)⟩

/-- For every matched row, the loss in replacing the hub limit
of suprema by the actual value lies in a common short interval. -/
theorem Good.loss {f : Family p b} {x : Torus p b} (hx : f.Good ε x) (i : Fin f.n) :
    (f.row i).bestLimit - (f.row i).limit ((f.root i).lower x) ∈ Set.Icc 0 ε := by
  exact ⟨sub_nonneg.mpr ((f.row i).limit_le _), sub_le_iff_le_add'.mpr (hx i).2⟩

end Family

variable {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}

/-- The lists used by an arithmetic replica. Selection is only
required on the successful indices. -/
structure Lists (p : ℕ) [Fact p.Prime] (h d : ℕ) (U : Ultrafilter ℕ)
    (ok : ℕ → ℕ → Prop) where
  dim : ℕ → Request h d → ℕ
  pos : ∀ i ν, 0 < dim i ν
  tol : ℕ → ℝ
  positive : ∀ i, 0 < tol i
  small : Tendsto tol U.toFilter (𝓝 0)
  family : ∀ j i ν, ok i j → Family p (dim i ν)

namespace Lists

variable (l : Lists p h d U ok)

/-- Realize the finite receiver component of `UnitGrid.Checks`
from the analytic hypotheses alone. -/
def receivers : Receivers p h d U ok where
  dim := l.dim
  valid j i ν z := ∀ hj : ok i j, (l.family j i ν hj).Good (l.tol i) z
  covered j ν := Eventually.of_forall fun i hj => by
    obtain ⟨L, g, t, ht⟩ := (l.family j i ν hj).covered (l.pos i ν) (l.positive i)
    exact ⟨L, g, t, fun _ hz _ => ht _ hz⟩

/-- Success of one fixed phase with the same tuples on all tests. -/
def Chosen (j : ℕ) (u : ∀ i ν, Torus p (l.dim i ν)) : Prop :=
  ∀ᶠ i in U, ok i j ∧ ∀ ν, l.receivers.valid j i ν (u i ν)

/-- At fixed arithmetic scale and replica even a varying test on
the matched lists has vanishing loss in the cloud ultrafilter.
There is no requirement on the values outside its good set. -/
theorem loss_tendsto {j : ℕ} {u : ∀ i ν, Torus p (l.dim i ν)} (hs : l.Chosen j u)
    {f : ℕ → ℝ} (hf : ∀ᶠ i in U, ∀ hj : ok i j, ∃ ν,
      ∃ a : Fin (l.family j i ν hj).n, f i =
        ((l.family j i ν hj).row a).bestLimit -
        ((l.family j i ν hj).row a).limit (((l.family j i ν hj).root a).lower (u i ν))) :
    Tendsto f U.toFilter (𝓝 0) := by
  have hb : ∀ᶠ i in U, f i ∈ Set.Icc 0 (l.tol i) := by
    filter_upwards [hs, hf] with i hi he
    obtain ⟨ν,a, ha⟩ := he hi.1
    rw [ha]
    exact (hi.2 ν hi.1).loss a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds l.small (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

open PhaseTests

/-- The complex approximation budgets at one fixed phase and
the ordinary-unit lists on the very same cloud give the checks
expected at a successful replica in §23.8. -/
def checks {n : ℕ} {v : UnitAddTorus (Fin n)} (hv : Averages v)
    (w : UnitAddTorus (Fin n)) (B : Batch n) {f : Targets h d} {σ : ℝ}
    (observe : ∀ j : ℕ, B.Good (w + j • v) → ∀ u, l.Chosen j u →
      Nonempty (Observations f σ)) : Checks p f σ U ok :=
  UnitGrid.checks hv w B l.receivers observe

end Lists

end
end SectionConjecture.LogBound.Hubs
