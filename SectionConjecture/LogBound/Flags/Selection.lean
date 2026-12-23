import SectionConjecture.LogBound.Flags.Endpoints
import SectionConjecture.LogBound.Flags.Orbit

/-!
# Simultaneous selections of §23 (`sec:choose5`)

After choosing the private phase, the unit tuple can depend on the
cloud index and receiver. It has to be shared by all the rows. The
geometric targets are specified before these choices.
-/

open Filter

namespace SectionConjecture.LogBound.Flags

noncomputable section

variable {h d : ℕ} {σ : ℝ} {U : Ultrafilter ℕ}
  {ok : ℕ → ℕ → Prop} {a : Targets h d}

/-- The unit tuples of Corollary 23.5 (`cor:orduse`). At each
successful index, choose a tuple for each receiver. `valid` tests
all the relevant rows and hub positions of that receiver at once. -/
structure Units (h d : ℕ) (U : Ultrafilter ℕ) (ok : ℕ → ℕ → Prop) where
  tuples : ℕ → Request h d → Type
  inhabited : ∀ b ν, Nonempty (tuples b ν)
  valid : ℕ → ∀ b ν, tuples b ν → Prop
  possible : ∀ i ν, ∀ᶠ b in U, ok b i → ∃ u, valid i b ν u

/-- §23, the choice after Corollary 23.5 (`cor:orduse`). Intersect
the finitely many eventual conditions and use choice there. Off the
successful set the tuple can be arbitrary. -/
theorem Units.choose (u : Units h d U ok) (i : ℕ) (hi : ∀ᶠ b in U, ok b i) :
    ∃ z : ∀ b ν, u.tuples b ν, ∀ᶠ b in U, ok b i ∧ ∀ ν, u.valid i b ν (z b ν) := by
  classical
  let z : ∀ b ν, u.tuples b ν := fun b ν =>
    if hv : ∃ t, u.valid i b ν t then hv.choose else Classical.choice (u.inhabited b ν)
  refine ⟨z, ?_⟩
  filter_upwards [hi, eventually_all.mpr (u.possible i)] with b hb hpossible
  refine ⟨hb, fun ν => ?_⟩
  have hv := hpossible ν hb
  simpa only [z, dite_eq_left hv] using hv.choose_spec

/-- Estimates at one dyadic replica, including all prescribed
arithmetic comparisons and the geometric approximations. The phase
index i is a single natural number, independent of b. -/
structure Replica (a : Targets h d) (σ : ℝ) (U : Ultrafilter ℕ) (ok : ℕ → ℕ → Prop) where
  errors : Errors
  units : Units h d U ok
  compare : ∀ i, (∀ r, errors.cost r i < 1) →
    ∀ u : ∀ b ν, units.tuples b ν,
      (∀ᶠ b in U, ok b i ∧ ∀ ν, units.valid i b ν (u b ν)) →
      ∃ z : Request h d → Matched,
        (∀ ν j, ((z ν).sample.readings j).anchorSq = a.anchor ν j) ∧
        (∀ ν j, rms ((z ν).w j).geometric = a.geometric ν j) ∧
        ∀ ν j, ((z ν).w j).Estimates j σ

/-- The arithmetic success bits of Lemma 23.2 and the later
geometric realization thresholds. The ultrafilter and the orbit
are fixed before the choice of a successful replica. -/
structure Selection (a : Targets h d) (σ : ℝ) where
  cloud : Ultrafilter ℕ
  ok : ℕ → ℕ → ℕ → Prop
  usable : ℕ → Prop
  often : ∃ᶠ j in atTop, usable j ∧ Prefixes cloud (ok j)
  late : ∀ᶠ j in atTop, usable j → Nonempty (Replica a σ cloud (ok j))

/-- §23, simultaneous selection for Theorem 19.1 (`thm:pair5`).
Choose the replica above the threshold, next the phase, and only
then the ordinary units. -/
theorem Selection.fits (s : Selection a σ) (hσ : 0 ≤ σ) : ∃ z, a.Fits z σ := by
  obtain ⟨j, ⟨hj, hp⟩, hl⟩ := (s.often.and_eventually s.late).exists
  obtain ⟨r⟩ := hl hj
  obtain ⟨i, hi, hb⟩ := r.errors.fixed hp
  obtain ⟨u, hu⟩ := r.units.choose i hb
  obtain ⟨z, ha, hg, he⟩ := r.compare i hi u hu
  exact ⟨z, ha, hg, fun ν j => (he ν j).bounds hσ⟩

end
end SectionConjecture.LogBound.Flags
