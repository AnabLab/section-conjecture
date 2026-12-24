import SectionConjecture.LogBound.RaySizes.Apartments

/-!
# The five anchor distances in a single cap interval

Lemmas 15.1, 16.1 and 21.1 and equation (17.3). Use the last
convolution for V. Its chain is longer than F, but the two rows
at the final comparison have only s+5 slots.
-/

namespace SectionConjecture.LogBound.RaySizes

noncomputable section
open Flags
open scoped Classical

variable {A : Type} [AddCommGroup A] {n cap : ℕ} {D : Chain A}
    {c : Chart A n} {p q : Profile}

variable (r : Registers) [Finite r.AB]

/-- A chart with heated coordinates between 0 and the common cap
for each actual reading. Only F and the two intermediate flags
are needed as inputs to the chart construction. -/
theorem adapted (a : Test) :
    ∃ n, 2 * n ≤ 2 * (r.s + 4) + 2 ∧ ∃ (c : Chart r.AB n) (p : Profile),
      c.Reads (r.reference a) p ∧ p.Fits n (2 * (r.s + 4)) := by
  have singleRow (Y : AddSubgroup r.AB) :
      ∃ n, 2 * n ≤ 2 * (r.s + 4) + 2 ∧ ∃ (c : Chart r.AB n) (p : Profile),
        c.Reads (single Y) p ∧ p.Fits n (2 * (r.s + 4)) := by
    obtain ⟨c, h, -, -⟩ := simultaneous Y r.flag_F
    exact ⟨_, by omega, c, Profile.row, h, fun j _ => ⟨Nat.zero_le _, by dsimp [Profile.row]; omega⟩⟩
  cases a with
  | H => exact singleRow r.H
  | E => exact singleRow r.E
  | graph => exact singleRow r.graph
  | F =>
    obtain ⟨c, -, h, -⟩ := simultaneous r.H r.flag_F
    refine ⟨_, by omega, c, Profile.col, h, ?_⟩
    intro j hj
    dsimp [Profile.col]
    omega
  | V =>
    obtain ⟨c, -, -, h⟩ := simultaneous r.graph ((r.flag_F.push r.H).push r.E)
    rw [r.slot] at h
    refine ⟨_, by omega, c, Profile.merged, h, ?_⟩
    intro j hj
    dsimp [Profile.merged]
    omega

variable {X : Type} [MetricSpace X] [OAI.NumberTheory.Transcendence.Schanuel.CAT.Space X]
    {v : Sites r.AB (2 * (r.s + 4)) → X} {ρ : ℝ}

/-- The common speed law identifies all five squared anchor distances
before averaging over lifts, markings or windows. -/
theorem five (h : Apartment v ρ) (a : Test) :
    dist h.atlas.cold (h.atlas.ray (r.reference a)) ^ 2 =
      ρ * energy (r.reference a) (2 * (r.s + 4)) := by
  obtain ⟨_, hn, _, _, he, hp⟩ := adapted r a
  exact h.length hn he hp

end
end SectionConjecture.LogBound.RaySizes
