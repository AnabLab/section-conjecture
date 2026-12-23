import SectionConjecture.LogBound.Register.Means

/-!
# Common lengths of all subgroup restrictions

Section 15 (`sec:metric`). Compactness on the *same* ultrafilter for
every test gives lengths on the full lattice. We use the exact sequence
of the pair of subgroups for supermodularity. The normalized index in
`Hot` uses the scale rather than the position in the sequence.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Register

open Active Active.Stage Ranks

noncomputable section

variable {A : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]
variable {u v : ℕ → ℕ} {c : ℕ}
variable {X Y : Restrictions A}
variable {U : Ultrafilter (Stage u v c)}
variable (hU : Tendsto Stage.world U.toFilter World.good)

/-- There is no extraction depending on a subgroup. All readings are
taken at the same points and along the same ultrafilter. -/
theorem limits (D : Ensemble A u v c) {C : ℝ} (hc : ∀ᶠ j in indices hU, cost u A j ≤ C) :
    ∃ (m : Restrictions A → ℝ) (N : ℝ), Length m ∧
      (∀ X, m X ∈ Set.Icc 0 N ∧ Tendsto (reading D X) U.toFilter (𝓝 (m X))) ∧
      ∀ X Y, X ≤ Y → ∀ r, Tendsto (indexCost u X Y) (indices hU) (𝓝 r) → m Y ≤ m X + r := by
  obtain ⟨N, hn⟩ := fits hU hc
  have lim (X : Restrictions A) :
      ∃ z ∈ Set.Icc 0 N, Tendsto (reading D X) U.toFilter (𝓝 z) := by
    have t := bounded D hU hn X
    exact isCompact_Icc.ultrafilter_le_nhds' (U.map (reading D X)) t
  choose m hm hm' using lim
  refine ⟨m, N, ⟨?_, ?_⟩, fun X => ⟨hm X, hm' X⟩, ?_⟩
  · intro X Y h
    exact le_of_tendsto_of_tendsto (hm' X) (hm' Y) (order D hU hn h)
  · intro X Y
    exact le_of_tendsto_of_tendsto ((hm' X).add (hm' Y)) ((hm' _).add (hm' _))
      (balance D hU hn X Y)
  · intro X Y h r hr
    exact le_of_tendsto_of_tendsto (hm' Y) ((hm' X).add (of_limit hU hr).2)
      (hot D hU hn h hr)

/-- The finite groups are indexed by the actual scale and the
nonstandard state is constructed on the chosen subsequence. -/
theorem lengths (D : Ensemble (fun j => A (u j)) u v c) {C : ℝ}
    (hc : ∀ᶠ j in indices hU, cost u (fun j => A (u j)) j ≤ C) :
    ∃ (m : Restrictions A → ℝ) (N : ℝ), Length m ∧ Hot ((indices hU).map u) m ∧
      ∀ X, m X ∈ Set.Icc 0 N ∧
        Tendsto (reading D (fun j => X (u j))) U.toFilter (𝓝 (m X)) := by
  obtain ⟨p, N, hp, hb, ho⟩ := limits hU D hc
  let restrict (X : Restrictions A) : Restrictions (fun j => A (u j)) := fun j => X (u j)
  refine ⟨p ∘ restrict, N, ⟨?_, ?_⟩, ?_, fun X => hb (restrict X)⟩
  · intro X Y h
    exact hp.mono (show restrict X ≤ restrict Y from fun j => h (u j))
  · exact fun X Y => hp.supermod (restrict X) (restrict Y)
  · intro X Y h r hr
    apply ho (restrict X) (restrict Y) (fun j => h (u j)) r
    exact hr.comp (tendsto_map : Tendsto u (indices hU) ((indices hU).map u))

end

end SectionConjecture.LogBound.Register
