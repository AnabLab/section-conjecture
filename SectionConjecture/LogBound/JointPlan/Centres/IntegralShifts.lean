import SectionConjecture.LogBound.JointPlan.Centres.Integral

/-!
# Bounded integral shifts for the central presentations of Lemma 17.1

The fixed diagram of §19.1 (trmark 7–31) is reduced on every band. For a given
column, the marker inequalities on its lifts only specify a subset of the
finitely many rows on which the shifted column must vanish. Take the union
over the good lifts before choosing any shifts. One integral solution per
feasible subset suffices at all indices and for every sampled slot.

The hypothesis here is integral feasibility. The complex image equality in
`CentralFlags.markers` alone would give neither integrality nor simultaneity.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open Filter MarkedWires Centres

variable {S : Shape} {h d R : ℕ} {L : FI} {w : ℕ → ℕ} {l : Filter ℕ}

namespace Centres

/-- Lemma 17.1, the common lift condition. At a fixed stage, one kernel shift
for each column must work for every good representative. Only finitely many
sets of equations occur, even as the markers and good sets vary. -/
theorem exists_bounded_cutoff_shifts {ι κ J : Type} [Finite ι] [Finite κ] [Finite J]
    {Γ : ℕ → Type} (good : ∀ i, Set (Γ i)) (μ : ∀ i, Γ i → ι → ℝ)
    (r : κ → ℝ) (v : κ → (J → ℤ) → ι → ℂ)
    (h : ∀ᶠ i in l, ∀ c, ∃ z, ∀ j ∈ good i, v c z ∈ cutoff (μ i j) (r c)) :
    ∃ (shift : ℕ → κ → J → ℤ) (C : ℝ), (∀ i c a, |(shift i c a : ℝ)| ≤ C) ∧
      ∀ᶠ i in l, ∀ j ∈ good i, ∀ c, v c (shift i c) ∈ cutoff (μ i j) (r c) := by
  classical
  let solves (c : κ) (T : Set ι) (z : J → ℤ) := ∀ a ∈ T, v c z a = 0
  let pick (c : κ) (T : Set ι) : J → ℤ :=
    if hz : ∃ z, solves c T z then hz.choose else 0
  let rows (i : ℕ) (c : κ) := {a | ∃ j ∈ good i, r c < μ i j a}
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : κ × Set ι × J =>
    |(pick p.1 p.2.1 p.2.2 : ℝ)|).bddAbove
  refine ⟨fun i c => pick c (rows i c), C, fun i c a => hC ⟨(c, rows i c, a), rfl⟩, ?_⟩
  filter_upwards [h] with i hi
  intro j hj c a ha
  have hz : ∃ z, solves c (rows i c) z := by
    obtain ⟨z, hzt⟩ := hi c
    refine ⟨z, ?_⟩
    rintro b ⟨k, hk, hb⟩
    exact hzt k hk b hb
  have hp : solves c (rows i c) (pick c (rows i c)) := by
    rw [show pick c (rows i c) = hz.choose from dite_eq_left hz]
    exact hz.choose_spec
  exact hp a ⟨j, hj, ha⟩

/-- When the good lifts have the same cutoff sets, individual integral
feasibility suffices for Lemma 17.1. The equality is required only on the
given columns and only between good representatives. -/
theorem exists_simultaneous_cutoff_shifts {ι κ J : Type} {Γ : ℕ → Type}
    (good : ∀ i, Set (Γ i)) (μ : ∀ i, Γ i → ι → ℝ)
    (r : κ → ℝ) (v : κ → (J → ℤ) → ι → ℂ)
    (same : ∀ᶠ i in l, ∀ j ∈ good i, ∀ k ∈ good i, ∀ c,
      cutoff (μ i j) (r c) = cutoff (μ i k) (r c))
    (h : ∀ᶠ i in l, ∀ j ∈ good i, ∀ c, ∃ z, v c z ∈ cutoff (μ i j) (r c)) :
    ∀ᶠ i in l, ∀ c, ∃ z, ∀ j ∈ good i, v c z ∈ cutoff (μ i j) (r c) := by
  filter_upwards [same, h] with i hi hf
  intro c
  by_cases hg : (good i).Nonempty
  · obtain ⟨j, hj⟩ := hg
    obtain ⟨z, hz⟩ := hf j hj c
    exact ⟨z, fun k hk => hi j hj k hk c ▸ hz⟩
  · exact ⟨0, fun j hj => (hg ⟨j, hj⟩).elim⟩

end Centres

namespace Frame

/-- Lemma 17.1, the common and arc lifts in `PairAt`. Starting with the two
fixed integral diagrams of §19.1, choose bounded presentations with the
specified energy and kernel markers. A shift may depend on the index and
column, and is shared by every good lift at that index. -/
theorem exists_presentations_with_lifts (f : Frame S h d) (w : ℕ → ℕ) {L' : FI}
    (c : f.common.Integral w L R) (a : f.arc.Integral w L' R) (ha : ∀ i, (a.frame i).c = 0)
    (mainMarker : L.α → ℝ) (arcMarker : L'.α → ℝ) (energy : ℝ)
    (hc : ∀ᶠ i in l, ∀ x, ∃ z : L.α → ℤ, ∀ j ∈ f.good i,
      (c.diagram.presentation (c.presents i)).vector (fun b => (z b : ℂ)) (unitP x) (unitD x)
        0 0 0 0 0 ∈ cutoff (f.mainFlags i j).marker (columnMarker R energy x))
    (ha' : ∀ᶠ i in l, ∀ x, ∃ z : L'.α → ℤ, ∀ j ∈ f.good i,
      (a.diagram.presentation (a.presents i)).vector (fun b => (z b : ℂ)) (unitP x) (unitD x)
        0 0 0 0 0 ∈ cutoff (f.arcFlags i j).marker (columnMarker R energy x)) :
    ∃ (m : ℕ → Request h d ⊕ Centres.Coeff h d R → L.α → ℤ)
      (n : ℕ → Request h d ⊕ Centres.Coeff h d R → L'.α → ℤ),
      let e := f.presentations w c a ha mainMarker arcMarker energy m n
      e.bounded l ∧ ∀ᶠ i in l, ∀ j ∈ f.good i, ∀ x,
        (e.main i).vector (fun b => (e.mainShift i x b : ℂ)) (unitP x) (unitD x) 0 0 0 0 0 ∈
          cutoff (f.mainFlags i j).marker (columnMarker R e.energy x) ∧
        (e.arc i).vector (fun b => (e.arcShift i x b : ℂ)) (unitP x) (unitD x) 0 0 0 0 0 ∈
          cutoff (f.arcFlags i j).marker (columnMarker R e.energy x) := by
  -- The vectors use only the fixed integer matrices. Reading them at index
  -- zero gives the same maps definitionally at every stage.
  obtain ⟨m, M, hm, hm'⟩ := exists_bounded_cutoff_shifts f.good
    (fun i j => (f.mainFlags i j).marker) (columnMarker R energy)
    (fun x z => (c.diagram.presentation (c.presents 0)).vector
      (fun b => (z b : ℂ)) (unitP x) (unitD x) 0 0 0 0 0) hc
  obtain ⟨n, N, hn, hn'⟩ := exists_bounded_cutoff_shifts f.good
    (fun i j => (f.arcFlags i j).marker) (columnMarker R energy)
    (fun x z => (a.diagram.presentation (a.presents 0)).vector
      (fun b => (z b : ℂ)) (unitP x) (unitD x) 0 0 0 0 0) ha'
  refine ⟨m, n, f.presentations_bounded w c a ha mainMarker arcMarker energy m n ?_, ?_⟩
  · exact ⟨max M N, Eventually.of_forall fun i =>
      ⟨fun x b => (hm i x b).trans (le_max_left _ _),
       fun x b => (hn i x b).trans (le_max_right _ _)⟩⟩
  · filter_upwards [hm', hn'] with i hi hi'
    exact fun j hj x => ⟨hi j hj x, hi' j hj x⟩

end Frame

end

end SectionConjecture.LogBound.JointPlan
