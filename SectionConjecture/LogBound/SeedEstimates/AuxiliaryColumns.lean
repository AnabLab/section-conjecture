import SectionConjecture.LogBound.SeedEstimates.PeriodTour
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PeriodAssignment

/-!
# A common bound on the actual integral columns at the auxiliary section
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport.PeriodCalibration Filter Topology

/-- One frame bound, on a neighbourhood of the fixed compact set, for
every chosen integral generator and every marking of the auxiliary point. -/
theorem auxiliary_columns {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [Fintype I] [DecidableEq I] {B : MarkedBlock P I}
    {E : ArchChart B} {N : ℕ} (plays : E.Plays N) {K : Set T} (compact : IsCompact K)
    (name : I → B.gen.Name) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝ˢ K, ∀ x ∈ P.landing, P.base x = t →
      ∀ j, FrameBound (E.B x) (E.F x) (B.gen.note (name j) x) M := by
  -- The local gauge is constant over all markings. Keep the neighbourhood
  -- supplied by the finite subcover, then intersect over the chosen names.
  have bound (j : I) : ∀ᶠ M : ℝ in atTop, ∀ᶠ t in 𝓝ˢ K,
      ∀ x ∈ P.landing, P.base x = t → E.gauge false (name j) x ≤ M := by
    choose c hc using plays.gauge_locally false (name j)
    obtain ⟨s, -, hs⟩ := compact.elim_nhds_subcover_nhdsSet (fun t _ => hc t)
    have high : ∀ᶠ M in atTop, ∀ u ∈ s, c u ≤ M :=
      (eventually_all_finset s).mpr fun _ _ => eventually_ge_atTop _
    filter_upwards [high] with M hM
    filter_upwards [hs] with t ht x hx hxt
    subst t
    obtain ⟨u, hu, gu⟩ := Set.mem_iUnion₂.mp ht
    exact (gu x (Prod.ext rfl hx)).trans_le (hM u hu)
  obtain ⟨M, hM, large⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.mpr bound)).exists
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_all.mpr large] with t ht x hx hxt j
  have := Vec.Variations.holds
  obtain ⟨q, S, hf⟩ := Vec.Variations.frame (plays.pos x)
  let v := fun i => (B.gen.note (name j) x i : ℂ)
  have real : star v = v := by ext; simp [v]
  have tone : Tone false (E.F x) v := plays.tones x hx false (name j)
  refine ⟨q, S, frameCoords false S v, hf, ?_,
    tone.frameCoords_zero real hf (plays.antipodal x),
    fun i => (tone.frameCoords_bound real hf (plays.antipodal x) i).trans (ht j x hx hxt)⟩
  simp only [frameCoords, Bool.false_eq_true, ↓reduceIte, Matrix.mulVec_mulVec,
    MumfordTate.Spec.mat_mul_inv hf.isUnit, Matrix.one_mulVec, v]

/-- Take one bound over the finite family before choosing the wire
or the horizontal and vertical phases. Any smaller neighbourhood may
be used when taking the intersection with the grid test. -/
theorem reserve_columns {J : Type} [Finite J] {I : Type} [Fintype I] [DecidableEq I]
    {T : J → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) I}
    (E : ∀ j, ArchChart (B j)) (K : ∀ j, Set (T j))
    (name : ∀ j, I → (B j).gen.Name)
    (plays : ∀ j, ∃ n, (E j).Plays n) (compact : ∀ j, IsCompact (K j)) :
    ∃ (M : ℝ) (V : ∀ j, Set (T j)), 0 ≤ M ∧ (∀ j, V j ∈ 𝓝ˢ (K j)) ∧
      ∀ j z, z ∈ (P j).landing → (P j).base z ∈ V j →
        ∀ i, FrameBound ((E j).B z) ((E j).F z) ((B j).gen.note (name j i) z) M := by
  choose M _ good using fun j =>
    auxiliary_columns (plays j).choose_spec (compact j) (name j)
  obtain ⟨L, le⟩ := (Set.finite_range M).bddAbove
  refine ⟨max 0 L, fun j => {t | ∀ z ∈ (P j).landing, (P j).base z = t →
    ∀ i, FrameBound ((E j).B z) ((E j).F z) ((B j).gen.note (name j i) z) (M j)},
    le_max_left _ _, good, ?_⟩
  intro j z hz mem i
  obtain ⟨q, g, v, pol, vec, support, size⟩ := mem z hz rfl i
  exact ⟨q, g, v, pol, vec, support,
    fun k => (size k).trans ((le ⟨j, rfl⟩).trans (le_max_right _ _))⟩

end SectionConjecture.LogBound.SeedEstimates
