import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Semialgebraic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Reference markings on compact subcharts

Trmark 122–149. Pick a lift at the centre of each of finitely many
balls. Continue along the radial segments on the closed balls. The
result is compact and contained in a finite family of placements,
before any level changes of the markings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Geo
open scoped unitInterval

private theorem finite_window {H : Hall} {s : Set H.Mark} (hs : s.Finite) :
    Window s := by
  classical
  let p (y : H.Mark) : Placement H :=
    { X := ℝ, f := fun _ => y, cont := continuous_const, sa := fun _ => by sadef }
  refine ⟨hs.toFinset.image p, fun y hy => ⟨p y, ?_, 0, rfl⟩⟩
  exact Finset.mem_image_of_mem _ (hs.mem_toFinset.mpr hy)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
  (B : BoundaryPair E ι)

private theorem radial (y : B.D.Mark) {r : ℝ}
    (hr : Metric.closedBall (center B y) r ⊆ B.face.good)
    {z : ι → ℂ} (hz : z ∈ Metric.closedBall (center B y) r) :
    corridor B y (z - center B y) 1 := by
  intro t
  apply hr
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans hz

/-- The reference markings are a compact window projecting onto
exactly the given compact set in the face. -/
theorem reference_window (K : Set (ι → ℂ)) (hc : IsCompact K) (hg : K ⊆ B.face.good) :
    ∃ S : Set B.D.Mark, IsCompact S ∧ Window S ∧ center B '' S = K := by
  classical
  have start (x : K) : ∃ y : B.D.Mark, center B y = x.val := by
    obtain ⟨y, hy⟩ := B.D.surjective (B.face.point x.val (hg x.property))
    exact ⟨y, (congrArg B.face.coord hy).trans (B.face.coord_point _ _)⟩
  choose y hy using start
  have small (x : K) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (center B (y x)) r ⊆ B.face.good :=
    Metric.nhds_basis_closedBall.mem_iff.mp (B.face.isOpen_good.mem_nhds
      (B.face.good_coord (B.D.loc (y x))))
  choose r hr hg' using small
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover
    (fun x : K => Metric.ball (center B (y x)) (r x)) (fun _ => Metric.isOpen_ball) (by
      intro z hz
      refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
      rw [hy]
      exact Metric.mem_ball_self (hr _))
  let D (x : K) := Metric.closedBall (center B (y x)) (r x)
  let f (x : K) (z : ι → ℂ) := leg B (y x) (z - center B (y x)) 1
  have cont (x : K) : ContinuousOn (f x) (D x) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (leg_family B (y := fun _ : D x => y x)
        (a := fun z => z.val - center B (y x)) (s := fun _ => 1)
        continuous_const (continuous_subtype_val.sub continuous_const) continuous_const
        (fun z => radial B _ (hg' x) z.property)).1
  let W := ⋃ x ∈ t, f x '' D x
  have hw : IsCompact W := t.finite_toSet.isCompact_biUnion fun x _ =>
    (isCompact_closedBall _ _).image_of_continuousOn (cont x)
  refine ⟨W ∩ center B ⁻¹' K, hw.inter_right (hc.isClosed.preimage (continuous_center B)), ?_, ?_⟩
  · have hs : Window (y '' (t : Set K)) := finite_window (t.finite_toSet.image y)
    obtain ⟨u, hu⟩ := hs.walk
    refine ⟨u, fun z hz => hu z ?_⟩
    obtain ⟨x, hx, w, hw', rfl⟩ := Set.mem_iUnion₂.mp hz.1
    exact ⟨y x, ⟨x, hx, rfl⟩, _, 1, radial B _ (hg' x) hw', rfl⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz.2
    · intro z hz
      obtain ⟨x, hx, hl⟩ := Set.mem_iUnion₂.mp (ht hz)
      have hd : z ∈ D x := Metric.ball_subset_closedBall hl
      have he : center B (f x z) = z := by
        unfold f
        rw [center_leg B _ _ _ (radial B _ (hg' x) hd)]
        simp
      exact ⟨f x z, ⟨Set.mem_iUnion₂.mpr ⟨x, hx, z, hd, rfl⟩, show center B (f x z) ∈ K by
        rw [he]; exact hz⟩, he⟩

end SectionConjecture.LogBound.SeedEstimates
