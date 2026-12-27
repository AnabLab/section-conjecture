import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Semialgebraic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Compact sets of prescribed markings lie in a finite family of placements

The centres in trmark 122–145 are taken on specified local sections of the marking
cover. This version keeps the given marks even when several marks project to the
same face coordinate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Geo
open scoped unitInterval

/-- A finite set of marks lies in finitely many constant placements. -/
private theorem window_of_finite {H : Hall} {s : Set H.Mark} (hs : s.Finite) :
    Window s := by
  classical
  let p (y : H.Mark) : Placement H :=
    { X := ℝ, f := fun _ => y, cont := continuous_const, sa := fun _ => by sadef }
  refine ⟨hs.toFinset.image p, fun y hy => ⟨p y, ?_, 0, rfl⟩⟩
  exact Finset.mem_image_of_mem _ (hs.mem_toFinset.mpr hy)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
  (B : BoundaryPair E ι)

/-- Each mark `y` has an open neighbourhood in which every mark `z` is the end of the
straight leg from `y` to the centre of `z`. -/
private theorem exists_leg_nhds (y : B.D.Mark) :
    ∃ U : Set B.D.Mark, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U,
      corridor B y (center B z - center B y) 1 ∧ leg B y (center B z - center B y) 1 = z := by
  obtain ⟨e, hy, he⟩ : ∃ e : OpenPartialHomeomorph B.D.Mark (ι → ℂ),
      y ∈ e.source ∧ center B = e :=
    B.face.isOpenEmbedding_coord.isLocalHomeomorph.comp B.D.covering.isLocalHomeomorph y
  have he' (w : B.D.Mark) : center B w = e w := congrFun he w
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (center B y)
    (by rw [he']; exact e.map_source hy)
  refine ⟨e.source ∩ center B ⁻¹' Metric.ball (center B y) r,
    e.open_source.inter (Metric.isOpen_ball.preimage (continuous_center B)),
    ⟨hy, Metric.mem_ball_self hr⟩, ?_⟩
  rintro z ⟨hz, hzb⟩
  obtain ⟨g, hg⟩ : ∃ g : I → ι → ℂ,
      ∀ i, g i = center B y + ((i : ℝ) * 1 : ℂ) • (center B z - center B y) :=
    ⟨_, fun _ => rfl⟩
  have hs (i : I) : g i ∈ e.target := by
    apply hball
    rw [hg, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg i.property.1]
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hzb
    exact (mul_le_of_le_one_left (norm_nonneg _) i.property.2).trans_lt hzb
  have hc (i : I) : center B (e.symm (g i)) = g i := (he' _).trans (e.right_inv (hs i))
  have cg : Continuous g := by
    rw [funext hg]
    exact continuous_const.add (((Complex.continuous_ofReal.comp continuous_subtype_val).mul
      continuous_const).smul continuous_const)
  have h0 : g 0 = e y := by rw [hg, ← he']; simp
  have h1 : g 1 = e z := by rw [hg, ← he']; simp
  refine ⟨fun i => ?_, leg_eq B y _ 1 z ⟨⟨fun i => e.symm (g i),
    e.continuousOn_symm.comp_continuous cg hs⟩, ?_, ?_⟩ fun i => (hc i).trans (hg i)⟩
  · rw [← hg, ← hc]
    exact B.face.good_coord _
  · change e.symm (g 0) = y
    rw [h0, e.left_inv hy]
  · change e.symm (g 1) = z
    rw [h1, e.left_inv hz]

/-- Any compact set of marks on the face is contained in finitely many placements. -/
theorem window_of_compact (W : Set B.D.Mark) (hW : IsCompact W) : Window W := by
  choose U hU hyU hUz using exists_leg_nhds B
  obtain ⟨t, ht⟩ := hW.elim_finite_subcover U hU fun y _ => Set.mem_iUnion.mpr ⟨y, hyU y⟩
  obtain ⟨u, hu⟩ := (window_of_finite t.finite_toSet).walk
  refine ⟨u, fun z hz => hu z ?_⟩
  obtain ⟨y, hy, hz'⟩ := Set.mem_iUnion₂.mp (ht hz)
  exact ⟨y, hy, _, 1, hUz y z hz'⟩

end SectionConjecture.LogBound.SeedEstimates
