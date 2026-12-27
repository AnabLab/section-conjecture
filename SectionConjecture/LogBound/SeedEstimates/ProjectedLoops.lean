import SectionConjecture.LogBound.SeedEstimates.LineMonodromy
import Mathlib.Topology.MetricSpace.Thickening

/-!
The tolerance for the generating line is fixed on one finite set of
loops. Every sufficiently close pair of tracks gives the based homotopies
on the actual fibre, even if the tracks pause at the auxiliary point.
-/

set_option autoImplicit false
noncomputable section
open scoped unitInterval

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems
open SectionConjecture.LogBound.LegendreBlock

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {n : Type} [DecidableEq n] [Fintype n]
    {J : Type} {δ : ℝ}

/-- Clearance in the affine coordinates of the given detector, including
its missing vertical coordinate. -/
def ClearLoops (B : BoundaryPair E ι) {p : B.U.Pt}
    (γ : J → Path p p) (δ : ℝ) : Prop :=
  ∀ j t, Metric.ball (B.open.coord (γ j t)) δ ⊆ B.open.good

/-- The same positive tolerance works for the reversed loops. -/
theorem choose_loops (V : ArithmeticSystem 2 B.U n) (G : VariationBase B) (h : G.Generates V) :
    ∃ (γ : n × n → Path (B.U.loc G.cp) (B.U.loc G.cp)) (δ : ℝ), 0 < δ ∧
      Spanning V γ ∧ Spanning V.dual (fun j => (γ j).symm) ∧ ClearLoops B γ δ := by
  obtain ⟨γ, hγ, hγ'⟩ := spanning_loops V G h
  let K := ⋃ j, Set.range (fun t => B.open.coord (γ j t))
  have hK : IsCompact K := isCompact_iUnion fun j =>
    isCompact_range (B.open.continuous_coord.comp (γ j).continuous)
  have hU : K ⊆ B.open.good := by
    intro x hx
    obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.mp hx
    exact B.open.good_coord _
  obtain ⟨δ, hδ, hD⟩ := hK.exists_thickening_subset_open B.open.isOpen_good hU
  refine ⟨γ, δ, hδ, hγ, hγ', fun j t x hx => hD ?_⟩
  exact Metric.mem_thickening_iff.mpr ⟨_, Set.mem_iUnion.mpr ⟨j, t, rfl⟩, hx⟩

private theorem close_loop (B : BoundaryPair E ι) {p : B.U.Pt}
    (q γ : Path p p) (u : C(I, I)) (h₀ : u 0 = 0) (h₁ : u 1 = 1)
    (clear : ∀ t, Metric.ball (B.open.coord (γ t)) δ ⊆ B.open.good)
    (near : ∀ t, ‖B.open.coord (q t) - B.open.coord (γ (u t))‖ < δ) :
    q.Homotopic γ := by
  apply Path.Homotopic.symm
  refine Path.Homotopic.trans ⟨Path.Homotopy.reparam γ u u.continuous h₀ h₁⟩ ?_
  let Q (t : I) := B.open.coord (q t)
  let P (t : I) := B.open.coord (γ (u t))
  let Y (s : I × I) := (s.1 : ℝ) • (Q s.2 - P s.2) + P s.2
  have inU (s : I × I) : Y s ∈ B.open.good := by
    apply clear (u s.2)
    change dist ((s.1 : ℝ) • (Q s.2 - P s.2) + P s.2) (P s.2) < δ
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg s.1.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.1.2.2) (near s.2)
  have cQ : Continuous Q := B.open.continuous_coord.comp q.continuous
  have cP : Continuous P := B.open.continuous_coord.comp (γ.continuous.comp u.continuous)
  have cY : Continuous Y := by unfold Y; fun_prop
  refine ⟨{ toFun := fun s => B.open.point (Y s) (inU s)
            continuous_toFun := B.open.continuous_of_coord ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · simp_rw [B.open.coord_point]
    exact cY
  · intro t
    apply B.open.injective_coord
    rw [B.open.coord_point]
    simp [Y, P]
  · intro t
    apply B.open.injective_coord
    rw [B.open.coord_point]
    simp [Y, Q]
  · intro s t ht
    apply B.open.injective_coord
    change B.open.coord (B.open.point (Y (s, t)) (inU (s, t))) = B.open.coord (γ (u t))
    rw [B.open.coord_point]
    rcases ht with rfl | ht
    · simp [Y, P, Q, h₀]
    · rw [Set.mem_singleton_iff] at ht
      subst t
      simp [Y, P, Q, h₁]

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {H : Hall}

private theorem vertical_loop (x : P.Y) (hx : P.z x = 1)
    (w : Path (1 : ℂ) 1) (hw : ∀ t, (P.base x, w t) ∈ P.dom) :
    ∃ q : Path (P.loc x) (P.loc x), Marking.Vertical x q ∧ ∀ t, (q t).val.2 = w t := by
  let q : Path (P.loc x) (P.loc x) :=
    { toFun := fun t => ⟨(P.base x, w t), hw t⟩
      continuous_toFun := (continuous_const.prodMk w.continuous).subtype_mk _
      source' := Subtype.ext (Prod.ext rfl (w.source.trans hx.symm))
      target' := Subtype.ext (Prod.ext rfl (w.target.trans hx.symm)) }
  exact ⟨q, fun _ => rfl, fun _ => rfl⟩

/-- Apply the polynomial approximation on a fibre. The two functions
give its affine coordinates and `allowed` excludes the fixed poles.
The tracks for a pair of generators must use the very same w-loop.
The projections of the marked family have to read these functions on
the fibre, including at the prescribed auxiliary value 1. -/
theorem full_of_tracks (a : Marking P H) (x : P.Y) (hx : P.z x = 1)
    (V : ArithmeticSystem 2 B.U n) (f g : Pass H B.U) {p : B.U.Pt}
    (γ : J → Path p p) (h : Spanning V γ) (d : Spanning V.dual (fun j => (γ j).symm))
    (clear : ClearLoops B γ δ)
    (left right : ℂ → Option ι → ℂ) (allowed : Set ℂ)
    (hl : left 1 = B.open.coord p) (hr : right 1 = B.open.coord p)
    (inside : ∀ w ∈ allowed, left w ∈ B.open.good → right w ∈ B.open.good →
      (P.base x, w) ∈ P.dom)
    (lf : ∀ z : ↥P.dom, z.val.1 = P.base x →
      B.open.coord (f.pt (a.base z)) = left z.val.2)
    (rg : ∀ z : ↥P.dom, z.val.1 = P.base x →
      B.open.coord (g.pt (a.base z)) = right z.val.2)
    (tracks : ∀ i j, ∃ (w : Path (1 : ℂ) 1) (u : C(I, I)), u 0 = 0 ∧ u 1 = 1 ∧
      ∀ t, w t ∈ allowed ∧
        ‖left (w t) - B.open.coord (γ i (u t))‖ < δ ∧
        ‖right (w t) - B.open.coord ((γ j).symm (u t))‖ < δ) :
    a.Full ((V.pull f).tensor (V.dual.pull g)) x := by
  have ef : f.pt (H.loc (a.mark x)) = p := by
    apply B.open.injective_coord
    rw [a.agrees, lf _ rfl]
    exact (congrArg left hx).trans hl
  have eg : g.pt (H.loc (a.mark x)) = p := by
    apply B.open.injective_coord
    rw [a.agrees, rg _ rfl]
    exact (congrArg right hx).trans hr
  refine full_of_pairs a x V f g ef eg γ h d ?_
  intro i j
  obtain ⟨w, u, h₀, h₁, near⟩ := tracks i j
  have back (t : I) : Metric.ball (B.open.coord ((γ j).symm t)) δ ⊆ B.open.good :=
    clear j _
  have hw (t : I) : (P.base x, w t) ∈ P.dom := by
    obtain ⟨ok, l, r⟩ := near t
    exact inside _ ok (clear i (u t) (by rwa [Metric.mem_ball, dist_eq_norm]))
      (back (u t) (by rwa [Metric.mem_ball, dist_eq_norm]))
  obtain ⟨q, hq, qw⟩ := vertical_loop x hx w hw
  refine ⟨q, hq, close_loop B _ _ u h₀ h₁ (clear i) ?_, close_loop B _ _ u h₀ h₁ back ?_⟩
  · intro t
    change ‖B.open.coord (f.pt (a.base (q t))) - B.open.coord (γ i (u t))‖ < δ
    rw [lf _ (hq t), qw]
    exact (near t).2.1
  · intro t
    change ‖B.open.coord (g.pt (a.base (q t))) - B.open.coord ((γ j).symm (u t))‖ < δ
    rw [rg _ (hq t), qw]
    exact (near t).2.2

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
