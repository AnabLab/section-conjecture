import SectionConjecture.LogBound.TateSeeds.TateSeat

/-!
# One scalar clearance for all the selected templates

Trcal 194–232. The pitch is priced separately. The fixed endpoints,
interior sections, punctures and frame radii are read before the
embedding or the replica is chosen.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open BoundaryCosts.Physical ShearCalibration
open scoped Grid Alphabet UpperHalfPlane Classical


/-- The algebraic noncollisions of one scalar chart. The two positions
at the cusp move with the pitch and need no fixed distance from it. -/
structure Template where
  tour : CuspRoute Unit
  stops : tour.Stops
  cusp : tour.S.c ∈ tour.S.C.holes
  aux : ∀ i ∈ tour.S.C.holes, tour.M.q i - tour.M.q tour.S.c ≠ 1
  inside : ∀ j, j ≠ 0 → j ≠ Fin.last tour.r.n → ∀ i ∈ tour.S.C.holes,
    tour.M.q (tour.r.centre j) ≠ tour.M.q i
  step : ∀ j : Fin tour.r.n, j.castSucc ≠ 0 → j.succ ≠ Fin.last tour.r.n →
    tour.M.q (tour.r.centre j.castSucc) ≠ tour.M.q (tour.r.centre j.succ)
  temp : Therm
  frame : ℝ
  weight : ℕ

/-- The two tests on D in `calibrated_stops` which precede the choice
of the pitch and the number of jets. -/
def Template.Covered (t : Template) (δ R : ℝ) : Prop :=
  (∀ σ : qbar →+* ℂ, t.tour.Separated σ δ R) ∧
  200 * t.temp.width * t.frame ≤ R

/-- The source is fixed before the packet. The issue may change all
labels by `CuspRoute.labels`. Its actual thermal radius and its grid
weight must still fit the reservation for this source. The radius uses
the full number of input columns, before taking the top quotient. -/
def Template.Used (t : Template) (v : CuspRoute Unit) (b : TensorBand)
    (temp : Therm) (M : ℝ) (weight : ℕ) : Prop :=
  t.tour = v ∧ radius b.I temp.width M ≤ 200 * t.temp.width * t.frame ∧
    weight ≤ t.weight

/-- The phase and the new marked labels do not enter these estimates. -/
theorem Template.at_issue {t : Template} {v : CuspRoute Unit} {b : TensorBand}
    {temp : Therm} {M δ R : ℝ} {weight : ℕ} (h : t.Covered δ R)
    (use : t.Used v b temp M weight) :
    v.Stops ∧ (∀ σ : qbar →+* ℂ, v.Separated σ δ R) ∧ radius b.I temp.width M ≤ R := by
  obtain ⟨rfl, hu, -⟩ := use
  exact ⟨t.stops, h.1, hu.trans h.2⟩

/-- Fix the whole list before the embeddings. The conjugates of each
algebraic coordinate form a finite set. Bound their norms and the frame
radii above, and take a positive lower bound on the nonzero distances
in `Separated`, including the auxiliary coordinate one unit from the
cusp. Equal coordinates in the gap clause use the equality alternative.
The family of genuine interior steps may be empty. -/
theorem schedule_radius {I : Type} [Finite I] (t : I → Template) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ i, (t i).Covered δ R := by
  -- Take the algebraic coordinates first, since the embeddings themselves
  -- need not form a finite set.
  let A : Set qbar := ⋃ i, ((t i).tour.M.q '' (↑((t i).tour.S.C.holes) : Set (t i).tour.S.A)) ∪
    Set.range (fun j => (t i).tour.M.q ((t i).tour.r.centre j))
  have ha : A.Finite := Set.finite_iUnion fun i =>
    ((t i).tour.S.C.holes.finite_toSet.image _).union (Set.finite_range _)
  let V : Set ℂ := ⋃ a ∈ A, Set.range (fun σ : qbar →+* ℂ => σ a)
  have hv : V.Finite := by
    refine ha.biUnion fun a _ => ?_
    obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
    refine (p.rootSet_finite ℂ).subset ?_
    rintro _ ⟨σ, rfl⟩
    refine Polynomial.mem_rootSet.mpr ⟨hp, ?_⟩
    change Polynomial.aeval (σ.toRatAlgHom a) p = 0
    rw [Polynomial.aeval_algHom_apply, he, map_zero]
  let frame (i : I) := 200 * (t i).temp.width * (t i).frame
  obtain ⟨R, upper⟩ := (((hv.image (fun z => ‖z‖ + 1)).union
    (Set.finite_range frame)).insert 1).bddAbove
  have size (z : ℂ) (hz : z ∈ V) : ‖z‖ + 1 ≤ R :=
    upper (Set.mem_insert_of_mem _ (Or.inl ⟨z, hz, rfl⟩))
  -- Include the auxiliary difference and discard only exact collisions.
  let D : Set ℂ := (fun p : ℂ × ℂ => p.1 - p.2) '' (V ×ˢ V)
  let E : Set ℂ := D ∪ (fun z => z - 1) '' D
  have hd : D.Finite := (hv.prod hv).image _
  have he : E.Finite := hd.union (hd.image _)
  have hs : (insert 1 (E \ {0})).Finite := he.sdiff.insert _
  obtain ⟨z, hz, least⟩ := Set.exists_min_image _ (fun x : ℂ => ‖x‖) hs
    ⟨1, Set.mem_insert _ _⟩
  have nz : z ≠ 0 := by
    rcases hz with rfl | h
    · exact one_ne_zero
    · exact h.2
  have lower {x : ℂ} (hx : x ∈ E) (hn : x ≠ 0) : ‖z‖ ≤ ‖x‖ :=
    least x (Set.mem_insert_of_mem _ ⟨hx, hn⟩)
  have diff {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) : x - y ∈ D :=
    ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  refine ⟨R, upper (Set.mem_insert _ _), ‖z‖, norm_pos_iff.mpr nz, fun i =>
    ⟨fun σ => ?_, upper (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩))⟩⟩
  let w := (t i).tour
  have hole (x) (hx : x ∈ w.S.C.holes) : σ (w.M.q x) ∈ V :=
    Set.mem_iUnion₂.mpr ⟨_, Set.mem_iUnion.mpr ⟨i, Or.inl ⟨x, hx, rfl⟩⟩, σ, rfl⟩
  have stop (j) : σ (w.M.q (w.r.centre j)) ∈ V :=
    Set.mem_iUnion₂.mpr ⟨_, Set.mem_iUnion.mpr ⟨i, Or.inr ⟨j, rfl⟩⟩, σ, rfl⟩
  have cusp := hole _ (t i).cusp
  refine ⟨(t i).cusp, size _ cusp, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact or_iff_not_imp_left.mpr fun h =>
      lower (Or.inl (diff (hole x hx) cusp)) (sub_ne_zero.mpr h)
  · intro x hx
    refine lower (Or.inr ⟨_, diff (hole x hx) cusp, rfl⟩) (sub_ne_zero.mpr ?_)
    rw [← map_sub, ← map_one σ]
    exact σ.injective.ne ((t i).aux x hx)
  · intro j _ _
    exact (le_add_of_nonneg_right zero_le_one).trans (size _ (stop j))
  · intro j h₀ h₁ x hx
    rw [dist_eq_norm]
    exact lower (Or.inl (diff (stop j) (hole x hx)))
      (sub_ne_zero.mpr (σ.injective.ne ((t i).inside j h₀ h₁ x hx)))
  · intro j h₀ h₁
    rw [dist_eq_norm]
    exact lower (Or.inl (diff (stop j.castSucc) (stop j.succ)))
      (sub_ne_zero.mpr (σ.injective.ne ((t i).step j h₀ h₁)))

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
end
