import SectionConjecture.LogBound.PlaneAnchor.StripPatch
import SectionConjecture.LogBound.PlaneAnchor.StripLocation

/-!
# Restricting the plane expansion around a point of the face

The local chart is approached at every angle. Shrink the height and
base interval together, keeping the full turn. The coordinates of the
given lift identify its point with the mark of the expansion.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open MvPolynomial Matrix Filter Set
open scoped Topology unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {A : AffineChart E} {a : ι → A.A} {F : MvPolynomial (Option τ) A.A}
    {P : PlaneChart A a F} {n : Type} [Fintype n] [DecidableEq n]
    {V : Panel 2 P.star.U.H n} {Y : Type*} [TopologicalSpace Y] {x : Y} {w : Y → ℂ}
    {b : Y → A.H.Pt} {G : Y → τ → ℂ} {S : MarkedStrip V x w}

local notation "R" => (I × I) × I
local notation "D" => Set.prod (univ : Set I) (Ioi (0 : I))

/-- Use the coordinate tests at the actual marks on the strip. The
connected neighbourhood input is purely topological. -/
theorem Located.patch (h : P.Located S.mark b G x w) (i : I)
    (window : ∀ L : R → Prop,
      (∀ r : I, ∀ᶠ v in 𝓝[D ×ˢ univ] ((i, (0 : I)), r), L v) →
      ∃ W : Set (I × I), W ∈ 𝓝[D] (i, (0 : I)) ∧ W ⊆ D ∧
        IsConnected W ∧ ∀ v ∈ W, ∀ r : I, L (v, r))
    (m : R → P.star.U.H.Mark) (y : R → Y) (z : R → ℂ) (δ : I)
    (hy : ∀ r : I, Tendsto y (𝓝[D ×ˢ univ] ((i, (0 : I)), r)) (𝓝 x))
    (data : ∀ r : I, ∀ᶠ v in 𝓝[D ×ˢ univ] ((i, (0 : I)), r),
      v.1.2 < δ ∧ ContinuousAt y v ∧ ContinuousAt z v ∧
      y (v.1, 1) = y (v.1, 0) ∧ z (v.1, 1) = z (v.1, 0) + 1 ∧
      Puiseux.q (z v) = w (y v) ∧
      P.coords (P.star.U.H.loc (m v)) =
        eval₂Hom (b (y v)).toRingHom (splice (G (y v)) (w (y v)))) :
    ∃ W : Set (I × I), W ∈ 𝓝[D] (i, (0 : I)) ∧ W ⊆ univ ×ˢ Ioo 0 δ ∧
      IsConnected W ∧ ∃ p : S.Patch m W, p.y = y ∧ p.z = z := by
  obtain ⟨W, hn, hd, hc, good⟩ := window (fun v => v.1.2 < δ ∧ ContinuousAt y v ∧
      ContinuousAt z v ∧ y (v.1, 1) = y (v.1, 0) ∧ z (v.1, 1) = z (v.1, 0) + 1 ∧
      y v ∈ S.domain ∧ Puiseux.q (z v) = w (y v) ∧
      P.star.U.H.loc (m v) = P.star.U.H.loc (S.mark (y v) (z v))) (by
    intro r
    filter_upwards [data r, (hy r).eventually S.domain_mem,
      (hy r).eventually h.on_sheet] with v hv hmem hs
    obtain ⟨ht, cy, cz, h1, h2, hq, he⟩ := hv
    exact ⟨ht, cy, cz, h1, h2, hmem, hq, (hs _ hq _ he).1.symm⟩)
  refine ⟨W, hn, fun v hv => ⟨mem_univ _, (hd hv).2, (good v hv 0).1⟩, hc, ?_⟩
  exact ⟨{
    y := y
    z := z
    point := fun v hv => (good v.1 hv.1 v.2).2.1.continuousWithinAt
    log := fun v hv => (good v.1 hv.1 v.2).2.2.1.continuousWithinAt
    at_end := fun v hv => (good v hv 0).2.2.2.1
    turn := fun v hv => (good v hv 0).2.2.2.2.1
    mem := fun v hv => (good v.1 hv.1 v.2).2.2.2.2.2.1
    time := fun v hv => (good v.1 hv.1 v.2).2.2.2.2.2.2.1
    loc := fun v hv => (good v.1 hv.1 v.2).2.2.2.2.2.2.2
  }, rfl, rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
