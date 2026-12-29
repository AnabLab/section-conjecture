import SectionConjecture.LogBound.PlaneAnchor.RegularSlice
import SectionConjecture.LogBound.PlaneAnchor.ProjectionCover
import SectionConjecture.LogBound.PlaneAnchor.ProjectionTrials
import SectionConjecture.LogBound.PlaneAnchor.LegReadings
import SectionConjecture.LogBound.PlaneAnchor.GoodDirection

/-!
# Growth from the actual projected periods on a smooth open

The only geometric input after choosing the marked equations is
the interpretation of the lifted legs as periods in the given marking.
The direction and the growth bounds are chosen on the same evaluation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial Matrix AlgebraicGeometry
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {d : ℕ} (L : Polynomial H.A) (F : MvPolynomial (Fin 2) H.A)

/-- Work over the given marked curve throughout the selection of directions. -/
theorem projected_periods [GeometricPeriods.Tin] (hd : 3 ≤ d)
    (regular : ∀ s : H.Mark, RegularSlice L F d s)
    (P : H.Mark → GL n ℂ)
    (localPeriods : ∀ {T : Type} [SACoord T] [TopologicalSpace T] [SASpace Set.univ T]
      (x : T → H.Mark), Continuous x → SemialgebraicMark x →
      ∀ g : Growth T, g.marks x → ∀ (i : ℕ),
      let l := L.eval (i : H.A)
      let Q := shear (i : H.A) F
      (∀ t, H.eval (x t) l ≠ 0) →
      g.Bound (fun t => (H.eval (x t) l)⁻¹) →
      ∀ V : Vertical T (d * (d - 1)) d,
      V.P = (fun u => normalizedSlice l Q (H.eval (x u.1)) u.2) →
      V.Paid g → SA Set.univ V.branch → SA Set.univ V.equation →
      Nonempty (Trials g (P ∘ x)))
    {X : Type} [SACoord X] [TopologicalSpace X] [SASpace Set.univ X]
    (x : X → H.Mark) (cx : Continuous x) (sx : SemialgebraicMark x)
    (g : Growth X) (m : g.marks x) : Nonempty (Trials g (P ∘ x)) := by
  let M := d * (d - 1)
  refine projection_trials (directionTest d M L F) ?_ x sx g m _ ?_
  · intro s
    obtain ⟨G, hom, lead, inf, aff, hl⟩ := (regular s).equation
    obtain ⟨a, ha⟩ := good_direction hd G hom lead inf _ aff (regular s).smooth _ hl
    exact ⟨a, by rw [directionTest_eval]; exact ha⟩
  intro i U su nz bound
  have := SASpace.subtype su
  let y : Subtype U → H.Mark := fun t => x t.val
  let h := alongMap g (Subtype.val : Subtype U → X)
  let r := fun t => H.eval (y t)
  let l := L.eval (i : H.A)
  let Q := shear (i : H.A) F
  have cy : Continuous y := cx.comp continuous_subtype_val
  have sy : SemialgebraicMark y := fun a => (sx a).comp (by sadef)
  have cr (a : H.A) : Continuous fun t => r t a :=
    (Sol.continuous_apply a).comp (H.loc.continuous.comp cy)
  have cost : h.marks y := by
    intro a
    obtain ⟨k, hk⟩ := m a
    exact ⟨k, fun t => hk t.val⟩
  have eq : (directionTest d M L F).eval (i : H.A) = directionValue d M l Q := by
    simpa only [Polynomial.map_id, MvPolynomial.map_id] using
      directionTest_eval d M L F (RingHom.id H.A) (i : H.A)
  rw [eq] at nz bound
  have live (t : Subtype U) := nz t.val t.property
  have nl (t) : r t l ≠ 0 := by
    have hh := live t
    rw [directionValue, map_mul] at hh
    exact (mul_ne_zero_iff.mp hh).1
  have fibers (t) :
      (ramification d (Q.map (mapRingHom (r t)))).natDegree = M ∧
      ∀ z, ((Q.map (mapRingHom (r t))).map (evalRingHom z)).natDegree = d ∧
        (C (r t l)⁻¹ * (Q.map (mapRingHom (r t))).map (evalRingHom z)).Monic := by
    obtain ⟨G, hom, lead, inf, aff, hl⟩ := (regular (y t)).equation
    have hv : MvPolynomial.eval ![1, 0, -(r t (i : H.A))] G = r t l := by
      rw [← hl]
      exact eval_map_apply _ _
    obtain ⟨_, deg, monic⟩ := slope_geometry hd G hom lead inf _ aff (r t (i : H.A))
      (hv.trans_ne (nl t))
    rw [hv] at monic
    unfold Q
    rw [map_shear]
    exact ⟨deg, monic⟩
  obtain ⟨V, hP, -, paid, branch, equation⟩ :=
    projection_cover d M l Q r cr sy h cost live bound (fun t => (fibers t).1)
      (fun t => (fibers t).2)
  have il := (normalizedBranch_bounds d M l Q r cost live bound).1
  exact localPeriods y cy sy h cost i nl il V hP paid branch equation

end SectionConjecture.LogBound.PlaneAnchor.Comb
