import SectionConjecture.LogBound.PlaneAnchor.IncidenceLabels
import SectionConjecture.LogBound.PlaneAnchor.FiniteInfinity

/-!
# Cutting the normalized curve in the affine chart

For trperiod, Lemma `lem:gen`, the exterior legs have to avoid infinity
while meeting the prescribed rims. The marked component loops avoid
both sets. These conditions refer to the same projection of the curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J) (x : J.Pt)

/-- The normalized inverse images of all the nodes, including P. -/
def branchEnds : Set (r.I.C.pt (J.seat x)) :=
  (r.I.c ≫ r.I.π).an (J.seat x) ⁻¹' Set.range (r.I.i.an (J.seat x))

/-- Poles of the affine coordinates in the same fibre. -/
def atInfinity : Set (r.I.C.pt (J.seat x)) :=
  {y | ¬ PSpace.InChart
    ((model W.a).incl ((W.m.hom.an _) (r.z.pt ((r.I.c ≫ r.I.π).an (J.seat x) y)))) 1}

private theorem avoid_poles {X : SchFT J.A} (f : X ⟶ r.I.N)
    (inj : Function.Injective (f.an (J.seat x))) :
    let endSet := (f ≫ r.I.π).an (J.seat x) ⁻¹' Set.range (r.I.i.an (J.seat x))
    let poles := {y : X.pt (J.seat x) |
      ¬ PSpace.InChart ((model W.a).incl ((W.m.hom.an _)
        (r.z.pt ((f ≫ r.I.π).an (J.seat x) y)))) 1}
    endSet.Finite ∧ poles.Finite ∧ Disjoint endSet poles := by
  intro endSet poles
  unfold endSet poles
  obtain ⟨E, -, rep⟩ := incidence_labels r x
  let t := J.seat x
  let branch (i : ((((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit) × Bool)) :=
    (r.I.branch i.2).an t (E i.1)
  refine ⟨?_, ?_, Set.disjoint_left.mpr ?_⟩
  · refine ((Set.finite_range branch).preimage inj.injOn).subset ?_
    rintro y ⟨e, he⟩
    rw [SFT.comp_an, ContinuousMap.comp_apply] at he
    obtain ⟨b, hb, -⟩ := r.I.onNodes t e (f.an t y) he.symm
    exact ⟨(E.symm e, b), by unfold branch; simpa using hb⟩
  · rw [SFT.comp_an]
    exact (finite_infinity_normalization r x).preimage inj.injOn
  · rintro y ⟨e, he⟩ hy
    obtain ⟨i, rfl⟩ := E.surjective e
    apply hy
    rw [← he]
    apply (rep i).inChart_iff.mpr
    rw [(r.nodal x.toRingHom).affine i]
    exact isUnit_one

/-- Each node has just two branches and the given representatives have
coordinate 1 in the chart used by the measured periods. -/
theorem branch_avoidance :
    (branchEnds r x).Finite ∧ (atInfinity r x).Finite ∧
      Disjoint (branchEnds r x) (atInfinity r x) := by
  exact avoid_poles r x r.I.c fun _ _ h => Sum.inl_injective ((r.I.hN (J.seat x)).injective h)

/-- The return on the joining line can avoid all points outside the
integration chart while keeping the two prescribed branch endpoints. -/
theorem line_poles {H J : Hall} {s₀ : H.Mark}
    {S : PlaneSpread H.A (H.loc s₀).toRingHom} {d : ℕ} {W : S.Source d}
    (r : W.Restriction J) (x : J.Pt) :
    let endSet := (r.I.l ≫ r.I.π).an (J.seat x) ⁻¹' Set.range (r.I.i.an (J.seat x))
    let poles := {y : r.I.J.pt (J.seat x) |
      ¬ PSpace.InChart ((model W.a).incl ((W.m.hom.an _)
        (r.z.pt ((r.I.l ≫ r.I.π).an (J.seat x) y)))) 1}
    endSet.Finite ∧ poles.Finite ∧ Disjoint endSet poles := by
  exact avoid_poles r x r.I.l fun _ _ h => Sum.inr_injective ((r.I.hN (J.seat x)).injective h)

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
