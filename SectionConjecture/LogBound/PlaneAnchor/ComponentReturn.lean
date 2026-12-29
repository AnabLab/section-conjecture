import SectionConjecture.LogBound.PlaneAnchor.ComponentFibre
import SectionConjecture.LogBound.PlaneAnchor.ComponentEnds
import SectionConjecture.LogBound.PlaneAnchor.CarryComponent
import SectionConjecture.LogBound.PlaneAnchor.NormalizedReturn
import SectionConjecture.LogBound.PlaneAnchor.RayGeometry

/-!
# Component representatives at an unmarked base point

For trperiod, Lemma `lem:gen`, choose the integral basis over the point
before choosing any mark above it. Every parametrized image of these
same loops then has the smooth normalization return used in the period.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence Betti Analytic PeriodBounds MarkedSystems
open PlaneEquation Smoothing

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d} (r : W.Restriction J) (x : J.Pt)

/-- Avoid the given branch endpoints and the polar set on the normalization.
Keep the full parametrization, including for a component basis of rank zero. -/
theorem component_returns [Cell.HBFinite] [ConnectedSpace (r.I.C.pt (J.seat x))]
    (dim : PureDim (r.I.C.pt (J.seat x)) 1)
    {B : Type} [Fintype B] [DecidableEq B]
    (size : finrank ℚ ((Cell.single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card B) :
    ∃ F : ComponentBasis B (∅ : Set (r.I.C.pt (J.seat x))),
      F.x ∉ branchEnds r x ∧ (∀ i t, F.q i t ∉ branchEnds r x) ∧
      ∀ i {z : r.I.Z.pt (J.seat x)} (γ : Path z z),
        (∀ t, γ t = (r.I.c ≫ r.I.π).an (J.seat x) (F.q i t)) →
          Projects r x (.inl i) γ := by
  obtain ⟨fin, hU, -⟩ := branch_avoidance r x
  have : ConnectedSpace (r.I.C.pt (Sp.pt x.toRingHom)) :=
    inferInstanceAs (ConnectedSpace (r.I.C.pt (J.seat x)))
  obtain ⟨Y, sm, c, hs, n, hn, A, paths⟩ :=
    component_fibre r.I.C x.toRingHom dim (fin.union hU)
  let e := Fintype.equivFinOfCardEq (size.symm.trans hn)
  obtain ⟨F, start, path, -⟩ := carry_component (T := ∅) (c.ptHomeo hs) e
    (fun _ h => False.elim h) A
  have avoid (i t) : F.q i t ∉ branchEnds r x ∪ atInfinity r x := by
    rw [path]
    exact A.avoids _ _
  refine ⟨F, ?_, fun i t h => avoid i t (.inl h), ?_⟩
  · rw [start]
    exact fun h => A.hx (.inl h)
  intro i z γ hγ s he
  have ha (t : unitInterval) : F.q i t ∉ atInfinity r x := fun h => avoid i t (.inr h)
  subst x
  obtain ⟨g, smooth, hg⟩ := paths (e i)
  have h (t : unitInterval) : F.q i t = c.ptEquiv' hs (g t) := by
    rw [path, hg]
    rfl
  obtain ⟨u, hu⟩ := r.I.normalized_return s
    (fun z => (model W.a).incl ((W.m.hom.an _) (r.z.pt z))) c hs g smooth
    (fun t => by erw [← h t]; exact not_not.mp (ha t))
  refine ⟨u, ?_⟩
  change u.atCurve 0 = u.atCurve 1 ∧ ∀ t, γ t = u.atZ t
  constructor
  · have q (t : unitInterval) : u.atCurve t = F.q i t := (hu t).trans (h t).symm
    exact (q 0).trans ((F.q i).source.trans ((F.q i).target.symm.trans (q 1).symm))
  · intro t
    exact (hγ t).trans (congrArg _ ((h t).trans (hu t).symm))

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
