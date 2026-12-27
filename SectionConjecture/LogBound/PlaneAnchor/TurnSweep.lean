import SectionConjecture.LogBound.PlaneAnchor.TurnCylinders

/-!
# Sweeps through a complete turn

The same moving exterior and cylinders sweep all the chosen loops.
In particular the two exterior arcs of a joining return are unchanged
when the graph loop is read back on the original fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {B X O Y G : Type} [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace Y] [TopologicalSpace (Option G)]
    {π : X → B} {β : I → B} {f : Y → X} {near : C(O, Y)}
    {neck : C(Option G × I × Circle, Y)}

/-- Restrictions of the exterior product and of the moving cylinders
to the lifted turn. Agreement is required only on the seams. -/
structure Turn (π : X → B) (β : I → B) (f : Y → X)
    (near : C(O, Y)) (neck : C(Option G × I × Circle, Y)) where
  exterior : C(I × O, X)
  projects : ∀ t o, π (exterior (t, o)) = β t
  start : ∀ o, exterior (0, o) = f (near o)
  finish : ∀ o, exterior (1, o) = f (near o)
  cylinder : ∀ e, Moving π β f neck e
  seam : ∀ e (s : I) z, s = 0 ∨ s = 1 →
    ∃ o, near o = neck (e, s, z) ∧ ∀ t, exterior (t, o) = (cylinder e).chart (t, s, z)

namespace Turn

variable (D : Turn π β f near neck)

include D in
/-- An exterior loop returns to itself. -/
theorem component {x : Y} (p : Path x x) (arc : C(I, O))
    (hp : ∀ r, near (arc r) = p r) (hi : Function.Injective near) :
    ∃ l : I → X, Sweeps π β f p p l l := by
  have eq := hi ((hp 1).trans (p.target.trans (p.source.symm.trans (hp 0).symm)))
  have h : Sweeps π β f p p (fun t => D.exterior (t, arc 0)) (fun t => D.exterior (t, arc 1)) :=
    Sweeps.of_product D.exterior (.id I) arc (fun t r => D.projects t (arc r))
      (fun r => (D.start _).trans (congrArg f (hp r)))
      (fun r => (D.finish _).trans (congrArg f (hp r)))
  rw [eq] at h
  exact ⟨_, h⟩

variable {OC OJ : Type} [TopologicalSpace OC] [TopologicalSpace OJ]
    {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} [DecidablePred join]

include D in
/-- The outgoing and returning crossings use the same lifted turn.
The last equality is valid before the choice of any marking. -/
theorem graph (hi : Function.Injective near) (i : G) (z a : C(I, Circle))
    (R : ReturnLegs near neck c j join i (z 0) (z 1) (a 0) (a 1))
    (t : I) (k : C(Option G × Circle, Y)) (hk : ∀ e b, k (e, b) = neck (e, t, b))
    {d : Option G → Circle} (u : ∀ e, Path (d e) (d e))
    (hu : ∀ e (r : I), u e r = d e * Circle.exp (2 * Real.pi * (r : ℝ))) :
    (∃ l : I → X, Sweeps π β f (R.graph (crossing z) (crossing a))
      (R.graph (twisted z) (twisted a)) l l) ∧
      ∀ A : Type, ∀ [AddCommGroup A], ∀ v : cohom A Y 1,
        loopValue (R.graph (twisted z) (twisted a)) v =
          loopValue (R.graph (crossing z) (crossing a)) v +
          loopValue (latitude neck (some i) t (u (some i))) v -
          (if join i then 1 else 0 : ℤ) • loopValue (latitude neck none t (u none)) v := by
  obtain ⟨track, ht⟩ := exterior_tracks f hi D.exterior
  have edge (e : Option G) (s : I) (b : Circle) (hs : s = 0 ∨ s = 1) (r : I) :
      (D.cylinder e).chart (r, s, b) = track (neck (e, s, b)) r := by
    obtain ⟨o, ho, he⟩ := D.seam e s b hs
    rw [← he r, ht, ho]
  constructor
  · refine ⟨_, R.sweep (track := track) ?_ ?_
      ((D.cylinder (some i)).sweep_crossing z track (edge _ _ _ (.inl rfl)) (edge _ _ _ (.inr rfl)))
      ((D.cylinder none).sweep_crossing a track (edge _ _ _ (.inl rfl)) (edge _ _ _ (.inr rfl)))⟩
    · exact fun _ _ l => l.sweep D.exterior (.id I) D.projects D.start D.finish ht
    · exact fun _ _ l => l.sweep D.exterior (.id I) D.projects D.start D.finish ht
  · intro A _ v
    rw [latitude_read t k hk, latitude_read t k hk]
    exact R.graph_change (Moving.crossing_adds _ z t k hk _ (hu _))
      (Moving.crossing_adds _ a t k hk _ (hu _)) v

end Turn
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
