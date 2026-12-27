import SectionConjecture.LogBound.PlaneAnchor.SliceLegs
import SectionConjecture.LogBound.PlaneAnchor.SweptPieces

/-!
# Sweeping paths between two fibres

The fibres at the two ends may be different spaces. Parametrize the
paths by the unchanged exterior arcs and cylinder coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open scoped unitInterval

variable {B X Y Y' O G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']
    [TopologicalSpace O] [TopologicalSpace (Option G)] {π : X → B} {β : I → B}
    {f : C(Y, X)} {g : C(Y', X)} {near : C(O, Y)} {near' : C(O, Y')}
    {neck : C(Option G × I × Circle, Y)} {neck' : C(Option G × I × Circle, Y')}

/-- The parametrizations agree along the two seams of each neck.
All incidences may be tested in the initial fibre. -/
structure Motion (π : X → B) (β : I → B) (f : C(Y, X)) (g : C(Y', X))
    (near : C(O, Y)) (near' : C(O, Y')) (neck : C(Option G × I × Circle, Y))
    (neck' : C(Option G × I × Circle, Y')) where
  exterior : C(I × O, X)
  cylinders : C(I × Option G × I × Circle, X)
  base : ∀ t o, π (exterior (t, o)) = β t
  projects : ∀ t p, π (cylinders (t, p)) = β t
  old : ∀ o, exterior (0, o) = f (near o)
  old' : ∀ o, exterior (1, o) = g (near' o)
  start : ∀ p, cylinders (0, p) = f (neck p)
  stop : ∀ p, cylinders (1, p) = g (neck' p)
  seam : ∀ o e (r : I) z, r = 0 ∨ r = 1 → near o = neck (e, r, z) →
    ∀ t, exterior (t, o) = cylinders (t, e, r, z)

namespace Motion

variable (M : Motion π β f g near near' neck neck')

/-- A fixed path in a closed neck moves with that neck. -/
theorem along {a b : I × Circle} (e : Option G) (p : Path a b) :
    Sweeps π β id ((p.map (collar neck e).continuous).map f.continuous)
      ((p.map (collar neck' e).continuous).map g.continuous)
      (fun t => M.cylinders (t, e, a)) (fun t => M.cylinders (t, e, b)) := by
  let arc : C(I, Option G × I × Circle) := ⟨fun u => (e, p u), by fun_prop⟩
  have h : Sweeps π β id ((p.map (collar neck e).continuous).map f.continuous)
      ((p.map (collar neck' e).continuous).map g.continuous)
      (fun t => M.cylinders (t, e, p 0)) (fun t => M.cylinders (t, e, p 1)) :=
    Sweeps.of_product M.cylinders (.id I) arc (fun t u => M.projects t (arc u))
      (fun u => M.start (arc u)) (fun u => M.stop (arc u))
  rwa [p.source, p.target] at h

/-- Use a single exterior arc, with incidence at its initial and final points. -/
theorem leg {A : Type} [TopologicalSpace A] {c : C(A, O)}
    {e e' : Option G} {a b : I} {z w : Circle} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (p : Leg near c (collar neck e (a, z)) (collar neck e' (b, w)))
    (q : Leg near' c (collar neck' e (a, z)) (collar neck' e' (b, w)))
    (he : p.arc = q.arc) :
    Sweeps π β id (p.path.map f.continuous) (q.path.map g.continuous)
      (fun t => M.cylinders (t, e, a, z)) (fun t => M.cylinders (t, e', b, w)) := by
  refine ⟨⟨fun r => M.exterior (r.1, c (p.arc r.2)), by fun_prop⟩,
    fun t u => M.base t _, fun u => M.old _, ?_,
    M.seam _ _ _ _ ha p.start, M.seam _ _ _ _ hb p.stop⟩
  intro u
  change M.exterior (1, c (p.arc u)) = _
  rw [he]
  exact M.old' _

variable {OC OJ : Type} [TopologicalSpace OC] [TopologicalSpace OJ]
    {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {i : G} {u v a b : Circle}

/-- A graph cycle on two different fibres, with the same reference arcs.
The basing paths need no continuation through the family. -/
theorem graph (D : ReturnLegs near neck c j join i u v a b)
    (D' : ReturnLegs near' neck' c j join i u v a b)
    (he : D.exteriorArcs = D'.exteriorArcs)
    (p : Path ((0 : I), u) ((1 : I), v)) (q : Path ((0 : I), a) ((1 : I), b)) :
    let l := fun t => M.cylinders (t, some i, 0, u)
    Sweeps π β id ((D.graph p q).map f.continuous) ((D'.graph p q).map g.continuous) l l := by
  have hp := M.along (some i) p
  have hq := M.along none q
  cases D <;> cases D' <;> simp only [ReturnLegs.exteriorArcs, Prod.mk.injEq,
    Option.some.injEq] at he
  · simp only [ReturnLegs.graph, ReturnLegs.back, Path.map_trans]
    exact hp.trans (M.leg (.inr rfl) (.inl rfl) _ _ he.1) (fun _ => rfl)
  · contradiction
  · contradiction
  · simp only [ReturnLegs.graph, ReturnLegs.back, Path.map_trans]
    exact hp.trans (((M.leg (.inr rfl) (.inr rfl) _ _ he.1).trans hq.symm
      (fun _ => rfl)).trans (M.leg (.inl rfl) (.inl rfl) _ _ he.2) (fun _ => rfl))
      (fun _ => rfl)

end Motion
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
