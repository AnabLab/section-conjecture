import SectionConjecture.LogBound.PlaneAnchor.MovedLoops

/-!
# Comparing the pinch at two different smooth endpoints

After collapse the reference arcs and the cone paths coincide. The
basing paths may still differ. This handles the central half of the
comparison when a chart requires shortening a ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {V B X Y Y' O G OC OJ : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace O]
    [TopologicalSpace OC] [TopologicalSpace OJ] [TopologicalSpace (Option G)]
    {π : X → V} {β : I → V} {f : C(Y, X)} {g : C(Y', X)}
    {near : C(O, Y)} {near' : C(O, Y')}
    {neck : C(Option G × I × Circle, Y)} {neck' : C(Option G × I × Circle, Y')}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : Y} {x' : Y'}
    {L : Loops B near neck t c j join x} {L' : Loops B near' neck' t c j join x'}
    (same : L.Same L') {A : Type} [AddCommGroup A]

include same

/-- Test the two classes on all three blocks using invariance on swept
free loops. No transport of basing paths is needed. -/
theorem Motion.compare (M : Motion π β f g near near' neck neck')
    {u : cohom A Y 1} {v : cohom A Y' 1}
    (read : ∀ {a : Y} {b : Y'} (p : Path a a) (q : Path b b),
      (∃ l, Sweeps π β id (p.map f.continuous) (q.map g.continuous) l l) →
      loopValue p u = loopValue q v) (i : G ⊕ B ⊕ G) :
    loopValue (L.based i) u = loopValue (L'.based i) v := by
  rcases i with i | i | i <;> simp only [Loops.based, Sum.elim_inl, Sum.elim_inr, loopValue_conj]
  · exact read _ _ (M.waists same (some i))
  · exact read _ _ (M.components same i)
  · exact read _ _ (M.graphs same i)

variable {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)}
    (P : Pinch old near cone neck node t) (P' : Pinch old near' cone neck' node t)

/-- Both pinches fix the same exterior and use the same parametrized
cone. In the singular fibre the comparison square can be constant in
the path parameter, even at the shared node of a joining edge. -/
theorem Loops.Same.pinched (v : cohom A X 1) (i : G ⊕ B ⊕ G) :
    loopValue (L.based i) ((pull A P.f).H 1 v) =
      loopValue (L'.based i) ((pull A P'.f).H 1 v) := by
  let M : Motion (fun _ : X => ()) (fun _ => ()) P.f P'.f near near' neck neck' :=
    { exterior := old.comp ContinuousMap.snd
      cylinders := cone.comp ContinuousMap.snd
      base := fun _ _ => rfl
      projects := fun _ _ => rfl
      old := fun o => (P.outside o).symm
      old' := fun o => (P'.outside o).symm
      start := fun p => (P.inside p).symm
      stop := fun p => (P'.inside p).symm
      seam := fun o e r z _ h _ =>
        (P.outside o).symm.trans ((congrArg P.f h).trans (P.inside (e, r, z))) }
  refine M.compare same ?_ i
  intro a b p q sq
  obtain ⟨_, F, _, hp, hq, lo, hi⟩ := sq
  rw [loopValue_pull, loopValue_pull]
  exact loopValue_swept _ _ F hp hq (fun t => (hi t).trans (lo t).symm) v

/-- Once the central restriction is known at the short end, determine
the class at the original endpoint by its readings. -/
theorem Loops.Same.restore {u : cohom A Y 1} {v : cohom A X 1} {u' : cohom A Y' 1}
    (short : u = (pull A P.f).H 1 v)
    (travel : ∀ i, loopValue (L.based i) u = loopValue (L'.based i) u')
    (detect : ∀ a b : cohom A Y' 1, (∀ i, loopValue (L'.based i) a =
      loopValue (L'.based i) b) → a = b) :
    u' = (pull A P'.f).H 1 v := by
  refine detect _ _ fun i => ?_
  rw [← travel, short, same.pinched P P']

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
