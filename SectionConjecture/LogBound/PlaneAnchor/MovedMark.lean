import SectionConjecture.LogBound.PlaneAnchor.MovedLoops

/-!
# Carrying a single marking to all sheets

Read each representative before and after its motion. Conjugation cancels
the two independent basing choices. The tree relation can also be tested
in the marked basis, so no new cap computation is needed in the other fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {H : Hall} {V : SchFT H.A} {s r : H.Mark}

/-- The inclusion of the fibre at a mark into the total space. -/
abbrev fibreIn (V : SchFT H.A) (s : H.Mark) :
    C(V.pt (H.seat (H.loc s)), V.X.pt ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private theorem swept {n : Type} (m : Marking H n (Cell.single V) 1) (a : Path s r)
    {y : V.pt (H.seat (H.loc s))} {z : V.pt (H.seat (H.loc r))}
    (p : Path y y) (q : Path z z)
    (sq : ∃ l, Sweeps V.π.pt (fun u => H.seat (H.loc (a u))) id
      (p.map (fibreIn V s).continuous) (q.map (fibreIn V r).continuous) l l) (i : n) :
    loopValue p (Cell.singleB _ ℚ 1 V (m.b s i)) =
      loopValue q (Cell.singleB _ ℚ 1 V (m.b r i)) := by
  obtain ⟨_, F, hπ, hp, hq, lo, hi⟩ := sq
  exact swept_mark m a.toContinuousMap a.source a.target p q F hπ hp hq
    (fun t => (hi t).trans (lo t).symm) i

namespace Motion

variable {G B O OC OJ : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    {x : V.pt (H.seat (H.loc s))} {x' : V.pt (H.seat (H.loc r))}
    {near : C(O, V.pt (H.seat (H.loc s)))} {near' : C(O, V.pt (H.seat (H.loc r)))}
    {neck : C(Option G × I × Circle, V.pt (H.seat (H.loc s)))}
    {neck' : C(Option G × I × Circle, V.pt (H.seat (H.loc r)))}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop}
    {L : Loops B near neck t c j join x} {L' : Loops B near' neck' t c j join x'}
    {a : Path s r}
    (M : Motion V.π.pt (fun u => H.seat (H.loc (a u))) (fibreIn V s) (fibreIn V r)
      near near' neck neck')
    (same : L.Same L') (m : Marking H (G ⊕ B ⊕ G) (Cell.single V) 1)

include M same

/-- The matrix of based loop readings is unchanged on the lifted path. -/
theorem values (i l : G ⊕ B ⊕ G) :
    loopValue (L.based i) (Cell.singleB _ ℚ 1 V (m.b s l)) =
      loopValue (L'.based i) (Cell.singleB _ ℚ 1 V (m.b r l)) := by
  rcases i with i | i | i <;> simp only [Loops.based, Sum.elim_inl, Sum.elim_inr, loopValue_conj]
  · exact swept m a _ _ (M.waists same (some i)) l
  · exact swept m a _ _ (M.components same i) l
  · exact swept m a _ _ (M.graphs same i) l

variable [Fintype G] [Fintype B] [DecidablePred join]

include m in
/-- Transfer the tree relation for every rational class at the new mark. -/
theorem relation (rel : L.Relation) : L'.Relation := by
  intro v
  let b := (m.b s).map (Cell.singleB _ ℚ 1 V)
  let b' := (m.b r).map (Cell.singleB _ ℚ 1 V)
  let w := ∑ i, b'.repr v i • b i
  have read (e) : loopValue (L.waist e) w = loopValue (L'.waist e) v := by
    conv_rhs => rw [← b'.sum_repr v]
    simp only [w, map_sum, loopValue_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (b'.repr v i • ·)
      (swept m a _ _ (M.waists same e) i)
  simpa only [read] using rel w

/-- Both tests needed for the turn on a new sheet, from a single initial
mark. The marking itself does not depend on the sheet. -/
theorem dual [DecidableEq G] [DecidableEq B] (rel : L.Relation)
    (hd : ∀ i l, loopValue (L.based i) (Cell.singleB _ ℚ 1 V (m.b s l)) =
      if l = i then 1 else 0) :
    L'.Relation ∧ ∀ i l, loopValue (L'.based i) (Cell.singleB _ ℚ 1 V (m.b r l)) =
      if l = i then 1 else 0 :=
  ⟨M.relation same m rel, fun i l => (M.values same m i l).symm.trans (hd i l)⟩

end Motion
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
