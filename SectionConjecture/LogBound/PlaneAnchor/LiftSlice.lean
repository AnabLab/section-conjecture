import SectionConjecture.LogBound.PlaneAnchor.LiftReadout

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

/-- Read a lifted word on one fibre of a family of finite covers.
A nonclosing lift gives the zero row. -/
theorem lift_slice {B E T Y A : Type} [AddCommGroup A] [TopologicalSpace B]
    [TopologicalSpace E]
    [TopologicalSpace T] [TopologicalSpace Y] {p : E → B} (hp : IsCoveringMap p)
    {f : Y → T} (hf : IsCoveringMap f)
    (i : C(E, Y)) (hi : Function.Injective i) (j : B → T)
    (sq : ∀ u, f (i u) = j (p u))
    (x : E) {b : B} (hx : p x = b) (γ : Path b b) (a : Y) (ha : i x = a)
    (G : C(I, Y)) (hg : G 0 = a) (hl : ∀ t, f (G t) = j (γ t))
    (c : cohom A Y 1) (r : A)
    (closed : ∀ q : Path x x, (∀ t, p (q t) = γ t) →
      r = loopValue q ((pull A i).H 1 c))
    (zero : (¬ ∃ q : Path x x, ∀ t, p (q t) = γ t) → r = 0) :
    (G 1 ≠ a → r = 0) ∧
      ∀ q : Path a a, (∀ t, q t = G t) → r = loopValue q c := by
  -- Uniqueness in the total cover compares any slice lift with G.
  have agree (L : C(I, E)) (hL : L 0 = x) (h : ∀ t, p (L t) = γ t) :
      ∀ t, i (L t) = G t := by
    apply congrFun (hf.eq_of_comp_eq (i.continuous.comp L.continuous) G.continuous ?_ 0 ?_)
    · exact funext fun t => (sq (L t)).trans ((congrArg j (h t)).trans (hl t).symm)
    · exact (congrArg i hL).trans (ha.trans hg.symm)
  constructor
  · intro hn
    apply zero
    rintro ⟨q, hq⟩
    exact hn ((agree q.toContinuousMap q.source hq 1).symm.trans
      ((congrArg i q.target).trans ha))
  · intro q hq
    let L := hp.liftPath γ x (γ.source.trans hx.symm)
    have hL : L 0 = x := hp.liftPath_zero ..
    have h : ∀ t, p (L t) = γ t := fun t => congrFun (hp.liftPath_lifts ..) t
    have e : ∀ t, i (L t) = q t := fun t => (agree L hL h t).trans (hq t).symm
    let v : Path x x := ⟨L, hL, hi ((e 1).trans (q.target.trans ha.symm))⟩
    rw [closed v h, loopValue_pull]
    exact DFunLike.congr_fun (loopValue_congr (p := v.map i.continuous) (q := q) e) c

end SectionConjecture.LogBound.PlaneAnchor.Comb
