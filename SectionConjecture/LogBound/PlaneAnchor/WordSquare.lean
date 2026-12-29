import SectionConjecture.LogBound.PlaneAnchor.WordTrials
import SectionConjecture.LogBound.PlaneAnchor.LiftSlice

/-!
# One word on two fibres of the relative covering

Use the total cover along a parameter path. The same square compares the
closing tests and all readings of the marked classes at its endpoints.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb.WordCover

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

variable {m d : ℕ} {n Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
    {p : Y → T} {c : n → cohom ℂ Y 1} {w : TestWord m d}

/-- The marked classes and the underlying word at one end of a square. -/
structure Slice (D : WordCover m d n) (w : TestWord m d) (p : Y → T)
    (c : n → cohom ℂ Y 1) (a : Y) (γ : I → T) where
  i : C(D.E, Y)
  inj : Function.Injective i
  j : D.B → T
  square : ∀ u, p (i u) = j (D.p u)
  start : i (D.sheets w.1).val = a
  along : ∀ t, γ t = j (routeWord D.letter w.2.val t)
  reads : ∀ k, D.c k = (pull ℂ i).H 1 (c k)

private theorem Slice.at_end {D : WordCover m d n} {a : Y} {γ : I → T}
    (u : D.Slice w p c a γ) (hp : IsCoveringMap p)
    (G : C(I, Y)) (hg : G 0 = a) (hl : ∀ t, p (G t) = γ t) (k : n) :
    (G 1 ≠ a → D.rows w k = 0) ∧
      ∀ q : Path a a, (∀ t, q t = G t) → D.rows w k = loopValue q (c k) := by
  refine lift_slice D.cover hp u.i u.inj u.j u.square _ (D.sheets w.1).property
    (routeWord D.letter w.2.val) a u.start G hg (fun t => (hl t).trans (u.along t))
    (c k) _ ?_ ?_
  · intro q hq
    rw [← u.reads]
    exact D.row w ⟨q, hq⟩ k
  · intro h
    apply D.inactive
    rintro ⟨q⟩
    exact h ⟨q.val, q.property⟩

/-- Compare one row. The loop on a sheet need not close. -/
theorem row_square {D D' : WordCover m d n} (hp : IsCoveringMap p)
    (F : C(I × I, T)) (base : C(I, Y))
    (h₀ : ∀ t, F (0, t) = p (base t)) (h₁ : ∀ t, F (1, t) = p (base t))
    (u : D.Slice w p c (base 0) (fun r => F (r, 0)))
    (v : D'.Slice w p c (base 1) (fun r => F (r, 1))) :
    D.rows w = D'.rows w := by
  funext k
  obtain ⟨G, ha, hl, h⟩ := lifted_word hp (ContinuousMap.id Y) (c k) F base h₀ h₁
  let slice (t : I) : C(I, Y) := ⟨fun r => G (r, t), G.continuous.comp (Continuous.prodMk_left t)⟩
  have x := u.at_end hp (slice 0) (ha 0) (fun t => hl (t, 0)) k
  have y := v.at_end hp (slice 1) (ha 1) (fun t => hl (t, 1)) k
  rcases h with h | ⟨z, hz⟩
  · exact (x.1 (h 0)).trans (y.1 (h 1)).symm
  · obtain ⟨q, hq, eq⟩ := hz 0
    obtain ⟨r, hr, er⟩ := hz 1
    exact ((x.2 q hq).trans eq).trans ((y.2 r hr).trans er).symm

end SectionConjecture.LogBound.PlaneAnchor.Comb.WordCover
