import SectionConjecture.LogBound.PlaneAnchor.PencilRead

/-!
# One complete turn on the nearby projective fibre

A sweep needed by the marking argument, with the exact fixed subspace
of its end map. The hypothesis on p is in the signed product coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Metric Smoothing OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {d : ℕ} {a : ℂ} {r s : ℝ} {Y : Type} [TopologicalSpace Y]

/-- The lift of the exterior return is the one associated to the
sweep used for the turn. The statement holds for every coefficient group. -/
theorem fibre_twist (hd : 3 ≤ d) (u : OpenPartialHomeomorph ℂ ℂ)
    (P : ExteriorReturn d a u r) (H : Outside (productChart hd a u) r)
    (h : s < r ^ 2 / 16) (hε : s < H.radius)
    (j : C(Y, Pencil d a)) (hj : InFibre (productChart hd a u) r s j)
    {x : Y} (p : Path x x) (hp : ∀ t, j (p t) ∈ filled (productChart hd a u) r)
    (α : C(I, ℝ)) (hα₀ : α 0 = 0) (hα₁ : α 1 = 1)
    (ang : ∀ t, (productChart hd a u (j (p t))).1 =
      (productChart hd a u (j x)).1 * (Circle.exp (2 * Real.pi * α t) : ℂ)) :
    ∃ (F : C(I × Y, Pencil d a)) (T : C(Y, Y)),
      (∀ t y, time (F (t,y)) = around s t) ∧
      (∀ y, F (0,y) = j y) ∧ (∀ y, F (1,y) = j (T y)) ∧
      ∀ {A : Type} [AddCommGroup A] (w : cohom A Y 1),
        (pull A T).H 1 w = w ↔ loopValue p w = 0 := by
  obtain ⟨M⟩ := H.sweep hj.prod hj.radius hj.into hj.pos h hε j hj.time_eq
  let endMap : C(Y, Pencil d a) := ⟨fun y => M.F (1, y), by fun_prop⟩
  have he (y : Y) : endMap y ∈ Set.range j :=
    hj.full _ ((M.project 1 y).trans (around_one s))
  obtain ⟨T, hT⟩ := factor_map j hj.emb endMap he
  obtain ⟨γ, hγ, h₀, h₁⟩ := P.nearby hd hj.radius hj.into H (t := (s : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hj.pos]; exact hε)
  exact ⟨M.F, T, M.project, M.initial, fun y => (hT y).symm,
    fun {_} _ w => hj.reads M T hT _ _ P.final.2.2 P.initial.2.2 γ hγ h₀ h₁
      p hp α hα₀ hα₁ ang w⟩

end SectionConjecture.LogBound.PlaneAnchor.Fermat
