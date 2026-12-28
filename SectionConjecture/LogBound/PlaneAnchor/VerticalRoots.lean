import SectionConjecture.LogBound.PlaneAnchor.BranchResultant
import SectionConjecture.LogBound.PlaneAnchor.FiniteSheets
import SectionConjecture.LogBound.PlaneAnchor.OpenRoots

/-!
# The two vertical coverings of a family of projected plane curves

The same derivative resultant controls the cover of each punctured line
and the cover over a path of tests. We only need continuity of each
fixed ordinate evaluation of the equation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

/-- A monic equation and its branch polynomial on one projection chart. -/
structure Vertical (X : Type) [TopologicalSpace X] (m d : ℕ) where
  P : X × ℂ → Polynomial ℂ
  D : X → Polynomial ℂ
  cont : ∀ a, Continuous (fun u => (P u).eval a)
  deg : ∀ u, (P u).natDegree = d
  monic : ∀ u, (P u).Monic
  eval : ∀ u, (D u.1).eval u.2 = (P u).resultant (P u).derivative d (d - 1)
  order : ∀ x, (D x).natDegree = m
  ne : ∀ x, D x ≠ 0
  simple : ∀ x, (D x).resultant (D x).derivative m (m - 1) ≠ 0

namespace Vertical

variable {X : Type} [TopologicalSpace X] {m d : ℕ}
  (V : Vertical X m d)

/-- The branch polynomial at the chosen abscissa. -/
def branch (u : X × ℂ) := (V.D u.1).eval u.2

/-- The equation of the affine chart. -/
def equation (u : X × ℂ × ℂ) := (V.P (u.1, u.2.1)).eval u.2.2

/-- Enumerate the distinct branch points in a single fibre. -/
theorem roots (x : X) : ∃ z : Fin m → ℂ, Function.Injective z ∧
    ∀ a, V.branch (x, a) = 0 ↔ ∃ i, z i = a :=
  (branch_resultant (V.D x) (V.order x) (V.ne x) (V.simple x)).1

/-- Enumerate the distinct sheets at any regular abscissa. -/
theorem sheets (x : X) (a : ℂ) (h : V.branch (x, a) ≠ 0) :
    ∃ z : Fin d → ℂ, Function.Injective z ∧
      ∀ y, V.equation (x, a, y) = 0 ↔ ∃ i, z i = y :=
  (branch_resultant (V.P (x, a)) (V.deg _) (V.monic _).ne_zero
    ((V.eval _).symm.trans_ne h)).1

/-- Pull back the equation along any continuous family avoiding the branch values. -/
theorem covering {B : Type} [TopologicalSpace B] [T2Space B]
    (f : B → X × ℂ) (hf : Continuous f) (h : ∀ b, V.branch (f b) ≠ 0) :
    IsCoveringMap (fun u : {u : B × ℂ // (V.P (f u.1)).IsRoot u.2} => u.val.1) := by
  refine finite_sheets (d := d) _ (by fun_prop)
    (open_roots (fun b => V.P (f b)) (fun b => V.deg _) (fun b => V.monic _)
      (fun z => (V.cont z).comp hf)) ?_
  intro b
  obtain ⟨z, inj, all⟩ := V.sheets (f b).1 (f b).2 (h b)
  refine ⟨Equiv.ofBijective
    (fun i => ⟨⟨(b, z i), (all _).mpr ⟨i, rfl⟩⟩, rfl⟩) ⟨?_, ?_⟩⟩
  · intro i j e
    exact inj (congrArg (fun u => u.val.val.2) e)
  · rintro ⟨⟨⟨b', y⟩, hy⟩, e⟩
    change b' = b at e
    subst b'
    obtain ⟨i, rfl⟩ := (all _).mp hy
    exact ⟨i, rfl⟩

end Vertical

end SectionConjecture.LogBound.PlaneAnchor.Comb
