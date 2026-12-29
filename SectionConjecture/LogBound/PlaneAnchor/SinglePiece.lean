import SectionConjecture.LogBound.PlaneAnchor.PlaneChain

/-!
# A single oriented crossing

Insert a crossing or a waist between exterior chains. For a joining
edge the return uses the reverse of the tree crossing, changing both
the integrand and the cocycle reading by the same sign.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock.Chain

open AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {Y : SchFT ℂ} {n : Type} {X Y' P Q : Γ(Y.X, ⊤)} {A : n → Γ(Y.X, ⊤)}
  {a b : Y.pt (Sp.pt (RingHom.id ℂ))} {F : n → ℝ → ℂ} {z : ℝ → ℂ × ℂ}
  (q : Path a b) (coords : ∀ t : I, ((q t).val.evalΓ X, (q t).val.evalΓ Y') = z t)
  (hz : AnalyticOnNhd ℝ z (Icc 0 1))
  (read : ∀ j, Reads X Y' P Q (A j) q z (F j))

/-- A forward path in the same format as a subdivision into chords. -/
def single : Chain (Y := Y) X Y' P Q A (k := 1) (fun j _ => F j) where
  vertex := ![a, b]
  edge i := q.cast (by fin_cases i; rfl) (by fin_cases i; rfl)
  xy _ := z
  coords _ := coords
  analytic _ := hz
  read j _ := read j

/-- The reverse tree crossing uses the opposite differential. -/
def back : Chain (Y := Y) X Y' P Q A (k := 1) (fun j _ t => -F j (1 - t)) :=
  single (z := fun t => z (1 - t)) q.symm (fun t => coords (unitInterval.symm t))
    (fun t ht => (hz (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩).comp
      (f := fun u : ℝ => 1 - u) (by fun_prop)) (fun j => (read j).reverse)

variable {T G : Type} [TopologicalSpace T] [AddCommGroup G]
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) {c : (cochain G T).E 1}

theorem reading_single :
    (single q coords hz read).reading f c = pathEval (q.map f.continuous) c := by
  rw [reading, Fintype.sum_unique]
  rfl

theorem reading_back (hc : (cochain G T).Cycle c) :
    (back q coords hz read).reading f c = -pathEval (q.map f.continuous) c := by
  rw [reading, Fintype.sum_unique]
  exact pathEval_symm hc (q.map f.continuous)

end SectionConjecture.LogBound.PlaneAnchor.Clock.Chain
