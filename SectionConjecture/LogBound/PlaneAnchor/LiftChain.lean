import SectionConjecture.LogBound.PlaneAnchor.PlaneChain

/-!
# Lifting a chain from a plane locus

Use the same mapped paths for the affine coordinate formulas and the
Betti reading after projection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock.Chain

open AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {Z : Set (ℂ × ℂ)} {Y : SchFT ℂ} {n : Type} {k : ℕ}
    {X Y' P Q : Γ(Y.X, ⊤)} {A : n → Γ(Y.X, ⊤)} {F : n → Fin k → ℝ → ℂ}
    (f : C(↥Z, Y.pt (Sp.pt (RingHom.id ℂ))))
    (proj : ∀ z : Z, ((f z).val.evalΓ X, (f z).val.evalΓ Y') = z.val)
    (w : Fin (k + 1) → Z) (q : ∀ i : Fin k, Path (w i.castSucc) (w i.succ))
    (z : Fin k → ℝ → ℂ × ℂ) (formula : ∀ i (t : I), (q i t).val = z i t)
    (analytic : ∀ i, AnalyticOnNhd ℝ (z i) (Icc 0 1))
    (read : ∀ j i, Reads X Y' P Q (A j) (fun t => f (q i t)) (z i) (F j i))

/-- Map a chain on the plane locus to the affine fibre using its coordinate chart. -/
def ofLocus : Chain (Y := Y) X Y' P Q A F where
  vertex i := f (w i)
  edge i := (q i).map f.continuous
  xy := z
  coords i t := (proj (q i t)).trans (formula i t)
  analytic := analytic
  read := read

/-- Evaluate the lifted chain by pulling the cochain back to the original locus. -/
theorem reading_ofLocus {T G : Type} [TopologicalSpace T] [AddCommGroup G]
    (g : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) (c : (cochain G T).E 1) :
    (ofLocus f proj w q z formula analytic read).reading g c =
      ∑ i, pathEval (q i) ((Betti.pull G (g.comp f)).f 1 c) := rfl

end SectionConjecture.LogBound.PlaneAnchor.Clock.Chain
