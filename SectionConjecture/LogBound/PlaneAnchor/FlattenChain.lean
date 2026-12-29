import SectionConjecture.LogBound.PlaneAnchor.PlaneChain

/-!
# Chains with a specified enumeration of their pieces

The supplied vertex list identifies both endpoints of every enumerated
edge. Changing the endpoint labels preserves its coordinates, integrand
and evaluation on a singular cochain.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock.Chain

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti

variable {Y : SchFT ℂ} {n : Type} {k : ℕ} {m : Fin k → ℕ}
    {X Y' P Q : Γ(Y.X, ⊤)} {A : n → Γ(Y.X, ⊤)}
    (F : ∀ i, n → Fin (m i) → ℝ → ℂ)
    (D : ∀ i, Chain (Y := Y) X Y' P Q A (F i))
    (e : Fin (∑ i, m i) ≃ (Σ i, Fin (m i)))
    (w : Fin ((∑ i, m i) + 1) → Y.pt (Sp.pt (RingHom.id ℂ)))
    (left : ∀ l, w l.castSucc = (D (e l).1).vertex (e l).2.castSucc)
    (right : ∀ l, w l.succ = (D (e l).1).vertex (e l).2.succ)

/-- Place all the pieces in the given order using the prescribed vertices. -/
def flatten : Chain (Y := Y) X Y' P Q A (fun j l => F (e l).1 j (e l).2) where
  vertex := w
  edge l := ((D (e l).1).edge (e l).2).cast (left l) (right l)
  xy l := (D (e l).1).xy (e l).2
  coords l := (D (e l).1).coords (e l).2
  analytic l := (D (e l).1).analytic (e l).2
  read j l := (D (e l).1).read j (e l).2

/-- Reading the flattened chain after a continuous projection gives the sum of the readings. -/
theorem reading_flatten {T G : Type} [TopologicalSpace T] [AddCommGroup G]
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) (c : (cochain G T).E 1) :
    (flatten F D e w left right).reading f c = ∑ i, (D i).reading f c := by
  let v (z : Σ i, Fin (m i)) := pathEval (((D z.1).edge z.2).map f.continuous) c
  unfold reading
  exact (Fintype.sum_equiv e _ v (fun _ => rfl)).trans (Fintype.sum_sigma v)

end SectionConjecture.LogBound.PlaneAnchor.Clock.Chain
