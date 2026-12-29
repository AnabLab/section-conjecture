import SectionConjecture.LogBound.PlaneAnchor.JoinedDensity

/-!
# A common chain for the analytic and Betti readings

An exterior return can comprise many chords. The vertex sequence keeps
track of the actual endpoints in the affine fibre. The sum can be read
after mapping to the complete curve, where the marking is defined.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence Betti

variable {Y : SchFT ℂ} {n : Type} {k : ℕ}

/-- A portion of a row, with one coordinate description across the columns. -/
structure Chain (X Y' P Q : Γ(Y.X, ⊤)) (A : n → Γ(Y.X, ⊤))
    (F : n → Fin k → ℝ → ℂ) where
  vertex : Fin (k+1) → Y.pt (Sp.pt (RingHom.id ℂ))
  edge : ∀ i : Fin k, Path (vertex i.castSucc) (vertex i.succ)
  xy : Fin k → ℝ → ℂ × ℂ
  coords : Coordinates edge X Y' xy
  analytic : ∀ i, AnalyticOnNhd ℝ (xy i) (Icc 0 1)
  read : ∀ j i, Reads X Y' P Q (A j) (edge i) (xy i) (F j i)

namespace Chain

variable {X Y' P Q : Γ(Y.X, ⊤)} {A : n → Γ(Y.X, ⊤)} {F : n → Fin k → ℝ → ℂ}
    (R : Chain (Y := Y) X Y' P Q A F)

/-- The same sum can be used with the identity or after any continuous projection. -/
def reading {T G : Type} [TopologicalSpace T] [AddCommGroup G]
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) (c : (cochain G T).E 1) : G :=
  ∑ i, pathEval ((R.edge i).map f.continuous) c

/-- All rows use the actual clock of their representative. -/
def pieces (hk : 0 < k) :
    Pieces (fun j => PlaneTest.chartDensity (join R.edge) X Y' P Q (A j)) F :=
  R.coords.pieces hk R.read

end Chain

end SectionConjecture.LogBound.PlaneAnchor.Clock
