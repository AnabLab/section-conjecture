import SectionConjecture.LogBound.PlaneAnchor.PieceDensity
import SectionConjecture.LogBound.PlaneAnchor.PeriodRows
import SectionConjecture.LogBound.PlaneAnchor.SmoothCoordinates

/-!
# Differential readings on the joined plane path

The reversed tree edge uses the same density calculation as the forward
edge with opposite speed. The clocks, points and coordinate germs are
shared by every column.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open AlgebraicGeometry Set
open scoped unitInterval

variable {Y : SchFT ℂ} {X Y' P Q D : Γ(Y.X, ⊤)}

/-- Reverse the orientation of the path and the differential together. -/
theorem Reads.reverse {a b : Y.pt (Sp.pt (RingHom.id ℂ))} {q : Path a b}
    {z : ℝ → ℂ × ℂ} {F : ℝ → ℂ} (h : Reads X Y' P Q D q z F) :
    Reads X Y' P Q D q.symm (fun t => z (1 - t)) (fun t => -F (1 - t)) := by
  intro g l r t v ρ ht hv he hx hy
  refine Expansion.reverse_agree hv fun hd => ?_
  exact h g l r t (-v) (fun s => 1 - ρ s)
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ hd he hx hy

variable {n : Type} {k : ℕ}
    {p : Fin (k+1) → Y.pt (Sp.pt (RingHom.id ℂ))}
    {q : ∀ i : Fin k, Path (p i.castSucc) (p i.succ)}
    {z : Fin k → ℝ → ℂ × ℂ} {A : n → Γ(Y.X, ⊤)} {F : n → Fin k → ℝ → ℂ}

/-- The subdivision used to integrate every column along a single row. -/
def Coordinates.pieces (h : Coordinates q X Y' z) (hk : 0 < k)
    (read : ∀ j i, Reads X Y' P Q (A j) (q i) (z i) (F j i)) :
    Pieces (fun j => PlaneTest.chartDensity (join q) X Y' P Q (A j)) F where
  cuts := cut
  start := start k
  finish := finish hk
  param _ := param
  speed _ := speed
  left _ := zero
  right _ := one
  maps _ t _ := mem t
  continuous _ := continuous_speed.continuousOn
  deriv _ t _ := hasDeriv t
  agree j i t ht := by
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨hx, hy⟩ := h.germs i ht'
    exact read j i (join q) (cut i.castSucc) (cut i.succ) t (speed t) param
      (mem t) (hasDeriv t) (on_piece q i ht') hx hy

end SectionConjecture.LogBound.PlaneAnchor.Clock
