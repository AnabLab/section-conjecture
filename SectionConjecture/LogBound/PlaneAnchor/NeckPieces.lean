import SectionConjecture.LogBound.PlaneAnchor.NeckLifts
import SectionConjecture.LogBound.PlaneAnchor.PieceCharts
import SectionConjecture.LogBound.PlaneAnchor.SinglePiece

/-!
# The two one-piece readings on the actual affine neck

Use the chart of the affine fibre for both readings. The waist is written
with the smoothing unit, exactly as in Reading.waist. Reversing the forward
piece on the tree then uses Clock.Chain.back and Expansion.reverse.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open AlgebraicGeometry Set
open scoped unitInterval

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {C : Chart S G} {F : Pencil S G} {y : S × G × ℂ} {r : ℝ}
    {J : Type} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {Y : SchFT ℂ} {X Y' P Q : Γ(Y.X, ⊤)} {A : J → Γ(Y.X, ⊤)}
    {k : C(F.fibre y, Y.pt (Sp.pt (RingHom.id ℂ)))}

/-- Evaluation on the plane locus at the chosen parameter. These tests
are common to all nodes, both orientations and all logarithmic lifts. -/
structure AffineEvaluation (F : Pencil S G) (y : S × G × ℂ)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ)
    (k : C(F.fibre y, Y.pt (Sp.pt (RingHom.id ℂ))))
    (X Y' P Q : Γ(Y.X, ⊤)) (A : J → Γ(Y.X, ⊤)) : Prop where
  cop : IsCoprime P Q
  coords : ∀ z : F.fibre y, ((k z).val.evalΓ X, (k z).val.evalΓ Y') = z.val
  first : ∀ z : F.fibre y, (k z).val.evalΓ P = fderiv ℂ F.equation (y, z.val) (0, 0, 1)
  second : ∀ z : F.fibre y, (k z).val.evalΓ Q = -fderiv ℂ F.equation (y, z.val) (0, 1, 0)
  numerator : ∀ z : F.fibre y, ∀ j, (k z).val.evalΓ (A j) = B j (y, z.val)

/-- The three arguments to Clock.Chain.single and Clock.Chain.back. -/
structure NeckPiece (X Y' P Q : Γ(Y.X, ⊤)) (A : J → Γ(Y.X, ⊤))
    {a b : Y.pt (Sp.pt (RingHom.id ℂ))} (q : Path a b)
    (z : ℝ → ℂ × ℂ) (f : J → ℝ → ℂ) : Prop where
  coords : ∀ t : I, ((q t).val.evalΓ X, (q t).val.evalΓ Y') = z t
  analytic : AnalyticOnNhd ℝ z (Icc 0 1)
  read : ∀ j, Clock.Reads (Y := Y) X Y' P Q (A j) q z (f j)

theorem AffineEvaluation.piece (H : AffineEvaluation (Y := Y) F y B k X Y' P Q A)
    (W : C.Window F y r) {u v L : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hL : L.re ≤ 0)
    {a b : F.fibre y} (q : Path a b)
    (formula : ∀ t : I, (q t).val = C.xy (y, traverse u v L t))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, let z := traverse u v L t
      C.CrossingAt F y z ∧ z.1 * z.2 = y.2.2 * C.h y) :
    NeckPiece (Y := Y) X Y' P Q A (q.map k.continuous)
      (fun t => C.xy (y, traverse u v L t))
      (fun j t => L * C.density (B j) (y, traverse u v L t)) := by
  refine ⟨fun t => (H.coords (q t)).trans (formula t), ?_, ?_⟩
  · intro t ht
    obtain ⟨_, ha, hb⟩ := traverse_bounds u v L hL ht
    exact Clock.crossing (W.inverse (traverse u v L t) (max_le (ha.trans hu) (hb.trans hv)))
  · intro j
    refine Clock.Reads.traverse (Y := Y) (q := q.map k.continuous) (X := X) (Y' := Y')
      (D := A j) (s := y) (u₀ := u) (v₀ := v) (L := L)
      (x := fun t => (C.xy t).1) (y := fun t => (C.xy t).2)
      (A := fun t => B j (t.1, C.xy t)) (d := fun _ => 1)
      (F := F.equation) (w := fun s => s.2.2 * C.h s) H.cop ?_
    intro t
    obtain ⟨he, hm⟩ := hc t t.property
    have hp := H.first (q t)
    have hq := H.second (q t)
    have hd := H.numerator (q t) j
    rw [formula t] at hp hq hd
    exact ⟨he.inverse.fst, he.inverse.snd, differentiableAt_const 1, he.plane,
      he.equation, hm, one_ne_zero, hp, hq, hd⟩

namespace Reading.Realization

variable {p : S} {g : G} {u v c τ : ℂ} {R : Reading C p g B u v c}
    (D : R.Realization F y τ) (H : AffineEvaluation (Y := Y) F y B k X Y' P Q A)
    (W : C.Window F y r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)

include H W hu hv in
/-- The through path has exactly the integrand of R.crossing, with the same endpoints. -/
theorem through_piece :
    let L := spin * τ + R.log y
    NeckPiece (Y := Y) X Y' P Q A (D.cylinder.through.map k.continuous)
      (fun t => C.xy (y, traverse u v L t))
      (fun j t => L * C.density (B j) (y, traverse u v L t)) :=
  H.piece W hu hv D.negative.le D.cylinder.through D.cylinder.through_val D.crossing

include H W hu hv in
/-- The positive seam turn has exactly the integrand of R.waist. -/
theorem rim_piece :
    let b := v * (y.2.2 * (C.h y / (u * v)))
    NeckPiece (Y := Y) X Y' P Q A (D.cylinder.rimLoop.map k.continuous)
      (fun t => C.xy (y, traverse u b spin t))
      (fun j t => spin * C.density (B j) (y, traverse u b spin t)) := by
  dsimp only
  rw [← D.scale]
  have hb : ‖v * Complex.exp (spin * τ + R.log y)‖ ≤ r := by
    rw [norm_mul, Complex.norm_exp]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr D.negative.le)).trans hv
  exact H.piece W hu hb (show spin.re ≤ 0 by simp [spin])
    D.cylinder.rimLoop D.cylinder.rimLoop_val D.waist

end Reading.Realization

end SectionConjecture.LogBound.PlaneAnchor.Node
