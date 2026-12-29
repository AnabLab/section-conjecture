import SectionConjecture.LogBound.PlaneAnchor.RayGeometry

/-!
# Determine the component rank on the same smooth pencil

For C2.5 and C2.16 of trperiod, Lemma `lem:gen`, first use the rank of
the normalized component itself for the loop construction. Comparing
two bases of the same smooth fibre then recovers the required size
of the component block. No positivity of this rank is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent
open Betti PlaneEquation Cell

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d} (r : W.Restriction J)
  {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
  [DecidableEq S.o] [DecidableEq S.a] {B : Type} [Fintype B]

/-- The comparison is on one prescribed smooth mark even if the
auxiliary basis is produced by a different choice of cuts. -/
theorem component_rank
    (m : Marking L.P.star.U.H (Rows S B) (single (model L.coeffsAt).sft) 1)
    (x : J.Pt)
    (make : ∀ {I : Type} [Fintype I] [DecidableEq I],
      finrank ℚ ((single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card I →
      ∃ D : RayCut r L x, Nonempty (RayLoops r L I D)) :
    finrank ℚ ((single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card B := by
  let n := finrank ℚ ((single r.I.C).HB (J.seat x) ℚ 1)
  obtain ⟨D, ⟨F⟩⟩ := make (I := Fin n) (Fintype.card_fin n).symm
  have e : Fintype.card (Rows S (Fin n)) = Fintype.card (Rows S B) :=
    (finrank_eq_card_basis (F.w.b (D.ray.lift 1))).symm.trans
      (finrank_eq_card_basis (m.b (D.ray.lift 1)))
  simp only [Rows, Fintype.card_sum, Fintype.card_fin] at e
  exact Nat.add_right_cancel (Nat.add_left_cancel e)

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
