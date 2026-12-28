import SectionConjecture.LogBound.AbelianPanel.DivisionRows
import SectionConjecture.LogBound.MarkedLimits.HorizontalPeriods

/-!
# Calibrating a continuous panel logarithm at the common mark

Choose the lift through the assigned logarithm of the long root,
then multiply by the full level before extending over the Hall.
At that level the resulting division marking has exactly the
prescribed projected root.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.AbelianPanel

open SAV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies
open Vertical (model)
open MarkedLimits.SharedBox

attribute [local instance] AGp.ExpTheory.assembled

variable {H : Hall} {Y : AGp (Sp H.E)} (E : Y.VecExt)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A))) (hg : Y.AbVar) (t : H.Mark)

include hg in
theorem exists_log_through (w : E.total.Lie (base H))
    (hw : E.total.exp (base H) w = atMark E.total Z t) :
    ∃ L : C(H.Mark, E.total.Lie (base H)),
      (∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) ∧ L t = w := by
  have := AGp.GeometryTheory.assembled
  obtain ⟨L, ⟨h₀, hL⟩, _⟩ :=
    ((E.good hg.toGood).covering (base H)).existsUnique_continuousMap_lifts
      ⟨atMark E.total Z, continuous_atMark E.total Z⟩ t w hw
  exact ⟨L, fun v => congrFun hL v, h₀⟩

variable {k : Type} [Field k] {G : AbVar k} {g : ℕ} (W : Vertical.Universal G g)
    {u : Sp k ⟶ Sp H.E} (b : AGp.Cart u W.E.total E.total)
    {s : (Sp k).pt ℂ} (e : u.pt s = base H)

include hg in
/-- The prescribed exponential determines the endpoint of the lift.
The actual value at the mark is fixed before the integral frame. -/
theorem common_lift (N : ℕ) (x : W.E.total.Lie s)
    (hZ : atMark E.total Z t = b.pt e (N • W.E.total.exp s x)) :
    ∃ L : C(H.Mark, E.total.Lie (base H)),
      (∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) ∧
      L t = b.d e (N • x) := by
  apply exists_log_through E Z hg t
  rw [← AGp.Cart.pt_exp, map_nsmul, hZ]

include hg in
set_option maxHeartbeats 400000 in
theorem common_lift_of_root
    {F : Type} [Field F] [Algebra F ℂ] {B : AbVar F} {ι : F →+* k}
    (a : AGp.Cart (Sp.map ι) (model G) (model B))
    (hs : (Sp.map ι).pt s = Vertical.base F ℂ)
    (v : Trace.Space g ≃ₗ[ℂ] (model B).Lie (Vertical.base F ℂ))
    (N : ℕ) (R : W.E.total.pt s) (z : Trace.Space g)
    (hz : (model B).exp (Vertical.base F ℂ) (v z) = a.pt hs (W.E.p.pt s R))
    (hZ : atMark E.total Z t = b.pt e (N • R)) :
    ∃ x : W.E.total.Lie s, W.E.total.exp s x = R ∧ a.d hs (W.E.p.d s x) = v z ∧
      ∃ L : C(H.Mark, E.total.Lie (base H)),
        (∀ w, E.total.exp (base H) (L w) = atMark E.total Z w) ∧
        L t = b.d e (N • x) := by
  obtain ⟨x, ⟨hx, hp⟩, _⟩ := MarkedLimits.SharedBox.exists_log v a hs W R z hz
  exact ⟨x, hx, hp, common_lift E Z hg t W b e N x (by rw [hx, hZ])⟩

variable {h : ℕ} (r : AGp.Cart u (model G) Y) (comm : b.Comm r W.E.p E.p)
    (m : Y.Mark (base H) (Fin h)) (hm : m.Integral)
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ w, E.total.exp (base H) (L w) = atMark E.total Z w)

include comm in
/-- This equality is at the full level. Equality of projected endpoints
alone would leave an arbitrary torsion discrepancy in this equation. -/
theorem common_division_root (l : ℕ) (x : W.E.total.Lie s)
    (ht : L t = b.d e ((2 ^ l : ℕ) • x)) :
    (divisionMark E m hm Z L hL hg l t).root = r.pt e (W.E.p.pt s (W.E.total.exp s x)) := by
  change Y.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ • E.p.d (base H) (L t)) = _
  rw [ht, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (pow_ne_zero l (by decide : (2 : ℕ) ≠ 0))), AGp.pt_exp, AGp.Cart.pt_exp, comm.d e]

include comm in
set_option maxHeartbeats 400000 in
/-- For an already fixed continuous logarithm the only extra condition
is the equality of the full division root. The vector-kernel coordinates
are then forced by uniqueness in the vector extension. -/
theorem common_lift_iff (l : ℕ) (R : W.E.total.pt s)
    (hZ : atMark E.total Z t = b.pt e ((2 ^ l : ℕ) • R)) :
    (divisionMark E m hm Z L hL hg l t).root = r.pt e (W.E.p.pt s R) ↔
      ∃ x : W.E.total.Lie s, W.E.total.exp s x = R ∧ L t = b.d e ((2 ^ l : ℕ) • x) := by
  constructor
  · intro root
    let z := (((2 ^ l : ℕ) : ℂ)⁻¹ • E.p.d (base H) (L t))
    have hz : (model G).exp s ((r.d e).symm z) = W.E.p.pt s R := by
      apply (r.pt e).injective
      rw [AGp.Cart.pt_exp, LinearEquiv.apply_symm_apply]
      exact root
    obtain ⟨x, dx, hx⟩ := W.E.exists_lift R _ hz
    refine ⟨x, hx, E.lift_unique ?_ ?_⟩
    · rw [← comm.d e, map_nsmul, map_nsmul, dx, LinearEquiv.apply_symm_apply,
        ← Nat.cast_smul_eq_nsmul ℂ]
      exact (smul_inv_smul₀ (Nat.cast_ne_zero.mpr (pow_ne_zero l (by decide : (2 : ℕ) ≠ 0)) : ((2 ^ l : ℕ) : ℂ) ≠ 0) _).symm
    · rw [hL, hZ, ← AGp.Cart.pt_exp, map_nsmul (W.E.total.exp s), hx]
  · rintro ⟨x, rfl, ht⟩
    exact common_division_root E Z hg t W b e r comm m hm L hL l x ht

end SectionConjecture.LogBound.AbelianPanel
