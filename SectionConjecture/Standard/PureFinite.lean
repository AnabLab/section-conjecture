import OAI.AlgebraicGeometry.FunctionFieldBSD.Assembly.BirchSwinnertonDyer
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.FrobeniusPolynomial
import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Weights
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-!
# Purity of geometric Frobenius on the rational Tate module over a finite field

The root bound and constant term in the finite-field Frobenius polynomial theorem
give equality in the bound, since the product of the squared norms of the roots
is the squared norm of the constant term.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry Polynomial OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations
open EffectivePlaces (PurePoly)

private theorem purePoly_of_root_bound {q d : ℕ} (hq : 0 < q) (P : ℚ[X])
    (hP : P.Monic) (hD : P.natDegree = 2*d) (h0 : P.eval 0 = ((q : ℚ) ^ d)⁻¹)
    (hbound : ∀ α ∈ P.aroots ℂ, ‖α‖ ^ 2 ≤ (q : ℝ)⁻¹) : PurePoly q (-1) P := by
  let Q := P.map (algebraMap ℚ ℂ)
  have hQ : Q.Monic := hP.map _
  have hs : Q.Splits := IsAlgClosed.splits Q
  have hcard : Q.roots.card = 2*d := by
    rw [← hs.natDegree_eq_card_roots]
    simpa only [Q, natDegree_map (f := algebraMap ℚ ℂ)] using hD
  have h0Q : Q.eval 0 = ((q : ℂ) ^ d)⁻¹ := by
    rw [show Q = P.map (algebraMap ℚ ℂ) from rfl, eval_zero_map, h0, map_inv₀, _root_.map_pow,
      map_natCast]
  have hn : ‖Q.eval 0‖ ^ 2 = (Q.roots.map (fun x ↦ ‖x‖ ^ 2)).prod := by
    rw [hs.eval_eq_prod_roots_of_monic hQ]
    change (normHom ((Q.roots.map (0 - ·)).prod)) ^ 2 = _
    rw [map_multiset_prod]
    simp only [Multiset.map_map, Function.comp_apply, normHom_apply, zero_sub, norm_neg,
      pow_two, Multiset.prod_map_mul]
  have hprod : (Q.roots.map (fun x ↦ ‖x‖ ^ 2)).prod = ((q : ℝ)⁻¹) ^ Q.roots.card := by
    rw [← hn, h0Q, hcard, norm_inv, norm_pow, Complex.norm_natCast, ← inv_pow, ← pow_mul,
      Nat.mul_comm d 2]
  refine ⟨P, hP, by simp, fun α hα ↦ ?_⟩
  rw [zpow_neg, zpow_one]
  have hroot : α ∈ Q.roots := mem_aroots.mpr ⟨hP.ne_zero, hα⟩
  apply le_antisymm (hbound α hroot)
  by_contra! hlt
  classical
  let B := (q : ℝ)⁻¹
  have hB : 0 < B := inv_pos.mpr (Nat.cast_pos.mpr hq)
  let t := Q.roots.erase α
  have hcons : α ::ₘ t = Q.roots := Multiset.cons_erase hroot
  rw [← hcons, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ' ((q : ℝ)⁻¹)] at hprod
  have htail : (t.map fun y ↦ ‖y‖ ^ 2).prod ≤ B ^ t.card := by
    calc
      _ ≤ (t.map fun _ ↦ B).prod := Multiset.prod_map_le_prod_map₀ _ _
        (fun y _ ↦ sq_nonneg ‖y‖) (fun y hy ↦ hbound y (Multiset.mem_of_mem_erase hy))
      _ = _ := by simp
  exact (ne_of_lt ((mul_le_mul_of_nonneg_left htail (sq_nonneg ‖α‖)).trans_lt
    (mul_lt_mul_of_pos_right hlt (pow_pos hB _)))) hprod

/-- The rational polynomial of geometric Frobenius on an abelian variety over a finite field
is pure of weight `-1`. -/
theorem purePoly_of_result {k : Type} [Field k] [Finite k] {G : AGp (Sp k)} (r : FFPoly.Result G)
    (hG : G.AbVar) : PurePoly (Nat.card k) (-1) (FFPoly.poly G) := by
  obtain ⟨d, hd⟩ := FFPoly.exists_dim hG.toGood
  exact purePoly_of_root_bound Nat.card_pos _ r.byCounts.monic (r.natDegree hG hd)
    (r.eval_zero hG hd) r.byCounts.bound

/-- Purity of the geometric Frobenius characteristic polynomial on the rational Tate module. -/
theorem purePoly_geometricTate {k Ω : Type} [Field k] [Finite k] [Field Ω] [IsAlgClosed Ω]
    {G : AGp (Sp k)} (hG : G.AbVar) (i : k →+* Ω) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (σ : Ω →+* Ω) (hσ : ∀ x, (σ x) ^ Nat.card k = x) (h : (Sp.pt i).map σ = Sp.pt i) :
    let r : FFPoly.Result G := FFPoly.Available.functionBSD.result hG.toGood
    letI := Tate.finiteV _ ℓ (r.torsion_finite i ℓ hℓ)
    PurePoly (Nat.card k) (-1) (Tate.map ℓ (G.map σ h)).charpoly := by
  let r : FFPoly.Result G := FFPoly.Available.functionBSD.result hG.toGood
  let := Tate.finiteV _ ℓ (r.torsion_finite i ℓ hℓ)
  change PurePoly (Nat.card k) (-1) (Tate.map ℓ (G.map σ h)).charpoly
  rw [← r.geo i ℓ hℓ σ hσ h]
  exact (purePoly_of_result r hG).map _

end SectionConjecture.Standard
