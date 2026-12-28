import SectionConjecture.LogBound.AbelianPanel.IntegralPaths

/-!
# The torsion splitting in the actual abelian period row

In the full extension the logarithm at the initial mark of the arc
is a rational period. Its numerator is the one used by integralPaths,
including the non-holomorphic coordinates. Subtracting this rational
row of cycles leaves the increment of the logarithm on the marked leg.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ}
    {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))}
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)} (A : Standard E Z m.betti L)
    (hg : G.AbVar) (hm : m.Integral)
    (π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ))
    (x : G.Lie (base H)) (lower : Bool → Fin h → ℂ)
    (o : H.Mark) (n : ℕ) (hn : n ≠ 0)
    (torsion : n • E.total.exp (base H) (L o) = 0)

include torsion in
theorem projected_torsion :
    n • G.exp (base H) (E.p.d (base H) (L o)) = 0 := by
  rw [← AGp.pt_exp, ← map_nsmul, torsion, map_zero]

include hg in
set_option maxHeartbeats 400000 in
theorem Standard.arc_numerator :
    let p := integralPaths m hm π x (E.p.d (base H) (L o)) lower n hn
      (projected_torsion (E := E) (L := L) o n torsion)
    A.Ω.valᵀ *ᵥ (fun i => (p.numerator i : ℂ)) =
      n • (extendBasis (base H) A.b).equivFun (L o) := by
  intro p
  let z : E.total.lattice (base H) :=
    ⟨n • L o, AGp.mem_lattice.mpr (by rw [map_nsmul, torsion])⟩
  have num : p.numerator = divisionRecord E m hm z := by
    apply (m.int hm).injective
    rw [int_divisionRecord]
    apply Subtype.ext
    dsimp only [p, integralPaths]
    rw [LinearEquiv.apply_symm_apply, dZ_val]
    change n • E.p.d (base H) (L o) = E.p.d (base H) (n • L o)
    rw [map_nsmul]
  rw [num, ← map_nsmul]
  funext j
  have eq := integral_lift_period E m hm hg A.absolute A.b.coord A.match_d
    (divisionRecord E m hm z) j
  rw [liftZ_divisionRecord, extend_coord, Basis.coord_apply] at eq
  exact eq

/-- Betti change in the raw, positive logarithm convention of Standard.row. -/
def torsionRows (z : Fin h → ℤ) (n : ℕ) : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) ℚ :=
  Matrix.fromBlocks 1 (Matrix.of fun (_ : Unit) i => -((z i : ℚ) / n)) 0 1

private theorem subtract_row (z : Fin h → ℤ) (n : ℕ) (hn : n ≠ 0)
    (Ω : Matrix (Fin h) (Fin h) ℂ) (a b : Fin h → ℂ)
    (period : Ωᵀ *ᵥ (fun i => (z i : ℂ)) = n • a) :
    (torsionRows z n).map (algebraMap ℚ ℂ) *
        Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun (_ : Unit) j => b j) 0 Ω =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun (_ : Unit) j => b j - a j) 0 Ω := by
  let K : Matrix Unit (Fin h) ℚ := Matrix.of fun _ i => -((z i : ℚ) / n)
  have hk : (torsionRows z n).map (algebraMap ℚ ℂ) =
      Matrix.fromBlocks 1 (K.map (algebraMap ℚ ℂ)) 0 1 := by
    ext (i | i) (j | j) <;> simp [torsionRows, K, Matrix.one_apply, apply_ite]
  rw [hk, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  congr 1
  ext u j
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have col : (∑ i, Ω i j * (z i : ℂ)) = (n : ℂ) * a j := by
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply,
      nsmul_eq_mul] using congrFun period j
  rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, sub_eq_add_neg, Matrix.mul_apply]
  congr 1
  calc
    _ = -((∑ i, Ω i j * (z i : ℂ)) / n) := by
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [K, Matrix.map_apply, Matrix.of_apply, map_neg, map_div₀,
        map_intCast, map_natCast]
      rw [neg_mul, div_mul_eq_mul_div, mul_comm (z i : ℂ)]
    _ = _ := by rw [col, mul_div_cancel_left₀ _ hne]

include hg in
set_option maxHeartbeats 400000 in
theorem Standard.arc_split_row (w : H.Mark) :
    let p := integralPaths m hm π x (E.p.d (base H) (L o)) lower n hn
      (projected_torsion (E := E) (L := L) o n torsion)
    let D := (extendBasis (base H) A.b).equivFun
    (torsionRows p.numerator n).map (algebraMap ℚ ℂ) * (A.F.P.P w).val =
      Matrix.fromBlocks 1 (Matrix.of fun _ j => D (L w - L o) j) 0 A.Ω.val := by
  intro p D
  rw [A.row, map_sub]
  exact subtract_row p.numerator n hn A.Ω.val (D (L o)) (D (L w))
    (A.arc_numerator hg hm π x lower o n hn torsion)

end SectionConjecture.LogBound.AbelianPanel
