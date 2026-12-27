import SectionConjecture.LogBound.AbelianPanel.DivisionPanelMap
import SectionConjecture.LogBound.AbelianPanel.DivisionRecord

/-!
# Division records at a different reference mark

For #2720, relativepaths 23–53. The division path stays fixed when
changing the reference logarithm. The difference of the two period
rows determines the shift in the original Betti frame.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H J : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]
    {d : Basis ι H.E ((single G.alg).HN 1)} {Ω : GL ι ℂ}

/-- Two records measured against the same division path determine the
shift from the reference mark x to the projected mark y. -/
theorem Framed.shift_of_record_difference
    {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    (F : Framed Y a d) (ho : FitsPeriod (base H) a d Ω)
    (x y : H.Mark) (e : H.loc x = H.loc y) (c z : ι → ℤ)
    (hr : ∀ j, (F.P.P y).val (.inl ()) (.inr j) - (F.P.P x).val (.inl ()) (.inr j) =
      (∑ i, Ω.val i j * (c i : ℂ)) - ∑ i, Ω.val i j * (z i : ℂ)) :
    (F.P.shift x y e).val = Matrix.fromBlocks 1
      (Matrix.of fun (_ : Unit) i => (c i : ℚ) - (z i : ℚ)) 0 1 := by
  let K : Matrix Unit ι ℚ := Matrix.of fun _ i => (c i : ℚ) - (z i : ℚ)
  let M := Matrix.fromBlocks (1 : Matrix Unit Unit ℚ) K 0 (1 : Matrix ι ι ℚ)
  have hk : M.map (algebraMap ℚ ℂ) =
      Matrix.fromBlocks 1 (K.map (algebraMap ℚ ℂ)) 0 1 := by
    ext (i | i) (j | j) <;> simp [M, Matrix.one_apply, apply_ite]
  have he : (F.P.P y).val = M.map (algebraMap ℚ ℂ) * (F.P.P x).val := by
    rw [F.period_matrix ho y, F.period_matrix ho x, hk, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    congr 1
    ext u j
    simp only [Matrix.add_apply, Matrix.of_apply]
    rw [← sub_eq_iff_eq_add', hr, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.map_apply, K, Matrix.of_apply, map_sub, map_intCast]
    rw [← mul_sub, mul_comm]
  rw [F.P.P_eq x y e, Units.val_mul] at he
  have eq : (F.P.shift x y e).val.map (algebraMap ℚ ℂ) = M.map (algebraMap ℚ ℂ) := by
    simpa [Matrix.mul_assoc] using congrArg (fun A => A * (F.P.P x)⁻¹.val) he
  exact Matrix.map_injective (f := algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective eq

section Reference

variable {Z : G.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, G.Lie (base H))}
    (hL : ∀ t, G.exp (base H) (L t) = atMark G Z t)
    (x y : H.Mark) (e : H.loc x = H.loc y) (c : G.lattice (base H))

/-- Move only the reference logarithm from y to x. -/
def referenceCycle : G.lattice (base H) :=
  c - ⟨L y - L x, sub_mem_lattice hL x y e⟩

lemma referenceCycle_val (N : ℕ) (LD : G.Lie (base H)) (hc : c.val = L y - N • LD) :
    (referenceCycle hL x y e c).val = L x - N • LD := by
  change c.val - (L y - L x) = _
  rw [hc]
  abel

end Reference

set_option maxHeartbeats 400000 in
/-- A division map with record c upstairs gives the shifted matrix required
by `division_trZ_at_reference_marks`. Only the original logarithm and the
cycle c are needed downstairs. -/
theorem Framed.division_shift_of_logs [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    (E : G.VecExt) (m : G.Mark (base H) ι) (hm : m.Integral)
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    (F : Framed (E.p.pt _ Z) m.betti d) (h : G.AbVar) (ho : FitsPeriod (base H) m.betti d Ω)
    (ℓ : ι → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    {L : C(H.Mark, E.total.Lie (base H))}
    (hL : ∀ t, E.total.exp (base H) (L t) = atMark E.total Z t)
    (hr : ∀ t j, (F.P.P t).val (.inl ()) (.inr j) = extendDual (base H) (ℓ j) (L t))
    (φ : Pass J H) {Q : Panel 2 J (Unit ⊕ ι)} (u : (F.P.pull φ).Map Q)
    (s : J.Mark) (x : H.Mark) (e : φ.pt (J.loc s) = H.loc x)
    (N : ℕ) (c : E.total.lattice (base H))
    (hβ : u.β = divisionMatrix ℚ N (divisionRecord E m hm c)) :
    let ex := e.symm.trans (φ.loc_lift s).symm
    let z := referenceCycle hL x (φ.lift s) ex c
    u.β * (F.P.shift x (φ.lift s) ex).val = divisionMatrix ℚ N (divisionRecord E m hm z) := by
  intro ex z
  have hs := F.shift_of_record_difference ho x (φ.lift s) ex
    (divisionRecord E m hm c) (divisionRecord E m hm z) (by
      intro j
      rw [hr, hr, integral_lift_period E m hm h ho ℓ hd,
        integral_lift_period E m hm h ho ℓ hd, liftZ_divisionRecord, liftZ_divisionRecord,
        ← map_sub (extendDual (base H) (ℓ j)), ← map_sub (extendDual (base H) (ℓ j))]
      change _ = extendDual (base H) (ℓ j) (c.val - (c.val - (L (φ.lift s) - L x)))
      rw [sub_sub_cancel])
  rw [hβ, hs, divisionMatrix_shift]

end SectionConjecture.LogBound.AbelianPanel
