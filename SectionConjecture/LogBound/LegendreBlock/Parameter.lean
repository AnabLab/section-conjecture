import SectionConjecture.LogBound.LegendreBlock.Logarithmic

/-!
# The Legendre residue in a logarithmic parameter

Pull back the equation along a function with zero along the face and
with values away from both other finite singularities on the chart.
Writing out d log of this function suffices for the regular extension.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open KaehlerDifferential

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}

lemma inverse_eval {A : Type} [CommRing A] (x : A →+* ℂ) {a : A} (h : IsUnit a) :
    x (Ring.inverse a) = (x a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one]

/-- The regular factor of the equation after extracting d log t. -/
def factor {A : Type} [CommRing A] (t : A) : Square A :=
  let u := (1-2*t^2) * Ring.inverse (3 : A)
  Ring.inverse (t^2-1) • !![u, (t^4-t^2+1) * Ring.inverse (9 : A); -1, -u]

theorem factor_eval {A : Type} [CommRing A] [Algebra ℚ A] (x : A →+* ℂ)
    {t : A} (h : IsUnit (t^2-1)) :
    (factor t).map x = ((x t)^2-1)⁻¹ • num (x t) := by
  have h₃ : IsUnit (3 : A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (3 : ℚ) ≠ 0)).map (algebraMap ℚ A)
  have h₉ : IsUnit (9 : A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (9 : ℚ) ≠ 0)).map (algebraMap ℚ A)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [factor, num, map_ofNat, inverse_eval x h₃, inverse_eval x h₉, inverse_eval x h, div_eq_mul_inv]

/-- A scalar differential in the basis dw/w, dy. -/
def form (u : Option ι → B.A) (g : Plot B.U) : ℂ :=
  ∑ i : Option ι, (g.hit (D ℚ B.U.A (B.open.X i)) /
    i.elim (B.U.eval (g.pt 0) (B.open.X none)) (fun _ => 1)) *
    B.loc.pt (B.U.loc (g.pt 0)) (u i)

/-- A choice of regular parameter and the logarithmic derivative
in the given chart, for a specified map to the Legendre line. -/
structure Parameter (B : BoundaryPair E ι) (f : Pass B.U (line E).H) where
  t : B.A
  unit : IsUnit (t^2-1)
  zero (y : B.D.Pt) : B.base.pt y t = 0
  value (x : B.U.Mark) : coord (f.lift x) = B.loc.pt (B.U.loc x) t
  u : Option ι → B.A
  logder (g : Plot B.U) : (f.plot g).hit (D ℚ _ ((line E).X ())) /
    coord (f.lift (g.pt 0)) = form (B := B) u g

namespace Parameter

variable {f : Pass B.U (line E).H} (p : Parameter B f)

theorem eval (x : B.H.Pt) (i) :
    (p.u i • factor p.t).map x = (x (p.u i) * ((x p.t)^2-1)⁻¹) • num (x p.t) := by
  have h := factor_eval x.toRingHom p.unit
  rw [← smul_smul]
  change _ = x (p.u i) • ((x.toRingHom p.t ^ 2 - 1)⁻¹ • num (x.toRingHom p.t))
  rw [← h]
  ext
  simp

/-- Pull back in the given frame, with the actual marking. -/
def perfect (m : Model E) : Perfect (B := B) (m.L.pull f) where
  J := GeneralLinearGroup.map (Model.reference B).ψ m.L.J
  pairing := m.paired f
  ω i := p.u i • factor p.t
  smooth g := by
    rw [m.differential, ode, mul_inv, smul_smul, ← mul_assoc, ← div_eq_mul_inv _ (coord _), p.logder,
      p.value, form, Finset.sum_mul, Finset.sum_smul, along]
    apply Finset.sum_congr rfl
    intro i _
    rw [p.eval, smul_smul, mul_assoc]
  nil y := by
    rw [p.eval, p.zero]
    refine ⟨2, ?_⟩
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, num_sq (by simp [den]), smul_zero, smul_zero]

end Parameter
end
end SectionConjecture.LogBound.LegendreBlock
