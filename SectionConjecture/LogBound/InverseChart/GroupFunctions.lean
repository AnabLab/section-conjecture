import SectionConjecture.LogBound.InverseChart.ArithmeticChart
import SectionConjecture.LogBound.InverseChart.Chart
import SectionConjecture.LogBound.TorusCharts.Values

/-!
# Applying the inverse to the group and torus coordinates

Trperiod 779–815. Use exactly the given affine generators and the
functions of the translated section on its principal neighbourhood.
The fixed presentation identifies these functions over all algebras,
including the full power series ring.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open SAV AV MvPolynomial TorusCharts

variable {k σ τ : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {u : σ → O.R} {V : Values O τ} (P : V.Presentation u)

/-- The full fixed list of regular group functions, with torus entries. -/
def groupFunctions : σ ⊕ τ → Regular O.origin :=
  Sum.elim (fun i => ⟨u i, 1, by simp⟩) fun j =>
    ⟨aeval u (P.formula.num j), aeval u (P.formula.den j), by
      rw [comp_aeval_apply]
      exact (P.defined O.origin (isUnit_iff_ne_zero.mpr V.regular) j).ne_zero⟩

variable {A : Type} [CommRing A] [Algebra k A]

/-- Group entries over a point in the prescribed open. -/
def groupValues (u : σ → O.R) (V : Values O τ) (x : O.R →ₐ[k] A)
    (hx : IsUnit (x V.den)) : σ ⊕ τ → A := Sum.elim (x ∘ u) (V.atPoint x hx)

theorem group_relation (x : O.R →ₐ[k] A) (hx : IsUnit (x V.den)) (i : σ ⊕ τ) :
    x (groupFunctions P i).den * groupValues u V x hx i = x (groupFunctions P i).num := by
  cases i with
  | inl j => simp [groupFunctions, groupValues]
  | inr j =>
    simp only [groupFunctions, groupValues, Sum.elim_inr, comp_aeval_apply]
    exact P.solves x hx j

variable {b : Parameters O.origin u}
  {f : O.R →ₐ[k] b.Series} (hf : b.IsInverse f)

open MvPowerSeries

/-- The formal inverse stays in the prescribed open under every input scaling. -/
theorem regular_scale (hf : b.IsInverse f) (V : Values O τ) (a : k) :
    IsUnit (((scale b.J a).comp f) V.den) := by
  rw [isUnit_iff_constantCoeff, AlgHom.comp_apply, scale_constant, hf.origin]
  exact isUnit_iff_ne_zero.mpr V.regular

variable [Fintype σ] [CharZero k]

/-- Field of definition and integrality for every positive-degree coefficient
of the actual functions on the inverse. -/
theorem group_coefficients (D : ArithmeticChart b (groupFunctions P))
    {F : IntermediateField ℚ k} (hF : D.ground.field ≤ F)
    {m : ℕ} (hm : 0 < m) (hd : D.ground.den ∣ m) (i : σ ⊕ τ) (d : b.J →₀ ℕ) :
    let g := (scale b.J (m ^ 2 : k)).comp f
    let y := groupValues u V g (regular_scale hf V _) i
    MvPowerSeries.coeff d y ∈ F ∧ (d ≠ 0 → IsIntegral ℤ (MvPowerSeries.coeff d y)) := by
  let g := (scale b.J (m ^ 2 : k)).comp f
  exact D.coefficients hF hm hd hf i (group_relation P g (regular_scale hf V _) i) d

end
end SectionConjecture.LogBound.InverseChart
