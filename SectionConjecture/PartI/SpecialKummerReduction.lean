import SectionConjecture.PartI.CentreAbel
import SectionConjecture.PartI.DivisorReduction
import SectionConjecture.PartI.LocalGoodModels

/-!
# The special divisor class of a Kummer function

Step (F) of `SplitPieces.exists_specialKummerDivisor_of_isUnit` (`SplitKummer.lean`;
`metrodisks.tex` l.28–47 and l.62–73): for a unit `a` at the special fibre valuation with
`div a = p D`, the residue `ā` has divisor `p D̄`, and `D̄` is not principal if the Abel–Jacobi sum
of `D` does not reduce to `0`.

* `SplitPieces.exists_specialDivisor_of_reduction_ne_zero`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti.AlgebraicGeometry

namespace SectionConjecture.SplitPieces

open LocalCover SplitLocal SmoothProjCurve

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **The special divisor class is the reduction of the Abel–Jacobi class**
(`metrodisks.tex` l.28–47 and l.62–73). Let `O_X` be the valuation of the special fibre of the
good model of `X` over `𝒪_{ℂ_p}`, with residue field `F_0`, `α` the Abel–Jacobi values at the
centres of the places of `F_X` (`centreAbel`, Abel data by `hα`), and `a ∈ F_X` with `|a|_X = 1`
and `div a = p D`. If `Σ_α D` does not reduce to `0` on the good model of `J`, then the residue `ā`
has divisor `p D₀` for a divisor `D₀` of `F_0` that is not principal.

Proof. Every place `Q` of `F_X` lies in the residue disk of exactly one closed point `x_Q` of the
special fibre, which is the centre of a place of `F_0`, and the reduction of `α(Q)` depends only on
`x_Q`: it is the image of the `κ`-point `x_Q` under the Abel map of the models. The divisor of `ā`
is the reduction of `div a` (`ord_residue_eq_sum`), so it is `p D₀`. If `D₀ = div v̄`, then
`ā = c v̄^p`; lifting `c` and `v̄`, `a / (c v^p)` has residue `1` and divisor `p E` with
`E = D - div v`, so the coefficients of `E` add up to `0` on every residue disk
(`ord_residue_eq_sum` again). Hence `Σ_α D = Σ_α E` reduces to `0`. -/
theorem exists_specialDivisor_of_reduction_ne_zero (K : IntermediateField k ℂ_[p])
    {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p])))
    {FX : Type} [Field FX] [Algebra ℂ_[p] FX] (hFX : TauCeti.IsFunctionField ℂ_[p] FX)
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (OX : OverInt p FX)
    (hOX : GoodModel.IsSpecialFibreValuation
      (𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)) ηX OX)
    (hF₀ : TauCeti.IsFunctionField (κ p) (ResidueField OX.1))
    (ab : Standard.AbelIso hFX ((ofTC 𝒥.J).Point ℂ_[p]))
    (hα : ∀ Q, ab.α Q = centreAbel 𝒥 z hFX ηX Q)
    {a : FX} (ha : OX.1.valuation a = 1) {D : TauCeti.Divisor ℂ_[p] FX}
    (hdiv : TauCeti.Divisor.principal hFX
      (Units.mk0 a fun h ↦ by simp [h] at ha) = (p : ℤ) • D)
    (hred : 𝒢.jac.reduction (comap_padicComplexInt p) (AbelKummer.abelSum ab.α D) ≠ 0) :
    ∃ (a₀ : (ResidueField OX.1)ˣ) (D₀ : TauCeti.Divisor (κ p) (ResidueField OX.1)),
      residue OX.1 ⟨a, (OX.1.valuation_le_one_iff _).mp ha.le⟩ = a₀ ∧
      TauCeti.Divisor.principal hF₀ a₀ = (p : ℤ) • D₀ ∧
      ¬ ∃ v, TauCeti.Divisor.principal hF₀ v = D₀ := by
  sorry

end SectionConjecture.SplitPieces
