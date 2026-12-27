import SectionConjecture.LogBound.TorusCharts.CommonGerm

/-!
# A logarithm germ with a fixed series

Keep the coefficients as data so the period marking can be stated
directly in terms of the constant coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence
open Filter Topology Analytic AV Vertical Division TorusExpansion

variable {k : Type} [Field k] [Algebra k ℂ]

variable {G : AbVar k} {g n : ℕ} (W : Universal G g) {O : OriginChart G}
    {s : W.family.Normalized O} {T : W.family.B k}
    {U : ScalarChart (V := W.family) T (Fin n)}

variable (M : U.Pullback s) (e : 2 * g = n)
    (q : O.R →ₐ[k] k) (hq : IsUnit (q M.d))
    (D : Module.Basis (Fin (2 * g)) k W.E.total.ratLie)
    (w : W.E.total.Lie (base k ℂ))

/-- A chart branch and logarithm with the given Taylor series. -/
def ExpandsAt (x : Fin (2 * g) → ℂ)
    (common : Fin (2 * g) → MvPowerSeries (Fin (2 * g)) ℂ) : Prop :=
    let H := AGp.extendBasis (base k ℂ) D
    ∃ (b : (Fin (2 * g) → ℂ) → Localization.Away U.h →ₐ[k] ℂ)
      (L : (Fin (2 * g) → ℂ) → Fin (2 * g) → ℂ),
      b x = (Algebra.ofId k ℂ).comp ((Fractions.lift M.d q hq).comp M.ψ) ∧
      HolAt (fun z => Sp.pt (b z).toRingHom) x ∧
      AnalyticAt ℂ L x ∧ L x = H.equivFun w ∧
      (∀ j, TaylorAt (fun z => L z j) x (common j)) ∧
      (∀ j, MvPowerSeries.constantCoeff (common j) = H.equivFun w j) ∧
      ∀ᶠ z in 𝓝 x, (∀ i, b z (U.y (finCongr e i)).val = z i) ∧
        W.E.total.exp (base k ℂ) (H.equivFun.symm (L z)) = W.family.map (b z) U.fullPoint

theorem expands_at (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U.h))
      (fun i => (U.y i).val)).Etale)
    (hw : W.E.total.exp (base k ℂ) w =
      W.family.map (Algebra.ofId k ℂ) (T + W.family.map q s.val)) :
    let x := fun i => algebraMap k ℂ (M.values.atPoint q hq (finCongr e i))
    ∃ common, ExpandsAt W M e q hq D w x common ∧
      (fun j => MvPowerSeries.constantCoeff (common j)) = (AGp.extendBasis (base k ℂ) D).equivFun w := by
  obtain ⟨b, L, common, hb, hhol, hL, hL₀, hT, hc, hlocal⟩ := common_germ W M e het q hq D w hw
  exact ⟨common, ⟨b, L, hb, hhol, hL, hL₀, hT, hc, hlocal⟩, funext hc⟩

end
end SectionConjecture.LogBound.TorusCharts
