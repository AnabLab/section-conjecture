import SectionConjecture.LogBound.AbelianPanel.Adapted
import SectionConjecture.LogBound.AbelianPanel.Shape
import SectionConjecture.LogBound.AbelianPanel.Grades

/-!
# A rational Lie basis giving the prescribed complex Hodge filtration
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι]

private def restrictForm (φ : Dual ℂ (G.Lie (base H))) : G.ratLie →ₗ[H.E] ℂ where
  toFun v := φ (G.extend (base H) v)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' c v := by
    rw [G.extend_sp_smul, map_smul]
    exact IsScalarTower.algebraMap_smul ℂ c _

/-- Every linear form with values in the complex numbers extends to
a complex-linear form on the complex Lie algebra. -/
lemma extend_form (φ : G.ratLie →ₗ[H.E] ℂ) :
    ∃ ψ : Dual ℂ (G.Lie (base H)), ∀ v, ψ (G.extend (base H) v) = φ v := by
  let b := Module.finBasis H.E G.ratLie
  let ψ : Dual ℂ (G.Lie (base H)) := (extendBasis (base H) b).constr ℂ (φ ∘ b)
  refine ⟨ψ, ?_⟩
  have e : restrictForm ψ = φ := by
    apply b.ext
    intro i
    change ψ (G.extend (base H) (b i)) = φ (b i)
    rw [← extendBasis_apply]
    exact (extendBasis (base H) b).constr_basis ℂ (φ ∘ b) i
  exact fun v => DFunLike.congr_fun e v

/-- Select the rational basis before making any choice of marking. -/
theorem adapted_lie (E : G.VecExt) (h : finrank H.E E.total.ratLie = Fintype.card ι) :
    ∃ (b : Basis ι H.E E.total.ratLie) (I : Set ι), ∀ x : ι → ℂ,
      (∃ φ : Dual ℂ (G.Lie (base H)), ∀ j,
        x j = φ (E.p.d (base H) (extendBasis (base H) b j))) ↔ ∀ j ∉ I, x j = 0 := by
  obtain ⟨b, I, hb⟩ := exists_adapted_basis (E.p.d (Sp.pt (.id H.E))) h
  refine ⟨b, I, fun x => ?_⟩
  rw [← hb x]
  simp only [extendBasis_apply, d_extend]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨restrictForm φ, hφ⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨ψ, e⟩ := extend_form φ
    exact ⟨ψ, fun j => (hφ j).trans (e _).symm⟩

end SectionConjecture.LogBound.AbelianPanel
