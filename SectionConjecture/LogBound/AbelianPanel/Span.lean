import SectionConjecture.LogBound.AbelianPanel.Cotangent

/-!
# Complex span of ground cotangent vectors
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open AGp Module

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type}

lemma extend_coord (b : Basis ι H.E G.ratLie) (i : ι) :
    extendDual (base H) (b.coord i) = (extendBasis (base H) b).coord i :=
  LinearMap.ext_on_range (G.span_extend (base H)) fun x => by simp [Basis.coord_apply]

lemma dual_span (G : AGp (Sp H.E)) :
    Submodule.span ℂ (Set.range (extendDual (G := G) (base H))) = ⊤ := by
  classical
  let b := Module.finBasis H.E G.ratLie
  refine top_unique ?_
  rw [← (extendBasis (base H) b).dualBasis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨b.coord i, ?_⟩
  rw [extend_coord]
  ext x
  simp [Basis.coord_apply]

/-- The complex span of the coordinates of the ground forms consists of all
forms factoring through the differential of the projection. -/
theorem mem_cotangent_span (E : G.VecExt) (b : Basis ι H.E E.total.ratLie) (x : ι → ℂ) :
    x ∈ Submodule.span ℂ (Set.range fun φ j => algebraMap H.E ℂ (cotangent E b φ j)) ↔
      ∃ φ : Dual ℂ (G.Lie (base H)), ∀ j,
        x j = φ (E.p.d (base H) (extendBasis (base H) b j)) := by
  let f : Dual ℂ (G.Lie (base H)) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun φ j => φ (E.p.d (base H) (extendBasis (base H) b j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have e : (fun φ j => algebraMap H.E ℂ (cotangent E b φ j)) = f ∘ extendDual (base H) := by
    funext φ j
    simp [f, cotangent, base]
  rw [e, Set.range_comp, ← Submodule.map_span, dual_span, Submodule.map_top]
  exact ⟨fun ⟨φ, h⟩ => ⟨φ, congrFun h.symm⟩, fun ⟨φ, h⟩ => ⟨φ, (funext h).symm⟩⟩

end SectionConjecture.LogBound.AbelianPanel
