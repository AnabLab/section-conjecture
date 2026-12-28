import SectionConjecture.LogBound.MarkedCharts.FixedSheets
import SectionConjecture.LogBound.TorusCharts.TranslatedCover
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The algebraic sheet underlying both lifted legs

The origin of the first lifted leg is a complex point of a finite
fibre. Over an algebraically closed coefficient field it comes from
a point of the very fibre used to index the marking spread.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence

variable {k S E : Type} [Field k] [IsAlgClosed k] [CommRing S] [CommRing E]
    [Algebra S E] [Module.Finite S E]

theorem algebraic_origin (χ : S →+* k) (ψ : k →+* ℂ) (q : E →+* ℂ)
    (hq : q.comp (algebraMap S E) = ψ.comp χ) :
    ∃ x : Sol χ E, ∀ a, ψ (x a) = q a := by
  letI := ψ.toAlgebra
  have mem (a : E) : q a ∈ Set.range ψ := by
    have hi : IsIntegral k (q a) :=
      IsIntegral.map_of_comp_eq χ q hq.symm (Algebra.IsIntegral.isIntegral a)
    exact show q a ∈ (⊥ : IntermediateField k ℂ) from
      hi.mem_intermediateField_of_minpoly_splits ((IsAlgClosed.splits _).map _)
  choose f hf using mem
  refine ⟨{ toFun := f
            map_one' := ψ.injective (by simp [hf])
            map_mul' := fun _ _ => ψ.injective (by simp [hf])
            map_zero' := ψ.injective (by simp [hf])
            map_add' := fun _ _ => ψ.injective (by simp [hf])
            commutes' := fun a => ψ.injective ((hf _).trans (RingHom.congr_fun hq a)) }, hf⟩

end SectionConjecture.LogBound.MarkedCharts
