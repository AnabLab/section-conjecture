import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# Scheme-theoretic images of morphisms that factor through a proper scheme

If `f = r ≫ s` with `s ≫ g` proper and `g` separated and locally of finite type, then the
scheme-theoretic image of `f` is proper over the base of `g`: it is a closed subscheme of the
image of `s`, which is the image of a proper scheme.
-/

open CategoryTheory

namespace AlgebraicGeometry

/-- The scheme-theoretic image of a proper morphism `s : Y ⟶ Z` is proper over `S` when
`Y ⟶ S` is proper and `Z ⟶ S` is separated and locally of finite type. -/
theorem Scheme.Hom.isProper_imageι_comp {Y Z S : Scheme} (s : Y ⟶ Z) (g : Z ⟶ S)
    [IsProper (s ≫ g)] [IsSeparated g] [LocallyOfFiniteType g] : IsProper (s.imageι ≫ g) := by
  have : IsProper s := .of_comp s g
  suffices UniversallyClosed (s.imageι ≫ g) from ⟨⟩
  have : UniversallyClosed (s.toImage ≫ s.imageι ≫ g) := by
    rw [Scheme.Hom.toImage_imageι_assoc]; infer_instance
  exact .of_comp_surjective s.toImage _

/-- If `f = r ≫ s` factors through a scheme `Y` proper over `S`, and `Z ⟶ S` is separated and
locally of finite type, then the scheme-theoretic image of `f` is proper over `S`. -/
theorem Scheme.Hom.isProper_imageι_comp_of_comp {X Y Z S : Scheme} (r : X ⟶ Y) (s : Y ⟶ Z)
    (g : Z ⟶ S) [IsProper (s ≫ g)] [IsSeparated g] [LocallyOfFiniteType g] :
    IsProper ((r ≫ s).imageι ≫ g) := by
  have := s.isProper_imageι_comp g
  have h : (r ≫ s).imageι = Scheme.IdealSheafData.inclusion (Scheme.Hom.le_ker_comp r s) ≫
      s.imageι := (Scheme.IdealSheafData.inclusion_subschemeι _).symm
  rw [h, Category.assoc]
  infer_instance

end AlgebraicGeometry
