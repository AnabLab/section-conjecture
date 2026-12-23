import SectionConjecture.LogBound.Extension.Models
import SectionConjecture.LogBound.Extension.Transport
import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtLift

/-!
# Realizing vector extensions and their morphisms on points

Apply the affine lifting and exactness results of MixedTate to every
algebra in the construction of §§10 and 12. Universality gives a
morphism of the total spaces over a homomorphism of abelian varieties.
-/

open SAV AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.Vertical

noncomputable section

variable {k : Type} [Field k] {G A : AbVar k} {n a : ℕ}
  {E : (model G).VecExt} {F : (model A).VecExt}

/-- The extension in the coordinates used in (12.1). -/
def bundle (E : (model G).VecExt) (c : E.ker.VectorCoords (Fin n)) : Family G n where
  B R _ _ := E.total.pt (base k R)
  group := fun _ _ _ => inferInstance
  π R := (points G R).symm.toAddMonoidHom.comp (E.p.pt (base k R))
  ι R := (E.i.pt (base k R)).comp (c.pt (base k R)).symm.toAddMonoidHom
  map f := E.total.map f.toRingHom (base_map f)
  comp g f x := AGp.map_map f.toRingHom (base_map f) g.toRingHom (base_map g) x
  identity x := AGp.map_id x
  project f x := by
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [E.p.naturality, points_symm]
  vector f z := by
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [← E.i.naturality]
    apply congrArg (E.i.pt _)
    apply (c.pt _).injective
    funext j
    rw [c.naturality, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rfl
  injective R _ _ {_ _} h := (c.pt (base k R)).symm.injective (E.seq.inj _ h)
  kernel {R} _ _ x := by
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, map_eq_zero_iff _
      (points G R).symm.injective, E.seq.exact (base k R) x]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨c.pt _ y, by rw [AddEquiv.symm_apply_apply, hy]⟩
    · rintro ⟨z, hz⟩
      exact ⟨_, hz⟩
  affine := affine_lift E

/-- Evaluate the lift of a homomorphism under the universal property.
The base map is expressed in the original group of points. -/
def lifted (c : E.ker.VectorCoords (Fin n)) (d : F.ker.VectorCoords (Fin a))
    (h : E.Universal) (f : model G ⟶ model A) : (bundle E c).Hom (bundle F d) where
  base R := (points A R).symm.toAddMonoidHom.comp
    ((f.pt (base k R)).comp (points G R).toAddMonoidHom)
  total R := (h.lift F f).pt (base k R)
  commute {R} _ _ X := by
    change (points A R).symm (F.p.pt _ ((h.lift F f).pt _ X)) =
      (points A R).symm (f.pt _ (points G R ((points G R).symm (E.p.pt _ X))))
    rw [AddEquiv.apply_symm_apply]
    exact congrArg (points A R).symm (AGp.congr_pt (h.lift_p F f) X)
  base_map g x := by
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [points_map, f.naturality, points_symm]
  total_map g X := ((h.lift F f).naturality g.toRingHom (base_map g) X).symm

end
end SectionConjecture.LogBound.Vertical
