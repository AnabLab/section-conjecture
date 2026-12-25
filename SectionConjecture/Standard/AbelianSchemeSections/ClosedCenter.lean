import SectionConjecture.Standard.AbelianSchemeSections.RationalCurve
import SectionConjecture.Standard.AbelianSchemeSections.Residue

/-!
# Closed images of centers with algebraic or ruled residue fields
-/

namespace SectionConjecture.SectionExtension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)

/-- A field-valued point with an integral composite to the base has closed image
in a scheme separated over that base. -/
private theorem isClosed_point_of_integral {R E : Type u} [CommRing R] [Field E]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) [IsSeparated p]
    (x : Spec (.of E) ⟶ X) (j : R →+* E) (hj : j.IsIntegral)
    (hx : x ≫ p = sp[j]) : IsClosed ({x (closedPoint E)} : Set X) := by
  have : IsIntegralHom (x ≫ p) := by
    rw [hx, IsIntegralHom.SpecMap_iff]
    exact hj
  have : UniversallyClosed x := UniversallyClosed.of_comp_of_isSeparated x p
  have hrange : Set.range x = {x (closedPoint E)} :=
    Set.range_eq_singleton fun a ↦ congrArg x (Subsingleton.elim a _)
  rw [← hrange, ← Set.image_univ]
  exact x.isClosedMap _ isClosed_univ

/-- A valuation centre is closed if its residue field is algebraic over the residue
field of the base, or rational in one variable over an algebraic extension of that field. -/
theorem closed_center_of_ruled {R F : Type u} [CommRing R] [IsLocalRing R] [Field F]
    (G : Over (Spec (.of R))) [GrpObj G] [IsCommMonObj G] [IsProper G.hom]
    (V : ValuationSubring F) (i : R →+* V) [IsLocalHom i]
    (w : Spec (.of V) ⟶ G.left) (hw : w ≫ G.hom = sp[i])
    (hr : (ResidueField.map i).IsIntegral ∨ RuledExtension (ResidueField.map i)) :
    IsClosed ({w (closedPoint V)} : Set G.left) := by
  let L := ResidueField V
  let y : Spec (.of L) ⟶ G.left := sp[residue V] ≫ w
  have hy : y ≫ G.hom = sp[(ResidueField.map i).comp (residue R)] := by
    change (sp[residue V] ≫ w) ≫ G.hom = _
    rw [Category.assoc, hw, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← ResidueField.map_comp_residue]
  have hyc : y (closedPoint L) = w (closedPoint V) :=
    congrArg w (PrimeSpectrum.comap_residue V (closedPoint L))
  have hres : (residue R).IsIntegral :=
    (RingHom.Finite.of_surjective _ residue_surjective).to_isIntegral
  rcases hr with h | h
  · rw [← hyc]
    exact isClosed_point_of_integral G.hom y _ (hres.trans _ _ h) hy
  · obtain ⟨K, hK, φ, ψ, hφ, hφψ, t, ht, htgen⟩ := h
    let j := φ.comp (residue R)
    let r := sp[j]
    have hcomp : y ≫ G.hom = sp[ψ] ≫ r := by
      change y ≫ G.hom = sp[ψ] ≫ sp[j]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show ψ.comp j =
        (ResidueField.map i).comp (residue R) by rw [← RingHom.comp_assoc, hφψ]]
      exact hy
    let B := (Over.pullback r).obj G
    let : GrpObj B := Functor.grpObjObj
    have : IsCommMonObj B := Functor.isCommMonObj_obj
    have : IsProper B.hom := inferInstanceAs (IsProper (pullback.snd G.hom r))
    let : Algebra K L := ψ.toAlgebra
    let x : Spec (.of L) ⟶ B.left := pullback.lift y sp[ψ] hcomp
    have hx : x ≫ B.hom = sp[algebraMap K L] := pullback.lift_snd _ _ _
    obtain ⟨z, hz⟩ := exists_constant_of_rational t ht htgen B x hx
    have hzb : z ≫ B.hom = 𝟙 _ := by
      obtain ⟨a, ha⟩ := Spec.map_surjective (z ≫ B.hom)
      have hza : a ≫ CommRingCat.ofHom ψ = CommRingCat.ofHom ψ := by
        apply Spec.map_injective
        rw [Spec.map_comp, ha, ← Category.assoc, hz]
        exact hx
      have ha' : a = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext fun v ↦
        ψ.injective (congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of L ↦ f.hom v) hza))
      rw [← ha, ha', Spec.map_id]
    let z₀ := z ≫ pullback.fst G.hom r
    have hz₀ : z₀ ≫ G.hom = sp[j] := by
      change (z ≫ pullback.fst G.hom r) ≫ G.hom = r
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change (z ≫ B.hom) ≫ r = r
      rw [hzb, Category.id_comp]
    have hzgen : sp[ψ] ≫ z₀ = y := by
      change sp[ψ] ≫ z ≫ pullback.fst G.hom r = y
      rw [← Category.assoc, show sp[ψ] ≫ z = x from hz]
      exact pullback.lift_fst _ _ _
    have hzc : y (closedPoint L) = z₀ (closedPoint K) :=
      (congrArg (fun f : Spec (.of L) ⟶ G.left ↦ f (closedPoint L)) hzgen).symm.trans
        (congrArg z₀ (Subsingleton.elim (sp[ψ] (closedPoint L)) (closedPoint K)))
    rw [← hyc, hzc]
    exact isClosed_point_of_integral G.hom z₀ j (hres.trans _ _ hφ) hz₀

end SectionConjecture.SectionExtension
