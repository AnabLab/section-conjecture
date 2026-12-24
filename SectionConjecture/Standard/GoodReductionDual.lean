import SectionConjecture.Standard.GoodReductionFactor
import SectionConjecture.Standard.AlbaneseBridge
import SectionConjecture.Standard.AlbaneseModel

/-!
# Good reduction of the dual abelian variety

For the Jacobian in §4 (`splitlocal.tex`, lines 5–21), the Albanese construction
takes the dual of Pic⁰. A polarization exhibits this dual as an isogeny factor.
-/

namespace SectionConjecture.JacobianExistence

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp

open scoped MonObj CategoryTheory.Obj in
/-- A good model of `J` is a good model of `J'`, through an isomorphism `J ≅ J'`. -/
noncomputable def _root_.SAV.AbVar.GoodModel.ofTCIso {k : Type} [Field k] {O : ValuationSubring k}
    {J J' : TauCeti.AlgebraicGeometry.AbelianVariety k} (𝒜 : (ofTC J).GoodModel O) (φ : J ≅ J') :
    (ofTC J').GoodModel O where
  sch := 𝒜.sch
  generic := 𝒜.generic ≪≫ TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverFunctor.mapIso φ
  isMonHom_generic := by
    let g : (ofTC J).sch ⟶ (ofTC J').sch :=
      TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom φ.hom
    have : IsMonHom g :=
      (inferInstance : IsMonHom (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom φ.hom))
    change IsMonHom (𝒜.generic.hom ≫ g)
    infer_instance

variable {k : Type} [Field k]

private theorem exists_asTC_hom {A B : AGp (Sp k)} (hA : A.AbVar) (hB : B.AbVar)
    (f : A ⟶ B) :
    ∃ F : asTC hA ⟶ asTC hB, AbelianVariety.Hom.toOverHom F = f.asOver := by
  exact ⟨AbelianVariety.Hom.mk' f.asOver (IsMonHom.one_hom f.asOver)
    (IsMonHom.mul_hom f.asOver), AbelianVariety.Hom.toOverHom_mk' _ _ _⟩

private theorem asOver_nsmul_id {J : AGp (Sp k)} (hJ : J.AbVar) {n : ℕ} (hn : 1 ≤ n) :
    (n • 𝟙 J).asOver = AbelianVariety.Hom.toOverHom
      (AbelianVariety.End.toHom (n : AbelianVariety.End (asTC hJ))) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [one_smul, asOver_id, Nat.cast_one, AbelianVariety.End.toHom_one,
      AbelianVariety.Hom.toOverHom_id]
    rfl
  | succ n _ ih =>
    rw [succ_nsmul, asOver_add, ih, asOver_id, Nat.cast_succ, AbelianVariety.End.toHom_add,
      AbelianVariety.End.toHom_one, AbelianVariety.Hom.toOverHom_mul,
      AbelianVariety.Hom.toOverHom_id]
    rfl

/-- Good reduction over a DVR passes to the dual abelian variety. This gives the
passage from Pic⁰ to the Albanese in §4 (`splitlocal.tex`, lines 5–21). -/
theorem hasGoodReduction_of_isDual {O : ValuationSubring k} [IsDiscreteValuationRing O]
    {C J : AGp (Sp k)} {Q : Bi C J} (q : IsDual C J Q)
    (hC : (ofTC (asTC q.left)).HasGoodReduction O) :
    (ofTC (asTC q.right)).HasGoodReduction O := by
  obtain ⟨f, hf⟩ := DualTheory.isogenous q
  obtain ⟨n, g, hn, -, hgf⟩ := IsogenyTheory.quasiInv hf
  have hn' := Nat.pos_of_ne_zero hn
  obtain ⟨F, hF⟩ := exists_asTC_hom q.left q.right f
  obtain ⟨G, hG⟩ := exists_asTC_hom q.right q.left g
  refine Standard.hasGoodReduction_of_sum_comp_eq O (A := fun _ : Unit ↦ asTC q.left)
    (fun _ ↦ G) (fun _ ↦ F) hn' ?_ (fun _ ↦ hC)
  rw [Fintype.sum_unique]
  apply AbelianVariety.End.toHom_injective
  apply AbelianVariety.Hom.toOverHom_injective
  rw [AbelianVariety.End.toHom_ofHom, AbelianVariety.Hom.toOverHom_comp,
    ← asOver_nsmul_id q.right hn', ← hgf, asOver_comp, hG, hF]
  rfl

end SectionConjecture.JacobianExistence
