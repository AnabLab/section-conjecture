import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import OAI.NumberTheory.ShaAV.Statement.Spec
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import OAI.ArithmeticGeometry.Models.SpreadingOut.TensorDomain

/-! # Generalizations of pairs and the generic point of a product of fields -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.Standard.KummerImage

variable {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)

/-- One-sided lifting of generalizations (first factor). If `Spec κ(y₀) ⟶ S` is flat and
`z : X ×[S] Y` lies over `y₀`, every generalization `x` of `pr₁ z` is `pr₁` of a generalization
of `z` still lying over `y₀`. -/
private theorem exists_generalization_fixing_snd (y₀ : Y)
    (hflat : Flat (Y.fromSpecResidueField y₀ ≫ g)) (z : ↥(pullback f g))
    (hz : pullback.snd f g z = y₀) (x : X) (hx : x ⤳ pullback.fst f g z) :
    ∃ z' : ↥(pullback f g), z' ⤳ z ∧ pullback.fst f g z' = x ∧ pullback.snd f g z' = y₀ := by
  let i := Y.fromSpecResidueField y₀
  have hi' : ∀ t, i t = y₀ := fun t ↦ by simp [i]
  have e₁ : f ≫ 𝟙 S = 𝟙 X ≫ f := by simp
  have e₂ : (i ≫ g) ≫ 𝟙 S = i ≫ g := by simp
  let m := pullback.map f (i ≫ g) f g (𝟙 X) i (𝟙 S) e₁ e₂
  have h₁ : m ≫ pullback.fst f g = pullback.fst f (i ≫ g) := by
    unfold m
    rw [pullback.map, pullback.lift_fst, Category.comp_id]
  have h₂ : m ≫ pullback.snd f g = pullback.snd f (i ≫ g) ≫ i := by
    unfold m
    rw [pullback.map, pullback.lift_snd]
  obtain ⟨p, rfl⟩ : z ∈ Set.range m := by
    unfold m
    rw [Scheme.Pullback.range_map]
    refine ⟨⟨pullback.fst f g z, (by simp)⟩, ?_⟩
    unfold i
    rw [Scheme.range_fromSpecResidueField]
    exact hz
  have hxp : x ⤳ pullback.fst f (i ≫ g) p := by rwa [← h₁, Scheme.Hom.comp_apply]
  obtain ⟨p', hp', hp'x⟩ := Flat.generalizingMap (pullback.fst f (i ≫ g)) hxp
  refine ⟨m p', ?_, ?_, ?_⟩
  · exact Specializes.map hp' (Scheme.Hom.continuous m)
  · rw [← Scheme.Hom.comp_apply, h₁, hp'x]
  · rw [← Scheme.Hom.comp_apply, h₂, Scheme.Hom.comp_apply, hi']

/-- One-sided lifting of generalizations (second factor). If `Spec κ(x₀) ⟶ S` is flat and
`z : X ×[S] Y` lies over `x₀`, every generalization `y` of `pr₂ z` is `pr₂` of a generalization
of `z` still lying over `x₀`. -/
private theorem exists_generalization_fixing_fst (x₀ : X)
    (hflat : Flat (X.fromSpecResidueField x₀ ≫ f)) (z : ↥(pullback f g))
    (hz : pullback.fst f g z = x₀) (y : Y) (hy : y ⤳ pullback.snd f g z) :
    ∃ z' : ↥(pullback f g), z' ⤳ z ∧ pullback.fst f g z' = x₀ ∧ pullback.snd f g z' = y := by
  let e := pullbackSymmetry f g
  obtain ⟨t, ht, ht₁, ht₂⟩ := exists_generalization_fixing_snd g f x₀ hflat (e.hom z)
    (by rw [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_snd, hz]) y
    (by rw [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_fst]; exact hy)
  refine ⟨e.inv t, ?_, ?_, ?_⟩
  · have hs := ht.map e.inv.continuous
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id] at hs
    exact hs
  · rw [← Scheme.Hom.comp_apply, pullbackSymmetry_inv_comp_fst, ht₂]
  · rw [← Scheme.Hom.comp_apply, pullbackSymmetry_inv_comp_snd, ht₁]

/-- Lifting a pair of generalizations to the fibre product. If all residue-field points
`Spec κ(x) ⟶ S` and `Spec κ(y) ⟶ S` are flat, then for `z : X ×[S] Y`, `x ⤳ pr₁ z` and
`y ⤳ pr₂ z`, there is a generalization `z'` of `z` with `pr₁ z' = x` and `pr₂ z' = y`. -/
theorem exists_generalization_pair
    (hxflat : ∀ x : X, Flat (X.fromSpecResidueField x ≫ f))
    (hyflat : ∀ y : Y, Flat (Y.fromSpecResidueField y ≫ g))
    (z : ↥(pullback f g)) (x : X) (y : Y)
    (hx : x ⤳ pullback.fst f g z) (hy : y ⤳ pullback.snd f g z) :
    ∃ z' : ↥(pullback f g), z' ⤳ z ∧ pullback.fst f g z' = x ∧ pullback.snd f g z' = y := by
  obtain ⟨z₁, h₁, hx₁, hy₁⟩ :=
    exists_generalization_fixing_snd f g (pullback.snd f g z) (hyflat _) z rfl x hx
  obtain ⟨z', h', hx', hy'⟩ :=
    exists_generalization_fixing_fst f g x (hxflat x) z₁ hx₁ y (by rw [hy₁]; exact hy)
  exact ⟨z', h'.trans h₁, hx', hy'⟩

end SectionConjecture.Standard.KummerImage

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace SectionConjecture.Standard.KummerImage

noncomputable section

variable {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N]

/-- The point of the product of `Spec M` with itself given by two embeddings of `M`. -/
def specPair (i j : M →ₐ[k] N) :
    Spec (.of N) ⟶ pullback (SAV.spec k M).hom (SAV.spec k M).hom :=
  pullback.lift (SAV.specMap i).left (SAV.specMap j).left
    ((SAV.specMap i).w.trans (SAV.specMap j).w.symm)

/-- The first projection of a pair of embeddings. -/
@[reassoc (attr := simp)]
lemma specPair_fst (i j : M →ₐ[k] N) :
    specPair i j ≫ pullback.fst (SAV.spec k M).hom (SAV.spec k M).hom = (SAV.specMap i).left :=
  pullback.lift_fst _ _ _

/-- The second projection of a pair of embeddings. -/
@[reassoc (attr := simp)]
lemma specPair_snd (i j : M →ₐ[k] N) :
    specPair i j ≫ pullback.snd (SAV.spec k M).hom (SAV.spec k M).hom = (SAV.specMap j).left :=
  pullback.lift_snd _ _ _

private lemma fg_fieldRange (hM : (⊤ : IntermediateField k M).FG) (f : M →ₐ[k] N) :
    f.fieldRange.FG := by
  obtain ⟨s, hs, hstop⟩ := IntermediateField.fg_def.mp hM
  rw [AlgHom.fieldRange_eq_map, ← hstop, IntermediateField.adjoin_map]
  exact IntermediateField.fg_adjoin_of_finite (hs.image f)

/-- Over an algebraically closed field, the product of two copies of the spectrum of a
finitely generated extension has a generic point over another finitely generated extension. -/
theorem exists_generic_pair [IsAlgClosed k] (hM : (⊤ : IntermediateField k M).FG) :
    ∃ (N : Type) (field : Field N), letI : Field N := field
      ∃ (algebra : Algebra k N), letI : Algebra k N := algebra
        (⊤ : IntermediateField k N).FG ∧ ∃ (i j : M →ₐ[k] N),
          IsGenericPoint (specPair i j (IsLocalRing.closedPoint N)) Set.univ := by
  let T := M ⊗[k] M
  let : IsDomain T :=
    OAI.ArithmeticGeometry.Models.SpreadingOut.TensorDomain.Construction.tensor_domain_over_algClosed
      k M M
  let N := FractionRing T
  let i₀ : M →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let j₀ : M →ₐ[k] T := Algebra.TensorProduct.includeRight
  let u : T →ₐ[k] N := IsScalarTower.toAlgHom k T N
  let i := u.comp i₀
  let j := u.comp j₀
  refine ⟨N, inferInstance, inferInstance, ?_, i, j, ?_⟩
  · let F := i.fieldRange ⊔ j.fieldRange
    have hu : ∀ t : T, u t ∈ F := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        have ha : i a ∈ F := (show i.fieldRange ≤ F from le_sup_left) ⟨a, rfl⟩
        have hb : j b ∈ F := (show j.fieldRange ≤ F from le_sup_right) ⟨b, rfl⟩
        have hprod : i₀ a * j₀ b = a ⊗ₜ[k] b := by
          change (a ⊗ₜ[k] (1 : M)) * ((1 : M) ⊗ₜ[k] b) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [← hprod, map_mul]
        exact F.mul_mem ha hb
      | add s t hs ht => rw [map_add]; exact F.add_mem hs ht
    have ht : F = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective T x
      exact F.div_mem (hu a) (hu b)
    rw [← ht]
    exact IntermediateField.fg_sup (fg_fieldRange hM i) (fg_fieldRange hM j)
  · let e := (pullbackSpecIso k M M).symm
    let s : Spec (.of N) ⟶ Spec (.of T) := Spec.map (CommRingCat.ofHom u.toRingHom)
    have hpair : specPair i j = s ≫ e.hom := by
      apply pullback.hom_ext
      · rw [specPair_fst, Category.assoc]
        change (SAV.specMap i).left = s ≫ (pullbackSpecIso k M M).inv ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k M)))
            (Spec.map (CommRingCat.ofHom (algebraMap k M)))
        rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
        rfl
      · rw [specPair_snd, Category.assoc]
        change (SAV.specMap j).left = s ≫ (pullbackSpecIso k M M).inv ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k M)))
            (Spec.map (CommRingCat.ofHom (algebraMap k M)))
        rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
        rfl
    let x : PrimeSpectrum T := PrimeSpectrum.comap u.toRingHom (IsLocalRing.closedPoint N)
    have hgen : IsGenericPoint x Set.univ := by
      rw [isGenericPoint_def, PrimeSpectrum.closure_singleton]
      have hp : x.asIdeal = ⊥ := by
        change Ideal.comap u.toRingHom (IsLocalRing.maximalIdeal N) = ⊥
        rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective]
        exact IsFractionRing.injective T N
      rw [hp, PrimeSpectrum.zeroLocus_bot]
    rw [hpair]
    change IsGenericPoint (e.hom x) Set.univ
    refine isGenericPoint_iff_specializes.mpr fun y ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    obtain ⟨z, rfl⟩ := e.hom.surjective y
    have hz : x ⤳ (z : PrimeSpectrum T) := hgen.specializes (Set.mem_univ _)
    exact hz.map (f := fun z : PrimeSpectrum T ↦ e.hom z) e.hom.continuous

end

end SectionConjecture.Standard.KummerImage
