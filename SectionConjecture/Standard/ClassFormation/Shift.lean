import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Injective.Basic
import SectionConjecture.Standard.ClassFormation.Basic

/-!
# Dimension shifting for the class formation pairing

The Ext long exact sequences in the two variables form Milne's diagram (1.9.1)
after dualizing the covariant sequence into `ℚ/ℤ`.
-/

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian

universe u v

private noncomputable def precompose {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : (B →+ AddCircle (1 : ℚ)) →+ (A →+ AddCircle (1 : ℚ)) :=
  AddMonoidHom.mk' (fun χ => χ.comp f) fun _ _ => rfl

private theorem precompose_surjective {A B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) : Function.Surjective (precompose f) := by
  let J := AddCommGrpCat.of (ULift.{v} (AddCircle (1 : ℚ)))
  have : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  let f' := AddCommGrpCat.ofHom f
  have : Mono f' := (AddCommGrpCat.mono_iff_injective f').2 hf
  intro χ
  let χ' : AddCommGrpCat.of A ⟶ J :=
    AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp χ)
  let ξ := Injective.factorThru χ' f'
  refine ⟨AddEquiv.ulift.toAddMonoidHom.comp ξ.hom, AddMonoidHom.ext fun a => ?_⟩
  exact congrArg ULift.down (ConcreteCategory.congr_hom (Injective.comp_factorThru χ' f') a)

private theorem precompose_exact {A B D : Type v} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] (f : A →+ B) (g : B →+ D) (h : Function.Exact f g) :
    Function.Exact (precompose g) (precompose f) := by
  let J := AddCommGrpCat.of (ULift.{v} (AddCircle (1 : ℚ)))
  have : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  let f' := AddCommGrpCat.ofHom f
  let g' := AddCommGrpCat.ofHom g
  let S := ShortComplex.mk f' g' (AddCommGrpCat.ext fun a => h.apply_apply_eq_zero a)
  have hS : S.Exact := (ShortComplex.ab_exact_iff_function_exact S).2 h
  have hDual := (ShortComplex.moduleCat_exact_iff _).1 (hS.op.map (preadditiveYonedaObj J))
  change ∀ (χ : AddCommGrpCat.of B ⟶ J), f' ≫ χ = 0 →
    ∃ (ψ : AddCommGrpCat.of D ⟶ J), g' ≫ ψ = χ at hDual
  intro χ
  constructor
  · intro hχ
    let χ' : AddCommGrpCat.of B ⟶ J :=
      AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp χ)
    obtain ⟨ψ, hψ⟩ := hDual χ' (AddCommGrpCat.ext fun a =>
      congrArg ULift.up (DFunLike.congr_fun hχ a))
    exact ⟨AddEquiv.ulift.toAddMonoidHom.comp ψ.hom, AddMonoidHom.ext fun b =>
      congrArg ULift.down (ConcreteCategory.congr_hom hψ b)⟩
  · rintro ⟨ψ, rfl⟩
    apply AddMonoidHom.ext
    intro a
    change ψ (g (f a)) = 0
    rw [h.apply_apply_eq_zero, map_zero]

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {C : DiscreteMod G} (ι : Ext (trivialZ G) C 2 →+ AddCircle (1 : ℚ))

private theorem alphaMap_natural {M B : DiscreteMod G} (f : M ⟶ B) (r : ℕ) (hr : r ≤ 2) :
    (precompose ((Ext.mk₀ f).postcomp (trivialZ G) (add_zero (2 - r)))).comp
      (alphaMap ι B r hr) = (alphaMap ι M r hr).comp ((Ext.mk₀ f).precomp C (zero_add r)) := by
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  exact congrArg ι (Ext.comp_assoc_of_second_deg_zero y (Ext.mk₀ f) x (Nat.sub_add_cancel hr))

private theorem alphaMap_boundary {M Q : DiscreteMod G} (e : Ext Q M 1) :
    (precompose (e.postcomp (trivialZ G) (zero_add 1))).comp (alphaMap ι M 1 (by decide)) =
      (alphaMap ι Q 2 le_rfl).comp (e.precomp C (by decide : 1 + 1 = 2)) := by
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  exact congrArg ι (Ext.comp_assoc y e x (zero_add 1) (by decide) (by decide))

variable {S : ShortComplex (DiscreteMod G)} (hS : S.ShortExact)

include hS in
/-- Surjectivity in the degree-one dimension shift for the class formation pairing
(Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, proof of Theorem 1.8,
diagram (1.9.1)). -/
theorem surjective_alphaMap_one_of_shortExact
    (hB : Function.Bijective (alphaMap ι S.X₂ 1 (by decide)))
    (hQ : Function.Bijective (alphaMap ι S.X₃ 2 le_rfl))
    (hB' : Function.Injective (alphaMap ι S.X₂ 2 le_rfl)) :
    Function.Surjective (alphaMap ι S.X₁ 1 (by decide)) :=
  AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
    ((Ext.mk₀ S.f).precomp C (zero_add 1))
    (hS.extClass.precomp C (by decide : 1 + 1 = 2))
    ((Ext.mk₀ S.g).precomp C (zero_add 2))
    (precompose ((Ext.mk₀ S.f).postcomp (trivialZ G) (add_zero 1)))
    (precompose (hS.extClass.postcomp (trivialZ G) (zero_add 1)))
    (precompose ((Ext.mk₀ S.g).postcomp (trivialZ G) (add_zero 0)))
    (alphaMap ι S.X₂ 1 (by decide)) (alphaMap ι S.X₁ 1 (by decide))
    (alphaMap ι S.X₃ 2 le_rfl) (alphaMap ι S.X₂ 2 le_rfl)
    (alphaMap_natural ι S.f 1 (by decide))
    (alphaMap_boundary ι hS.extClass)
    (alphaMap_natural ι S.g 2 le_rfl)
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₃' hS C 1 2 (by decide)))
    (precompose_exact _ _ ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₁' (trivialZ G) hS 0 1 (zero_add 1))))
    (precompose_exact _ _ ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₃' (trivialZ G) hS 0 1 (zero_add 1))))
    hB.2 hQ.2 hB'

include hS in
/-- Bijectivity in the degree-one dimension shift for the class formation pairing
(Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, proof of Theorem 1.8,
diagram (1.9.1)). -/
theorem bijective_alphaMap_one_of_shortExact
    (hB : Function.Bijective (alphaMap ι S.X₂ 1 (by decide)))
    (hQ : Function.Bijective (alphaMap ι S.X₃ 2 le_rfl))
    (hB' : Function.Injective (alphaMap ι S.X₂ 2 le_rfl))
    (hQ₁ : Function.Surjective (alphaMap ι S.X₃ 1 (by decide))) :
    Function.Bijective (alphaMap ι S.X₁ 1 (by decide)) := by
  refine ⟨?_, surjective_alphaMap_one_of_shortExact ι hS hB hQ hB'⟩
  exact AddMonoidHom.injective_of_surjective_of_injective_of_injective
    ((Ext.mk₀ S.g).precomp C (zero_add 1))
    ((Ext.mk₀ S.f).precomp C (zero_add 1))
    (hS.extClass.precomp C (by decide : 1 + 1 = 2))
    (precompose ((Ext.mk₀ S.g).postcomp (trivialZ G) (add_zero 1)))
    (precompose ((Ext.mk₀ S.f).postcomp (trivialZ G) (add_zero 1)))
    (precompose (hS.extClass.postcomp (trivialZ G) (zero_add 1)))
    (alphaMap ι S.X₃ 1 (by decide)) (alphaMap ι S.X₂ 1 (by decide))
    (alphaMap ι S.X₁ 1 (by decide)) (alphaMap ι S.X₃ 2 le_rfl)
    (alphaMap_natural ι S.g 1 (by decide))
    (alphaMap_natural ι S.f 1 (by decide))
    (alphaMap_boundary ι hS.extClass)
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₂' hS C 1))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₁' hS C 1 2 (by decide)))
    (precompose_exact _ _ ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₂' (trivialZ G) hS 1)))
    hQ₁ hB.1 hQ.1

include hS in
/-- In degree two, surjectivity passes to the submodule because characters on its
invariants extend to the invariants of the middle term (Milne, *Arithmetic Duality
Theorems*, 2nd ed., Chapter I, proof of Theorem 1.8, diagram (1.9.1)). -/
theorem surjective_alphaMap_two_of_shortExact
    (hB : Function.Surjective (alphaMap ι S.X₂ 2 le_rfl)) :
    Function.Surjective (alphaMap ι S.X₁ 2 le_rfl) := by
  have := hS.mono_f
  intro χ
  obtain ⟨ψ, rfl⟩ := precompose_surjective _
    (Ext.postcomp_mk₀_injective_of_mono (trivialZ G) S.f) χ
  obtain ⟨x, rfl⟩ := hB ψ
  exact ⟨_, (DFunLike.congr_fun (alphaMap_natural ι S.f 2 le_rfl) x).symm⟩

include hS in
/-- The degree-two dimension shift. The vanishing of the quotient's `Ext³` group
terminates the contravariant row (Milne, *Arithmetic Duality Theorems*, 2nd ed.,
Chapter I, proof of Theorem 1.8, diagram (1.9.1)). -/
theorem bijective_alphaMap_two_of_shortExact
    (hB : Function.Bijective (alphaMap ι S.X₂ 2 le_rfl))
    (hQ₃ : Subsingleton (Ext S.X₃ C 3))
    (hQ : Function.Surjective (alphaMap ι S.X₃ 2 le_rfl)) :
    Function.Bijective (alphaMap ι S.X₁ 2 le_rfl) := by
  refine ⟨?_, surjective_alphaMap_two_of_shortExact ι hS hB.2⟩
  exact AddMonoidHom.injective_of_surjective_of_injective_of_right_exact
    ((Ext.mk₀ S.g).precomp C (zero_add 2))
    ((Ext.mk₀ S.f).precomp C (zero_add 2))
    (precompose ((Ext.mk₀ S.g).postcomp (trivialZ G) (add_zero 0)))
    (precompose ((Ext.mk₀ S.f).postcomp (trivialZ G) (add_zero 0)))
    (alphaMap ι S.X₃ 2 le_rfl) (alphaMap ι S.X₂ 2 le_rfl) (alphaMap ι S.X₁ 2 le_rfl)
    (alphaMap_natural ι S.g 2 le_rfl)
    (alphaMap_natural ι S.f 2 le_rfl)
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₂' hS C 2))
    (precompose_exact _ _ ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₂' (trivialZ G) hS 0)))
    hQ hB.1
    (fun x => Ext.contravariant_sequence_exact₁ hS C x (by decide : 1 + 2 = 3)
      (hQ₃.elim _ _))

end SectionConjecture.Standard.DiscreteMod
