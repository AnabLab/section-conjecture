import SectionConjecture.AbelianVarieties.Power
import SectionConjecture.PartI.PointKummer

/-!
# Zero padding of points

In draft §8 (`sec:joint`, proof of Lemma 8.1, `lem:avoid`) the targets of the tests are
replaced by their product. A morphism over the base acts on points by composition, and this
commutes with base change and with specialization at a place. Each target embeds in the
product by zero in the other coordinates. The projection makes this injective on points.
-/

open CategoryTheory AlgebraicGeometry SAV
open scoped MonObj MonoidalCategory

namespace SectionConjecture

noncomputable section

namespace AV

variable {k : Type} [Field k] {A B : AbVar k}
  {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Compose a point with a morphism over the base, as for the tests in draft §8. -/
def pushPoint (g : A.sch ⟶ B.sch) (x : A.Point R) : B.Point R :=
  Additive.ofMul (Additive.toMul x ≫ g)

/-- Composition with a morphism commutes with change of the coefficient ring. -/
theorem map_pushPoint (g : A.sch ⟶ B.sch) (e : R →ₐ[k] S) (x : A.Point R) :
    B.map e (pushPoint g x) = pushPoint g (A.map e x) := by
  change Additive.ofMul (specMap e ≫ Additive.toMul x ≫ g) =
    Additive.ofMul ((specMap e ≫ Additive.toMul x) ≫ g)
  rw [Category.assoc]

/-- A morphism with a retraction is injective on points over every algebra. -/
theorem pushPoint_injective (g : A.sch ⟶ B.sch) (r : B.sch ⟶ A.sch) (h : g ≫ r = 𝟙 A.sch) :
    Function.Injective (pushPoint (R := R) g) := by
  have hr (x : A.Point R) : pushPoint r (pushPoint g x) = x := by
    have hx : (Additive.toMul x ≫ g) ≫ r = Additive.toMul x := by
      rw [Category.assoc, h, Category.comp_id]
    exact congrArg Additive.ofMul hx
  intro x y hxy
  exact (hr x).symm.trans ((congrArg (pushPoint r) hxy).trans (hr y))

/-- Inclusion of the first factor, with zero in the second coordinate. -/
def padFst (A B : AbVar k) : A.sch ⟶ (A.prod B).sch :=
  CartesianMonoidalCategory.lift (𝟙 A.sch) (1 : A.sch ⟶ B.sch)

/-- Inclusion of the second factor, with zero in the first coordinate. -/
def padSnd (A B : AbVar k) : B.sch ⟶ (A.prod B).sch :=
  CartesianMonoidalCategory.lift (1 : B.sch ⟶ A.sch) (𝟙 B.sch)

/-- The first projection of a product of abelian varieties. -/
def projFst (A B : AbVar k) : (A.prod B).sch ⟶ A.sch :=
  CartesianMonoidalCategory.fst A.sch B.sch

/-- The second projection of a product of abelian varieties. -/
def projSnd (A B : AbVar k) : (A.prod B).sch ⟶ B.sch :=
  CartesianMonoidalCategory.snd A.sch B.sch

/-- The first projection retracts the first zero-padded inclusion. -/
theorem padFst_projFst (A B : AbVar k) : padFst A B ≫ projFst A B = 𝟙 A.sch :=
  CartesianMonoidalCategory.lift_fst (𝟙 A.sch) (1 : A.sch ⟶ B.sch)

/-- The second projection retracts the second zero-padded inclusion. -/
theorem padSnd_projSnd (A B : AbVar k) : padSnd A B ≫ projSnd A B = 𝟙 B.sch :=
  CartesianMonoidalCategory.lift_snd (1 : B.sch ⟶ A.sch) (𝟙 B.sch)

/-- On points the first inclusion is padding by zero. -/
theorem pushPoint_padFst (x : A.Point R) :
    pushPoint (padFst A B) x = prodPoint x (0 : B.Point R) := by
  have h : Additive.toMul x ≫ CartesianMonoidalCategory.lift (𝟙 A.sch) (1 : A.sch ⟶ B.sch) =
      CartesianMonoidalCategory.lift (Additive.toMul x) (1 : spec k R ⟶ B.sch) := by
    rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, MonObj.comp_one]
  exact congrArg Additive.ofMul h

/-- Every member of a finite family of abelian varieties is a retract of one abelian
variety, namely the product `A_*` in the proof of draft Lemma 8.1 (`lem:avoid`). -/
theorem exists_split_family {I : Type} [Finite I] (A : I → AbVar k) :
    ∃ P : AbVar k, ∀ i, ∃ (s : (A i).sch ⟶ P.sch) (r : P.sch ⟶ (A i).sch),
      s ≫ r = 𝟙 (A i).sch := by
  refine Finite.induction_empty_option
    (P := fun I ↦ ∀ A : I → AbVar k, ∃ P : AbVar k, ∀ i,
      ∃ (s : (A i).sch ⟶ P.sch) (r : P.sch ⟶ (A i).sch), s ≫ r = 𝟙 (A i).sch)
    ?_ ?_ ?_ I A
  · intro α β e h A
    obtain ⟨P, hP⟩ := h fun j ↦ A (e j)
    refine ⟨P, fun i ↦ ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact hP j
  · intro A
    exact ⟨ofTC (TauCeti.AlgebraicGeometry.AbelianVariety.trivial k), fun i ↦ i.elim⟩
  · intro α _ h A
    obtain ⟨P, hP⟩ := h fun j ↦ A (some j)
    refine ⟨(A none).prod P, fun i ↦ ?_⟩
    cases i with
    | none => exact ⟨padFst (A none) P, projFst (A none) P, padFst_projFst (A none) P⟩
    | some j =>
      obtain ⟨s, r, hsr⟩ := hP j
      refine ⟨s ≫ padSnd (A none) P, projSnd (A none) P ≫ r, ?_⟩
      rw [Category.assoc, ← Category.assoc (padSnd (A none) P), padSnd_projSnd,
        Category.id_comp]
      exact hsr

/-- A common target for a finite family, with injective maps on points over all algebras,
in particular over the completions. Draft §8, proof of Lemma 8.1 (`lem:avoid`). -/
theorem exists_common_target {I : Type} [Finite I] (A : I → AbVar k) :
    ∃ (P : AbVar k) (s : ∀ i, (A i).sch ⟶ P.sch),
      ∀ (i : I) (T : Type) [CommRing T] [Algebra k T],
        Function.Injective (pushPoint (R := T) (s i)) := by
  obtain ⟨P, h⟩ := exists_split_family A
  choose s r hsr using h
  exact ⟨P, s, fun i T _ _ ↦ pushPoint_injective (s i) (r i) (hsr i)⟩

end AV

namespace PointKummer

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- Specialization at a place commutes with a morphism of abelian varieties. This is the
functoriality used for the tests in draft §8 (`sec:joint`). -/
theorem reduce_pushPoint {J J' : SAV.AbVar K} (g : J.sch ⟶ J'.sch)
    {W : ValuationSubring (Ω F)} [Algebra K W] [IsScalarTower K W (Ω F)]
    {L : Type} [Field L] [Algebra K L] (r : W →ₐ[K] L) (x : J.Point (Ω F)) :
    PointKummer.reduce J' r (AV.pushPoint g x) =
      AV.pushPoint g (PointKummer.reduce J r x) := by
  let incl : W →ₐ[K] Ω F := IsScalarTower.toAlgHom K W (Ω F)
  obtain ⟨e, he, hred⟩ : ∃ e : J.Point W ≃+ J.Point (Ω F), (∀ z, e z = J.map incl z) ∧
      ∀ x, PointKummer.reduce J r x = J.map r (e.symm x) := ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨e', he', hred'⟩ : ∃ e' : J'.Point W ≃+ J'.Point (Ω F),
      (∀ z, e' z = J'.map incl z) ∧
      ∀ x, PointKummer.reduce J' r x = J'.map r (e'.symm x) :=
    ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨z, rfl⟩ := e.surjective x
  have hz : AV.pushPoint g (e z) = e' (AV.pushPoint g z) := by
    rw [he, he', AV.map_pushPoint]
  rw [hz, hred', hred, e'.symm_apply_apply, e.symm_apply_apply, AV.map_pushPoint]

end PointKummer

end

end SectionConjecture
