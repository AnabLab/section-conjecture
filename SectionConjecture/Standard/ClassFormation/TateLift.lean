import Mathlib.Algebra.Ring.ULift
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TateTheorem

/-!
# Tate's theorem for lifted integral coefficients

Here the finite group may live in the same universe as the coefficient module.
The trivial representation uses the integers lifted to that universe.
The proof adapts `TauCeti.TateCohomology.cup_bijective_of_forall_isPGroup` from TauCeti
(copyright 2026 The Tau Ceti contributors, Apache-2.0).
-/

namespace SectionConjecture.Standard

open CategoryTheory Limits MonoidalCategory Rep TauCeti.TateCohomology
open LinearMap (range)

universe u

private noncomputable def h0LiftOne (H : Type u) [Group H] [Fintype H] :
    tateCohomology (Rep.trivial (ULift.{u} ℤ) H (ULift.{u} ℤ)) 0 :=
  H0π _ ⟨1, fun _ => rfl⟩

private theorem h0LiftOne_zsmul_eq_zero_iff (H : Type u) [Group H] [Fintype H] (z : ℤ) :
    z • h0LiftOne H = 0 ↔ (Nat.card H : ℤ) ∣ z := by
  rw [h0LiftOne, ← map_zsmul, H0π_eq_zero_iff]
  change z • (1 : ULift.{u} ℤ) ∈
    range (Rep.trivial (ULift.{u} ℤ) H (ULift.{u} ℤ)).ρ.norm ↔ _
  have hn (a : ULift.{u} ℤ) :
      (Rep.trivial (ULift.{u} ℤ) H (ULift.{u} ℤ)).ρ.norm a = Nat.card H • a := by
    simp [Representation.norm, Nat.card_eq_fintype_card]
  let e : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  constructor
  · rintro ⟨a, ha⟩
    rw [hn] at ha
    refine ⟨a.down, ?_⟩
    have h := congrArg e ha
    rw [map_nsmul, map_zsmul, map_one, nsmul_eq_mul, zsmul_eq_mul, mul_one] at h
    exact h.symm
  · rintro ⟨a, ha⟩
    refine ⟨⟨a⟩, ?_⟩
    rw [hn]
    apply e.injective
    rw [map_nsmul, map_zsmul, map_one, nsmul_eq_mul, zsmul_eq_mul, mul_one]
    exact ha.symm

private theorem h0LiftOne_generates (H : Type u) [Group H] [Fintype H]
    (x : tateCohomology (Rep.trivial (ULift.{u} ℤ) H (ULift.{u} ℤ)) 0) :
    ∃ z : ℤ, z • h0LiftOne H = x := by
  induction x using H0_induction_on with
  | h y =>
    refine ⟨(y : ULift.{u} ℤ).down, ?_⟩
    rw [h0LiftOne, ← map_zsmul]
    congr 1
    apply Subtype.ext
    apply ULift.down_injective
    simp [zsmul_eq_mul]

private theorem addOrderOf_eq_card_of_generates {A : Type u} [AddCommGroup A] (a : A)
    (hgen : ∀ x : A, ∃ z : ℤ, z • a = x) : addOrderOf a = Nat.card A := by
  have htop : AddSubgroup.zmultiples a = ⊤ := eq_top_iff.mpr fun x _ => by
    obtain ⟨z, rfl⟩ := hgen x
    exact AddSubgroup.zsmul_mem_zmultiples a z
  rw [← Nat.card_zmultiples, htop, AddSubgroup.card_top]

private theorem h0Lift_card (H : Type u) [Group H] [Fintype H] :
    Nat.card (tateCohomology (Rep.trivial (ULift.{u} ℤ) H (ULift.{u} ℤ)) 0) = Nat.card H := by
  rw [← addOrderOf_eq_card_of_generates (h0LiftOne H) (h0LiftOne_generates H)]
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← natCast_zsmul, h0LiftOne_zsmul_eq_zero_iff]
  · have h := (h0LiftOne_zsmul_eq_zero_iff H (addOrderOf (h0LiftOne H))).mp (by
      rw [natCast_zsmul, addOrderOf_nsmul_eq_zero])
    exact Int.ofNat_dvd.mp h

private theorem h1Lift_isZero (H : Type u) [Group H] [Fintype H] :
    IsZero (tateCohomology (Rep.trivial (ULift.{u} ℤ) H (ULift.{u} ℤ)) 1) := by
  have : IsAddTorsionFree (ULift.{u} ℤ) := ⟨by
    intro n hn a b hab
    let e : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
    exact e.injective (IsAddTorsionFree.nsmul_right_injective hn
      (by simpa only [map_nsmul] using congrArg e hab))⟩
  exact (TauCeti.groupCohomology.isZero_H1_of_isTrivial
    (Rep.trivial (ULift.{u} ℤ) H (ULift.{u} ℤ))).of_iso
      ((_root_.TateCohomology.isoGroupCohomology 1).app _)

section Tate

variable {G : Type u} [Group G] [Fintype G]

attribute [local instance] Subgroup.fintypeOfFinite

private noncomputable def cupTrivialLift (N : Rep (ULift.{u} ℤ) G) {q : ℤ}
    (a : tateCohomology N q) :
    tateCohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) 0 →+ tateCohomology N q where
  toFun x := (tateCohomologyFunctor q).map (λ_ N).hom
    (cup (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) N 0 q q (zero_add q) x a)
  map_zero' := by simp
  map_add' := by intro x y; simp

private theorem cupTrivialLift_h0LiftOne (N : Rep (ULift.{u} ℤ) G) {q : ℤ}
    (a : tateCohomology N q) :
    cupTrivialLift N a (h0LiftOne G) = a := by
  let one : (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)).ρ.invariants := ⟨1, fun _ => rfl⟩
  have hunit : Rep.tensorInvariant N one ≫
      (β_ N (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ))).hom ≫ (λ_ N).hom =
        𝟙 N := Rep.tensorInvariant_one_braiding_leftUnitor N
  change (tateCohomologyFunctor q).map (λ_ N).hom
    (cup (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) N 0 q q (zero_add q) (H0π _ one) a) = a
  rw [cup_zero_left, cup0H_H0π, ← ModuleCat.comp_apply, ← Functor.map_comp,
    Category.assoc, hunit]
  simp

private theorem cupTrivialLift_bijective (N : Rep (ULift.{u} ℤ) G) (a : tateCohomology N 2)
    (hgen : ∀ x : tateCohomology N 2, ∃ n : ℤ, n • a = x)
    (hcard : Nat.card (tateCohomology N 2) = Nat.card G) :
    Function.Bijective (cupTrivialLift N a) := by
  have hs : Nat.card (tateCohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) 0) =
    Nat.card G := h0Lift_card G
  let : Finite (tateCohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) 0) :=
    Nat.finite_of_card_ne_zero (hs.trans_ne Nat.card_pos.ne')
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨?_, hs.trans hcard.symm⟩
  intro x
  obtain ⟨n, hn⟩ := hgen x
  exact ⟨n • h0LiftOne G, by rw [map_zsmul, cupTrivialLift_h0LiftOne, hn]⟩

private theorem map_res_zero_bijective_lift {B : Rep (ULift.{u} ℤ) G}
    (f : Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ) ⟶ B)
    (hinj : Function.Injective ((tateCohomologyFunctor 0).map f)) (S : Subgroup G)
    (hcard : Nat.card (tateCohomology (Rep.res S.subtype B) 0) = Nat.card S) :
    Function.Bijective ((tateCohomologyFunctor 0).map ((resFunctor S.subtype).map f)) := by
  let fS : Rep.trivial (ULift.{u} ℤ) S (ULift.{u} ℤ) ⟶ Rep.res S.subtype B :=
    (resFunctor S.subtype).map f
  change Function.Bijective ((tateCohomologyFunctor 0).map fS)
  have hy : (tateCohomologyFunctor 0).map fS (h0LiftOne S) =
      H0Res B S ((tateCohomologyFunctor 0).map f (h0LiftOne G)) := by
    rw [h0LiftOne, h0LiftOne, H0π_comp_tateCohomologyFunctor_map_apply,
      H0π_comp_tateCohomologyFunctor_map_apply, H0π_comp_H0Res_apply]
    rfl
  have hi : Function.Injective ((tateCohomologyFunctor 0).map fS) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨n, rfl⟩ := h0LiftOne_generates S x
    rw [map_zsmul, hy, ← map_zsmul] at hx
    -- Corestriction gives an index multiple of the corresponding relation on `G`.
    have hcor := congrArg (H0Cor B S) hx
    rw [H0Cor_comp_H0Res_apply, map_zero, ← natCast_zsmul, smul_smul, ← map_zsmul] at hcor
    have hzero := hinj (hcor.trans (map_zero _).symm)
    have hd := (h0LiftOne_zsmul_eq_zero_iff G _).mp hzero
    rw [← S.index_mul_card, Nat.cast_mul] at hd
    exact (h0LiftOne_zsmul_eq_zero_iff S n).2
      ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 S.index_ne_zero_of_finite)).1 hd)
  have : Finite (tateCohomology (Rep.res S.subtype B) 0) :=
    Nat.finite_of_card_ne_zero (hcard.trans_ne Nat.card_pos.ne')
  exact (Nat.bijective_iff_injective_and_card _).2 ⟨hi, (h0Lift_card S).trans hcard.symm⟩

/-- Tate's cup product theorem with lifted integral coefficients
(Milne, *Arithmetic Duality Theorems*, I, Theorem 0.2).
Suppose `a` generates the second Tate group of order `|G|`. On each prime-power subgroup, suppose
the first Tate group vanishes and the second Tate group has the order of the subgroup.
Then cup product with `a` is bijective in every degree. -/
theorem cup_bijective_of_forall_isPGroup_ulift (N : Rep (ULift.{u} ℤ) G) (a : tateCohomology N 2)
    (hgen : ∀ x : tateCohomology N 2, ∃ n : ℤ, n • a = x)
    (hcardG : Nat.card (tateCohomology N 2) = Nat.card G)
    (h1 : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G) [Fintype S], IsPGroup p S →
      IsZero (tateCohomology (Rep.res S.subtype N) 1))
    (hcard : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G) [Fintype S], IsPGroup p S →
      Nat.card (tateCohomology (Rep.res S.subtype N) 2) = Nat.card S)
    (r r' : ℤ) (h : r + 2 = r') :
    Function.Bijective fun x : tateCohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) r ↦
      cup (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) N r 2 r' h x a := by
  subst h
  have hinj₀ := (cupTrivialLift_bijective N a hgen hcardG).injective
  -- Two dimension shifts represent the cup map by a morphism of representations.
  obtain ⟨b, hb⟩ := H0_induction_on
    (C := fun z ↦ ∃ b, H0π (dimensionShiftUp (dimensionShiftUp N)) b = z)
    ((dimensionShiftUpTwoIso N).inv a) fun y ↦ ⟨y, rfl⟩
  have ha : a = (dimensionShiftUpTwoIso N).hom (H0π _ b) := by
    rw [hb, Iso.inv_hom_id_apply]
  let f := Rep.tensorInvariant (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) b
  have hcup : ∀ s : ℤ,
      (fun x : tateCohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) s ↦
        cup (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) N s 2 (s + 2) rfl x a) =
      ⇑(tensorDimensionShiftUpIso N (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ))
          (s + 1) (s + 2) (by omega)).hom ∘
        ⇑(tensorDimensionShiftUpIso (dimensionShiftUp N)
          (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) s (s + 1) rfl).hom ∘
        ⇑((tateCohomologyFunctor s).map f) := fun s ↦ funext fun x ↦ by
    rw [ha, cup_dimensionShiftUpTwoIso_hom, cupH0_H0π]
    rfl
  have hinj : Function.Injective ((tateCohomologyFunctor 0).map f) := by
    have hc : ⇑(cupTrivialLift N a) = ⇑((tateCohomologyFunctor 2).map (λ_ N).hom) ∘
        fun x : tateCohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) 0 ↦
          cup (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) N 0 2 (0 + 2) rfl x a := rfl
    rw [hc, hcup 0] at hinj₀
    exact hinj₀.of_comp.of_comp.of_comp
  rw [hcup r]
  refine (ConcreteCategory.bijective_of_isIso _).comp
    ((ConcreteCategory.bijective_of_isIso _).comp ?_)
  refine map_bijective_of_forall_isPGroup f (q := 0) ?_ ?_ ?_ r
  · intro p _ S inst hS
    obtain rfl : inst = Subgroup.fintypeOfFinite S := Subsingleton.elim _ _
    have : Subsingleton (tateCohomology
        (Rep.res S.subtype
          (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ) ⊗ dimensionShiftUp (dimensionShiftUp N)))
        (0 - 1)) :=
      ModuleCat.subsingleton_of_isZero ((h1 p S hS).of_iso
        ((tateCohomologyFunctor (0 - 1)).mapIso
          ((resFunctor S.subtype).mapIso (λ_ (dimensionShiftUp (dimensionShiftUp N)))) ≪≫
        dimensionShiftUpTwoResIso N S (0 - 1)))
    exact Function.surjective_to_subsingleton _
  · intro p _ S inst hS
    obtain rfl : inst = Subgroup.fintypeOfFinite S := Subsingleton.elim _ _
    exact map_res_zero_bijective_lift f hinj S
      ((Nat.card_congr ((tateCohomologyFunctor 0).mapIso
          ((resFunctor S.subtype).mapIso (λ_ (dimensionShiftUp (dimensionShiftUp N)))) ≪≫
        dimensionShiftUpTwoResIso N S 0).toLinearEquiv.toEquiv).trans (hcard p S hS))
  · intro p _ S inst _
    obtain rfl : inst = Subgroup.fintypeOfFinite S := Subsingleton.elim _ _
    have : Subsingleton (tateCohomology
        (Rep.res S.subtype (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ))) (0 + 1)) :=
      ModuleCat.subsingleton_of_isZero (h1Lift_isZero S)
    exact Function.injective_of_subsingleton _

end Tate

end SectionConjecture.Standard
