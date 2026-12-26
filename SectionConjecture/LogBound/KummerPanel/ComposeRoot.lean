import SectionConjecture.LogBound.KummerPanel.Specialization
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Composition with a rotation of the first chart

Substitute β X u into the rotation comparison. The middle Laurent
points agree by étale lifting, giving the comparison for the rotated
root βζ. In particular the second chart needs no separate calculation
of the action of roots of unity.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open PowerSeries LaurentSeries

variable {A B F S : Type} [CommRing A] [CommRing B] [CommRing F] [Algebra B F]
  [CommRing S] {D : Tab A} {f : B →+* D.L} {E : Tab A} {g : B →+* E.L}
  {x : A →+* S} {Q P : EtRoot A} {s s' : Fibre D f F →+* S}
  {t : Fibre E g F →+* S} {β ζ : S}

private theorem subst_parameter {q : S⟦X⟧} (hq : constantCoeff q = 0)
    (hu : IsUnit (algebraMap S⟦X⟧ S⸨X⸩ q)) :
    ∃ (i : S⟦X⟧ →+* S⟦X⟧) (j : S⸨X⸩ →+* S⸨X⸩),
      i X = q ∧ (∀ a, i (C a) = C a) ∧ (∀ a, constantCoeff (i a) = constantCoeff a) ∧
      ∀ a, j (algebraMap S⟦X⟧ S⸨X⸩ a) = algebraMap S⟦X⟧ S⸨X⸩ (i a) := by
  let i : S⟦X⟧ →ₐ[S] S⟦X⟧ := substAlgHom (HasSubst.of_constantCoeff_zero hq)
  have hi : i X = q := substAlgHom_X _
  let l := (algebraMap S⟦X⟧ S⸨X⸩).comp i.toRingHom
  have hl : IsUnit (l X) := by
    change IsUnit (algebraMap S⟦X⟧ S⸨X⸩ (i X))
    rwa [hi]
  refine ⟨i.toRingHom, IsLocalization.Away.lift X hl, hi, i.commutes, ?_,
    IsLocalization.Away.lift_eq X hl⟩
  intro a
  obtain ⟨b, hb⟩ := X_dvd_iff.mpr (show constantCoeff (a - C (constantCoeff a)) = 0 by simp)
  have e := congrArg (constantCoeff.comp i.toRingHom) hb
  have hi' (s : S) : i.toRingHom (C s) = C s := i.commutes s
  rw [RingHom.comp_apply, map_sub, hi', map_sub, constantCoeff_C, RingHom.comp_apply,
    map_mul, show i.toRingHom X = q from hi, map_mul, hq, zero_mul] at e
  exact sub_eq_zero.mp e

theorem Specializes.subst {p : D.R →+* S⟦X⟧} {l : F →+* S⸨X⸩}
    (h : Specializes D f p s l) (i : S⟦X⟧ →+* S⟦X⟧) (j : S⸨X⸩ →+* S⸨X⸩)
    (hi : ∀ a, constantCoeff (i a) = constantCoeff a)
    (hj : ∀ a, j (algebraMap S⟦X⟧ S⸨X⸩ a) = algebraMap S⟦X⟧ S⸨X⸩ (i a)) :
    Specializes D f (i.comp p) s (j.comp l) := by
  obtain ⟨v, a, ha, hc, hv, hl⟩ := h
  exact ⟨j.comp v, i.comp a, fun r => congrArg i (ha r), fun r => (hi _).trans (hc r),
    fun r => (congrArg j (hv r)).trans (hj _), fun r => congrArg j (hl r)⟩

theorem Related.rotate [Module.Finite B F] (hh : D.Healed f F)
    (hp : P.t = 1) (hb : IsUnit β)
    (h : Related D f D f x P ζ s s') (h' : Related D f E g x Q β s' t) :
    Related D f E g x Q (β * ζ) s t := by
  obtain ⟨l, p, u, hu, he, ha, hw, hs, hm⟩ := h
  obtain ⟨l', p', v, hv, he', ha', hw', hm', ht⟩ := h'
  have eu : u = 1 := by
    apply (mobius_root P.ne (by simpa using P.n_unit.map x) (x P.t)).unique ⟨hu, he⟩
    simp [denominator, hp]
  subst u
  have hv' : IsUnit v := isUnit_iff_constantCoeff.mpr (hv ▸ isUnit_one)
  have hq : IsUnit (algebraMap S⟦X⟧ S⸨X⸩ (p' D.w)) := by
    rw [hw', map_mul, map_mul]
    exact (((hb.map C).map _).mul (IsLocalization.Away.algebraMap_isUnit X)).mul (hv'.map _)
  obtain ⟨i, j, hi, hc, h0, hj⟩ := subst_parameter (by simp [hw']) hq
  have ej : i.comp (D.jet x 1) = p' := by
    apply D.extR <;> simp [hc, hi, ha']
  have hmid := hm.subst i j h0 hj
  rw [ej] at hmid
  have el := hmid.laurent hh hm'
  refine ⟨l', i.comp p, v, hv, he', fun a => ?_, ?_, el ▸ hs.subst i j h0 hj, ht⟩
  · rw [RingHom.comp_apply, ha, hc]
  · rw [RingHom.comp_apply, hw, mul_one, map_mul, hc, hi, hw', map_mul]
    ring

theorem Related.one [Module.Finite B F] (hh : D.Healed f F)
    (hp : P.t = 1) (y : Sol x (Fibre D f F)) :
    Related D f D f x P 1 y.toRingHom y.toRingHom := by
  let p := D.jet x 1
  have hv : IsUnit (algebraMap S⟦X⟧ S⸨X⸩ (p D.w)) := by
    rw [show p D.w = X from by simp [p]]
    exact IsLocalization.Away.algebraMap_isUnit X
  have eq : constantCoeff.comp p = x.comp (zeroSection D) := by
    apply D.extR <;> simp [zeroSection, p]
  obtain ⟨v, a, ha, hc, hw, _⟩ := punctured_frame D f hh p hv
    (y.toRingHom.comp (Fibre.inc D f F)) (fun r => by
      rw [RingHom.comp_apply, Fibre.inc_base, Sol.coe_toRingHom, y.commutes]
      exact RingHom.congr_fun eq r)
  let l := v.comp (D.inc f F)
  have h : Specializes D f p y.toRingHom l := ⟨v, a, ha, hc, hw, fun _ => rfl⟩
  exact ⟨l, p, 1, map_one _, by simp [denominator, hp], D.jet_base x 1, by simp [p], h, h⟩

end SectionConjecture.LogBound.KummerPanel
