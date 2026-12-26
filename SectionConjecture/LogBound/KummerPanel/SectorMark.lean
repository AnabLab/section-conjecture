import SectionConjecture.LogBound.KummerPanel.CuspFrame
import SectionConjecture.LogBound.KummerPanel.ComposeRoot
import SectionConjecture.LogBound.KummerPanel.FrameAction

/-!
# Normalized marks on the sector

A marking on the boundary is fixed by the requirement that its
Laurent lift sum to the given analytic marking. The positive change
of root acts on that marking by precisely the observed turn.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open PowerSeries LaurentSeries

variable {A B G : Type} [CommRing A] [CommRing B] [Group G]
  {D : Tab A} {f : B →+* D.L} {x : A →+* ℂ} {F : Torsor B G} {g : G}

theorem jet_lift (hh : D.Healed f F) (s : Sol x (Fibre D f F)) :
    ∃ l : F →+* ℂ⸨X⸩, Specializes D f (D.jet x 1) s.toRingHom l ∧
      ∀ b, l (algebraMap B F b) = D.mer x 1 (f b) := by
  let p := D.jet x 1
  have hv : IsUnit (algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (p D.w)) := by
    rw [show p D.w = X from by simp [p]]
    exact IsLocalization.Away.algebraMap_isUnit X
  have eq : constantCoeff.comp p = x.comp (zeroSection D) := by
    apply D.extR <;> simp [zeroSection, p]
  obtain ⟨v, a, ha, hc, hw, h⟩ := punctured_frame D f hh p hv
    (s.toRingHom.comp (Fibre.inc D f F)) (fun r => by
      rw [RingHom.comp_apply, Fibre.inc_base, Sol.coe_toRingHom, s.commutes]
      exact RingHom.congr_fun eq r)
  refine ⟨v.comp (D.inc f F), ⟨v, a, ha, hc, hw, fun _ => rfl⟩, fun b => ?_⟩
  rw [RingHom.comp_apply, D.inc_base, h]
  rfl

variable [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G]
  {φ : B →+* ℂ⸨X⸩} {m : ℕ+} (a : CuspFrame φ F g)

/-- Choose the reference label by the analytic frame on the whole sector. -/
theorem CuspFrame.mark (hh : D.Healed f F)
    (hφ : ∀ b, D.mer x 1 (f b) = expand m (φ b)) :
    ∃ (s : Sol x (Fibre D f F)) (l : F →+* ℂ⸨X⸩),
      Specializes D f (D.jet x 1) s.toRingHom l ∧
      Sheet l m (fun z => (a.frame z).toRingHom) := by
  obtain ⟨s⟩ := (fibreTorsor D f F hh).nonempty x
  obtain ⟨l, hl, hb⟩ := jet_lift hh s
  obtain ⟨k, hk⟩ := a.label (n := m) l (fun b => (hb b).trans (hφ b))
  refine ⟨s.comp ((fibreTorsor D f F hh).act k⁻¹).toAlgHom, _, hl.act F hh k⁻¹, ?_⟩
  intro z b
  have e := hk z (F.act k⁻¹ b)
  change HasSumAt _ _ (a.frame z (F.act k (F.act k⁻¹ b))) at e
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at e
  exact e

/-- Substitution by a root of unity reads the positive turn of the
sector frame. -/
theorem CuspFrame.rotation (hh : D.Healed f F) {P : EtRoot A} (hp : P.t = 1)
    {s : Sol x (Fibre D f F)} {l : F →+* ℂ⸨X⸩}
    (h : Specializes D f (D.jet x 1) s.toRingHom l)
    (hl : Sheet l m (fun z => (a.frame z).toRingHom)) :
    Related D f D f x P (q (1 / (m : ℕ))) s.toRingHom
      (s.comp ((fibreTorsor D f F hh).act g).toAlgHom).toRingHom := by
  let ζ := qUnit (1 / (m : ℕ))
  let i := PowerSeries.rescale (ζ : ℂ)
  let j := (LaurentSeries.rescale ζ).toRingHom
  have hi (r : ℂ⟦X⟧) : constantCoeff (i r) = constantCoeff r := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul]
  have hj (r : ℂ⟦X⟧) :
      j (algebraMap ℂ⟦X⟧ ℂ⸨X⸩ r) = algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (i r) :=
    LaurentSeries.rescale_coe ..
  have he : j.comp l = l.comp (F.act g).toRingEquiv.toRingHom := by
    have h' : Sheet (l.comp (F.act g).toRingEquiv.toRingHom) m
        (fun z => ((a.frame z).comp (F.act g)).toRingHom) := fun z b => hl z (F.act g b)
    apply RingHom.ext
    intro b
    have e := Sheet.rescale_eq a.pos hl h' 1
      (fun z => RingHom.ext (a.turn z)) b
    rw [Nat.cast_one] at e
    exact e
  refine ⟨j.comp l, i.comp (D.jet x 1), 1, map_one _, by simp [denominator, hp],
    fun b => ?_, ?_, h.subst i j hi hj, he.symm ▸ h.act F hh g⟩
  · rw [RingHom.comp_apply, D.jet_base]
    ext k
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with hk
    · rw [hk, pow_zero, one_mul]
    · rw [mul_zero]
  · rw [RingHom.comp_apply, D.jet_w, PNat.one_coe, pow_one, mul_one,
      PowerSeries.rescale_X]
    rfl

end SectionConjecture.LogBound.KummerPanel
