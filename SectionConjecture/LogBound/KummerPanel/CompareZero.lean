import SectionConjecture.LogBound.KummerPanel.ZeroFibre
import SectionConjecture.LogBound.KummerPanel.PuncturedFrame

/-!
# Comparing the normalized zero fibres on one common disc

Trmark 190–211 and 306–332. Evaluate the two maps to the original
line on the same formal disc. Equality on the punctured disc gives
a morphism of the zero fibres. Keep the common Laurent point of the
original cover to identify the specialization of each frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open PowerSeries LaurentSeries

variable {A B F S : Type} [CommRing A] [CommRing B] [CommRing F] [Algebra B F]
  [CommRing S] (D : Tab A) (f : B →+* D.L)

/-- The frame y over zero specializes the Laurent point l on the
original cover F along the parameter p on this root chart. -/
def Specializes (p : D.R →+* S⟦X⟧) (y : Fibre D f F →+* S) (l : F →+* S⸨X⸩) : Prop :=
  ∃ (v : D.Pull f F →+* S⸨X⸩) (a : D.Cap f F →+* S⟦X⟧),
    (∀ t, a (algebraMap D.R _ t) = p t) ∧
    (∀ t, constantCoeff (a t) = y (Fibre.inc D f F t)) ∧
    (∀ t : D.Cap f F, v t.val = algebraMap S⟦X⟧ S⸨X⸩ (a t)) ∧
    ∀ t, v (D.inc f F t) = l t

/-- The same specializations hold on every component after any change
of coefficient ring, in particular at each complex point. -/
theorem Specializes.map {p : D.R →+* S⟦X⟧} {y : Fibre D f F →+* S} {l : F →+* S⸨X⸩}
    (h : Specializes D f p y l) {T : Type} [CommRing T] (σ : S →+* T)
    (τ : S⸨X⸩ →+* T⸨X⸩) (hτ : ∀ a : S⟦X⟧, τ (algebraMap S⟦X⟧ S⸨X⸩ a) =
      algebraMap T⟦X⟧ T⸨X⸩ (PowerSeries.map σ a)) :
    Specializes D f ((PowerSeries.map σ).comp p) (σ.comp y) (τ.comp l) := by
  obtain ⟨v, a, ha, hc, hv, hl⟩ := h
  refine ⟨τ.comp v, (PowerSeries.map σ).comp a, fun t => congrArg (PowerSeries.map σ) (ha t), fun t => ?_,
    fun t => (congrArg τ (hv t)).trans (hτ _), fun t => congrArg τ (hl t)⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, ← coeff_zero_eq_constantCoeff, coeff_map,
    coeff_zero_eq_constantCoeff, hc]

variable [Algebra A S] [IsReduced S] [Module.Finite B F]

omit [Algebra A S] [IsReduced S] in
private theorem zero_eval (x : A →+* S) (d : D.R) :
    constantCoeff (D.jet x 1 d) = x (zeroSection D d) := by
  have e : constantCoeff.comp (D.jet x 1) = x.comp (zeroSection D) := by
    apply D.extR <;> simp [zeroSection]
  exact RingHom.congr_fun e d

/-- A frame on the first fibre and a parameter on its chart determine
a frame on the second fibre, with the same Laurent point on the original
system. Only the first cover is required to be healed. -/
theorem compare_zero (E : Tab A) (g : B →+* E.L) (hh : D.Healed f F)
    (p : D.R →+* S⟦X⟧)
    (hc : ∀ t, constantCoeff (p t) = algebraMap A S (zeroSection D t))
    (hu : IsUnit (algebraMap S⟦X⟧ S⸨X⸩ (p D.w)))
    (he : ∀ b, D.extend ((algebraMap S⟦X⟧ S⸨X⸩).comp p) hu (f b) =
      E.mer (algebraMap A S) 1 (g b)) (u : Fibre D f F →ₐ[A] S) :
    ∃ v : Fibre E g F →ₐ[A] S, ∃ l : F →+* S⸨X⸩,
      Specializes D f p u.toRingHom l ∧
      Specializes E g (E.jet (algebraMap A S) 1) v.toRingHom l := by
  obtain ⟨v, a, ha, h0, hv, hv'⟩ := punctured_frame D f hh p hu
    (u.toRingHom.comp (Fibre.inc D f F)) (fun t => by
      rw [RingHom.comp_apply, Fibre.inc_base, hc]
      exact (u.commutes _).symm)
  let l := v.comp (D.inc f F)
  let q := E.jet (algebraMap A S) 1
  have hq : IsUnit (algebraMap S⟦X⟧ S⸨X⸩ (q E.w)) := by
    rw [show q E.w = X from by simp [q]]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨w, b, hb, hw, hw'⟩ := close_frame E g q hq l (fun t => by
    rw [RingHom.comp_apply, Tab.inc_base, hv', he]
    rfl)
  obtain ⟨φ, hφ⟩ := Fibre.lift E g F (constantCoeff.comp b) (fun t => by
    rw [RingHom.comp_apply, hb]
    exact zero_eval E _ _)
  exact ⟨φ, l, ⟨v, a, ha, h0, hv, fun _ => rfl⟩,
    ⟨w, b, hb, fun t => (hφ t).symm, hw, hw'⟩⟩

end SectionConjecture.LogBound.KummerPanel
