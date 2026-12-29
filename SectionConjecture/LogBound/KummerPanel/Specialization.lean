import SectionConjecture.LogBound.KummerPanel.RootMap

/-!
# Uniqueness of specialization in the two root charts

A Laurent frame determines its value on the zero fibre by regularity.
Conversely étaleness at zero gives the unique Laurent lift along the
chosen parameter. In particular the comparison after a specified
change of parameter is single-valued.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open PowerSeries LaurentSeries

variable {A B F S : Type} [CommRing A] [CommRing B] [CommRing F] [Algebra B F]
  [CommRing S] {D : Tab A} {f : B →+* D.L} {E : Tab A} {g : B →+* E.L}
  {p : D.R →+* S⟦X⟧} {y : Fibre D f F →+* S} {l l' : F →+* S⸨X⸩}

theorem Specializes.laurent [Module.Finite B F] (hh : D.Healed f F)
    (h : Specializes D f p y l) (h' : Specializes D f p y l') : l = l' := by
  have : Algebra.Etale D.R (D.Cap f F) := hh.etale
  obtain ⟨v, a, ha, hc, hv, hl⟩ := h
  obtain ⟨w, b, hb, hd, hw, hl'⟩ := h'
  have eq : a = b := Curves.Taylor.ext (R := D.R)
    (fun t => (ha t).trans (hb t).symm) (fun t => (hc t).trans (hd t).symm)
  subst b
  have e : v = w := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap D.R (D.Cap f F) D.w))
    exact RingHom.ext fun t => (hv t).trans (hw t).symm
  exact RingHom.ext fun t => (hl t).symm.trans
    ((RingHom.congr_fun e (D.inc f F t)).trans (hl' t))

theorem Specializes.fibre {x : A →+* S} {s t : Sol x (Fibre D f F)}
    (h : Specializes D f p s.toRingHom l) (h' : Specializes D f p t.toRingHom l) : s = t := by
  obtain ⟨v, a, ha, hc, hv, hl⟩ := h
  obtain ⟨w, b, hb, hd, hw, hl'⟩ := h'
  have eq : v.comp (algebraMap D.L _) = w.comp (algebraMap D.L _) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers D.w)
    apply RingHom.ext
    intro r
    exact (hv (algebraMap D.R _ r)).trans ((congrArg (algebraMap S⟦X⟧ S⸨X⸩)
      ((ha r).trans (hb r).symm)).trans (hw (algebraMap D.R _ r)).symm)
  let ξ := v.comp (algebraMap D.L _)
  have eq' : v = w := by
    let i : Sol ξ (D.Pull f F) := ⟨v, fun _ => rfl⟩
    let j : Sol ξ (D.Pull f F) := ⟨w, RingHom.congr_fun eq.symm⟩
    have he : i = j := (D.pullSol f F ξ).injective
      (Sol.ext fun r => (hl r).trans (hl' r).symm)
    exact congrArg Sol.toRingHom he
  let := (zeroSection D).toAlgebra
  have e : ∀ r, s (Fibre.inc D f F r) = t (Fibre.inc D f F r) := by
    intro r
    have he : a r = b r := HahnSeries.ofPowerSeries_injective
      ((hv r).symm.trans ((RingHom.congr_fun eq' r.val).trans (hw r)))
    exact (hc r).symm.trans ((congrArg constantCoeff he).trans (hd r))
  exact (Sol.tensorEquiv (σ := x) (R := D.R) (S := A) (A := D.Cap f F)).injective
    (Sol.ext e)

theorem Related.unique [Module.Finite B F] (hh : D.Healed f F)
    {x : A →+* S} {Q : EtRoot A} {β : S} {s : Fibre D f F →+* S}
    {t t' : Sol x (Fibre E g F)}
    (h : Related D f E g x Q β s t.toRingHom)
    (h' : Related D f E g x Q β s t'.toRingHom) : t = t' := by
  obtain ⟨l, p, u, hu, he, ha, hw, hs, ht⟩ := h
  obtain ⟨l', p', u', hu', he', ha', hw', hs', ht'⟩ := h'
  have eu : u = u' := (mobius_root Q.ne (by simpa using Q.n_unit.map x)
    (x Q.t)).unique ⟨hu, he⟩ ⟨hu', he'⟩
  have ep : p = p' := D.extR (fun a => (ha a).trans (ha' a).symm) (by rw [hw, hw', eu])
  subst p'
  have el := hs.laurent hh hs'
  subst l'
  exact ht.fibre ht'

end SectionConjecture.LogBound.KummerPanel
