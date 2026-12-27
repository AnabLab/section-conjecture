import SectionConjecture.LogBound.KummerPanel.FrameTorsor
import SectionConjecture.LogBound.KummerPanel.Specialization
import SectionConjecture.LogBound.KummerPanel.RootTransport

/-!
# Reading a comparison on the frames of the normalized covers

The comparison respects the simultaneous right action on the two
frames. It suffices to test it on a reference marking at each root.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open AlgebraicGeometry OAI.NumberTheory.Transcendence Curves.Paths PeriodBounds MarkedSystems Puiseux
open PowerSeries LaurentSeries
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

variable {A B S : Type} [CommRing A] [CommRing B] [CommRing S]
  {D : Tab A} {f : B →+* D.L} {E : Tab A} {g : B →+* E.L} {Q : EtRoot A}

theorem Related.reads {F : Type} [CommRing F] [Algebra B F] [Module.Finite B F]
    (hh : D.Healed f F) {φ : Fibre E g F →ₐ[A] Q.Alg ⊗[A] Fibre D f F}
    (h : Related D f E g (algebraMap A _) Q
      (includeLeft (S := A) (R := A) Q.root) includeRight.toRingHom φ.toRingHom)
    {x : (EtSite (Sp A)).pt} {β : x.Ω} {s : Sol x.rv (Fibre D f F)}
    {t : Sol x.rv (Fibre E g F)}
    (hr : Related D f E g x.rv Q β s.toRingHom t.toRingHom) :
    Reads Q φ (x := x) β s t := by
  intro w hw hs
  have he := h.map w.toRingHom
  rw [show w.toRingHom.comp (algebraMap A _) = x.rv from RingHom.ext w.commutes,
    show w.toRingHom (includeLeft (S := A) (R := A) Q.root) = β from hw,
    show w.toRingHom.comp includeRight.toRingHom = s.toRingHom from
      congrArg Sol.toRingHom hs] at he
  exact Related.unique hh (t := w.comp φ) he hr

variable [Algebra ℚ A] [Algebra.Smooth ℚ A]
  {G : Type} [Group G] [Finite G] (F : Torsor B G)

theorem Specializes.act (hh : D.Healed f F)
    {p : D.R →+* S⟦X⟧} {s : Fibre D f F →+* S} {l : F →+* S⸨X⸩}
    (h : Specializes D f p s l) (k : G) :
    Specializes D f p (s.comp ((fibreTorsor D f F hh).act k).toRingEquiv.toRingHom)
      (l.comp (F.act k).toRingEquiv.toRingHom) := by
  obtain ⟨v, a, ha, hc, hv, hl⟩ := h
  refine ⟨v.comp (pullAct D f F k).toRingEquiv.toRingHom,
    a.comp (capAct D f F k).toRingEquiv.toRingHom, fun t => ?_, fun t => ?_,
    fun t => hv (capAct D f F k t), fun t => ?_⟩
  · change a (capAct D f F k _) = _
    rw [AlgEquiv.commutes, ha]
  · change constantCoeff (a (capAct D f F k t)) =
      s ((fibreTorsor D f F hh).act k (Fibre.inc D f F t))
    rw [fibre_act, hc]
  · change v (pullAct D f F k _) = l (F.act k t)
    rw [pull_act, hl]

/-- Simultaneous change of the two frames by right multiplication. -/
theorem Related.act (hd : D.Healed f F) (he : E.Healed g F)
    {x : A →+* S} {β : S} {s : Sol x (Fibre D f F)} {t : Sol x (Fibre E g F)}
    (h : Related D f E g x Q β s.toRingHom t.toRingHom) (k : G) :
    Related (F := F.A) D f E g x Q β (s.comp ((fibreTorsor D f F hd).act k).toAlgHom).toRingHom
      (t.comp ((fibreTorsor E g F he).act k).toAlgHom).toRingHom := by
  obtain ⟨l, p, u, hu, hm, ha, hw, hs, ht⟩ := h
  exact ⟨_, p, u, hu, hm, ha, hw, hs.act F hd k, ht.act F he k⟩

end SectionConjecture.LogBound.KummerPanel
