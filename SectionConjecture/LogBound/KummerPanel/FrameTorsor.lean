import SectionConjecture.LogBound.KummerPanel.PuncturedFrame
import SectionConjecture.LogBound.KummerPanel.ZeroFibre
import SectionConjecture.LogBound.MarkedCharts.RootLaw

/-!
# Torsor structure on healed normalizations

The group acts by functoriality of integral closure. Lift each point
along a transverse formal arc. On the punctured arc the group acts
simply transitively, and uniqueness of Taylor lifting identifies
its action there with the one on the original points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open PowerSeries LaurentSeries

variable {A B G : Type} [CommRing A] [CommRing B] [Group G]
  (D : Tab A) (f : B →+* D.L) (F : Torsor B G)

/-- The original torsor pulled back to the punctured chart. -/
def punctured : Torsor D.L G :=
  letI := f.toAlgebra
  F.baseChange D.L

def pullAct : G →* (D.Pull f F ≃ₐ[D.L] D.Pull f F) :=
  (punctured D f F).act

/-- Extend the action across the section. -/
def capAct : G →* (D.Cap f F ≃ₐ[D.R] D.Cap f F) where
  toFun g := ((pullAct D f F g).restrictScalars D.R).mapIntegralClosure
  map_one' := by
    apply AlgEquiv.ext
    intro t
    apply Subtype.ext
    change pullAct D f F 1 t.val = t.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply AlgEquiv.ext
    intro t
    apply Subtype.ext
    change pullAct D f F (g * h) t.val =
      pullAct D f F g (pullAct D f F h t.val)
    rw [map_mul]
    rfl

private theorem transverse (x : D.R →+* ℂ) :
    ∃ p : D.R →+* ℂ⟦X⟧, (∀ t, constantCoeff (p t) = x t) ∧
      IsUnit (algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (p D.w)) := by
  let a := x.comp (algebraMap A D.R)
  let p := D.ptHom (C.comp a) (C (x D.w) + X) (by
    rw [isUnit_iff_constantCoeff, Polynomial.hom_eval₂, map_add, constantCoeff_C,
      constantCoeff_X, add_zero]
    have he : constantCoeff.comp (C.comp a) = a := by ext; simp
    rw [he]
    simpa [Polynomial.hom_eval₂, a] using D.clear_w.map x)
  have e : constantCoeff.comp p = x := by apply D.extR <;> simp [p, a]
  refine ⟨p, RingHom.congr_fun e, ?_⟩
  by_cases h : x D.w = 0
  · simp only [p, Tab.ptHom_w, h, map_zero, zero_add]
    exact IsLocalization.Away.algebraMap_isUnit X
  · have : IsUnit (p D.w) := isUnit_iff_constantCoeff.mpr
      (by simpa [p] using isUnit_iff_ne_zero.mpr h)
    exact this.map _

variable [Algebra ℚ A] [Algebra.Smooth ℚ A]

private theorem cap_unique (hh : D.Healed f F) (x : D.R →+* ℂ)
    (y z : Sol x (D.Cap f F)) : ∃! g : G, y.comp (capAct D f F g⁻¹) = z := by
  have : Algebra.Etale D.R (D.Cap f F) := hh.etale
  have := MarkedCharts.countable_of_finiteType D.L
  obtain ⟨p, hp, hu⟩ := transverse D x
  let j := algebraMap ℂ⟦X⟧ ℂ⸨X⸩
  let ξ := D.extend (j.comp p) hu
  obtain ⟨v, a, ha, hc, hv, hξ⟩ := punctured_frame D f hh p hu y.toRingHom
    (fun t => (hp t).trans (y.commutes t).symm)
  obtain ⟨w, b, hb, hd, hw, hη⟩ := punctured_frame D f hh p hu z.toRingHom
    (fun t => (hp t).trans (z.commutes t).symm)
  let u : Sol ξ (punctured D f F) := ⟨v, hξ⟩
  let t : Sol ξ (punctured D f F) := ⟨w, hη⟩
  refine (existsUnique_congr ?_).mp ((punctured D f F).unique_pushSol ξ u t)
  intro g
  let α := capAct D f F g⁻¹
  let β := pullAct D f F g⁻¹
  constructor
  · intro he
    ext s
    have eq : j (a (α s)) = j (b s) :=
      (hv (α s)).symm.trans ((DFunLike.congr_fun he s.val).trans (hw s))
    exact (hc (α s)).symm.trans ((congrArg constantCoeff
      (HahnSeries.ofPowerSeries_injective eq)).trans (hd s))
  · intro he
    have eq : a.comp α.toRingEquiv.toRingHom = b := by
      apply Curves.Taylor.ext (R := D.R)
      · intro s
        change a (α _) = _
        rw [AlgEquiv.commutes, ha, hb]
      · intro s
        exact (hc (α s)).trans ((DFunLike.congr_fun he s).trans (hd s).symm)
    have eq' : v.comp β.toRingEquiv.toRingHom = w := by
      apply IsLocalization.ringHom_ext
        (Submonoid.powers (algebraMap D.R (D.Cap f F) D.w))
      apply RingHom.ext
      intro s
      exact (hv (α s)).trans ((congrArg j (RingHom.congr_fun eq s)).trans (hw s).symm)
    exact Sol.ext (RingHom.congr_fun eq')

variable [Finite G]

def capTorsor (hh : D.Healed f F) : Torsor D.R G where
  A := D.Cap f F
  etale := hh.etale
  finite := hh.finite
  act := capAct D f F
  nonempty := MarkedCharts.cap_torsor_sol D f F
  unique := cap_unique D f F hh

/-- The frame torsor on the normalized zero fibre. -/
def fibreTorsor (hh : D.Healed f F) : Torsor A G :=
  letI := (zeroSection D).toAlgebra
  (capTorsor D f F hh).baseChange A

theorem fibre_act (hh : D.Healed f F) (g : G) (a : D.Cap f F) :
    (fibreTorsor D f F hh).act g (Fibre.inc D f F a) =
      Fibre.inc D f F (capAct D f F g a) := by
  let := (zeroSection D).toAlgebra
  exact (capTorsor D f F hh).baseAct_tmul A g 1 a

omit [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G] in
theorem pull_act (g : G) (a : F) :
    pullAct D f F g (D.inc f F a) = D.inc f F (F.act g a) := by
  let := f.toAlgebra
  exact F.baseAct_tmul D.L g 1 a

end SectionConjecture.LogBound.KummerPanel
