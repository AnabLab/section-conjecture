import SectionConjecture.LogBound.TorusCharts.CommonSection
import SectionConjecture.LogBound.AbelianPanel.ShiftedGrowth

/-!
# A fixed logarithm above the torsion centre

Evaluate the descended section at the centre of the original chart.
The common section formula at the origin gives T itself. Every marked
lift over this evaluation then differs by an integral period.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.ScalarOpen

open SAV AV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Vertical PeriodBounds MarkedSystems

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {W : Universal G n}
    (U : ScalarOpen W.family) {O : OriginChart G} {T : W.family.B k} {a : U.At T}
    {S : W.family.Normalized O} (P : (U.atCentre a).Pullback S)
    {H : Hall} {Y : AGp (Sp H.E)} {E : Y.VecExt} {u : Sp k ⟶ Sp H.E}

include P in
set_option maxHeartbeats 400000 in
theorem reference_origin [AGp.ExpTheory]
    (b : AGp.Cart u W.E.total E.total) {s : (Sp k).pt ℂ} (e : u.pt s = AbelianPanel.base H)
    (f : H.A →+* Localization.Away U.h)
    (h : (Sp.pt (algebraMap H.E H.A)).map f = u.pt (Vertical.base k (Localization.Away U.h)))
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hz : E.total.map f h Z = b.pt rfl U.openSection)
    (ψ₀ : k →+* ℂ) (hψ : (Vertical.base k k).map ψ₀ = s)
    {N : ℕ} (hn : 0 < N) (ht : N • T = 0)
    (L : C(H.Mark, E.total.Lie (AbelianPanel.base H)))
    (hL : ∀ v, E.total.exp (AbelianPanel.base H) (L v) = AbelianPanel.atMark E.total Z v) :
    let χ := ψ₀.comp ((U.atCentre a).centre.toRingHom.comp f)
    ∃ o₀ : H.Mark, H.eval o₀ = χ ∧
      AbelianPanel.atMark E.total Z o₀ = b.pt e (W.E.total.map ψ₀ hψ T) ∧
      L o₀ ∈ E.total.latticeQ (AbelianPanel.base H) ∧
      ∀ o : H.Mark, H.eval o = χ →
        E.total.exp (AbelianPanel.base H) (L o₀) = AbelianPanel.atMark E.total Z o := by
  intro χ
  have hx := isUnit_iff_ne_zero.mpr P.regular
  obtain ⟨o₀, read⟩ := U.commonEval_exists_mark P O.origin hx e f h ψ₀ hψ
  have point := U.openSection_common P O.origin hx b e f h Z hz ψ₀ hψ o₀ read
  rw [S.zero, add_zero] at point
  have ce : U.commonEval P O.origin hx = (U.atCentre a).centre := P.centre
  rw [ce] at read
  have eq : H.eval o₀ = χ := read
  refine ⟨o₀, eq, point, AbelianPanel.torsion_lattice E hn ?_, ?_⟩
  · rw [hL, point, ← map_nsmul]
    have kill := (map_nsmul (W.E.total.map ψ₀ hψ) N T).symm.trans
      ((congrArg (W.E.total.map ψ₀ hψ) ht).trans (map_zero (W.E.total.map ψ₀ hψ)))
    exact (congrArg (b.pt e) kill).trans (map_zero (b.pt e))
  · intro o ho
    exact (hL o₀).trans (DFunLike.congr_fun
      (AGp.map_congr (G := E.total) (h := AbelianPanel.map_eval o₀)
        (h' := AbelianPanel.map_eval o) (eq.trans ho.symm)) Z)

end SectionConjecture.LogBound.TorusCharts.ScalarOpen
