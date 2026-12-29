import SectionConjecture.LogBound.PlaneAnchor.NodalForm
import SectionConjecture.LogBound.PlaneAnchor.NodalJet
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveSlice
import SectionConjecture.LogBound.PlaneAnchor.TotalChart

/-!
# Exterior paths in the smooth affine locus

For trperiod, Lemma `lem:gen`, C2 of #2721. On the chart with middle
coordinate one the normalized representative gives a continuous affine
path. Its vertical derivative is nonzero away from the marked nodes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial
open OAI.NumberTheory.Transcendence.Analytic

/-- Read a central path in the smooth affine locus, with nonvanishing
vertical derivative at every parameter, including the endpoints. -/
theorem exterior_coordinates {d : ℕ} {N T : Type} [TopologicalSpace T]
    {a : Terms d → ℂ} {v : N → Fin 3 → ℂ} (h : NodalForm a v)
    (γ : C(T, CP (Fin 3))) (ha : ∀ t, γ t ∈ (model a).image (Sp.pt (RingHom.id ℂ)))
    (hc : ∀ t, PSpace.InChart (γ t) 1)
    (hn : ∀ t i, ¬ PSpace.Rep (γ t) (v i)) :
    ∃ z : C(T, ℂ × ℂ), ∀ t,
      PSpace.Rep (γ t) ![(z t).2, 1, (z t).1] ∧
      eval ![(z t).2, 1, (z t).1] (form a) = 0 ∧
      fderiv ℂ (fun w : ℂ × ℂ => eval ![w.2, 1, w.1] (form a)) (z t) ≠ 0 := by
  let x : T → Fin 3 → ℂ := fun t => PSpace.normVec 1 (γ t)
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t =>
    (CP.regAt_normVec (k := .hol) (hc t)).continuousAt.comp (f := γ) (x := t)
      γ.continuous.continuousAt
  let z : C(T, ℂ × ℂ) :=
    ⟨fun t => (x t 2, x t 0), ((continuous_apply 2).comp cx).prodMk ((continuous_apply 0).comp cx)⟩
  refine ⟨z, fun t => ?_⟩
  have rep : PSpace.Rep (γ t) ![(z t).2, 1, (z t).1] := by
    have e : ![(z t).2, 1, (z t).1] = PSpace.normVec 1 (γ t) := by
      funext i
      fin_cases i
      · rfl
      · exact (hc t).normVec_self.symm
      · rfl
    rw [e]
    exact (hc t).rep
  have onCurve := (point_iff a (Sp.pt (RingHom.id ℂ)) rep).mp (ha t)
  rw [Sp.toRingHom_pt] at onCurve
  refine ⟨rep, onCurve, h.regular_off _ onCurve ?_⟩
  rintro ⟨i, e⟩
  apply hn t i
  have hv : v i = ![(z t).2, 1, (z t).1] := by
    rw [← e]
    funext j
    fin_cases j
    · rfl
    · exact h.affine i
    · rfl
  rwa [hv]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
