import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspLine

open OAI.AlgebraicGeometry.ZilberPink Tangent
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped unitInterval

/-- A continuous determination of the logarithm for all positive
times rules out any additional zero of the transverse coordinate. -/
theorem ray_nonzero {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {a : Ray E.A} {x : R →+* ℂ} {u : W →+* ℂ}
    (h : E.Runs a x u) (log : ContinuousOn a.z {t : I | t ≠ 0}) (t : I) (ht : t ≠ 0) :
    a.point t E.t ≠ 0 := by
  let S := Set.Ici t
  have sub : S ⊆ {i : I | i ≠ 0} := fun _ hi eq =>
    ht (le_antisymm (le_trans hi eq.le) bot_le)
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let f (i : S) := a.point i E.t
  let g (i : S) := Puiseux.q (a.z i)
  have cf : Continuous f := (continuous_points.mp h.cont E.t).comp continuous_subtype_val
  have cg : Continuous g := Puiseux.continuous_q.comp (continuousOn_iff_continuous_domRestrict.mp
    (log.mono sub))
  have cover : Set.univ ⊆ {i | f i = 0} ∪ {i | g i = f i} := by
    intro i _
    exact or_iff_not_imp_left.mpr (fun hi => h.exp i hi)
  intro zero
  obtain ⟨i, _, hi, eq⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    (isClosed_eq cf continuous_const) (isClosed_eq cg cf) cover
    ⟨⟨t, show t ≤ t from le_rfl⟩, trivial, zero⟩
    ⟨⟨1, show t ≤ (1 : I) from t.property.2⟩, trivial,
      h.exp 1 (by rw [h.finish]; exact (E.loc_unit.map u).ne_zero)⟩
  exact Puiseux.q_ne (a.z i) ((show g i = f i from eq).trans hi)

end SectionConjecture.LogBound.SeedEstimates.CuspLine
