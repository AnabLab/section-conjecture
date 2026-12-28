import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspLine

open OAI.AlgebraicGeometry.ZilberPink Tangent
open scoped unitInterval

/-- A second run with the same logarithm as a ray off the divisor
for positive time has the same transverse coordinate everywhere. -/
theorem same_coordinate {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {a b : Ray E.A} {x y : R →+* ℂ} {u v : W →+* ℂ}
    (h : E.Runs a x u) (k : E.Runs b y v)
    (log : ∀ t, a.z t = b.z t) (away : ∀ t : I, t ≠ 0 → b.point t E.t ≠ 0) (t : I) :
    a.point t E.t = b.point t E.t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [h.start, k.start, RingHom.comp_apply, RingHom.comp_apply, E.zero, map_zero, map_zero]
  have ne : ∀ i ∈ Set.Ici t, b.point i E.t ≠ 0 := fun i hi =>
    away i (unitInterval.pos_iff_ne_zero.mp ((unitInterval.pos_iff_ne_zero.mpr ht).trans_le hi))
  have one : ∀ i ∈ Set.Ici t, a.point i E.t ≠ 0 → a.point i E.t / b.point i E.t = 1 :=
    fun i hi h0 => by rw [div_eq_one_iff_eq (ne i hi), ← h.exp i h0, log i, k.exp i (ne i hi)]
  have maps : Set.MapsTo (fun i => a.point i E.t / b.point i E.t) (Set.Ici t) {0, 1} :=
    fun i hi => (eq_or_ne (a.point i E.t) 0).imp (fun h0 => by simp [h0]) (one i hi)
  have cont : ContinuousOn (fun i => a.point i E.t / b.point i E.t) (Set.Ici t) :=
    (continuous_points.mp h.cont E.t).continuousOn.div
      (continuous_points.mp k.cont E.t).continuousOn ne
  have fin : a.point 1 E.t ≠ 0 := by
    rw [h.finish]
    exact (E.loc_unit.map u).ne_zero
  have eq := isPreconnected_Ici.constant_of_mapsTo (Set.toFinite _).isDiscrete cont maps
    Set.self_mem_Ici (Set.mem_Ici.mpr unitInterval.le_one')
  rw [← div_eq_one_iff_eq (ne t Set.self_mem_Ici)]
  exact eq.trans (one 1 (Set.mem_Ici.mpr unitInterval.le_one') fin)

end SectionConjecture.LogBound.SeedEstimates.CuspLine
