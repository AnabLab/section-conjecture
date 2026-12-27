import SectionConjecture.LogBound.PlaneAnchor.RayStrip
import SectionConjecture.LogBound.CurveAnchor.Ray
import SectionConjecture.LogBound.CurveAnchor.Segment

/-!
# Logarithms on a transverse strip with one turn

The ambient time is divided by the multiplier. Its logarithm is corrected
on the same branch at both marked rays and increases by one over the turn.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open scoped unitInterval

/-- Correct the logarithm by the reciprocal multiplier over the whole turn. -/
def turnLog (z δ : I × I → ℂ) (p : (I × I) × I) : ℂ :=
  z p.1 + (p.2 : ℝ) + CurveAnchor.offset 0 (δ p.1)⁻¹

/-- The corresponding transverse coordinate extends to the bottom. -/
def turnTime (t δ : I × I → ℂ) (p : (I × I) × I) : ℂ :=
  t p.1 * Puiseux.q (p.2 : ℝ) / δ p.1

variable {t z δ : I × I → ℂ} {v : I × I}

/-- The transverse coordinate is continuous even where the time vanishes. -/
theorem continuousAt_turnTime (ht : ContinuousAt t v) (hd : ContinuousAt δ v)
    (hn : δ v ≠ 0) (r : I) : ContinuousAt (turnTime t δ) (v, r) := by
  have hc : Continuous (fun p : (I × I) × I => ((p.2 : ℝ) : ℂ)) := by fun_prop
  exact ((ht.comp continuousAt_fst).mul (Puiseux.continuous_q.comp hc).continuousAt).div
    (hd.comp continuousAt_fst) hn

/-- Joint continuity at any punctured point in the logarithm window. -/
theorem continuousAt_turnLog (hz : ContinuousAt z v) (hd : ContinuousAt δ v)
    (hn : δ v ≠ 0) (hs : (δ v)⁻¹ ∈ Complex.slitPlane) (r : I) :
    ContinuousAt (turnLog z δ) (v, r) := by
  have h := CurveAnchor.offset_cont 0 (u := (δ v)⁻¹) (by simpa using hs)
  have hc : Continuous (fun p : (I × I) × I => ((p.2 : ℝ) : ℂ)) := by fun_prop
  have hi : ContinuousAt (fun p : (I × I) × I => (δ p.1)⁻¹) (v, r) :=
    (hd.comp continuousAt_fst).inv₀ hn
  exact ((hz.comp continuousAt_fst).add hc.continuousAt).add (h.comp_of_eq hi rfl)

/-- Exponentiation recovers the rotated coordinate divided by the multiplier. -/
theorem q_turnLog (hq : Puiseux.q (z v) = t v) (hn : δ v ≠ 0) (r : I) :
    Puiseux.q (turnLog z δ (v, r)) = t v * Puiseux.q (r : ℝ) / δ v := by
  dsimp only [turnLog]
  rw [Puiseux.q_add, Puiseux.q_add, CurveAnchor.q_offset _ (inv_ne_zero hn), hq, div_eq_mul_inv]

/-- One full turn changes the chosen logarithm by exactly one. -/
theorem turnLog_one (z δ : I × I → ℂ) (v : I × I) :
    turnLog z δ (v, 1) = turnLog z δ (v, 0) + 1 := by
  simp [turnLog, add_right_comm]

/-- Interpolate the two given ray logarithms without choosing a new branch. -/
def stripLog (a b : I → ℂ) (v : I × I) : ℂ :=
  CurveAnchor.blend v.1 (a v.2) (b v.2)

/-- Away from the bottom, the interpolated logarithm is continuous. -/
theorem continuousAt_stripLog {a b : I → ℂ} (ca : ContinuousOn a (Set.Ioi 0))
    (cb : ContinuousOn b (Set.Ioi 0)) (hv : 0 < v.2) : ContinuousAt (stripLog a b) v := by
  have ha : ContinuousAt a v.2 := ca.continuousAt (isOpen_Ioi.mem_nhds hv)
  have hb : ContinuousAt b v.2 := cb.continuousAt (isOpen_Ioi.mem_nhds hv)
  unfold stripLog CurveAnchor.blend
  fun_prop

/-- This is a logarithm of the time used by the strip construction. -/
theorem q_stripLog (a b : I → ℂ) (hv : 0 < v.2) :
    Puiseux.q (stripLog a b v) = stripTime a b v := by
  rw [stripTime, ite_eq_right hv.ne']
  rfl

/-- On the strip of two marked rays the only additional input is the local
multiplier. The identity holds for every angle of rotation. -/
theorem turnLog_strip {H U : Hall} {e : Edge H.A U.A} {x y : H.Pt}
    (a : MarkedRay U e x.toRingHom) (b : MarkedRay U e y.toRingHom)
    (hv : 0 < v.2) (hd : ContinuousAt δ v) (hn : δ v ≠ 0)
    (hs : (δ v)⁻¹ ∈ Complex.slitPlane) (r : I) :
    ContinuousAt (turnLog (stripLog a.ray.z b.ray.z) δ) (v, r) ∧
    Puiseux.q (turnLog (stripLog a.ray.z b.ray.z) δ (v, r)) =
      turnTime (stripTime a.ray.z b.ray.z) δ (v, r) := by
  have ca : ContinuousOn a.ray.z (Set.Ioi 0) :=
    a.runs.arg.mono fun _ hi => CurveAnchor.ray_ne a hi
  have cb : ContinuousOn b.ray.z (Set.Ioi 0) :=
    b.runs.arg.mono fun _ hi => CurveAnchor.ray_ne b hi
  exact ⟨continuousAt_turnLog (continuousAt_stripLog ca cb hv) hd hn hs r,
    q_turnLog (q_stripLog a.ray.z b.ray.z hv) hn r⟩

/-- At each end, the corrected strip logarithm starts at the exact ray logarithm
for the reciprocal of the same ambient coordinate. -/
theorem turnLog_ends {H U : Hall} {e : Edge H.A U.A} {x y : H.Pt}
    (a : MarkedRay U e x.toRingHom) (b : MarkedRay U e y.toRingHom)
    (d : e.A) {j : I} (ha : δ (0, j) = a.ray.point j d) (hb : δ (1, j) = b.ray.point j d) :
    turnLog (stripLog a.ray.z b.ray.z) δ ((0, j), 0) =
      CurveAnchor.rayLog a (fun i => (a.ray.point i d)⁻¹) 0 j ∧
    turnLog (stripLog a.ray.z b.ray.z) δ ((1, j), 0) =
      CurveAnchor.rayLog b (fun i => (b.ray.point i d)⁻¹) 0 j := by
  simp [turnLog, stripLog, CurveAnchor.rayLog, ha, hb]

end SectionConjecture.LogBound.PlaneAnchor.Transport
