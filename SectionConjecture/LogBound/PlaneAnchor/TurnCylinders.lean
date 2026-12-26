import SectionConjecture.LogBound.PlaneAnchor.GraphSweeps
import SectionConjecture.LogBound.PlaneAnchor.GraphChange
import SectionConjecture.LogBound.PlaneAnchor.NeckMatrix

/-!
# Turning the marked cylinders

A lifted turn supplies a family of closed cylinders. Its final chart is
the initial chart composed with a twist through angle 2πs at latitude s.
This determines the actual sweeps of the crossings and of the waist loops.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {B X O Y G : Type} [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace Y] [TopologicalSpace (Option G)]
    {π : X → B} {β : I → B} {f : Y → X} {near : C(O, Y)}
    {neck : C(Option G × I × Circle, Y)}

/-- Tracks at the ends are well-defined given a moving exterior with
injective reference inclusion. Only values on that exterior matter. -/
theorem exterior_tracks (f : Y → X) (hi : Function.Injective near) (M : C(I × O, X)) :
    ∃ tr : Y → I → X, ∀ t o, M (t, o) = tr (near o) t := by
  exact ⟨fun y t => Function.extend near (fun a => M (t, a)) f y,
    fun t o => (hi.extend_apply (fun a => M (t, a)) f o).symm⟩

/-- Moving chart at one edge. The last identity uses the orientation of
`Cylinder.turn`, with rotation positive from the lower to the upper seam. -/
structure Moving (π : X → B) (β : I → B) (f : Y → X)
    (neck : C(Option G × I × Circle, Y)) (e : Option G) where
  chart : C(I × I × Circle, X)
  projects : ∀ r p, π (chart (r, p)) = β r
  start : ∀ p, chart (0, p) = f (neck (e, p))
  finish : ∀ s z, chart (1, s, z) =
    f (neck (e, s, Circle.exp (2 * Real.pi * (s : ℝ)) * z))

/-- One additional turn distributed along a given angular path. -/
def twisted (z : C(I, Circle)) : Path ((0 : I), z 0) ((1 : I), z 1) :=
  ⟨⟨fun s => (s, z s * Circle.exp (2 * Real.pi * (s : ℝ))), by fun_prop⟩,
    by simp, by simp⟩

namespace Moving

variable {e : Option G} (M : Moving π β f neck e)

/-- A crossing sweep with the same endpoint tracks as the exterior paths. -/
theorem sweep_crossing (z : C(I, Circle)) (track : Y → I → X)
    (lo : ∀ t, M.chart (t, 0, z 0) = track (neck (e, 0, z 0)) t)
    (hi : ∀ t, M.chart (t, 1, z 1) = track (neck (e, 1, z 1)) t) :
    Sweeps π β f ((crossing z).map (collar neck e).continuous)
      ((twisted z).map (collar neck e).continuous)
      (track (collar neck e (0, z 0))) (track (collar neck e (1, z 1))) := by
  refine ⟨⟨fun p => M.chart (p.1, p.2, z p.2), by fun_prop⟩, fun t s => M.projects t _,
    fun s => M.start _, ?_, lo, hi⟩
  intro s
  change M.chart (1, s, z s) = f (neck (e, s, z s * Circle.exp (2 * Real.pi * (s : ℝ))))
  rw [M.finish, mul_comm (z s)]

/-- The same rotation also describes the gain on all closed cochains. -/
theorem crossing_adds {A : Type} [AddCommGroup A] (e : Option G) (z : C(I, Circle))
    (t : I) (k : C(Option G × Circle, Y)) (hk : ∀ i d, k (i, d) = neck (i, t, d))
    {d : Circle} (u : Path d d)
    (hu : ∀ r : I, u r = d * Circle.exp (2 * Real.pi * (r : ℝ))) :
    AddsLoop A ((crossing z).map (collar neck e).continuous)
      ((twisted z).map (collar neck e).continuous)
      ((u.map (waistIn e).continuous).map k.continuous) :=
  addsLoop_twist e (crossing z) (twisted z) z ⟨Subtype.val, continuous_subtype_val⟩ rfl rfl
    (fun _ => rfl) (fun _ => rfl) t k hk u hu

include M in
/-- Transporting a waist rotates its starting point. Its reading on
every class of the initial fibre remains the same. -/
theorem sweep_waist (t : I) {d : Circle} (u : Path d d)
    (hu : ∀ r : I, u r = d * Circle.exp (2 * Real.pi * (r : ℝ))) :
    ∃ y : Y, ∃ q : Path y y, ∃ l : I → X,
      Sweeps π β f (latitude neck e t u) q l l ∧
        ∀ A : Type, ∀ [AddCommGroup A], ∀ v : cohom A Y 1,
          loopValue q v = loopValue (latitude neck e t u) v := by
  let h := Circle.exp (2 * Real.pi * (t : ℝ))
  let w : Path (h * d) (h * d) := u.map (continuous_const.mul continuous_id :
    Continuous (fun z : Circle => h * z))
  let q := latitude neck e t w
  refine ⟨_, q, fun r => M.chart (r, t, d), ?_, ?_⟩
  · refine ⟨⟨fun p => M.chart (p.1, t, u p.2), by fun_prop⟩, fun r s => M.projects r _,
      fun s => M.start _, fun s => M.finish t (u s), ?_, ?_⟩
    · intro r
      change M.chart (r, t, u 0) = _
      rw [u.source]
    · intro r
      change M.chart (r, t, u 1) = _
      rw [u.target]
  · intro A _ v
    let k : C(Option G × Circle, Y) := ⟨fun r => neck (r.1, t, r.2), by fun_prop⟩
    rw [latitude_read t k (fun _ _ => rfl) e u]
    apply angular_reading e t t k (fun _ _ => rfl) q (h * d) _ u hu v
    intro r
    change neck (e, t, h * u r) = _
    rw [hu, mul_assoc h]

end Moving
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
