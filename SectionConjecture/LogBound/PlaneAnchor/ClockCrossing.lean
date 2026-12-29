import SectionConjecture.LogBound.PlaneAnchor.SmoothClock
import SectionConjecture.LogBound.PlaneAnchor.NeckTests
import SectionConjecture.LogBound.PlaneAnchor.JointCylinders
import SectionConjecture.LogBound.PlaneAnchor.CentralCylinder

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open scoped unitInterval

/-- C2.5 and C2.16 of #2721, trperiod, Lemma `lem:gen`. Cut the path at
the middle circle and let each half come to rest there. The pinched
coordinates are the precise parameters of the two normalized branches. -/
theorem clock_crossing :
    ∃ (lo : Path ((0 : I), (1 : Circle)) (waistTime, (1 : Circle)))
      (hi : Path (waistTime, (1 : Circle)) ((1 : I), (1 : Circle))),
      (lo.trans hi).Homotopic (crossing (.const I 1)) ∧
      ∀ (a b : ℂ) (t : I),
        Node.cone a b (lo t) = (a * Clock.param (1 - (t : ℝ)), 0) ∧
        Node.cone a b (hi t) = (0, b * Clock.param (t : ℝ)) := by
  have hc : Continuous Clock.param := Clock.smooth.continuous
  let loI : Path (0 : I) waistTime :=
    { toFun := fun t => ⟨(1 - Clock.param (1 - (t : ℝ))) / 2,
        by linarith [(Clock.mem (1 - (t : ℝ))).2], by linarith [(Clock.mem (1 - (t : ℝ))).1]⟩
      continuous_toFun := by fun_prop
      source' := by ext; simp
      target' := by ext; simp [waistTime] }
  let hiI : Path waistTime (1 : I) :=
    { toFun := fun t => ⟨(1 + Clock.param (t : ℝ)) / 2,
        by linarith [(Clock.mem (t : ℝ)).1], by linarith [(Clock.mem (t : ℝ)).2]⟩
      continuous_toFun := by fun_prop
      source' := by ext; simp [waistTime]
      target' := by ext; simp }
  let g : C(I, I × Circle) := ⟨fun s => (s, 1), by fun_prop⟩
  refine ⟨loI.map g.continuous, hiI.map g.continuous, ?_, fun a b t => ⟨?_, ?_⟩⟩
  · rw [← Path.map_trans]
    let P := loI.trans hiI
    have he : P.map g.continuous =
        (crossing (.const I 1)).reparam P P.continuous P.source P.target := by
      ext t <;> rfl
    exact (he ▸ ⟨Path.Homotopy.reparam _ P P.continuous P.source P.target⟩ :
      (crossing (.const I 1)).Homotopic (P.map g.continuous)).symm
  · have h : max (1 - 2 * ((1 - Clock.param (1 - (t : ℝ))) / 2)) 0 = Clock.param (1 - t) := by
      rw [show 1 - 2 * ((1 - Clock.param (1 - (t : ℝ))) / 2) = Clock.param (1 - t) by ring]
      exact max_eq_left (Clock.mem _).1
    have h' : max (2 * ((1 - Clock.param (1 - (t : ℝ))) / 2) - 1) 0 = 0 := by
      apply max_eq_right
      linarith [(Clock.mem (1 - (t : ℝ))).1]
    simp [Node.cone, g, loI, h, h']
  · have h : max (2 * ((1 + Clock.param (t : ℝ)) / 2) - 1) 0 = Clock.param t := by
      rw [show 2 * ((1 + Clock.param (t : ℝ)) / 2) - 1 = Clock.param t by ring]
      exact max_eq_left (Clock.mem _).1
    have h' : max (1 - 2 * ((1 + Clock.param (t : ℝ)) / 2)) 0 = 0 := by
      apply max_eq_right
      linarith [(Clock.mem (t : ℝ)).1]
    simp [Node.cone, g, hiI, h, h']

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
