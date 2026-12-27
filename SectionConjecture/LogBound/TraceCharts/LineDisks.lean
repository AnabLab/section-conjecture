import OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets.DiskBranches
import SectionConjecture.LogBound.TraceCharts.LineJets

/-!
# Line sheets through every complex point of a torsor

Trmark 463–472. A torsor over the punctured line is finite étale over it, so over every disk
of the line coordinate that misses the holes, its complex points with a fixed base form
holomorphic sheets (openai/math's `EtalePackets.branches`). The sheet through a complex point
`x` is a `LineSheet` (`exists_lineSheet`): it is holomorphic on the disk of radius `r` about
`x(w)`, keeps the base of `x`, and has line coordinate `x(w) + t`. Every bound on the complex
points with that base over the disk bounds the frame functions along it. This is what the
line-jet bound (`LineSheet.norm_coeff_cut_le`) and the step bound need at actual complex points.

The base points of the line are `PuncturedLineData.ptHom` (`linePoint`), which are holomorphic
in the line coordinate off the holes (`analyticOnNhd_linePoint`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Metric Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds

variable {A G : Type} [CommRing A] [Group G] (D : PuncturedLineData A) (F : Torsor D.B G)

open Classical in
/-- The base point of the line through `x` at the line coordinate `z`: the base of `x` and
`w = z`. Off the holes this is `D.ptHom`; at the holes (unused) it is the base point of `x`. -/
def linePoint (x : F →+* ℂ) (z : ℂ) : D.B →+* ℂ :=
  if h : ∀ i ∈ D.holes, IsUnit (z - (x.comp (Jet.origin D F)) i) then
    D.ptHom (x.comp (Jet.origin D F)) z h
  else x.comp (algebraMap D.B F)

variable {D F}

theorem linePoint_eq (x : F →+* ℂ) {z : ℂ}
    (h : ∀ i ∈ D.holes, IsUnit (z - (x.comp (Jet.origin D F)) i)) :
    linePoint D F x z = D.ptHom (x.comp (Jet.origin D F)) z h := by
  rw [linePoint, dite_eq_left_of_eq_true (eq_true h)]

/-- Off the holes of `x`, the line coordinate `z` is a valid point of the punctured line. -/
theorem isUnit_of_mem_ball (x : F →+* ℂ) {r : ℝ}
    (hholes : ∀ i ∈ D.holes, r ≤ ‖x (Jet.coord D F) - x (Jet.origin D F i)‖) {z : ℂ}
    (hz : z ∈ ball (x (Jet.coord D F)) r) :
    ∀ i ∈ D.holes, IsUnit (z - (x.comp (Jet.origin D F)) i) := by
  intro i hi
  rw [isUnit_iff_ne_zero, sub_ne_zero, RingHom.comp_apply]
  rintro rfl
  rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz
  exact absurd (hholes i hi) (not_le.mpr hz)

/-- The base point of `x` is the base point of its line at `x(w)`. -/
theorem linePoint_self (x : F →+* ℂ) :
    linePoint D F x (x (Jet.coord D F)) = x.comp (algebraMap D.B F) := by
  have h : ∀ i ∈ D.holes, IsUnit (x (Jet.coord D F) - (x.comp (Jet.origin D F)) i) := by
    intro i hi
    have := (D.w_clear i hi).map (x.comp (algebraMap D.B F))
    simpa [Jet.coord, Jet.origin] using this
  rw [linePoint_eq x h]
  apply D.hom_ext
  · intro a
    simp [Jet.origin]
  · simp [Jet.coord]

/-- **The base points are holomorphic** in the line coordinate off the holes. -/
theorem analyticOnNhd_linePoint (x : F →+* ℂ) {r : ℝ}
    (hholes : ∀ i ∈ D.holes, r ≤ ‖x (Jet.coord D F) - x (Jet.origin D F i)‖) (s : D.B) :
    AnalyticOnNhd ℂ (fun z => linePoint D F x z s) (ball (x (Jet.coord D F)) r) := by
  set y := x.comp (Jet.origin D F)
  obtain ⟨n, f, hf⟩ := IsLocalization.Away.surj D.divisor s
  have heq (z : ℂ) (hz : z ∈ ball (x (Jet.coord D F)) r) :
      linePoint D F x z s = f.eval₂ y z / (D.divisor.eval₂ y z) ^ n := by
    have hu := isUnit_of_mem_ball x hholes hz
    have hne : D.divisor.eval₂ y z ≠ 0 := ((D.divisor_unit_iff y z).mpr hu).ne_zero
    rw [linePoint_eq x hu, eq_div_iff (pow_ne_zero _ hne)]
    have h := congrArg (D.ptHom y z hu) hf
    rwa [map_mul, map_pow, D.ptHom_poly, D.ptHom_poly] at h
  intro z hz
  have hp (g : Polynomial A) : AnalyticAt ℂ (fun z' => g.eval₂ y z') z := by
    simp only [← Polynomial.eval_map]
    exact AnalyticOnNhd.eval_polynomial (g.map y) z trivial
  have hne : D.divisor.eval₂ y z ≠ 0 :=
    ((D.divisor_unit_iff y z).mpr (isUnit_of_mem_ball x hholes hz)).ne_zero
  refine ((hp f).div ((hp _).pow n) (pow_ne_zero _ hne)).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with z' hz'
  exact (heq z' hz').symm

/-- **The line sheet through a complex point.** Let the disk of radius `r` about `x(w)` miss the
holes of `x`. Then a holomorphic family of complex points `s t` on `‖t‖ < r` passes through `x`,
keeps the base of `x`, and has line coordinate `x(w) + t`. -/
theorem exists_lineSheet [IsDomain A] (x : F →+* ℂ) {r : ℝ} (hr : 0 < r)
    (hholes : ∀ i ∈ D.holes, r ≤ ‖x (Jet.coord D F) - x (Jet.origin D F i)‖) :
    ∃ s : ℂ → F →+* ℂ, LineSheet D F x s ∧
      (∀ a, DifferentiableOn ℂ (fun t => s t a) (ball 0 r)) ∧
      ∀ t ∈ ball (0 : ℂ) r, (∀ a : A, s t (Jet.origin D F a) = x (Jet.origin D F a)) ∧
        s t (Jet.coord D F) = x (Jet.coord D F) + t := by
  set c := x (Jet.coord D F)
  let P : (Unit → ℂ) → D.B →+* ℂ := fun z => linePoint D F x (z ())
  have hball (z : Unit → ℂ) (hz : z ∈ ball (fun _ => c) r) : z () ∈ ball c r := by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    exact (norm_le_pi_norm (z - fun _ => c) ()).trans_lt hz
  have hline (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) : (fun _ : Unit => c + t) ∈ ball (fun _ => c) r := by
    have he : (fun _ : Unit => c + t) - (fun _ => c) = fun _ => t := by
      ext
      simp
    rw [mem_ball, dist_eq_norm, sub_zero] at ht
    rw [mem_ball, dist_eq_norm, he, pi_norm_const]
    exact ht
  have hP (s : D.B) : AnalyticOnNhd ℂ (fun z => P z s) (ball (fun _ => c) r) := by
    intro z hz
    have he : AnalyticAt ℂ (fun z : Unit → ℂ => z ()) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ) ()).analyticAt z
    exact AnalyticAt.comp (g := fun w => linePoint D F x w s) (f := fun z : Unit → ℂ => z ())
      (analyticOnNhd_linePoint x hholes s (z ()) (hball z hz)) he
  obtain ⟨b, hb, hl, -⟩ := EtalePackets.branches F.A ⟨fun _ => c, mem_ball_self hr⟩ isOpen_ball
    (convex_ball _ r) P hP
  have hx : ∀ s, x (algebraMap D.B F s) = P (fun _ => c) s := fun s => by
    simp only [P, c, linePoint_self]
    rfl
  obtain ⟨i, -, hi⟩ := (hl _ (mem_ball_self hr)).surjOn hx
  have habove (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) (s : D.B) :
      b i (fun _ => c + t) (algebraMap D.B F s) = linePoint D F x (c + t) s :=
    (hl _ (hline t ht)).mapsTo (Set.mem_univ i) s
  have hu (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) := isUnit_of_mem_ball x hholes (hball _ (hline t ht))
  have hbase (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) (a : A) :
      b i (fun _ => c + t) (Jet.origin D F a) = x (Jet.origin D F a) := by
    have h := habove t ht (algebraMap A D.B a)
    rw [linePoint_eq x (hu t ht), D.ptHom_base] at h
    exact h
  have hcoord (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
      b i (fun _ => c + t) (Jet.coord D F) = c + t := by
    have h := habove t ht D.w
    rw [linePoint_eq x (hu t ht), D.ptHom_w] at h
    exact h
  have han (a : F) (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
      AnalyticAt ℂ (fun t => b i (fun _ => c + t) a) t := by
    have hl' : AnalyticAt ℂ (fun t : ℂ => (fun _ : Unit => c + t)) t :=
      analyticAt_pi_iff.mpr fun _ => by fun_prop
    exact (hb i a _ (hline t ht)).comp hl'
  refine ⟨fun t => b i (fun _ => c + t), ⟨fun a => han a 0 (mem_ball_self hr), fun a => ?_,
    fun a => ?_, ?_⟩, fun a t ht => (han a t ht).differentiableAt.differentiableWithinAt,
    fun t ht => ⟨hbase t ht, hcoord t ht⟩⟩
  · simp only [add_zero]
    exact DFunLike.congr_fun hi a
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with t ht
    exact hbase t ht a
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with t ht
    exact hcoord t ht

end
end SectionConjecture.LogBound.TraceCharts
