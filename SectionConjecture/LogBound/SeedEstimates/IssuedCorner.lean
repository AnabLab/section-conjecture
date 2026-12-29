import SectionConjecture.LogBound.SeedEstimates.CapFoot
import SectionConjecture.LogBound.SeedEstimates.MixedPath
import SectionConjecture.LogBound.SeedEstimates.PaidRoom
import SectionConjecture.LogBound.SeedEstimates.StrictPoint
import SectionConjecture.LogBound.SeedEstimates.CapEvaluation
import SectionConjecture.LogBound.SeedEstimates.CuspWindow

/-!
# The price comparison on the same lifted disk as the arm comparison

The marking is the translation at the first vertex supplied by the
cap construction. Its translation is fixed before the angles and the
resulting estimate uses the original wire prices.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts LocalSplitting Specialize Polynomial CuspLine
open scoped Alphabet

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire L ℓ σ} (M : w.M.RoomLift w.U)
    (full : FullRoom M.r) (read : Reads M.r) (shift : w.M.G)
    (at_zero : w.M.F.push shift (w.γ 0).1 = M.marking) (room : w.Room)

/-- Neither angle affects a passive coordinate, including coordinates
given by convergent substitutions in the new variables. -/
theorem passive_eq (w : Wire L ℓ σ) (u v : Spin) (i : Fin w.U.g) :
    subPt w.s σ (w.palette u) (some i.succ) =
      subPt w.s σ (w.palette v) (some i.succ) := by
  have same (j : w.A) (hc : j ≠ w.s.ι none) (hs : j ≠ w.s.ι (some 0)) :
      w.palette u j = w.palette v j := by
    rw [← w.cusp] at hc
    rw [← w.sample] at hs
    simp [Wire.palette, Puiseux.tint, hc, hs]
  rw [subPt, subPt]
  split_ifs with hm
  · apply tsum_congr
    intro m
    by_cases ha : m ∈ (w.s.U (some i.succ)).support
    · rw [term, term, mon, mon]
      refine congrArg (_ * ·) (Finset.prod_congr rfl (fun j _ => ?_))
      by_cases hj : j ∈ w.s.new
      · rw [same j (fun h => w.s.new_ι _ w.fits.kept (h ▸ hj))
          (fun h => w.s.new_ι _ w.js (h ▸ hj))]
      simp [(w.s.U_supp _ hm _ ha).2.2 _ hj]
    have h : (w.s.U (some i.succ)).coeff m = 0 := not_not.mp ha
    simp [term, h]
  exact same _ (fun h => Option.some_ne_none _ (w.s.ι_inj _ _ hm w.fits.kept h))
    (fun h => i.succ_ne_zero (Option.some.inj (w.s.ι_inj _ _ hm w.js h)))

include full read at_zero room in
/-- An interior point and convergence on the very marking issued by
the cap, with a translation independent of the sample. -/
theorem at_mark (u : Spin) :
    Inside (w := w) M (subPt w.s σ (w.palette u)) ∧
    ∀ f, RunConv w.s σ (w.palette u) (M.marking f) := by
  obtain ⟨h, c⟩ := w.strict_point room u
  refine ⟨inside_of_depth M full read shift at_zero h, fun f => ?_⟩
  rw [← at_zero, Torsor.push_apply]
  exact c 0 _

variable {H : Hall} {R : Type} [CommRing R] [Algebra R[X] H.A]
    {ev : H.A →+* R} {C : Cage H} (hc : C.cusp)
    {ι : Type} {b : ι → H.A} {χ : R →+* ℂ} {K : Set (ι → ℂ)} {δ : ℝ}
    (D : DiskLift ev C b χ K δ) (face : w.S.A →+* H.A)

include full read at_zero room in
/-- Read the marking on any cap with the prescribed axis and constant passive
coordinates. This also applies to the initial ticket on that same cap. -/
theorem corner_on_ray {x θ : Circle} {s τ : ℂ}
    (angles : Source.AtAngles ℓ x θ s τ) (origin : w.M.q (w.U.u 0) = 0)
    (β : unitInterval → H.A →+* ℂ) (hβ : Continuous β) (clear : CuspLine.Clear C β τ)
    (axis : ∀ t : unitInterval, β t (face (w.U.u 0)) = (t : ℝ) * s)
    (pass : ∀ t (i : Fin w.U.g), β t (face (w.U.u i.succ)) = σ (w.M.q (w.U.u i.succ)) +
      subPt w.s σ (w.palette (pair x θ)) (some i.succ)) :
    let c := CuspLine.cap C hc ℓ.d hβ clear
    (∀ i, β 1 (face (w.U.u i)) = σ (w.M.q (w.U.u i)) +
      subPt w.s σ (w.palette (pair x θ)) (some i)) ∧
    (∀ t, Inside (w := w) M (displacement w
      (eval₂RingHom ((β t).comp face) (c.ray.point t (rooted C hc ℓ.d).t)))) ∧
    ∀ f, RunConv w.s σ (w.palette (pair x θ)) (M.marking f) := by
  intro c
  obtain ⟨h, run⟩ := at_mark M full read shift at_zero room (pair x θ)
  have pow (t : unitInterval) : c.ray.point t (rooted C hc ℓ.d).t ^ ℓ.d.val =
      (t : ℝ) * subPt w.s σ (w.palette (pair x θ)) none ^ ℓ.d.val := by
    rw [← angles.root w, Puiseux.q_div_pow]
    dsimp only [c, CuspLine.cap, Edge.RootDiagram.load, rooted, Edge.hub]
    rw [Edge.RootDiagram.cap_u, Edge.RootDiagram.pulse_pow]
    exact radial_time C hc clear t
  obtain ⟨coords, inside⟩ := h.on_ray (fun t => (β t).comp face)
    (fun t => c.ray.point t (rooted C hc ℓ.d).t) pow (fun t => by
      rw [RingHom.comp_apply, axis, origin, map_zero, zero_add, sample_value, ← angles.1]) pass
  exact ⟨coords, inside, run⟩

include full read at_zero room in
/-- Read the sample in the adapted coordinates. Only the original
passive endpoint equations remain, on the zero section of the chart.
The root winds on the same branch that supplies the arm projections. -/
theorem issued_corner {x θ : Circle} {s τ : ℂ}
    (angles : Source.AtAngles ℓ x θ s τ) (hs : ‖s‖ ≤ δ) (hτ : ‖Puiseux.q τ‖ ≤ δ)
    (axis : face (w.U.u 0) = algebraMap R[X] H.A X)
    (origin : w.M.q (w.U.u 0) = 0)
    (p : Fin w.U.g → R) (u : Spin)
    (pass : ∀ i : Fin w.U.g, face (w.U.u i.succ) = algebraMap R[X] H.A (Polynomial.C (p i)))
    (mark : ∀ i : Fin w.U.g, χ (p i) = σ (w.M.q (w.U.u i.succ)) +
      subPt w.s σ (w.palette u) (some i.succ)) :
    let β := D.along s
    let c := D.path hc ℓ.d hs hτ
    (∀ i, β 1 (face (w.U.u i)) = σ (w.M.q (w.U.u i)) +
      subPt w.s σ (w.palette (pair x θ)) (some i)) ∧
    (∀ t, Inside (w := w) M (displacement w
      (eval₂RingHom ((β t).comp face) (c.ray.point t (rooted C hc ℓ.d).t)))) ∧
    ∀ f, RunConv w.s σ (w.palette (pair x θ)) (M.marking f) := by
  intro β c
  have small (t : unitInterval) : ‖(t : ℝ) * s‖ ≤ δ :=
    (Transit.radial_size s t).trans hs
  have ha (t : unitInterval) (P : R[X]) : β t (algebraMap R[X] H.A P) =
      eval₂ χ ((t : ℝ) * s) P := D.coord _ (small t) P
  refine corner_on_ray M full read shift at_zero room hc face angles origin β
    (D.along_continuous hs) (D.clear hs hτ) ?_ ?_
  · intro t
    rw [axis, ha, eval₂_X]
  · intro t i
    rw [pass, ha, eval₂_C, mark, passive_eq w u (pair x θ)]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
