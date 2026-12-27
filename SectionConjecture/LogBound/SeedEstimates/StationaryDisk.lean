import SectionConjecture.LogBound.SeedEstimates.DiskArms
import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.CuspRays

/-!
# Starting mark on the stationary fibre

Trmark 155–174 and 187–220. Choose one nonzero transverse value for
all the arms, within the disk and the comparison radius. The marked
endpoint on the corrected ray is the one above the chart projection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix GeneratingLine
open Polynomial Filter Topology Metric

/-- Simultaneous version of the open-face argument in OAI's
`Arc.exists_base`, with one turn for the tuple and a prescribed bound. -/
theorem stationary_lifts (O : VariationTuple) {r : ℝ} (hr : 0 < r) :
    ∃ τ : ℂ, ‖Puiseux.q τ‖ ≤ r ∧ Nonempty (O.RayLift (RingHom.id ℂ) 0 τ) := by
  have good : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, splice (O.a j).b z ∈ (O.B j).good := by
    refine eventually_all.mpr fun j => ?_
    exact ((O.B j).isOpen_good.preimage
      (continuous_splice (b := fun _ => (O.a j).b) continuous_const continuous_id)).mem_nhds
        (((O.B j).good_face _).mp ((O.B j).face.good_coord (O.a j).base))
  obtain ⟨ρ, pos, safe⟩ := Metric.nhds_basis_closedBall.mem_iff.mp good
  obtain ⟨τ, eq⟩ := q_surj (Complex.ofReal_ne_zero.mpr (lt_min hr pos).ne')
  have hq : ‖Puiseux.q τ‖ = min r ρ := by
    rw [eq, Complex.norm_real, Real.norm_of_nonneg (lt_min hr pos).le]
  refine ⟨τ, hq.trans_le (min_le_left ..), ⟨fun j => ?_⟩⟩
  have line (i) : (O.a j).line (RingHom.id ℂ) 0 i = (O.a j).b := by
    simp [Arc.line]
  have clear : (O.B j).Clear ((O.a j).line (RingHom.id ℂ) 0) τ := by
    intro i
    rw [line]
    refine safe (a := (i : ℝ) * Puiseux.q τ) ?_ j
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg i.property.1, hq]
    exact (mul_le_of_le_one_left (lt_min hr pos).le i.property.2).trans (min_le_right ..)
  have ht : splice ((O.a j).line (RingHom.id ℂ) 0 1) (Puiseux.q τ) ∈ (O.B j).open.good :=
    ((O.B j).good_open _).mpr ⟨by simpa using clear 1, Puiseux.q_ne τ⟩
  have lift := (O.U j).surjective ((O.B j).open.point _ ht)
  exact ⟨(O.a j).base, rfl, clear, lift.choose, by rw [lift.choose_spec, (O.B j).open.coord_point]⟩

variable {n : Type} [Fintype n] [DecidableEq n] {F : SeedFamily n} {a₁ a₂ : Arc F.B}
    {L : IntermediateField ℚ ℂ} {c v : Option F.ι ⊕ Option F.ι → L}
    {Q : Formula c v} {J : Hall} {C : Cage J} {hF : L ≤ J.E}
    {b : Option F.ι ⊕ Option F.ι → J.A} {D : Projections F.B C Q b hF}
    {hc : C.cusp} {R : Type} [CommRing R] [Algebra R[X] J.A] {ev : J.A →+* R}
    {K : Set ((Option F.ι ⊕ Option F.ι) → ℂ)} {δ r : ℝ} {d : ℕ+}

local notation "O" => VariationTuple.join (F.limb a₁) (F.limb a₂)

/-- The stationary mark is chosen before the moved centre and both
angles. Its two projections have the required source locations. -/
theorem DiskArms.start (A : DiskArms a₁ a₂ D hc ev K r δ d) (hr : 0 < r)
    (hδ : 0 < δ) {χ : R →+* ℂ} (U : CuspLine.DiskLift ev C b χ K δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (base slope : ∀ j, ((O).t j).ι → R)
    (hb : ∀ j i, b (side a₁ a₂ j (some i)) = algebraMap R[X] J.A
      (Polynomial.C (base j i) + X * Polynomial.C (slope j i)))
    (hbase : ∀ j i, χ (base j i) = ((O).a j).b i)
    (hslope : ∀ j i, χ (slope j i) = ((O).a j).slope i) :
    ∃ (τ : ℂ) (f : (O).RayLift (RingHom.id ℂ) 0 τ)
      (hs : ‖(0 : ℂ)‖ ≤ δ) (hτ : ‖Puiseux.q τ‖ ≤ δ),
      let h := U.path hc d hs hτ
      ‖Puiseux.q τ‖ ≤ r ∧ Clear f (onRay A.A h.ray) r ∧
      AlongCap (CuspLine.rooted C hc d) f (onRay A.A h.ray) (Puiseux.q τ) h.x h.ray
        (fun j => (A.A j).sq) d ∧
      ∃ (y : C.W.Mark) (p : End f (onRay A.A h.ray) (Puiseux.q τ)),
        h.u.comp (CuspLine.projection C hc d) = (C.W.loc y).toRingHom ∧
        p.mark = across a₁ a₂ D.left D.right y := by
  obtain ⟨τ, h, ⟨f⟩⟩ := stationary_lifts (O) (lt_min hr hδ)
  obtain ⟨hz, hτ⟩ := le_min_iff.mp h
  have hs : ‖(0 : ℂ)‖ ≤ δ := by simpa using hδ.le
  obtain ⟨clear, cap, mark⟩ := A.read U f hs hτ hz fixed base slope hb hbase hslope
  obtain ⟨y, hy⟩ := cap_mark C hc d (U.along_continuous hs) (U.clear hs hτ) (by
    intro t
    have eq : U.along 0 t = χ.comp ev := by simp [CuspLine.DiskLift.along, U.zero]
    rw [eq, fixed])
  obtain ⟨p, hp⟩ := mark y hy
  exact ⟨τ, f, hs, hτ, hz, clear, cap, y, p, hy, hp⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
