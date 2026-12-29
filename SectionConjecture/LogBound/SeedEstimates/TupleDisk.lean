import SectionConjecture.LogBound.SeedEstimates.AnchorDisks
import SectionConjecture.LogBound.SeedEstimates.StationaryDisk
import SectionConjecture.LogBound.SeedEstimates.TupleCaps

/-!
# A disk shared by the occurrence projections

Trmark 155–174 and 187–220. The equations for the base and slope
are read on the same étale chart as the cap. The stationary mark and
all endpoints use the same projection functions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix GeneratingLine
open CuspLine (cap rooted projection passive DiskLift)
open Polynomial Filter Topology
open scoped unitInterval

variable {O : VariationTuple} {J : Hall} {C : Cage J}
    (b : TupleIndex O → J.A) (f : ∀ j, Pass C.W (O.U j)) (hc : C.cusp)
    {R : Type} [CommRing R] [Algebra R[X] J.A] (ev : J.A →+* R)

/-- The projection squares are kept for the frame calculation
after the lift to the marked endpoint. -/
structure TupleDisk (K : Set (TupleIndex O → ℂ)) (r δ : ℝ) (d : ℕ+) where
  A : ∀ j, Arm (rooted C hc d) (O.B j) d
  maps : ∀ j, (projection C hc d).comp (f j).ψ = (A j).sq.openMap
  read : ∀ {χ : R →+* ℂ} (B : DiskLift ev C b χ K δ)
    {φ s τ} (g : O.RayLift φ s τ) (hs : ‖s‖ ≤ δ) (hτ : ‖Puiseux.q τ‖ ≤ δ),
    ‖Puiseux.q τ‖ ≤ r →
    (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ →
    ∀ (base slope : ∀ j, (O.t j).ι → R),
      (∀ j i, b ⟨j,some i⟩ = algebraMap R[X] J.A
        (Polynomial.C (base j i) + X * Polynomial.C (slope j i))) →
      (∀ j i, χ (base j i) = φ ((O.a j).b i)) →
      (∀ j i, χ (slope j i) = φ ((O.a j).slope i)) →
      let h := B.path hc d hs hτ
      Clear g (onRay A h.ray) r ∧
      AlongCap (rooted C hc d) g (onRay A h.ray) (Puiseux.q τ) h.x h.ray
        (fun j => (A j).sq) d ∧
      ∀ y : C.W.Mark, h.u.comp (projection C hc d) = (C.W.loc y).toRingHom →
      ∃ endpt : End g (onRay A h.ray) (Puiseux.q τ),
        endpt.mark = projected O f y


variable {b f hc ev} {K : Set (TupleIndex O → ℂ)} {δ r : ℝ} {d : ℕ+}

/-- The stationary mark is chosen before the moved centre and both
angles. Its projections have the required source locations. -/
theorem TupleDisk.start (A : TupleDisk b f hc ev K r δ d) (hr : 0 < r)
    (hδ : 0 < δ) {χ : R →+* ℂ} (U : CuspLine.DiskLift ev C b χ K δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (base slope : ∀ j, (O.t j).ι → R)
    (hb : ∀ j i, b ⟨j,some i⟩ = algebraMap R[X] J.A
      (Polynomial.C (base j i) + X * Polynomial.C (slope j i)))
    (hbase : ∀ j i, χ (base j i) = (O.a j).b i)
    (hslope : ∀ j i, χ (slope j i) = (O.a j).slope i) :
    ∃ (τ : ℂ) (g : O.RayLift (RingHom.id ℂ) 0 τ)
      (hs : ‖(0 : ℂ)‖ ≤ δ) (hτ : ‖Puiseux.q τ‖ ≤ δ),
      let h := U.path hc d hs hτ
      ‖Puiseux.q τ‖ ≤ r ∧ Clear g (onRay A.A h.ray) r ∧
      AlongCap (CuspLine.rooted C hc d) g (onRay A.A h.ray) (Puiseux.q τ) h.x h.ray
        (fun j => (A.A j).sq) d ∧
      ∃ (y : C.W.Mark) (p : End g (onRay A.A h.ray) (Puiseux.q τ)),
        h.u.comp (CuspLine.projection C hc d) = (C.W.loc y).toRingHom ∧
        p.mark = projected O f y := by
  obtain ⟨τ, h, ⟨g⟩⟩ := stationary_lifts O (lt_min hr hδ)
  obtain ⟨hz, hτ⟩ := le_min_iff.mp h
  have hs : ‖(0 : ℂ)‖ ≤ δ := by simpa using hδ.le
  obtain ⟨clear, cap, mark⟩ := A.read U g hs hτ hz fixed base slope hb hbase hslope
  obtain ⟨y, hy⟩ := cap_mark C hc d (U.along_continuous hs) (U.clear hs hτ) (by
    intro t
    have eq : U.along 0 t = χ.comp ev := by simp [CuspLine.DiskLift.along, U.zero]
    rw [eq, fixed])
  obtain ⟨p, hp⟩ := mark y hy
  exact ⟨τ, g, hs, hτ, hz, clear, cap, y, p, hy, hp⟩

theorem TupleDisk.of_caps (caps : TupleCaps O C b f hc d K r) :
    Nonempty (TupleDisk b f hc ev K r δ d) := by
  obtain ⟨A, maps, read⟩ := caps
  refine ⟨A, maps, ?_⟩
  intro χ B φ s τ g hs hτ small fixed base slope hb hbase hslope
  have line := B.path_line O Sigma.mk hc d hs hτ φ base slope hb hbase hslope
  have coord (t : I) (z : J.A) := (CuspLine.cap_base C hc d (B.along_continuous hs)
    (B.clear hs hτ) t z).symm
  refine read g (B.along s) (B.along_continuous hs) (B.clear hs hτ) small ?_ ?_ ?_
  · intro t
    have eq := B.path_field hc d hs hτ fixed t
    ext i
    exact (coord t _).trans (RingHom.congr_fun eq i)
  · intro t
    have eq : B.along s t ∘ b = (B.path hc d hs hτ).ray.point t ∘ passive C hc d ∘ b :=
      funext fun i => coord t (b i)
    rw [eq]
    exact B.path_mem hc d hs hτ t
  · exact fun j t i => (coord t _).trans (line j t i)

/-- Change only the arcs. In particular, the centre marks, the
occurrence indexing and the boundary charts are definitionally fixed. -/
def withArcs (O : VariationTuple) (a : ∀ j, Arc (O.B j)) : VariationTuple where
  J := O.J
  t j := { O.t j with a := a j }

variable {F : IntermediateField ℚ ℂ} {c : TupleIndex O → F} {Q : Formula c (tupleJet O F)}
    {κ : Type} [Fintype κ] [Algebra.Etale R[X] J.A]

/-- Choose the compact window and both radii before specifying any
of the arcs or the ramification index. -/
theorem tuple_disks (L : TupleLine C Q b f) (hF : F ≤ J.E)
    (zero : ∀ j, b ⟨j,none⟩ = 0)
    (start : ∀ s : J.Pt, ∀ j, (fun i => s (b ⟨j,some i⟩)) ∈ (O.B j).face.good)
    (hc : C.cusp) (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (x : (κ → ℂ) → R →+* ℂ) (Z : Set (κ → ℂ)) (compact : IsCompact Z)
    (hx : ∀ z ∈ Z, ∀ᶠ w in 𝓝 z, ∀ r, AnalyticAt ℂ (fun z => x z r) w)
    (fixed : ∀ z ∈ Z, ((x z).comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ) :
    ∃ (K : Set (TupleIndex O → ℂ)) (δ r : ℝ), IsCompact K ∧ 0 < δ ∧ 0 < r ∧
      (∀ z ∈ Z, Nonempty (DiskLift ev C b (x z) K δ)) ∧
      ∀ a : ∀ j, Arc (O.B j), ∀ d,
        Nonempty (TupleDisk (O := withArcs O a) b f hc ev K r δ d) := by
  obtain ⟨K, hk, sub, δ, pos, lifts⟩ :=
    CuspLine.window_for_arms ev hev x Z compact hx C hc b O Sigma.mk
      (fun z hz => start ⟨(x z).comp ev, RingHom.congr_fun (fixed z hz)⟩)
  obtain ⟨r, hr, disks⟩ := arm_disks Q O Sigma.mk K hk sub
  exact ⟨K, δ, r, hk, pos, hr, lifts, fun a d =>
    TupleDisk.of_caps (tuple_caps_at (withArcs O a) (F := F) (c := c) Q
      (K := K) (r := r) (b := b) (f := f) disks hF
      ⟨L.centre, L.aux, L.coords, L.den⟩ hc d zero start)⟩

/-- A disk at any of the supplied complex points over the coefficient
field. The point need not be the distinguished anchor of the hall. -/
theorem tuple_anchor (L : TupleLine C Q b f) (hF : F ≤ J.E)
    (zero : ∀ j, b ⟨j,none⟩ = 0)
    (start : ∀ s : J.Pt, ∀ j, (fun i => s (b ⟨j,some i⟩)) ∈ (O.B j).face.good)
    (hc : C.cusp) (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (x₀ : R →+* ℂ) (fixed : (x₀.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (chart : MvPolynomial κ ℚ →+* R) (ht : chart.Etale) :
    ∃ (K : Set (TupleIndex O → ℂ)) (x : (κ → ℂ) → R →+* ℂ) (ε δ r : ℝ),
      0 < ε ∧ 0 < δ ∧ 0 < r ∧ x 0 = x₀ ∧
      (∀ a, ContinuousOn (fun z => x z a) (Metric.closedBall 0 ε)) ∧
      (∀ z ∈ Metric.closedBall 0 ε,
        (∀ i, x z (chart (MvPolynomial.X i)) = x₀ (chart (MvPolynomial.X i)) + z i) ∧
        ((x z).comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ ∧
        Nonempty (DiskLift ev C b (x z) K δ)) ∧
      ∀ a : ∀ j, Arc (O.B j), ∀ d,
        Nonempty (TupleDisk (O := withArcs O a) b f hc ev K r δ d) := by
  obtain ⟨x, ε, pos, eq, read⟩ := centred_disk_at ev x₀ fixed chart ht
  obtain ⟨K, δ, r, _, hδ, hr, lifts, arms⟩ :=
    tuple_disks L hF zero start hc hev x (Metric.closedBall 0 ε) (isCompact_closedBall _ _)
      (fun z hz => (read z hz).2.1) (fun z hz => (read z hz).2.2)
  exact ⟨K, x, ε, δ, r, pos, hδ, hr, eq,
    fun a z hz => ((read z hz).2.1.self_of_nhds a).continuousAt.continuousWithinAt,
    fun z hz => ⟨(read z hz).1, (read z hz).2.2, lifts z hz⟩, arms⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
