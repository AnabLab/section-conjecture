import SectionConjecture.LogBound.SeedEstimates.CompositeLine
import SectionConjecture.LogBound.SeedEstimates.MarkedCap

/-!
# The projected tuple at each endpoint of a rooted cap

Trmark 155–174, 187–220 and 249–267. Retain the same ordered line
and all the actual projections, including repeated occurrences. Choose
the clearance radius before the chart, root order and angular data.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit GeneratingLine
open CuspLine (cap rooted projection passive)
open scoped unitInterval Real

variable {O : VariationTuple} {F : IntermediateField ℚ ℂ} {c : TupleIndex O → F}
    {Q : Formula c (tupleJet O F)} {J : Hall} {C : Cage J}
    {b : TupleIndex O → J.A} {f : ∀ j, Pass C.W (O.U j)}

section Edge

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}

/-- The locations of all end marks are read at one lift of the endpoint. -/
theorem projected_loc {Z : Hall} {g : ∀ j, Pass Z (O.U j)} {y : Z.Mark} {u : W →+* ℂ}
    {sq : ∀ j, UnitSquare E (O.B j).edge} (m : Z.A →+* W)
    (hy : u.comp m = (Z.loc y).toRingHom)
    (maps : ∀ j, m.comp (g j).ψ = (sq j).openMap) :
    ∀ j, u.comp (sq j).openMap = O.loc (projected O g y) j := by
  intro j
  rw [← maps j]
  change (u.comp m).comp (g j).ψ = ((O.U j).loc ((g j).lift y)).toRingHom
  rw [hy, (g j).loc_lift]
  rfl

/-- Issue the same rational formula along each coordinate projection.
The zero section is regular on the whole chart. -/
theorem TupleLine.issued (L : TupleLine C Q b f) (hF : F ≤ J.E)
    (p : J.A →+* E.A) (m : C.W.A →+* W) (d : ℕ+)
    (base : ∀ z, m (algebraMap J.A C.B z) = E.loc (p z))
    (root : m C.w = E.loc (E.t ^ d.val))
    (zero : ∀ j, b ⟨j,none⟩ = 0)
    (start : ∀ s : J.Pt, ∀ j, (fun i => s (b ⟨j,some i⟩)) ∈ (O.B j).face.good) :
    ∀ j, Q.Issued b (O.B j) (f j).le hF d p m (fun i => ⟨j,i⟩) (f j) := by
  intro j
  exact Q.issued b (O.B j) (f j).le hF d p m base root (fun i => ⟨j,i⟩) (f j)
    (fun s => L.coords s j) L.den (fun s => ((O.B j).good_face _).mp (start s j))
    (zero j) rfl (fun _ => rfl)

end Edge

variable (O)

/-- One square per occurrence, independent of the rays or the choice
of endpoint marking. Every occurrence uses the given pass on that mark. -/
abbrev TupleCaps (C : Cage J) (b : TupleIndex O → J.A) (f : ∀ j, Pass C.W (O.U j))
    (hc : C.cusp) (d : ℕ+) (K : Set (TupleIndex O → ℂ)) (r : ℝ) : Prop :=
  ∃ A : ∀ j, Arm (rooted C hc d) (O.B j) d,
    (∀ j, (projection C hc d).comp (f j).ψ = (A j).sq.openMap) ∧
  ∀ {φ s τ} (g : O.RayLift φ s τ) (β : I → J.A →+* ℂ)
    (hβ : Continuous β) (clear : CuspLine.Clear C β τ), ‖Puiseux.q τ‖ ≤ r →
    (∀ t, (β t).comp (algebraMap J.E J.A) = algebraMap J.E ℂ) →
    (∀ t, β t ∘ b ∈ K) →
    (∀ j t i, β t (b ⟨j,some i⟩) = (O.a j).line φ s t i) →
    let h := cap C hc d hβ clear
    Clear g (onRay A h.ray) r ∧
    AlongCap (rooted C hc d) g (onRay A h.ray) (Puiseux.q τ) (β 0) h.ray
      (fun j => (A j).sq) d ∧
    ∀ y : C.W.Mark, h.u.comp (projection C hc d) = (C.W.loc y).toRingHom →
    ∃ endpt : End g (onRay A h.ray) (Puiseux.q τ),
      endpt.mark = projected O f y

variable (Q) {K : Set (TupleIndex O → ℂ)} {r : ℝ}

/-- Apply the arithmetic squares to the prescribed cap, using a single
projected endpoint for every occurrence of the tuple. -/
theorem tuple_caps_of_issued (disks : ∀ j, ArmDisk Q O Sigma.mk K r j) (hF : F ≤ J.E)
    (hc : C.cusp) (d : ℕ+)
    (issued : ∀ j, Q.Issued b (O.B j) (f j).le hF d (passive C hc d)
      (projection C hc d) (fun i => ⟨j,i⟩) (f j)) :
    TupleCaps O C b f hc d K r := by
  obtain ⟨A, maps, run⟩ := formula_cap_at Q O Sigma.mk disks
    (J := J) (C := C) (E := rooted C hc d) (fun j => (f j).le) hF b
    (passive C hc d) (projection C hc d) d f issued
  have eq (j) : (projection C hc d).comp (f j).ψ = (A j).sq.openMap := (maps j).symm
  refine ⟨A, eq, ?_⟩
  intro φ s τ g β hβ clear size scalars mem line
  let h := cap C hc d hβ clear
  have base (t) : (h.ray.point t).comp (passive C hc d) = β t :=
    RingHom.ext (CuspLine.cap_base C hc d hβ clear t)
  have field (t) :
      (h.ray.point t).comp ((passive C hc d).comp (algebraMap J.E J.A)) = algebraMap J.E ℂ := by
    rw [← RingHom.comp_assoc, base, scalars]
  have inside (t) : h.ray.point t ∘ passive C hc d ∘ b ∈ K := by
    change (h.ray.point t).comp (passive C hc d) ∘ b ∈ K
    rw [base]
    exact mem t
  obtain ⟨good, along⟩ := run g h.runs (fun t _ => CuspLine.cap_log C hc d hβ clear t)
    (CuspLine.cap_ne C hc d hβ clear) size field inside
    (fun j t i => (CuspLine.cap_base C hc d hβ clear t _).trans (line j t i))
  refine ⟨good, along, fun y hy => ?_⟩
  exact ⟨along.at_mark h.runs good size (projected O f y)
    (projected_loc (E := rooted C hc d) (g := f) (y := y) (sq := fun j => (A j).sq)
      (projection C hc d) hy eq), rfl⟩

/-- Use an already fixed clearance radius. This keeps the same radius
when changing the arcs without changing the boundary pairs. -/
theorem tuple_caps_at (disks : ∀ j, ArmDisk Q O Sigma.mk K r j) (hF : F ≤ J.E)
    (L : TupleLine C Q b f) (hc : C.cusp) (d : ℕ+)
    (zero : ∀ j, b ⟨j,none⟩ = 0)
    (start : ∀ s : J.Pt, ∀ j, (fun i => s (b ⟨j,some i⟩)) ∈ (O.B j).face.good) :
    TupleCaps O C b f hc d K r :=
  tuple_caps_of_issued O Q disks hF hc d
    (L.issued hF (passive C hc d) (projection C hc d) d
      (CuspLine.projection_base C hc d) (CuspLine.projection_root C hc d) zero start)

/-- The compact family of inputs fixes one radius for all the caps. -/
theorem tuple_caps (K : Set (TupleIndex O → ℂ)) (compact : IsCompact K)
    (good : ∀ u ∈ K, ∀ j, (fun i => u ⟨j,some i⟩) ∈ (O.B j).face.good) :
    ∃ r : ℝ, 0 < r ∧
    ∀ {J : Hall} {C : Cage J} {b : TupleIndex O → J.A} {f : ∀ j, Pass C.W (O.U j)},
      F ≤ J.E → TupleLine C Q b f → ∀ (hc : C.cusp) (d : ℕ+),
      (∀ j, b ⟨j,none⟩ = 0) →
      (∀ s : J.Pt, ∀ j, (fun i => s (b ⟨j,some i⟩)) ∈ (O.B j).face.good) →
      TupleCaps O C b f hc d K r := by
  obtain ⟨r, pos, disks⟩ := arm_disks Q O Sigma.mk K compact good
  refine ⟨r, pos, ?_⟩
  intro J C b f hF L hc d zero start
  exact tuple_caps_at O Q disks hF L hc d zero start

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
