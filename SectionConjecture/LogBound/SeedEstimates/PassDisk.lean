import SectionConjecture.LogBound.SeedEstimates.PassReading
import SectionConjecture.LogBound.SeedEstimates.PulledSeed

/-!
# The original disk on the chart of the displayed seed

Trmark 189–211. Open the row specified by the point of the table.
The affine readings are transported along the displayed pass, and
the disk works for all root orders.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple

open OAI.AlgebraicGeometry.ZilberPink Transport Tangent Metric
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open RootedSweep MarkedCharts CircleSeed.GeometricTree.Ordinary Polynomial

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c : TupleIndex O → F} {b : TupleIndex O → R}
    {s : Set E} {t : Set R} {Q : Formula c (tupleJet O F)}
    (d : OrderedTuple (p := p) (q := q) O σ hz w b s t Q)
    {f' : MvPolynomial (Fin g) k →+* d.base.B} {A : RationalChart f'}
    (D : MovingChart A d.base.param d.base.zero)
    {w' : d.base.B →+* ℂ} {hw' : ∀ i : k, w' (f' (MvPolynomial.C i)) = σ i}

local notation "J₁" => D.orderedHall σ w' hw'

set_option maxHeartbeats 400000 in
/-- A disk for the same section at every pullback retaining both
the base and the transverse coordinate. -/
theorem pass_disk (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    {C' : Cage J₁} (φ : Hom J₁ d.hall) (hg : D.incl.comp φ.ψ = d.M.D.incl)
    (cage : C' = (show Cage d.hall from d.M.line).pull φ)
    (r : Pass C'.W (show Cage d.hall from d.M.line).W)
    (base : (show Cage d.hall from d.M.line).baseHom.comp r.toHom = φ.comp C'.baseHom)
    (par : r.ψ (show Cage d.hall from d.M.line).w = C'.w) (cusp : C'.cusp)
    (u : d.base.B →+* ℂ) (ground : ∀ i : k, u (f' (MvPolynomial.C i)) = σ i)
    (α : ∀ j, Arc (O.B j))
    (read :
      letI : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
      ReadsTuple (J := d.hall) (withArcs O α) d.u (u.comp d.M.A.incl)) :
    letI : Algebra A.R[X] (J₁).A := D.param
    let χ := u.comp A.incl
    (χ.comp D.ev).comp (algebraMap (J₁).E (J₁).A) = algebraMap (J₁).E ℂ ∧
    ReadsTuple (J := J₁) (withArcs O α) (φ.ψ ∘ d.u) χ ∧
    ∃ (Z : Set (TupleIndex O → ℂ)) (ρ η : ℝ), 0 < ρ ∧ 0 < η ∧
      Nonempty (CuspLine.DiskLift (J := J₁) D.ev C' (φ.ψ ∘ d.u) χ Z η) ∧
      ∀ e, Nonempty (TupleDisk (O := withArcs O α) (J := J₁)
        (φ.ψ ∘ d.u) (fun j => (d.legs.arm j).comp r) cusp D.ev Z ρ η e) := by
  let : Algebra A.R[X] (J₁).A := D.param
  let : Algebra.Etale A.R[X] (J₁).A := D.etale
  have fixed : ((u.comp A.incl).comp D.ev).comp (algebraMap (J₁).E (J₁).A) =
      algebraMap (J₁).E ℂ :=
    RingHom.ext (D.orderedHall σ u ground).a.commutes
  have lift := (d.line hc).on_pass φ cage r base par
  obtain ⟨Z, x, ε, η, ρ, he, hη, hρ, ref, _, win, arms⟩ :=
    tuple_anchor (O := O) (F := F) (c := c) (J := J₁) lift (d.field.trans φ.le)
      (fun j => (congrArg φ.ψ (d.zero_axis j)).trans (map_zero φ.ψ))
      (fun y j => d.on_face (φ.pt y) j) cusp D.zero (u.comp A.incl) fixed A.chart A.etale
  obtain ⟨_, _, disk⟩ := win 0 (mem_closedBall_self he.le)
  rw [ref] at disk
  exact ⟨fixed, reads_on_pass d.M.D D φ hg u read, Z, ρ, η, hρ, hη, disk, arms α⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple
