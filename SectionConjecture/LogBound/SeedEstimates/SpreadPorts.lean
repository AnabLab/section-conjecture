import SectionConjecture.LogBound.SeedEstimates.ArmFace
import SectionConjecture.LogBound.SeedEstimates.PulledSeed
import SectionConjecture.LogBound.GeneratingLine.TupleWindow

/-!
# The prescribed ports on the zero section of the ordered line

Trmark 189–211. The affine horizontal input specializes at zero on
the actual common lift. Its coordinates are unchanged when the line
is pulled to the chart used to issue the stops.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open RootedSweep CuspLine MarkedCharts Polynomial

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c : TupleIndex O → F}
    {s : Set E} {t : Set R} {Q : Formula c (tupleJet O F)}
    {a m : ∀ j, (O.t j).ι → E}
    (D : OrderedTuple (p := p) (q := q) O σ hz w (tupleBase O p a m) s t Q)

theorem port_coord (hq : q.comp p = evalRingHom 0) (j : O.J) (i : (O.t j).ι) :
    D.M.D.toSpread ((D.legs.base j).ψ ((O.B j).face.X i)) = D.base.base (a j i) := by
  rw [D.legs.base_eq, D.M.D.toSpread_eq, RingHom.comp_apply, D.lifts]
  refine (RingHom.congr_fun D.base.section_eq (p (C (a j i) + X * C (m j i)))).trans ?_
  rw [RingHom.comp_apply, ← RingHom.comp_apply q p, hq]
  simp

/-- Determine the constants at the common embedded point and the
coordinates by the actual lifted base. This compares ring maps. -/
theorem port_base {H : Hall} (δ : H.A →+* E) (port : ∀ j, Hom H (O.B j).D)
    (hq : q.comp p = evalRingHom 0) (hδ : z.comp δ = H.a.toRingHom)
    (inj : Function.Injective D.base.point)
    (eq : ∀ j i, a j i = δ ((port j).ψ ((O.B j).face.X i))) (j : O.J) :
    D.M.D.toSpread.comp (D.legs.base j).ψ = (D.base.base.comp δ).comp (port j).ψ := by
  apply (O.B j).face.ext_ring
  · intro x
    apply inj
    change ((D.legs.base j).pt D.hall.a) (algebraMap _ _ x) =
      (D.base.point.comp (D.base.base.comp δ)) ((port j).ψ (algebraMap _ _ x))
    rw [← RingHom.comp_assoc, D.base.lies, hδ]
    exact (((D.legs.base j).pt D.hall.a).commutes x).trans
      (((port j).pt H.a).commutes x).symm
  · intro i
    exact (D.port_coord hq j i).trans (congrArg D.base.base (eq j i))

/-- The chart used by the display can be a new descent. Its map to
the same spread is fixed by the equality of the two inclusions. -/
theorem lifted_face {J' : Hall} {C' : Cage J'}
    (g' : Hom J' D.hall) (cage : C' = (show Cage D.hall from D.M.line).pull g')
    (r : Pass C'.W (show Cage D.hall from D.M.line).W)
    (base : (show Cage D.hall from D.M.line).baseHom.comp r.toHom = g'.comp C'.baseHom)
    (par : r.ψ D.M.line.w = C'.w)
    (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    (incl : J'.A →+* D.base.S) (hg : incl.comp g'.ψ = D.M.D.incl)
    (spread : J'.A →+* D.base.B) (hs : spread = D.base.zero.comp incl)
    (cusp : C'.cusp) (d : ℕ+) (j : O.J) (A : Arm (rooted C' cusp d) (O.B j) d)
    (op : (projection C' cusp d).comp ((D.legs.arm j).comp r).ψ = A.sq.openMap) :
    spread.comp A.sq.face = D.M.D.toSpread.comp (D.legs.base j).ψ := by
  have line := (D.line hc).on_pass g' cage r base par
  have eq := line.arm_face cusp d (D.field.trans g'.le)
    (fun t => (congrArg g'.ψ (D.zero_axis t)).trans (map_zero g'.ψ))
    (fun t => (D.legs.base t).comp g') (fun t i => congrArg g'.ψ (D.legs.base_eq t i)) j A op
  rw [eq, hs, D.M.D.toSpread_eq, ← hg]
  rfl

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple
