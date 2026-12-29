import SectionConjecture.LogBound.SeedEstimates.CapArms
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Fullness

/-!
# Independence of the square from the choice of a tuple disk

Trmark 189–211. When the marked arcs are changed, the two disks
may have been chosen independently. Their squares still agree at
each ordered occurrence by the common projection on the open line.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {ι : Type} [Finite ι]
    {B : BoundaryPair K ι} {d : ℕ+}

/-- A common open map and a common order suffice. For two tuple disks
use this with the two `maps` identities at the same occurrence. -/
theorem Arm.sq_eq (a b : Arm E B d) (op : a.sq.openMap = b.sq.openMap) :
    a.sq = b.sq := by
  have amb : a.sq.ambient = b.sq.ambient := by
    have h := a.sq.onOpen.symm.trans ((congrArg (fun g => RingHom.comp g B.edge.loc) op).trans
      b.sq.onOpen)
    exact RingHom.ext fun x => E.loc_injective (RingHom.congr_fun h x)
  have face : a.sq.face = b.sq.face := by
    have h : a.sq.face.comp B.base.ψ = b.sq.face.comp B.base.ψ :=
      a.sq.onFace.trans ((congrArg E.base.comp amb).trans b.sq.onFace.symm)
    apply B.face.ext_ring
    · intro c
      have hc := RingHom.congr_fun h (algebraMap K B.A c)
      simp only [RingHom.comp_apply, B.base.comm] at hc
      exact hc
    · intro i
      have hi := RingHom.congr_fun h (B.X (some i))
      simpa only [RingHom.comp_apply, B.base_X, splice] using hi
  have power := a.power.trans b.power.symm
  have unit : a.sq.U = b.sq.U := by
    apply Units.ext
    apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem E.clear.regular a.sq.e)).mp
    rw [← a.sq.power, amb, b.sq.power, power]
  generalize a.sq = u at *
  generalize b.sq = v at *
  cases u
  cases v
  simp only at amb face op power unit
  subst_vars
  rfl

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
