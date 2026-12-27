import SectionConjecture.Ported.OAI.FullRoom
import SectionConjecture.LogBound.SeedEstimates.RoomCap
import SectionConjecture.LogBound.SeedEstimates.PassiveFace
import SectionConjecture.LogBound.SeedEstimates.HealedRoom

/-!
# A convergence estimate for every function of the chosen room

Use the pullback on the punctured part of the room, with values in the
ring of absolutely convergent series. Thus the radius already paid for
the full frame also works for every capped function, independently of
the level. The zero coordinate is allowed at the point under test. Only
the outer corner used for the convergence estimate must avoid zero.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux TraceCharts MarkedCharts Polynomial
open scoped Classical

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} (L : M.RoomLift U)
    {σ : qbar →+* ℂ} {z : U.Var → ℂ}

/-- Off the root divisor, the full marking suffices to control the
series of the entire finite algebra, with exactly the same radii. -/
theorem absolute_of_marking (read : Reads L.r) (full : FullRoom L.r)
    (hz : z none ≠ 0) (h : ∀ f, Absolute σ z (L.marking f)) (x : L.r.E) :
    Absolute σ z (RoomEndpoint.series L x) := by
  let T := absoluteRing σ z
  let m : M.F.A →+* T := L.marking.codRestrict T h
  let a := (m.comp (algebraMap S.C.B M.F.A)).comp (algebraMap S.A S.C.B)
  let t : T := ⟨U.zRoot, absolute_single 1 fun j hj => by
    have hn : j ≠ none := by rintro rfl; exact hz hj
    simp [hn]⟩
  have hu : IsUnit t := by
    let i : T := ⟨HahnSeries.single (-Pi.single none 1) 1, absolute_single 1 fun j hj => by
      have hn : j ≠ none := by rintro rfl; exact hz hj
      simp [hn]⟩
    apply (Units.mkOfMulEqOne t i ?_).isUnit
    apply Subtype.ext
    change U.zRoot * HahnSeries.single (-Pi.single none 1) 1 = 1
    rw [Coords.zRoot, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  let y := eval₂RingHom a t
  have ya (r : S.A) : y (Polynomial.C r) = a r := eval₂_C ..
  have yt : y X = t := eval₂_X ..
  have yw : y (Polynomial.C S.c + X ^ M.e.val) = m (algebraMap S.C.B M.F.A S.C.w) := by
    rw [map_add, map_pow, ya, yt]
    apply Subtype.ext
    change L.marking (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B S.c)) +
      U.zRoot ^ M.e.val = L.marking (algebraMap S.C.B M.F.A S.C.w)
    rw [L.isMixed.base, L.isMixed.line]
  have unit : IsUnit (y (shade S.C S.c M.e)) := by
    rw [shade, map_prod, IsUnit.prod_iff]
    intro i hi
    have hwi := (S.C.w_clear i (Finset.mem_erase.mp hi).2).map (m.comp (algebraMap S.C.B M.F.A))
    rw [map_sub, RingHom.comp_apply] at hwi
    rw [map_sub Polynomial.C, ← add_sub_assoc, add_comm (_ ^ _), map_sub, yw, ya]
    exact hwi
  let b : L.r.D →+* T := IsLocalization.Away.lift _ unit
  have hb (p : S.A[X]) : b (algebraMap S.A[X] L.r.D p) = y p :=
    IsLocalization.Away.lift_eq _ unit p
  obtain ⟨op, opb, opm⟩ := read b (by rw [hb, yt]; exact hu) m
    (fun r => by rw [hb, ya]; rfl) (by rw [hb, yw])
  have eq : T.subtype.comp op = L.pass := by
    apply full.ext
    · intro p
      rw [RingHom.comp_apply, Room.rail, RingHom.comp_apply, opb, hb, L.pass_algebraMap]
      have hr : T.subtype.comp y = ((sew U.Var qbar).comp L.δ).comp L.r.rail := by
        rw [L.sew_comp_lift]
        apply Polynomial.ringHom_ext
        · intro r
          rw [RingHom.comp_apply, ya, coe_eval₂RingHom, eval₂_C]
          exact L.isMixed.base r
        · rw [RingHom.comp_apply, yt, coe_eval₂RingHom, eval₂_X]
          rfl
      exact RingHom.congr_fun hr p
    · exact fun r => congrArg T.subtype (RingHom.congr_fun opm r)
  have val : T.subtype (op (algebraMap L.r.E L.r.M x)) = RoomEndpoint.series L x :=
    (RingHom.congr_fun eq _).trans (L.pass_algebraMap x)
  rw [← val]
  exact (op _).property

open OAI.AlgebraicGeometry.ZilberPink Transport PeriodCalibration
open FourierGates Arith MovingGates

variable {B : TensorBand} {ℓ : PrescribedBranch ℂ} {w : ArchSlice.Wire B ℓ σ}

/-- Apply the very same depth bound to the nominal marking and to
the shifted marking. No nonvanishing of the coordinates of v is needed. -/
theorem inside_of_depth (M : w.M.RoomLift w.U)
    (full : FullRoom M.r)
    (read : Reads M.r) (shift : w.M.G) (at_zero : w.M.F.push shift (w.γ 0).1 = M.marking)
    {v : w.U.Var → ℂ} (hv : ∀ i, ‖v i‖ < rad (rootOrders w.M w.U)
      (w.w.h (Emb.ofCompleted none σ)) i) :
    Inside (w := w) M v := by
  obtain ⟨z, hz, h⟩ := w.first_corner
  have hn : z none ≠ 0 := norm_pos_iff.mp ((rad_pos _ _ none).trans_eq (hz none).symm)
  have abs (y : w.M.F.A) : Absolute σ z (M.marking y) := by
    rw [← at_zero, Torsor.push_apply]
    exact h _
  exact fun f => ⟨z, absolute_of_marking M read full hn abs f, fun i => (hv i).trans_eq (hz i).symm⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
