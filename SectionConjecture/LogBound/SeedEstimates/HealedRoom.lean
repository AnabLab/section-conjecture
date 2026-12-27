import SectionConjecture.LogBound.MarkedCharts.RootLaw
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Room
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LineChart

/-!
# Reading the punctured part of a healed room

Trmark 155–174 and 187–220. Use the powered tab and the integral closure
as in OAI's `PuiseuxBounds.healed_room`. Retain the pullback property
on the punctured chart, so the actual frame on the line can be read
in the same room as the chosen series.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open HodgeBounds PuiseuxBounds Polynomial

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
    {c : A} {e : ℕ+} {F : Torsor C.B G}

/-- A homomorphism on the frame over a compatible punctured line
extends to a homomorphism on the punctured room. -/
def Reads (r : Room c F e) : Prop :=
  ∀ {K : Type} [CommRing K] (x : r.D →+* K),
    IsUnit (x (algebraMap A[X] r.D X)) →
    ∀ v : F →+* K,
      (∀ a, v (algebraMap C.B F (algebraMap A C.B a)) =
        x (algebraMap A[X] r.D (Polynomial.C a))) →
      v (algebraMap C.B F C.w) =
        x (algebraMap A[X] r.D (Polynomial.C c + X ^ e.val)) →
      ∃ op : r.M →+* K,
        (∀ a, op (algebraMap r.E r.M (algebraMap r.D r.E a)) = x a) ∧
        op.comp r.take = v

private theorem read_pull (F : Torsor C.B G) (D : Tab A) (f : C.B →+* D.L)
    (fb : ∀ a, f (algebraMap A C.B a) = algebraMap A D.L a)
    (fw : f C.w = algebraMap A D.L c + D.z ^ e.val)
    {K : Type} [CommRing K] (x : D.R →+* K) (hu : IsUnit (x D.w))
    (v : F →+* K)
    (vb : ∀ a, v (algebraMap C.B F (algebraMap A C.B a)) =
      x (algebraMap A[X] D.R (Polynomial.C a)))
    (vw : v (algebraMap C.B F C.w) =
      x (algebraMap A[X] D.R (Polynomial.C c + X ^ e.val))) :
    ∃ op : D.Pull f F →+* K,
      (∀ a, op (algebraMap D.L (D.Pull f F) (algebraMap D.R D.L a)) = x a) ∧
      op.comp (D.inc f F) = v := by
  let y := D.extend x hu
  have xa (a : A) : y (algebraMap A D.L a) =
      x (algebraMap A[X] D.R (Polynomial.C a)) := by
    unfold y
    rw [IsScalarTower.algebraMap_apply A D.R D.L, D.extend_apply,
      IsScalarTower.algebraMap_apply A A[X] D.R]
    rfl
  have xz : y D.z = x (algebraMap A[X] D.R X) := D.extend_apply x hu D.w
  have eq : v.comp (algebraMap C.B F) = y.comp f := by
    apply C.hom_ext
    · intro a
      exact (vb a).trans ((congrArg y (fb a)).trans (xa a)).symm
    · refine vw.trans (Eq.symm ?_)
      rw [RingHom.comp_apply, fw, map_add, map_pow, xa, xz, map_add, map_pow,
        map_add, map_pow]
  let s : Sol (y.comp f) F := ⟨v, fun a => RingHom.congr_fun eq a⟩
  let u := (D.pullSol f F y).symm s
  refine ⟨u.toRingHom, fun a => ?_, RingHom.ext fun a => ?_⟩
  · exact (u.commutes (algebraMap D.R D.L a)).trans (D.extend_apply x hu a)
  · exact DFunLike.congr_fun ((D.pullSol f F y).apply_symm_apply s) a

variable [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G]

private theorem read_tab (h : c ∈ C.holes) (F : Torsor C.B G)
    (D : Tab A) (d : D.d = shade C c e)
    (f : C.B →+* D.L)
    (fb : ∀ a, f (algebraMap A C.B a) = algebraMap A D.L a)
    (fw : f C.w = algebraMap A D.L c + D.z ^ e.val)
    (heal : D.Healed f F) :
    ∃ r : Room c F e, Reads r := by
  have : IsLocalization.Away (shade C c e) D.R := by rw [← d]; infer_instance
  have := heal.finite
  have := heal.etale
  refine ⟨{
    D := D.R
    E := D.Cap f F
    M := D.Pull f F
    lm := ?_
    full := MarkedCharts.cap_torsor_sol D f F
    take := D.inc f F
    base := ?_
    line := ?_
  }, ?_⟩
  · rw [notch, ite_eq_left h]
    exact D.away_cap f F
  · intro a
    rw [D.inc_base, fb, IsScalarTower.algebraMap_apply A D.R D.L,
      IsScalarTower.algebraMap_apply A A[X] D.R]
    rfl
  · rw [D.inc_base, fw, IsScalarTower.algebraMap_apply A D.R D.L,
      IsScalarTower.algebraMap_apply A A[X] D.R, Tab.z, ← map_pow, ← map_add]
    rw [map_add (algebraMap A[X] D.R), map_pow]
    rfl
  · exact read_pull F D f fb fw

/-- Kill the inertia at this cusp with the actual prescribed root order.
The resulting room retains every frame on the punctured base. -/
theorem healed_reads (h : c ∈ C.holes) (F : Torsor C.B G)
    (pitch : Pitch C c G e) : ∃ r : Room c F e, Reads r := by
  classical
  let : RootLaw := MarkedCharts.rootLaw
  let hc := C.clearAt_hole h
  let D := C.tab c hc
  let f := C.toTab c hc
  refine read_tab h F (D.pow e) ?_ ((D.toPow e).comp f) ?_ ?_ ?_
  · change expand A e (C.tab c hc).d = _
    rw [C.tab_d, shade, map_prod]
    refine Finset.prod_congr rfl fun _ _ => ?_
    rw [map_add, expand_X, expand_C]
  · intro a
    rw [RingHom.comp_apply, C.toTab_base, D.toPow_base]
  · rw [RingHom.comp_apply, C.toTab_w, map_add, D.toPow_base, D.toPow_z, add_comm]
  · exact RootLaw.heal_pow D f F e <| RootLaw.mild_torsor D f F e fun g =>
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard g).trans (pitch h))

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
