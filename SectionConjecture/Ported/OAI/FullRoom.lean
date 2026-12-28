/-
Copyright (c) 2026 The OAI contributors (openai/math).
Released under Apache 2.0 license as described in the file LICENSE of the OAI package.
-/
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Room
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LineChart
import SectionConjecture.LogBound.KummerPanel.FrameTorsor

/-!
# Root rooms with all frame readings

Adapted from openai/math at `25d68c071b4859f800ddbe07a3d51f37830104d2`,
`lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/PuiseuxBounds/Room.lean`.
The private constructions of the ordinary and healed rooms now retain the
universal property on the punctured chart and the extension of each change
of marking. At an ordinary point, localization at one uses the algebra itself.
At a cusp we use the action on the integral closure from `KummerPanel`.
The healed case also retains existence of the lift from the punctured
line and frame by `Tab.pullSol`, for the ordered return in trmark 155–174
and 187–220.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial
open scoped TensorProduct

variable {A G : Type} [CommRing A] [Group G]
  {C : PuncturedLineData A} {c : A} {e : ℕ+}

/-- A point on the punctured chart is determined by its line and frame.
Every change of frame extends across the central section. -/
structure FullRoom {F : Torsor C.B G} (r : Room c F e) : Prop where
  ext : ∀ {Ω : Type} [CommRing Ω] (x y : r.M →+* Ω),
    (∀ p, x (algebraMap r.E r.M (r.rail p)) = y (algebraMap r.E r.M (r.rail p))) →
    (∀ a, x (r.take a) = y (r.take a)) → x = y
  deck : ∀ g : G, ∃ (σ : r.E →ₐ[r.D] r.E) (η : r.M →+* r.M),
    (∀ x, η (algebraMap r.E r.M x) = algebraMap r.E r.M (σ x)) ∧
    ∀ a : F, η (r.take a) = r.take (F.act g⁻¹ a)

private lemma full_ordinary_room (F : Torsor C.B G) (h : c ∉ C.holes) :
    ∃ r : Room c F e, FullRoom r := by
  classical
  let D := Localization.Away (shade C c e)
  let φ := (algebraMap A[X] D).comp Polynomial.C
  let t := algebraMap A[X] D X
  have unit : IsUnit (∏ i ∈ C.holes, (t ^ e.val + (φ c - φ i))) := by
    rw [← Finset.erase_eq_of_notMem h]
    rw [← eval_shade]
    have eq : eval₂RingHom φ t = algebraMap A[X] D :=
      Polynomial.ringHom_ext (fun x => eval₂_C ..) (eval₂_X ..)
    rw [← coe_eval₂RingHom, eq]
    exact IsLocalization.Away.algebraMap_isUnit _
  have units (i) (hi : i ∈ C.holes) : IsUnit (φ c + t ^ e.val - φ i) := by
    rw [add_comm, add_sub_assoc]
    exact (IsUnit.prod_iff ..).mp unit i hi
  let f := C.ptHom _ _ units
  let := f.toAlgebra
  let E := D ⊗[C.B] F
  let i : F →ₐ[C.B] E := Algebra.TensorProduct.includeRight
  refine ⟨{
    D := D
    E := E
    M := E
    lm := ?_
    ae := inferInstanceAs (Algebra D E)
    full := ?_
    take := i.toRingHom
    base := fun x => ?_
    line := ?_
  }, ?_⟩
  · exact (F.baseChange D).nonempty
  · apply IsLocalization.Away.mk
    · simp [notch, h]
    · exact fun x => ⟨0, x, by simp⟩
    · exact fun x y hxy => ⟨0, by simpa using hxy⟩
  · change i _ = algebraMap D E _
    rw [i.commutes, IsScalarTower.algebraMap_apply C.B D E]
    apply congrArg (algebraMap D E)
    exact C.ptHom_base ..
  · change i _ = algebraMap D E (algebraMap A[X] D (Polynomial.C c + X ^ e.val))
    rw [i.commutes, IsScalarTower.algebraMap_apply C.B D E]
    apply congrArg (algebraMap D E)
    rw [map_add, map_pow]
    exact C.ptHom_w φ (φ c + t ^ e.val) units
  · constructor
    · intro Ω _ x y hp ha
      apply Algebra.TensorProduct.ringHom_ext
      · apply IsLocalization.ringHom_ext (Submonoid.powers (shade C c e))
        exact RingHom.ext hp
      · exact RingHom.ext ha
    · intro g
      let σ := F.baseAct D g⁻¹
      exact ⟨σ.toAlgHom, σ.toRingEquiv.toRingHom, fun _ => rfl,
        fun a => F.baseAct_tmul D g⁻¹ 1 a⟩

open Puiseux

/-- A homomorphism on the frame over a compatible punctured line
extends to a homomorphism on the punctured room. -/
def FullRoom.Reads {F : Torsor C.B G} (r : Room c F e) : Prop :=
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

/-- Matching the room divisor with the tab power chart. -/
private lemma full_shade_tab (h : C.ClearAt c) :
    ((C.tab c h).pow e).d = shade C c e := by
  classical
  change expand A e (C.tab c h).d = _
  rw [C.tab_d, shade, map_prod]
  refine Finset.prod_congr rfl fun _ _ => ?_
  rw [map_add, expand_X, expand_C]

/-- Feed a healed cusp chart into the room interface. -/
private lemma full_healed_room [RootLaw] [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G]
    (h : c ∈ C.holes) (F : Torsor C.B G)
    (D : Tab A) (d : D.d = shade C c e)
    (f : C.B →+* D.L)
    (fb : ∀ a, f (algebraMap A C.B a) = algebraMap A D.L a)
    (fw : f C.w = algebraMap A D.L c + D.z ^ e.val)
    (heal : D.Healed f F) :
    ∃ r : Room c F e, FullRoom r ∧ FullRoom.Reads r := by
  let E : Type := D.Cap f F
  let M := D.Pull f F
  have : IsLocalization.Away (shade C c e) D.R := d ▸ inferInstanceAs (IsLocalization.Away D.d D.R)
  have := heal.finite
  have := heal.etale
  refine ⟨{
    D := D.R
    E := E
    M := M
    lm := ?_
    full := ?_
    take := D.inc f F
    base := ?_
    line := ?_
  }, ?_, ?_⟩
  · exact RootLaw.cap_torsor_sol D f F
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
  · constructor
    · intro Ω _ x y hp ha
      let := f.toAlgebra
      apply Algebra.TensorProduct.ringHom_ext (R := C.B) (A := D.L) (B := F.A)
      · apply IsLocalization.ringHom_ext (Submonoid.powers D.w)
        apply IsLocalization.ringHom_ext (Submonoid.powers (shade C c e))
        exact RingHom.ext hp
      · exact RingHom.ext ha
    · intro g
      exact ⟨(KummerPanel.capAct D f F g⁻¹).toAlgHom,
        (KummerPanel.pullAct D f F g⁻¹).toRingEquiv.toRingHom, fun _ => rfl,
        KummerPanel.pull_act D f F g⁻¹⟩
  · exact read_pull F D f fb fw

/-- At a cusp, the same room admits deck changes and lifts every compatible
punctured frame, in addition to determining those lifts uniquely. -/
theorem full_cusp_room_exists [RootLaw] [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G]
    (h : c ∈ C.holes) (F : Torsor C.B G) (he : Pitch C c G e) :
    ∃ r : Room c F e, FullRoom r ∧ FullRoom.Reads r := by
  let hc := C.clearAt_hole h
  let D := C.tab c hc
  let f := C.toTab c hc
  refine full_healed_room h F (D.pow e) (full_shade_tab hc) ((D.toPow e).comp f) ?_ ?_ ?_
  · intro a; rw [RingHom.comp_apply, C.toTab_base, D.toPow_base]
  · rw [RingHom.comp_apply, C.toTab_w, map_add, D.toPow_base, D.toPow_z, add_comm]
  · exact RootLaw.heal_pow D f F e <| RootLaw.mild_torsor _ _ F e fun g =>
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard g).trans (he h))

/-- Choose the root room with the two properties needed to read the full list. -/
theorem full_room_exists [RootLaw] [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G]
    (F : Torsor C.B G) (he : Pitch C c G e) :
    ∃ r : Room c F e, FullRoom r := by
  by_cases h : c ∈ C.holes
  · obtain ⟨r, hr, -⟩ := full_cusp_room_exists h F he
    exact ⟨r, hr⟩
  · exact full_ordinary_room F h

end SectionConjecture.LogBound.TraceCharts
