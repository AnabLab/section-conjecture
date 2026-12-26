import SectionConjecture.LogBound.CurveAnchor.UnitChart

/-!
# Following a Legendre marking in scalar coordinates

Use the Legendre variable x, the multiplier u and an exact logarithm
of x/u. Between the endpoint rays the points only have to exist
in the two-coordinate chart.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily Transport
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H} {s t : D.Pt}

/-- A continuous family in scalar coordinates. The first argument
moves along the face path and the second along a ray. -/
structure Motion (C : Coordinate e f) (p : Path s t) where
  X : I → I → ℂ
  u : I → I → ℂ
  z : I → I → ℂ
  unit (i j) : u i j ≠ 0
  good (i j) : (X i j)^2 ≠ 1
  zero (i) : X i 0 = 0
  face (i) : u i 0 = p i (e.base C.u)
  contX : Continuous (fun v : I × I => X v.1 v.2)
  contU : Continuous (fun v : I × I => u v.1 v.2)
  arg : ContinuousOn (fun v : I × I => z v.1 v.2) {v | 0 < v.2}
  exp (i j) : 0 < j → Puiseux.q (z i j) * u i j = X i j

namespace Motion

variable {C : Coordinate e f} {p : Path s t} (M : Motion C p)

private def xy (i j : I) := splice (fun _ : Unit => M.u i j) (M.X i j / M.u i j)

private lemma domain (i j : I) : M.xy i j ∈ (chart E).good := by
  apply (good_chart E _).mpr
  exact ⟨M.unit i j, by simpa [xy, splice, div_mul_cancel₀ _ (M.unit i j)] using M.good i j⟩

private def pt (i j : I) := (chart E).point (M.xy i j) (M.domain i j)

private lemma eval_X (i j : I) (v : Option Unit) :
    (M.pt i j).toRingHom ((chart E).X v) = M.xy i j v :=
  congrFun ((chart E).coord_point _ _) _

private lemma eval_base (i j : I) (r : E) :
    (M.pt i j).toRingHom (algebraMap E (chart E).A r) = algebraMap E ℂ r :=
  (M.pt i j).commutes r

private def ray (i : I) : Ray C.edge.A :=
  ⟨fun j => (M.pt i j).toRingHom, M.z i⟩

private lemma bridge : Bridge C.edge p M.ray where
  start i := by
    change (M.pt i 0).toRingHom = (p i).toRingHom.comp (e.base.comp C.ambient)
    apply (chart E).ext_ring
    · intro r
      rw [M.eval_base, RingHom.comp_apply, RingHom.comp_apply, C.ambient_base]
      exact (C.face _ _).symm
    intro v
    rw [M.eval_X, RingHom.comp_apply, RingHom.comp_apply, C.ambient_X]
    cases v with
    | none => simp [xy, splice, M.zero, e.zero]
    | some => exact M.face i
  cont := by
    apply (forget (chart E).H).continuous.comp (f := fun v : I × I => M.pt v.1 v.2)
    apply (chart E).continuous_of_coord
    simp only [pt, Plain.coord_point]
    apply continuous_pi
    rintro (_ | _)
    · exact M.contX.div M.contU fun _ => M.unit _ _
    exact M.contU
  arg := M.arg
  exp i j hj := by
    change Puiseux.q (M.z i j) = (M.pt i j).toRingHom ((chart E).X none)
    rw [M.eval_X]
    exact (eq_div_iff (M.unit i j)).mpr (M.exp i j hj)

variable {v : D.Pt} (a : MarkedRay U e v.toRingHom)

private lemma constant (j : I) (r : E) :
    a.ray.point j (C.c r) = algebraMap E ℂ r := by
  rcases eq_or_lt_of_le (show (0 : I) ≤ j from bot_le) with h | h
  · rw [← h, a.runs.start, RingHom.comp_apply]
    exact C.face _ _
  rw [a.loc _ h, RingHom.comp_apply, C.constants, ← RingHom.comp_apply, ← f.eval_lift]
  exact ((line E).H.loc _).commutes _

/-- At each of the two ends, match the unit and the exact parameter
logarithm with those of the supplied marked ray. -/
structure Matches (i : I) : Prop where
  unit (j) : M.u i j = a.ray.point j C.u
  log (j) : M.z i j = a.ray.z j

private lemma sends {i : I} (h : M.Matches a i) : C.square.Sends a.ray (M.ray i) where
  point j := by
    change (a.ray.point j).comp C.ambient = (M.pt i j).toRingHom
    apply (chart E).ext_ring
    · intro r
      rw [RingHom.comp_apply, C.ambient_base, M.eval_base, constant a]
    intro k
    rw [RingHom.comp_apply, C.ambient_X, M.eval_X]
    cases k with
    | some => exact (h.unit j).symm
    | none =>
      change a.ray.point j e.t = M.X i j / M.u i j
      rcases eq_or_lt_of_le (show (0 : I) ≤ j from bot_le) with hj | hj
      · rw [← hj, a.runs.start, RingHom.comp_apply, e.zero, map_zero, M.zero, zero_div]
      have nz : a.ray.point j e.t ≠ 0 := by
        rw [a.loc _ hj]
        exact (e.loc_unit.map (U.eval _)).ne_zero
      rw [← M.exp i j hj, h.log, a.runs.exp j nz, mul_div_cancel_right₀ _ (M.unit i j)]
  arg j _ := by
    change M.z i j = a.ray.z j * ((1 : ℕ) : ℂ)
    rw [Nat.cast_one, mul_one, h.log]

private lemma evaluates (i : I) (w : (chart E).U.A →+* ℂ)
    (hw : w.comp (chart E).loc.ψ = (M.pt i 1).toRingHom)
    (m : (line E).H.Mark) (hm : coord m = M.X i 1) :
    w.comp (productMap E).ψ = (line E).H.eval m := by
  apply (line E).ext_ring
  · intro r
    have ha : (productMap E).ψ (algebraMap E (line E).A r) =
        (chart E).loc.ψ (algebraMap E (chart E).A r) :=
      ((productMap E).comm r).trans ((chart E).loc.comm r).symm
    rw [RingHom.comp_apply, ha, ← RingHom.comp_apply, hw, M.eval_base]
    exact ((line E).H.loc m).commutes r |>.symm
  rintro ⟨⟩
  rw [RingHom.comp_apply, product_X, ← (chart E).loc_X, ← (chart E).loc_X,
    map_mul w, ← RingHom.comp_apply, ← RingHom.comp_apply, hw, M.eval_X, M.eval_X]
  exact (div_mul_cancel₀ _ (M.unit i 1)).trans hm.symm

/-- A marking over the Legendre coordinates of the moving endpoints
computes the projected route. -/
theorem follows [Current] (a : MarkedRay U e s.toRingHom)
    (b : MarkedRay U e t.toRingHom) (ha : M.Matches a 0) (hb : M.Matches b 1)
    (m : I → (line E).H.Mark) (cm : Continuous m) (hm : ∀ i, coord (m i) = M.X i 1) :
    Follows (line E).H (f.sendLift _ _ (a.up b (D.sail ⟦p⟧))) m :=
  Bridge.follows M.bridge a b f C.square rfl (productMap E).ψ C.projection
    (M.sends a ha) (M.sends b hb) m cm (fun i w hw => M.evaluates i w hw _ (hm i))

end Motion
end SectionConjecture.LogBound.CurveAnchor.Legendre
