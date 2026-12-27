import SectionConjecture.LogBound.TraceCharts.RoomMarks
import SectionConjecture.LogBound.MarkedCharts.Mixed

/-!
# The endpoint comparison: evaluated mixed markings are continued markings

Part (I4d) of #2120 (comments 8093571961 and 8093799415). A room lift `L : M.RoomLift U`
(`MarkedCharts.Mixed`) gives the mixed marking `L.marking = L.pass.comp L.r.take`, a formal
sheet of the level in the variables `(u, σ, z^{1/e})`.
* `exists_lift_through`, `liftThrough`: a room lift through a **prescribed** central point
  `δ₀` of the room over the centre. This is `Mixed.nonempty_roomLift` with `r.center`
  replaced by `δ₀`, keeping the reduction equality: the constant terms of the lift are `δ₀`.
* `eval_marking_eq_mark`: where the lift converges, the evaluated mixed marking is the marking
  `RoomMarks.mark` at the evaluated point of the room. It is purely algebraic: both sides
  satisfy the numerator identity with the peg (`r.clear`).
* `eval_marking_eq_sheetMarks`: on a polydisk over which the room has its sheets, and where the
  lift converges, the evaluated mixed marking is the continued marking `RoomMarks.sheetMarks`
  through the central value of the lift (`DiskSheets.eval_eq`, #2876). So the formal markings
  of the rows, evaluated at an endpoint, are the markings of the continued sheets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux MarkedCharts MvPowerSeries Metric

namespace RoomEndpoint

variable {S : Bottom} (M : MarkedChart S) (U : Coords S)

/-- **A room lift through a prescribed central point.** For a point `δ₀` of the room over the
centre, a lift of the room to power series in `(u, σ, z^{1/e})` with constant terms `δ₀`. -/
theorem exists_lift_through (r : Room S.c M.F M.e) (δ₀ : r.E →+* qbar)
    (hδ₀ : r.Over M.q δ₀) :
    ∃ δ : r.E →+* MvPowerSeries U.Var qbar,
      δ.comp r.rail = Polynomial.eval₂RingHom
        ((rename (R := qbar) some).toRingHom.comp (U.taylor M.q)) (X none) ∧
      ∀ x, constantCoeff (δ x) = δ₀ x := by
  let T := MvPowerSeries U.Var qbar
  let β : Polynomial S.A →+* T :=
    Polynomial.eval₂RingHom ((rename (R := qbar) some).toRingHom.comp (U.taylor M.q)) (X none)
  let _ := r.rail.toAlgebra
  let _ := β.toAlgebra
  have : Algebra.Etale (Polynomial S.A) r.E := r.rail_etale
  let _ : LinearOrder U.Var := LinearOrder.lift' (Fintype.equivFin U.Var) (Equiv.injective _)
  let I : Ideal T := Ideal.span (Set.range X)
  have hβ (p : Polynomial S.A) : constantCoeff (β p) = Polynomial.eval₂ M.q 0 p := by
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => simp only [map_add, hp, hp', Polynomial.eval₂_add]
    | monomial n a =>
      simp [β, Polynomial.eval₂_monomial, constantCoeff_rename, U.constantCoeff_taylor]
  let q₀ : r.E →ₐ[Polynomial S.A] T ⧸ I :=
    { toRingHom := (Ideal.Quotient.mk I).comp (C.comp δ₀)
      commutes' := fun p => by
        change Ideal.Quotient.mk I (C (δ₀ (r.rail p))) = Ideal.Quotient.mk I (β p)
        rw [PowerSeriesIdeal.mk_eq_iff, constantCoeff_C, hβ]
        exact RingHom.congr_fun hδ₀ p }
  obtain ⟨δ, hδ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q₀
  refine ⟨δ.toRingHom, RingHom.ext fun p => δ.commutes p, fun x => ?_⟩
  have h := congrArg (fun g : r.E →ₐ[Polynomial S.A] T ⧸ I => g x) hδ
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  change Ideal.Quotient.mk I (δ x) = Ideal.Quotient.mk I (C (δ₀ x)) at h
  rw [PowerSeriesIdeal.mk_eq_iff, constantCoeff_C] at h
  exact h

/-- The room lift through a prescribed central point `δ₀`. -/
def liftThrough (r : Room S.c M.F M.e) (δ₀ : r.E →+* qbar) (hδ₀ : r.Over M.q δ₀) :
    M.RoomLift U :=
  ⟨r, (exists_lift_through M U r δ₀ hδ₀).choose, (exists_lift_through M U r δ₀ hδ₀).choose_spec.1⟩

theorem liftThrough_r (r : Room S.c M.F M.e) (δ₀ : r.E →+* qbar) (hδ₀ : r.Over M.q δ₀) :
    (liftThrough M U r δ₀ hδ₀).r = r := rfl

theorem constantCoeff_liftThrough (r : Room S.c M.F M.e) (δ₀ : r.E →+* qbar)
    (hδ₀ : r.Over M.q δ₀) (x : r.E) :
    constantCoeff ((liftThrough M U r δ₀ hδ₀).δ x) = δ₀ x :=
  (exists_lift_through M U r δ₀ hδ₀).choose_spec.2 x

/-! ### Evaluation -/

variable {M U} (L : M.RoomLift U) (σ₀ : qbar →+* ℂ)

/-- The lift of the room as Puiseux series. -/
def series : L.r.E →+* Puiseux U.Var qbar := (sew U.Var qbar).comp L.δ

/-- The point of the room given by evaluating the lift where it converges absolutely. -/
def evalPoint (w : U.Var → ℂ) (habs : ∀ x, Absolute σ₀ w (series L x)) : L.r.E →+* ℂ :=
  (evalRingHom σ₀ w).comp ((series L).codRestrict (absoluteRing σ₀ w) habs)

theorem evalPoint_apply (w : U.Var → ℂ) (habs : ∀ x, Absolute σ₀ w (series L x)) (x : L.r.E) :
    evalPoint L σ₀ w habs x = eval σ₀ w (series L x) := rfl

theorem mark_congr {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A} {c : A}
    {F : Torsor C.B G} {e : ℕ+} (r : Room c F e) {pt pt' : r.E →+* ℂ} (hp : pt = pt')
    (h : pt r.peg ≠ 0) (h' : pt' r.peg ≠ 0) : RoomMarks.mark r pt h = RoomMarks.mark r pt' h' := by
  subst hp
  rfl

/-- **The evaluated mixed marking is the marking at the evaluated point of the room.** -/
theorem eval_marking_eq_mark (w : U.Var → ℂ) (habs : ∀ x, Absolute σ₀ w (series L x))
    (f : M.F.A) (hm : Absolute σ₀ w (L.marking f)) (hpeg : evalPoint L σ₀ w habs L.r.peg ≠ 0) :
    eval σ₀ w (L.marking f) = RoomMarks.mark L.r (evalPoint L σ₀ w habs) hpeg f := by
  obtain ⟨x, n, hx⟩ := L.r.clear (L.r.take f)
  -- the numerator identity for the mark
  have h₁ := congrArg (RoomMarks.punct L.r (evalPoint L σ₀ w habs) hpeg) hx
  rw [map_mul, map_pow, RoomMarks.punct_algebraMap, RoomMarks.punct_algebraMap] at h₁
  -- the numerator identity for the evaluated marking
  have h₂ := congrArg L.pass hx
  rw [map_mul, map_pow, MarkedChart.RoomLift.pass_algebraMap,
    MarkedChart.RoomLift.pass_algebraMap] at h₂
  have h₃ : (⟨L.marking f, hm⟩ : absoluteRing σ₀ w) * ⟨series L L.r.peg, habs _⟩ ^ n =
      ⟨series L x, habs x⟩ :=
    Subtype.ext (by simpa [series, MarkedChart.RoomLift.marking] using h₂)
  have h₄ := congrArg (evalRingHom σ₀ w) h₃
  rw [map_mul, map_pow] at h₄
  change eval σ₀ w (L.marking f) * evalPoint L σ₀ w habs L.r.peg ^ n =
    evalPoint L σ₀ w habs x at h₄
  have h₅ : RoomMarks.mark L.r (evalPoint L σ₀ w habs) hpeg f *
      evalPoint L σ₀ w habs L.r.peg ^ n = evalPoint L σ₀ w habs x := h₁
  exact mul_right_cancel₀ (pow_ne_zero n hpeg) (h₄.trans h₅.symm)

/-! ### On a polydisk of sheets -/

variable {ι : Type} [Fintype ι] {c₀ : ι → ℂ} {ρ : ℝ} {p : (ι → ℂ) → L.r.D →+* ℂ}
  (Sh : DiskSheets L.r.E c₀ ρ p) {φ : (ι → ℂ) → U.Var → ℂ}
  (hφ : ContinuousOn φ (ball c₀ ρ))
  (habs : ∀ z ∈ ball c₀ ρ, ∀ x, Absolute σ₀ (φ z) (series L x))
  (hcorner : ∀ z ∈ ball c₀ ρ, ∀ x, ∃ b : U.Var → ℂ, Absolute σ₀ b (series L x) ∧
    ∀ j, ‖φ z j‖ < ‖b j‖)
  (hbase : ∀ z ∈ ball c₀ ρ, ∀ d, eval σ₀ (φ z) (series L (algebraMap L.r.D L.r.E d)) = p z d)

include hφ hcorner hbase in
/-- The evaluated lift is the sheet through its central value. -/
theorem evalPoint_eq_sheet (hρ : 0 < ρ) {z : ι → ℂ} (hz : z ∈ ball c₀ ρ) :
    evalPoint L σ₀ (φ z) (habs z hz) =
      Sh.b (Sh.through hρ (evalPoint L σ₀ (φ c₀) (habs c₀ (mem_ball_self hρ)))
        (hbase c₀ (mem_ball_self hρ))) z := by
  ext x
  exact Sh.eval_eq σ₀ (series L) hφ habs hcorner hbase hρ
    (fun a => (RingHom.congr_fun (Sh.b_through hρ
      (evalPoint L σ₀ (φ c₀) (habs c₀ (mem_ball_self hρ))) (hbase c₀ (mem_ball_self hρ))) a).symm)
    hz x

include hφ hcorner hbase in
/-- **The endpoint comparison.** Where the lift converges and the peg does not vanish, the
evaluated mixed marking is the continued marking through the central value of the lift. -/
theorem eval_marking_eq_sheetMarks (hρ : 0 < ρ) (q₀ : M.F.A →+* ℂ) {z : ι → ℂ}
    (hz : z ∈ ball c₀ ρ) (f : M.F.A) (hm : Absolute σ₀ (φ z) (L.marking f))
    (hpeg : evalPoint L σ₀ (φ z) (habs z hz) L.r.peg ≠ 0) :
    eval σ₀ (φ z) (L.marking f) =
      RoomMarks.sheetMarks L.r Sh hρ (evalPoint L σ₀ (φ c₀) (habs c₀ (mem_ball_self hρ)))
        (hbase c₀ (mem_ball_self hρ)) q₀ z f := by
  have he := evalPoint_eq_sheet L σ₀ Sh hφ habs hcorner hbase hρ hz
  have hpeg' := hpeg
  rw [he] at hpeg'
  rw [eval_marking_eq_mark L σ₀ (φ z) (habs z hz) f hm hpeg,
    RoomMarks.sheetMarks_of_ne L.r Sh hρ _ _ q₀ hpeg', mark_congr L.r he hpeg hpeg']

end RoomEndpoint

end

end SectionConjecture.LogBound.TraceCharts
