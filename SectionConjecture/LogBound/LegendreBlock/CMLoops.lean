import SectionConjecture.LogBound.LegendreBlock.CMLanding
import SectionConjecture.LogBound.LegendreBlock.Shear
import SectionConjecture.LogBound.SeedEstimates.PairedPlacement
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Vertical loops on the scalar Legendre line

Fxstart 10–26. The Legendre coefficient uses the square of its
coordinate as the parameter of the cubic. Take that coordinate to be
i w on the quadratic cover w² = w_c. The underlying cubic then has
parameter −w_c. The cover is unramified off the cusp and the section
w = 1 goes to the prescribed CM point. Lift loops on this cover while
avoiding every additional puncture in the moving construction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock.TateLanding

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open MarkedCharts.HallFrames SeedEstimates.GeneratingLine

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}

/-- Lift one loop class through any finite list of extra punctures. -/
private theorem lift_loop {X : Type} [TopologicalSpace X] {A S : Set ℂ}
    (hs : S.Finite) (a : A ⊆ S) (e : ↥Aᶜ ≃ₜ X) (f : C(↥Sᶜ, X))
    (eq : ∀ z, f z = e (Plane.forget a z)) (x : ↥Sᶜ) (p : Path (f x) (f x)) :
    ∃ q : Path x x, (q.map f.continuous).Homotopic p := by
  let g : C(↥Sᶜ, X) := (⟨e, e.continuous⟩ : C(↥Aᶜ, X)).comp (Plane.forget a)
  have same : f = g := ContinuousMap.ext eq
  subst f
  let w : Path (Plane.forget a x) (Plane.forget a x) :=
    (p.map e.symm.continuous).cast (e.symm_apply_apply _).symm (e.symm_apply_apply _).symm
  obtain ⟨q, h, -⟩ := Plane.apart hs (B := ∅) (by simp) a (Set.empty_subset _) x w
  have back : w.map e.continuous = p := by
    apply Path.ext
    funext t
    exact e.apply_symm_apply (p t)
  refine ⟨q, ?_⟩
  rw [← back]
  exact h.map (⟨e, e.continuous⟩ : C(↥Aᶜ, X))

section Coordinates

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

private def missing (c : ℂ) : Set ℂ := {w | c * w = 0 ∨ (c * w)^2 = 1}

omit [FiniteDimensional ℚ E] in
private theorem allowed {w c : ℂ} (h : w ∉ missing c) :
    (fun _ : Unit => c * w) ∈ (line E).good :=
  (good_iff E _).mpr (not_or.mp h)

private def chartAt (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (c : ℂ) (hc : c ≠ 0) : ↥(missing c)ᶜ ≃ₜ (line E).H.Pt where
  toFun w := (line E).point _ (allowed (E := E) w.property)
  invFun x := ⟨(line E).coord x () / c, by
    have h := (good_iff E _).mp ((line E).good_coord x)
    change ¬ (c * ((line E).coord x () / c) = 0 ∨ (c * ((line E).coord x () / c))^2 = 1)
    rw [mul_div_cancel₀ _ hc]
    exact not_or.mpr h⟩
  left_inv := by
    intro w
    apply Subtype.ext
    dsimp only
    rw [(line E).coord_point, mul_div_cancel_left₀ _ hc]
  right_inv := by
    intro x
    apply (line E).injective_coord
    rw [(line E).coord_point]
    funext j
    cases j
    exact mul_div_cancel₀ _ hc
  continuous_toFun := by
    apply (line E).continuous_of_coord
    simp only [(line E).coord_point]
    exact continuous_pi fun _ => continuous_const.mul continuous_subtype_val
  continuous_invFun :=
    (((continuous_apply ()).comp (line E).continuous_coord).div_const c).subtype_mk _

/-- Extra holes do not affect the required projection of based loop classes.
The proof keeps the given base point on the marked line. -/
theorem covers_of_coordinate (m : Marking P (line E).H) (c : ℂ) (hc : c ≠ 0)
    (finite : ∀ t, (↑(P.U t) : Set ℂ)ᶜ.Finite)
    (formula : ∀ z : ↥P.dom, (line E).coord (m.base z) () = c * z.val.2) :
    CoversLoops m := by
  intro x _ p
  let t := P.base x
  let S := (↑(P.U t) : Set ℂ)ᶜ
  let g : C(↥Sᶜ, ↥P.dom) :=
    ⟨fun w => ⟨(t, w.val), of_not_not w.property⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  have a : missing c ⊆ S := by
    intro w hw hw'
    let z : ↥P.dom := ⟨(t,w), hw'⟩
    have good := (good_iff E _).mp ((line E).good_coord (m.base z))
    rw [formula] at good
    exact Or.elim hw good.1 good.2
  let y : ↥Sᶜ := ⟨P.z x, fun bad => bad (P.mem x)⟩
  have e : (line E).H.loc (m.mark x) = (m.base.comp g) y := m.agrees x
  obtain ⟨q, hq⟩ := lift_loop (finite t) a (chartAt E c hc) (m.base.comp g) (by
    intro w
    apply (line E).injective_coord
    funext j
    cases j
    exact (formula (g w)).trans (congrFun ((line E).coord_point _
      (allowed (E := E) (Plane.forget a w).property)) ()).symm) y (p.cast e.symm e.symm)
  exact ⟨q.map g.continuous, fun _ => rfl, hq.pathCast e e⟩

end Coordinates

/-- On any ordinary domain of the original cusp coordinate, including
a punctured disk, the substitution used for the scalar line is a cover. -/
theorem square_cover {D : Set ℂ} (nz : ∀ z ∈ D, z ≠ 0) :
    IsCoveringMapOn (fun w : ℂ => w^2) D :=
  (isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).mono nz

variable {H : Hall} (C : Cage H) (hi : Complex.I ∈ H.E)

/-- Project to the Legendre coordinate i w on the full punctured cage.
The equations hold for all lifts of every ordinary point. -/
theorem projection (cusp : C.cusp)
    (pos : algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes)
    (neg : -algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes) :
    ∃ f : Pass C.W (line H.E).H, f.ψ ((line H.E).X () ^ 2) = -(C.w ^ 2) ∧
      (∀ x : C.W.Pt, (line H.E).coord (f.pt x) () = Complex.I * x C.w) ∧
      ∀ x : C.W.Mark, coord (f.lift x) ^ 2 = -(C.W.eval x C.w ^ 2) := by
  let i : H.E := ⟨Complex.I, hi⟩
  let t : C.W.A := algebraMap H.E C.B i * C.w
  have value (x : C.W.Pt) : x t = Complex.I * x C.w := by
    change x.toRingHom (algebraMap C.W.E C.W.A i * C.w) = _
    rw [map_mul, Sol.coe_toRingHom, x.commutes] <;> rfl
  have ok : (line H.E).Defined C.W le_rfl (fun _ => t) := by
    apply ((line H.E).defined_iff ..).mpr
    intro x
    rw [good_iff]
    change x t ≠ 0 ∧ (x t)^2 ≠ 1
    have nz := C.pt_clear x 0 cusp
    rw [map_zero] at nz
    rw [value, mul_pow, Complex.I_sq, neg_one_mul]
    refine ⟨mul_ne_zero Complex.I_ne_zero nz, ?_⟩
    intro eq
    have sq : (x C.w)^2 = Complex.I^2 := by
      rw [Complex.I_sq]
      exact neg_eq_iff_eq_neg.mp eq
    have atI : C.baseHom.pt x (algebraMap H.E H.A i) = Complex.I :=
      (C.baseHom.pt x).commutes i
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
    · exact C.pt_clear x _ pos (h.trans atI.symm)
    · apply C.pt_clear x _ neg
      rw [map_neg, atI]
      exact h
  let g := (line H.E).liftHom C.W le_rfl (fun _ => t) ok
  obtain ⟨f, hf⟩ := g.exists_pass
  have X : f.ψ ((line H.E).X ()) = t := by
    rw [hf]
    exact (line H.E).liftHom_X _ _ _ _ ()
  have square : f.ψ ((line H.E).X () ^ 2) = -(C.w ^ 2) := by
    have ii : i ^ 2 = -1 := Subtype.ext Complex.I_sq
    rw [map_pow, X]
    change (algebraMap H.E C.B i * C.w) ^ 2 = _
    rw [mul_pow, ← map_pow, ii, map_neg, map_one, neg_one_mul]
  refine ⟨f, square, fun x => ?_, fun x => ?_⟩
  · change x (f.ψ ((line H.E).X ())) = _
    rw [X]
    exact value x
  · rw [coord, ← map_pow, f.eval_lift, RingHom.comp_apply, square, map_neg, map_pow]

/-- Keep the prescribed arithmetic placement. All auxiliary marks lie
above the single CM point with coordinate i. -/
theorem placed_projection {π : T → H.Pt}
    (p : Placement C P (fun t => (π t).toRingHom))
    (cusp : C.cusp) (aux : C.aux = 1)
    (pos : algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes)
    (neg : -algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes) :
    ∃ (f : Pass C.W (line H.E).H) (s : (line H.E).H.Mark),
      coord s = Complex.I ∧ f.ψ ((line H.E).X () ^ 2) = -(C.w ^ 2) ∧
      (∀ x : C.W.Mark, coord (f.lift x) ^ 2 = -(C.W.eval x C.w ^ 2)) ∧
      (∀ x ∈ P.landing, (line H.E).H.loc s = (line H.E).H.loc (f.lift (p.mark x))) ∧
      CoversLoops (project (placed p) f) := by
  obtain ⟨f, square, eq, par⟩ := projection C hi cusp pos neg
  have good : (fun _ : Unit => Complex.I) ∈ (line H.E).good :=
    (good_iff H.E _).mpr ⟨Complex.I_ne_zero, by rw [Complex.I_sq]; norm_num⟩
  obtain ⟨s, hs⟩ := (line H.E).H.surjective ((line H.E).point _ good)
  have root : coord s = Complex.I := by
    change (line H.E).coord ((line H.E).H.loc s) () = _
    rw [hs, (line H.E).coord_point] <;> rfl
  refine ⟨f, s, root, square, par, ?_, ?_⟩
  · intro x hx
    apply loc_of_eq
    have one : C.W.loc (p.mark x) C.w = 1 := by
      rw [p.val, show P.z x = _ from hx, ← p.aux, aux, map_one]
    rw [root]
    change Complex.I = (line H.E).coord ((line H.E).H.loc (f.lift (p.mark x))) ()
    rw [f.loc_lift, eq, one, mul_one]
  · apply covers_of_coordinate _ Complex.I Complex.I_ne_zero
    · intro t
      apply (Set.finite_range (fun h : ↥C.holes => π t h)).subset
      intro w hw
      by_contra n
      exact hw ((p.mem t w).mpr (fun h e => n ⟨h, e.symm⟩))
    · intro z
      change (line H.E).coord (f.pt ((placed p).base z)) () = _
      rw [eq]
      have avoid : ∀ i ∈ C.holes, z.val.2 ≠ π z.val.1 i :=
        fun i hi => (p.mem _ _).mp z.property ⟨i, hi⟩
      exact congrArg (Complex.I * ·) (C.ptW (π z.val.1) z.val.2 avoid)

end SectionConjecture.LogBound.LegendreBlock.TateLanding
end
