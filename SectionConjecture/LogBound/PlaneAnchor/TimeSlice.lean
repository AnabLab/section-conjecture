import SectionConjecture.LogBound.PlaneAnchor.FaceLocation

/-!
# A transverse disk through a point of the time-zero face

For C2.12–13 of #2721, a localization chart permits time to vary with all
other coordinates fixed. Only the germ of this disk at zero will be used.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi MvPolynomial Filter Topology
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

/-- Vary time around a point of the zero face, keeping its base point and free
coefficients fixed. The disk stays in the chart obtained by inverting `F`. -/
theorem PlaneChart.exists_zero_slice
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F) (x : P.Y.H.Pt)
    (hx : x (P.p (MvPolynomial.X none)) = 0) :
    ∃ (r : ℝ) (hr : 0 < r) (d : C(↥(Metric.ball (0 : ℂ) r), P.Y.H.Pt)),
      d ⟨0, Metric.mem_ball_self hr⟩ = x ∧
        ∀ w, (d w).toRingHom.comp P.p.toRingHom =
          MvPolynomial.eval₂Hom (P.x.pt x).toRingHom
            (splice (fun j => x (P.p (MvPolynomial.X (some j)))) w.val) := by
  let G (j : τ) : ℂ := x (P.p (X (some j)))
  let g (w : ℂ) : MvPolynomial (Option τ) S.A →+* ℂ :=
    eval₂Hom (P.x.pt x).toRingHom (splice G w)
  have eval_C (w : ℂ) (a : S.A) : g w (C a) = P.x.pt x a := eval₂Hom_C _ _ _
  have eval_X (w : ℂ) (i : Option τ) : g w (X i) = splice G w i := eval₂Hom_X' _ _ _
  have hg (a : MvPolynomial (Option τ) S.A) : Continuous (fun w : ℂ => g w a) := by
    refine FaceLocation.continuous_eval (S := S) (b := fun _ : ℂ => P.x.pt x) (v := splice G)
      continuous_const (fun i => ?_) a
    cases i with
    | none => exact continuous_id
    | some j => exact continuous_const
  have hg0 : g 0 = x.toRingHom.comp P.p.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · rw [eval_C, RingHom.comp_apply]
      change x (P.x.ψ a) = x (P.p (C a))
      rw [P.coeff]
    · rw [eval_X, RingHom.comp_apply]
      cases i with
      | none => exact hx.symm
      | some j => rfl
  let := P.p.toRingHom.toAlgebra
  have : IsLocalization.Away F P.Y.A := P.away
  have hF : g 0 F ≠ 0 := by
    rw [hg0, RingHom.comp_apply]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) F).map x.toRingHom).ne_zero
  have openF : IsOpen {w : ℂ | g w F ≠ 0} := isOpen_ne_fun (hg F) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (openF.mem_nhds hF)
  let B := ↥(Metric.ball (0 : ℂ) r)
  have unitF (w : B) : IsUnit (g w.val F) := (hball w.property).isUnit
  let q (w : B) : P.Y.A →+* ℂ := IsLocalization.Away.lift F (unitF w)
  have hq (w : B) : (q w).comp P.p.toRingHom = g w.val :=
    IsLocalization.Away.lift_comp F (unitF w)
  have comm (w : B) (e : E) : q w (algebraMap E P.Y.A e) = algebraMap E ℂ e := by
    rw [← P.p.commutes]
    change ((q w).comp P.p.toRingHom) (algebraMap E (MvPolynomial (Option τ) S.A) e) = _
    rw [hq, IsScalarTower.algebraMap_apply E S.A (MvPolynomial (Option τ) S.A)]
    exact (eval_C w.val _).trans ((P.x.pt x).commutes' e)
  let y (w : B) : P.Y.H.Pt := ⟨q w, comm w⟩
  have hy : Continuous y := by
    refine (Sol.continuous_iff y).mpr fun a => continuous_of_away F q (fun b => ?_) a
    change Continuous (fun w : B => ((q w).comp P.p.toRingHom) b)
    simp only [hq]
    exact (hg b).comp continuous_subtype_val
  refine ⟨r, hr, ⟨y, hy⟩, ?_, hq⟩
  let w₀ : B := ⟨0, Metric.mem_ball_self hr⟩
  have eq : q w₀ = x.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers F)
    exact (hq w₀).trans hg0
  exact Sol.ext (RingHom.congr_fun eq)

/-- The time slice, defined on the whole parameter plane, is continuous and reads
the time coordinate near the original point of the face. -/
theorem PlaneChart.time_slice
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F) (x : P.Y.H.Pt)
    (hx : x (P.p (MvPolynomial.X none)) = 0) :
    ∃ d : ℂ → P.Y.H.Pt, d 0 = x ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ContinuousAt d w ∧ d w (P.p (MvPolynomial.X none)) = w := by
  classical
  obtain ⟨r, hr, d, h0, hread⟩ := P.exists_zero_slice x hx
  let B := Metric.ball (0 : ℂ) r
  let extend (w : ℂ) : P.Y.H.Pt := if hw : w ∈ B then d ⟨w, hw⟩ else x
  have he (w : ↥B) : extend w.val = d w := dite_eq_left w.property
  have time (w : ↥B) : d w (P.p (X none)) = w.val := by
    have h := RingHom.congr_fun (hread w) (X none)
    rw [RingHom.comp_apply, eval₂Hom_X'] at h
    exact h
  have hc : ContinuousOn extend B :=
    continuousOn_iff_continuous_domRestrict.mpr (d.continuous.congr fun w => (he w).symm)
  refine ⟨extend, (he ⟨0, Metric.mem_ball_self hr⟩).trans h0, ?_⟩
  have hB : B ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ hr
  filter_upwards [hB] with w hw
  refine ⟨hc.continuousAt (Metric.isOpen_ball.mem_nhds hw), ?_⟩
  rw [he ⟨w, hw⟩]
  exact time ⟨w, hw⟩

end SectionConjecture.LogBound.PlaneAnchor
