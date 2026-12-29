import SectionConjecture.LogBound.PlaneAnchor.FaceContinuation
import SectionConjecture.LogBound.PlaneAnchor.BandMarking
import SectionConjecture.LogBound.PlaneAnchor.StripPoints

/-!
# Correcting plane markings along the coefficient face

Only the plane moves in this comparison. At the two ends of a short
strip its logarithm and the ray logarithms can differ by a term tending
to zero. Keep the entire positive turn over the strip to identify the
monodromy in the transported marking.
-/
set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LinkFrame LegendreFamily
open scoped Topology unitInterval KaehlerDifferential Kronecker

open GradedPolarizationLaws
local notation "φ" => algebraMap ℚ ℂ
local notation "ψ" => algebraMap ℚ ℚ_[2]

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}
    {A : S.H.Mark → Matrix n c ℚ} {D : P.ZeroSection}

namespace Ends

open Set

local notation "ρ" => GeneralLinearGroup.map (n := n) ψ

variable {s t : (polyChart S τ).H.Mark}
    {a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)}
    {b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t)}

/-- A single lifted path of punctured discs. `z` is a logarithm of the
*plane* coordinate. Its endpoint errors include the inverse multiplier.
The locations close after a turn but the markings need not close. -/
structure Sweep (D : P.ZeroSection) {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) where
  ε : I
  pos : 0 < ε
  m : (I × I) × I → P.star.U.H.Mark
  cont : ContinuousOn m ((univ ×ˢ Ioo 0 ε) ×ˢ univ)
  z : I × I → ℂ
  arg : ContinuousOn z (univ ×ˢ Ioo 0 ε)
  xy : I → P.Y.Pt
  time : ∀ i, xy i (P.p (MvPolynomial.X none)) = 0
  base : ∀ i, P.x.pt (xy i) = D.π.pt (p i)
  coord : ∀ v : (I × I) × I, v.1.2 ∈ Ioo 0 ε →
    Puiseux.q (z v.1 + (v.2 : ℝ)) =
      P.star.loc.pt (P.star.U.H.loc (m v)) (P.p (MvPolynomial.X none))
  closed : ∀ v : I × I, v.2 ∈ Ioo 0 ε → P.star.U.H.loc (m (v,0)) = P.star.U.H.loc (m (v,1))
  approach : ∀ i θ, Tendsto (fun v => P.star.loc.pt (P.star.U.H.loc (m v)))
    (𝓝[(univ ×ˢ Ioi 0) ×ˢ univ] ((i,(0 : I)),θ)) (𝓝 (xy i))
  left : Tendsto (fun r => z (0,r) - a.ray.z r) (𝓝[>] (0 : I)) (𝓝 0)
  right : Tendsto (fun r => z (1,r) - b.ray.z r) (𝓝[>] (0 : I)) (𝓝 0)
  path : ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r,
    Follows P.star.U.H (D.l.sendLift _ _ ((cut a r hr).up (cut b r hr) ((polyChart S τ).H.sail ⟦p⟧)))
      (fun i => m ((i,r),0))

/-- The plane and multiplier charts with the *given* projection and rays.
For `StripChart.of_points` use the principal open defining P. Evaluation
is unique by localization, including the inverse multiplier. Project
each ray with `FaceRay.of_multiplier_face` using the coefficients of P. -/
structure Charts (D : P.ZeroSection) where
  plane : PlaneAnchor.Transport.StripChart (D := (polyChart S τ).H) (U := D.M.star.U.H)
    (J := P.star.U.H)
    (D.M.edge P.chart.smooth_t D.h0) D.M.δ P.coords
    (D.M.i.ψ.comp P.p.toRingHom) (PlaneAnchor.Transport.stripEval D.π)
  ray : ∀ (s : (polyChart S τ).H.Mark)
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)),
    PlaneAnchor.Transport.FaceRay (D := (polyChart S τ).H) (U := D.M.star.U.H)
      (D.M.edge P.chart.smooth_t D.h0) D.M.δ
      (D.M.i.ψ.comp P.p.toRingHom) (PlaneAnchor.Transport.stripEval D.π) a

omit [Current] in
/-- Evaluation of the plane coordinates is continuous in the face point and the time. -/
private lemma stripEval_cont (π : Pass (polyChart S τ).H S.H) :
    Continuous fun q : (polyChart S τ).H.Pt × ℂ =>
      PlaneAnchor.Transport.stripEval π q.1 q.2 := by
  refine continuous_points.mpr fun g => ?_
  induction g using MvPolynomial.induction_on with
  | C r =>
    simp only [PlaneAnchor.Transport.stripEval, MvPolynomial.eval₂Hom_C]
    exact (Sol.continuous_apply (π.ψ r)).comp continuous_fst
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, PlaneAnchor.Transport.stripEval, MvPolynomial.eval₂Hom_X']
    refine hp.mul ?_
    cases j with
    | none => exact continuous_snd
    | some j => exact (Sol.continuous_apply _).comp continuous_fst

omit [Current] in
/-- At time zero the plane point is the restriction along the face map. -/
private lemma stripEval_face (D : P.ZeroSection) (d : (polyChart S τ).H.Pt) :
    PlaneAnchor.Transport.stripEval D.π d 0 = (d.toRingHom.comp D.ρ).comp P.p.toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
  · rw [PlaneAnchor.Transport.stripEval, MvPolynomial.eval₂Hom_C]
    change d (D.π.ψ r) = d (D.ρ (P.p (MvPolynomial.C r)))
    rw [D.hπ, D.hρ, MvPolynomial.aeval_C]
    rfl
  · rw [PlaneAnchor.Transport.stripEval, MvPolynomial.eval₂Hom_X']
    change _ = d.toRingHom (D.ρ (P.p (MvPolynomial.X j)))
    rw [D.hρ, MvPolynomial.aeval_X]
    cases j with
    | none => exact (map_zero d.toRingHom).symm
    | some j => rfl

omit [Current] [Finite ι] [Finite τ] in
/-- A point of the punctured chart with prescribed coordinates, by localization. -/
private lemma coords_point (g : MvPolynomial (Option τ) S.A →+* ℂ)
    (hc : ∀ r : E, g (MvPolynomial.C (algebraMap E S.A r)) = algebraMap E ℂ r)
    (hF : IsUnit (g f)) (ht : IsUnit (g (MvPolynomial.X none))) :
    ∃ x, P.coords x = g := by
  let := P.p.toRingHom.toAlgebra
  have := P.away
  let q : P.Y.A →+* ℂ := IsLocalization.Away.lift f hF
  have hq (p) : q (P.p p) = g p := IsLocalization.Away.lift_eq f hF p
  have comm (r : E) : q (algebraMap E P.Y.A r) = algebraMap E ℂ r := by
    rw [← P.p.commutes, hq, IsScalarTower.algebraMap_apply E S.A (MvPolynomial (Option τ) S.A)]
    exact hc r
  let y : P.Y.H.Pt := ⟨q, comm⟩
  have hy : y ∈ Set.range P.star.loc.pt := by
    rw [P.star.range_pt]
    change q (P.p (MvPolynomial.X none)) ≠ 0
    rw [hq]
    exact ht.ne_zero
  obtain ⟨k, hk⟩ := hy
  exact ⟨k, RingHom.ext fun p => (congrArg (fun a : P.Y.H.Pt => a (P.p p)) hk).trans (hq p)⟩

omit [Current] in
/-- The strip chart on the principal open where the defining polynomial is
nonzero. The lift to the multiplier chart is unique by localization and by
the free unit, and continuous by the same mapping property into continuous
functions. -/
private lemma strip_chart (D : P.ZeroSection) :
    Nonempty (PlaneAnchor.Transport.StripChart (D := (polyChart S τ).H) (U := D.M.star.U.H)
      (J := P.star.U.H) (D.M.edge P.chart.smooth_t D.h0) D.M.δ P.coords
      (D.M.i.ψ.comp P.p.toRingHom) (PlaneAnchor.Transport.stripEval D.π)) := by
  have he := stripEval_cont (τ := τ) D.π
  let W : Set ((polyChart S τ).H.Pt × ℂ) :=
    {q | PlaneAnchor.Transport.stripEval D.π q.1 q.2 f ≠ 0}
  have ho : IsOpen W := isOpen_ne_fun (continuous_points.mp he f) continuous_const
  have hF (d : (polyChart S τ).H.Pt) : PlaneAnchor.Transport.stripEval D.π d 0 f ≠ 0 := by
    rw [stripEval_face D d]
    let := P.p.toRingHom.toAlgebra
    have := P.away
    exact ((IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) f).map
      (d.toRingHom.comp D.ρ)).ne_zero
  have lift (q : {q : (polyChart S τ).H.Pt × ℂ | q ∈ W ∧ q.2 ≠ 0}) : ∃ y : P.star.U.H.Pt,
      P.coords y = PlaneAnchor.Transport.stripEval D.π q.val.1 q.val.2 := by
    refine coords_point _ (fun r => ?_) (Ne.isUnit q.2.1) ?_
    · rw [PlaneAnchor.Transport.stripEval, MvPolynomial.eval₂Hom_C]
      exact (D.π.pt q.val.1).commutes r
    · rw [PlaneAnchor.Transport.stripEval, MvPolynomial.eval₂Hom_X']
      exact Ne.isUnit q.2.2
  choose y hy using lift
  have hyc : Continuous y := P.coords_continuous y fun g => by
    simp only [hy]
    exact (continuous_points.mp he g).comp continuous_subtype_val
  refine ⟨PlaneAnchor.Transport.StripChart.of_points P D.π D.M P.chart.smooth_t D.h0 W ho hF
    ⟨y, hyc⟩ hy he ?_ ?_ hF (stripEval_face D)⟩
  · intro d b t hb hf
    let := P.p.toRingHom.toAlgebra
    have := P.away
    have hu : IsUnit (PlaneAnchor.Transport.stripEval D.π d (t / b) f) := Ne.isUnit hf
    let q : P.Y.A →+* ℂ := IsLocalization.Away.lift f hu
    have hq : q.comp P.p.toRingHom = PlaneAnchor.Transport.stripEval D.π d (t / b) :=
      IsLocalization.Away.lift_comp f hu
    obtain ⟨v, hv, hδ⟩ := D.M.free.lift q b (Ne.isUnit hb)
    have hcomp : (v.comp D.M.i.ψ).comp P.p.toRingHom =
        PlaneAnchor.Transport.stripEval D.π d (t / b) := by
      rw [hv, hq]
    refine ⟨v, ⟨hδ, hcomp, ?_⟩, ?_⟩
    · have e : v (D.M.i.ψ (P.p (MvPolynomial.X none))) = t / b := by
        have h := RingHom.congr_fun hcomp (MvPolynomial.X none)
        rw [PlaneAnchor.Transport.stripEval, MvPolynomial.eval₂Hom_X'] at h
        exact h
      rw [map_mul, hδ, e, div_mul_cancel₀ t hb]
    · rintro v' ⟨h1, h2, -⟩
      apply D.M.free.ext
      · apply IsLocalization.ringHom_ext (Submonoid.powers f)
        exact h2.trans hcomp.symm
      · rw [h1, hδ]
  · intro T _ d b t v hd hb ht hv
    have hb0 (i : T) : b i ≠ 0 := by
      rw [← (hv i).1]
      exact (D.M.free.unit.map (v i)).ne_zero
    have hd' : Continuous d := (Sol.continuous_iff d).mpr fun r => continuous_points.mp hd r
    have hy (y : P.Y.A) : Continuous fun i => v i (D.M.i.ψ y) := by
      let := P.p.toRingHom.toAlgebra
      have := P.away
      refine continuous_of_away f (fun i => (v i).comp D.M.i.ψ) (fun r => ?_) y
      refine ((continuous_points.mp he r).comp (hd'.prodMk (ht.div hb hb0))).congr fun i => ?_
      exact (RingHom.congr_fun (hv i).2.1 r).symm
    let G : P.Y.A →+* C(T, ℂ) :=
      { toFun := fun y => ⟨fun i => v i (D.M.i.ψ y), hy y⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp
        map_zero' := by ext; simp
        map_add' := fun x y => by ext; simp }
    have hbu : IsUnit (⟨b, hb⟩ : C(T, ℂ)) :=
      (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr hb0
    obtain ⟨H, hH, hHδ⟩ := D.M.free.lift G _ hbu
    have key (i : T) (x : D.M.B.A) : v i x = H x i := by
      let ev : C(T, ℂ) →+* ℂ :=
        { toFun := fun g => g i
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have e : v i = ev.comp H := by
        apply D.M.free.ext
        · rw [RingHom.comp_assoc, hH]
          ext y
          rfl
        · rw [RingHom.comp_apply, hHδ]
          exact (hv i).1
      exact RingHom.congr_fun e x
    exact continuous_points.mpr fun x => (H x).continuous.congr fun i => (key i x).symm

omit [Current] in
/-- Project a ray of the multiplier chart to the full face, keeping the
free coefficients and the original base. -/
private lemma face_ray (D : P.ZeroSection) (s : (polyChart S τ).H.Mark)
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)) :
    Nonempty (PlaneAnchor.Transport.FaceRay (D := (polyChart S τ).H) (U := D.M.star.U.H)
      (D.M.edge P.chart.smooth_t D.h0) D.M.δ
      (D.M.i.ψ.comp P.p.toRingHom) (PlaneAnchor.Transport.stripEval D.π) a) := by
  let g (i : I) : MvPolynomial τ S.A →+* ℂ := ((a.ray.point i).comp D.M.i.ψ).comp
    (P.p.toRingHom.comp (MvPolynomial.rename some).toRingHom)
  have hE (i : I) (r : E) : a.ray.point i (algebraMap E D.M.B.A r) = algebraMap E ℂ r := by
    by_cases h : i = 0
    · subst h
      rw [a.runs.start]
      have e1 : algebraMap E D.M.B.A r = D.M.i.ψ (algebraMap E P.Y.A r) := (D.M.i.comm r).symm
      have e2 : D.M.r (D.M.i.ψ (algebraMap E P.Y.A r)) = D.ρ (algebraMap E P.Y.A r) :=
        RingHom.congr_fun D.M.face _
      have e3 : D.ρ (algebraMap E P.Y.A r) = algebraMap E (MvPolynomial τ S.A) r := by
        rw [← P.p.commutes r, D.hρ]
        exact ((MvPolynomial.aeval (R := S.A) (S₁ := MvPolynomial τ S.A)
          (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
            (MvPolynomial.X : τ → MvPolynomial τ S.A) 0)).restrictScalars E).commutes r
      change (polyChart S τ).H.loc s (D.M.r (algebraMap E D.M.B.A r)) = _
      rw [e1, e2, e3]
      exact ((polyChart S τ).H.loc s).commutes r
    · rw [a.loc i (unitInterval.pos_iff_ne_zero.mpr h)]
      exact (congrArg (D.M.star.U.H.eval (a.lift i)) (D.M.star.loc.comm r)).trans
        ((D.M.star.U.H.loc (a.lift i)).commutes _)
  have comm (i : I) (r : E) :
      g i (algebraMap E (MvPolynomial τ S.A) r) = algebraMap E ℂ r := by
    have e1 : MvPolynomial.rename (R := S.A) (some : τ → Option τ)
        (algebraMap E (MvPolynomial τ S.A) r) = algebraMap E (MvPolynomial (Option τ) S.A) r :=
      ((MvPolynomial.rename some).restrictScalars E).commutes r
    have e2 : D.M.i.ψ (algebraMap E P.Y.A r) = algebraMap E D.M.B.A r := D.M.i.comm r
    change a.ray.point i (D.M.i.ψ (P.p (MvPolynomial.rename some (algebraMap E _ r)))) = _
    rw [e1, P.p.commutes, e2]
    exact hE i r
  let d : C(I, (polyChart S τ).H.Pt) := ⟨fun i => ⟨g i, comm i⟩, (Sol.continuous_iff _).mpr
    fun r => continuous_points.mp a.runs.cont (D.M.i.ψ (P.p (MvPolynomial.rename some r)))⟩
  refine ⟨⟨d, Sol.ext fun (y : MvPolynomial τ S.A) => ?_, fun i => ?_⟩⟩
  · change a.ray.point 0 (D.M.i.ψ (P.p (MvPolynomial.rename some y))) = _
    rw [a.runs.start]
    change (polyChart S τ).H.loc s (D.M.r (D.M.i.ψ (P.p (MvPolynomial.rename some y)))) = _
    rw [show D.M.r (D.M.i.ψ (P.p (MvPolynomial.rename some y))) =
      D.ρ (P.p (MvPolynomial.rename some y)) from RingHom.congr_fun D.M.face _, D.hρ,
      MvPolynomial.aeval_rename]
    exact congrArg ((polyChart S τ).H.loc s) (MvPolynomial.aeval_X_left_apply y)
  · have hδ : a.ray.point i D.M.δ ≠ 0 := (D.M.free.unit.map (a.ray.point i)).ne_zero
    have ht : a.ray.point i (D.M.edge P.chart.smooth_t D.h0).t / a.ray.point i D.M.δ =
        a.ray.point i (D.M.i.ψ (P.p (MvPolynomial.X none))) := by
      rw [show a.ray.point i (D.M.edge P.chart.smooth_t D.h0).t =
          a.ray.point i (D.M.i.ψ (P.p (MvPolynomial.X none))) * a.ray.point i D.M.δ from
        map_mul (a.ray.point i) _ _, mul_div_cancel_right₀ _ hδ]
    rw [ht]
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · rw [PlaneAnchor.Transport.stripEval, MvPolynomial.eval₂Hom_C]
      change _ = d i (D.π.ψ r)
      rw [D.hπ]
      change _ = a.ray.point i (D.M.i.ψ (P.p (MvPolynomial.rename some (MvPolynomial.C r))))
      rw [MvPolynomial.rename_C]
      rfl
    · rw [PlaneAnchor.Transport.stripEval, MvPolynomial.eval₂Hom_X']
      cases j with
      | none => rfl
      | some j =>
        change _ = a.ray.point i (D.M.i.ψ (P.p (MvPolynomial.rename some (MvPolynomial.X j))))
        rw [MvPolynomial.rename_X]
        rfl

set_option linter.unusedSectionVars false in
/-- Supply the two fields of `Charts` from the localization of the
polynomial algebra and the free unit (see `Charts` and `StripFace`). -/
theorem charts (D : P.ZeroSection) : Nonempty (Charts D) := by
  exact ⟨⟨(strip_chart D).some, fun s a => (face_ray D s a).some⟩⟩

/-- Use `StripChart.join` on the given two rays, lift the short band
and its turn by simple connectivity, and apply
`Band.Marking.follows` on the cuts. For the logarithm subtract the
principal log of the multiplier divided by the Tate period. -/
theorem sweep (D : P.ZeroSection) (chart : Charts D) {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) :
    ∃ q, p.Homotopic q ∧ Nonempty (Sweep D a b q) := by
  sorry

/-- A rational change of the plane rows on one ray. -/
def Reads (D : P.ZeroSection) (X : Coeff P.star.U.H n) (N : Matrix n n ℚ)
    (U : S.H.Pt → Matrix n n ℂ) {s : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)) (B : GL n ℚ) : Prop :=
  Tendsto (fun i => (1 - a.ray.z i • N.map φ) *
    (B.val.map φ * ((X.pull D.l).P (a.lift i)).val))
    (𝓝[>] (0 : I)) (𝓝 (U (D.π.pt ((polyChart S τ).H.loc s))))

/-- Plane part of the path comparison. B may jump when the local
rational rows change. R is continuous in the marking on the strip. -/
def Move (D : P.ZeroSection) (X : Coeff P.star.U.H n) (U : S.H.Pt → Matrix n n ℂ)
    {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) (A B : GL n ℚ) : Prop :=
  ∃ (R : I → GL n ℂ) (G : I → GL n ℚ), Continuous (fun i => (R i).val) ∧
    (∀ i, (G i).val.map φ * (R i).val = U (D.π.pt (p i))) ∧
    ρ B * (X.pull D.l).tr _ _ (a.up b ((polyChart S τ).H.sail ⟦p⟧)) = ρ (G 1 * (G 0)⁻¹) * ρ A

variable (h : P.Boundary V N U) (hu : ∀ x, IsUnit (U x))
    (sound : Continuous V.P) (per : X.P = V.P)
    (arith : X.toArithmeticSystem = V.toArithmeticSystem)
    {p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)}

include h hu sound in
/-- Apply the marked strip expansion on connected windows through each
angle. As in `Boundary.strips`, undo the rational change in `expansion`,
retaining that change to convert the local regular value back to U.
`MarkedStrip.regular_along_path` gives continuity in the transported
marking. Restore each saved change in G before untwisting by N. -/
theorem regular (w : Sweep D a b p) :
    ∃ (R : I → GL n ℂ) (G : I → GL n ℚ),
      Continuous (fun i => (R i).val) ∧
      (∀ i, (G i).val.map φ * (R i).val = U (D.π.pt (p i))) ∧
      ∀ i, Tendsto (fun r => (1 - w.z (i,r) • N.map φ) *
        ((G i).val.map φ * (V.P (w.m ((i,r),0))).val))
        (𝓝[>] (0 : I)) (𝓝 (U (D.π.pt (p i)))) := by
  sorry

include per arith in
/-- Apply `final_shift` at the two ends of the strip. The two shifts
compare the actual lifts with m. Compose them with G at the endpoints,
apply `tr_of_short` to the same cuts, and remove the two vanishing
logarithm errors using square zero. -/
theorem endpoints (sq : N * N = 0) (w : Sweep D a b p)
    (R : I → GL n ℂ) (G : I → GL n ℚ) (cont : Continuous (fun i => (R i).val))
    (eq : ∀ i, (G i).val.map φ * (R i).val = U (D.π.pt (p i)))
    (lim : ∀ i, Tendsto (fun r => (1 - w.z (i,r) • N.map φ) *
      ((G i).val.map φ * (V.P (w.m ((i,r),0))).val))
      (𝓝[>] (0 : I)) (𝓝 (U (D.π.pt (p i))))) :
    ∃ A B, Reads D X N U a A ∧ Reads D X N U b B ∧ Move D X U a b p A B := by
  sorry

set_option linter.unusedSectionVars false in
/-- The two normalized matrices have the same invertible limit.
Their quotient tends to 1 and is a degree at most two polynomial in the
ray logarithm, whose norm tends to infinity. All positive-degree
coefficients vanish, and the constant term forces the same correction. -/
theorem unique (sq : N * N = 0) (hu : ∀ x, IsUnit (U x)) {A B : GL n ℚ}
    (ha : Reads D X N U a A) (hb : Reads D X N U a B) : A = B := by
  have : NeBot (𝓝[>] (0 : I)) := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  let z := a.ray.z
  let K : Matrix n n ℂ := N.map φ
  let W (i : I) : Matrix n n ℂ := ((X.pull D.l).P (a.lift i)).val
  let u := U (D.π.pt ((polyChart S τ).H.loc s))
  let C : Matrix n n ℂ := (B * A⁻¹).val.map φ
  let L := C * K - K * C
  let Q := K * C * K
  let M (i : I) := (1 - z i • K) * (A.val.map φ * W i)
  let Mb (i : I) := (1 - z i • K) * (B.val.map φ * W i)
  have hM : Tendsto M (𝓝[>] 0) (𝓝 u) := ha
  have hMb : Tendsto Mb (𝓝[>] 0) (𝓝 u) := hb
  have hKK : K * K = 0 := by
    change N.map φ * N.map φ = 0
    rw [← Matrix.map_mul, sq, Matrix.map_zero _ (map_zero _)]
  have hCA : C * A.val.map φ = B.val.map φ := by
    change (B * A⁻¹).val.map φ * A.val.map φ = B.val.map φ
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel_right]
  have hK (w : ℂ) : (1 + w • K) * (1 - w • K) = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hKK, smul_zero, smul_zero, sub_zero, sub_add_cancel]
  -- The quotient of the two normalized matrices is a polynomial in the logarithm.
  have hT (i : I) : Mb i = (C + z i • L - z i ^ 2 • Q) * M i := by
    have e : (1 - z i • K) * C * (1 + z i • K) = C + z i • L - z i ^ 2 • Q := by
      simp only [L, Q, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, pow_two]
      abel
    rw [← e]
    change (1 - z i • K) * (B.val.map φ * W i) =
      (1 - z i • K) * C * (1 + z i • K) * ((1 - z i • K) * (A.val.map φ * W i))
    rw [← hCA]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 + z i • K), hK, Matrix.one_mul]
  -- The ray logarithm tends to infinity.
  have hz := high_of_q (z := z) ((ray_zero a).congr' (by
    filter_upwards [self_mem_nhdsWithin] with i hi
    exact (a.runs.exp i (ray_ne a hi)).symm))
  have hn := LegendreTest.escapes hz
  have hinv : Tendsto (fun i => (z i)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hn)
  have hne : ∀ᶠ i in 𝓝[>] (0 : I), z i ≠ 0 :=
    (hn.eventually (eventually_gt_atTop 0)).mono fun i h => norm_pos_iff.mp h
  -- A coefficient vanishes once a vanishing multiple of the quotient isolates it.
  have lim (F : I → Matrix n n ℂ) (G : Matrix n n ℂ) (k : I → ℂ)
      (hk : Tendsto k (𝓝[>] 0) (𝓝 0)) (hF : Tendsto F (𝓝[>] 0) (𝓝 G))
      (he : ∀ᶠ i in 𝓝[>] (0 : I), k i • Mb i = F i * M i) : G = 0 := by
    have h1 : Tendsto (fun i => k i • Mb i) (𝓝[>] 0) (𝓝 0) := by
      simpa using hk.smul hMb
    have h2 : Tendsto (fun i => F i * M i) (𝓝[>] 0) (𝓝 (G * u)) := hF.mul hM
    exact (hu _).mul_left_eq_zero.mp
      (tendsto_nhds_unique (h2.congr' (he.mono fun i h => h.symm)) h1)
  have hQ : Q = 0 := by
    refine neg_eq_zero.mp (lim (fun i => (z i)⁻¹ ^ 2 • C + (z i)⁻¹ • L - Q) (-Q)
      (fun i => (z i)⁻¹ ^ 2) (by simpa using hinv.pow 2) ?_ ?_)
    · simpa using (((hinv.pow 2).smul_const C).add (hinv.smul_const L)).sub_const Q
    · filter_upwards [hne] with i h
      have e1 : (z i)⁻¹ ^ 2 * z i = (z i)⁻¹ := by
        rw [pow_two, mul_assoc, inv_mul_cancel₀ h, mul_one]
      have e2 : (z i)⁻¹ ^ 2 * z i ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ h, one_pow]
      rw [hT i, ← Matrix.smul_mul, smul_sub, smul_add, smul_smul, smul_smul, e1, e2, one_smul]
  have hL : L = 0 := by
    refine lim (fun i => (z i)⁻¹ • C + L) L (fun i => (z i)⁻¹) hinv ?_ ?_
    · simpa using (hinv.smul_const C).add_const L
    · filter_upwards [hne] with i h
      rw [hT i, hQ, ← Matrix.smul_mul, smul_zero, sub_zero, smul_add, smul_smul,
        inv_mul_cancel₀ h, one_smul]
  -- The constant term is then the identity.
  have hC : C = 1 := by
    have h1 : Tendsto Mb (𝓝[>] 0) (𝓝 (C * u)) := by
      refine (tendsto_const_nhds.mul hM).congr fun i => ?_
      rw [hT i, hL, hQ, smul_zero, smul_zero, add_zero, sub_zero]
    exact (hu _).mul_right_cancel ((tendsto_nhds_unique h1 hMb).trans (one_mul _).symm)
  have hB : B.val.map φ = A.val.map φ := by
    rw [← hCA, hC, Matrix.one_mul]
  exact (Units.ext (Matrix.map_injective (algebraMap ℚ ℂ).injective hB)).symm

/-- Recover inertia by moving to the same ray with logarithm increased
by one. Its new correction is the positive turn times the old one.
Lift the constant path up to homotopy and use the continuity of the
strip reading to identify its two endpoint rows. -/
theorem inertia (sq : N * N = 0) (C : Continued S.H N U)
    (all : ∀ (s t : (polyChart S τ).H.Mark)
      (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
      (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
      (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t))
      (A B), Reads D X N U a A → Reads D X N U b B →
        ∃ q, p.Homotopic q ∧ Move D X U a b q A B)
    {A : GL n ℚ} (ha : Reads D X N U a A) :
    ρ A * (X.pull D.l).tr _ _ a.inertia = ρ (turnMatrix N sq)⁻¹ * ρ A := by
  sorry

omit [Current] [Fintype c] [DecidableEq c] in
include per in
/-- Push through the strict square. The projected ray has exactly the
original lift and logarithm, and the projected base point is unchanged
by the section equation. -/
theorem section_reads (v : SectionValues D V N U A) (s : S.H.Mark) :
    Reads D X N U (sectionRay D.square v.ray s) (v.change s) := by
  let T := fun x : (polyChart S τ).H.Pt =>
    MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) x.toRingHom
  have cast_reads {x y} (e : x = y) (a : T x) :
      (cast (congrArg T e) a).lift = a.lift ∧ (cast (congrArg T e) a).ray.z = a.ray.z := by
    subst y
    exact ⟨rfl, rfl⟩
  have facts := cast_reads (D.s.loc_lift s).symm
    (D.square.push (x := S.H.loc s) (v.ray s))
  have hz : (sectionRay D.square v.ray s).ray.z = (v.ray s).ray.z := facts.2
  have hl (i : I) : D.l.lift ((sectionRay D.square v.ray s).lift i) = (v.ray s).lift i := by
    have h : (sectionRay D.square v.ray s).lift = D.k.lift ∘ (v.ray s).lift := facts.1
    rw [h]
    exact congrArg (fun p : Pass P.star.U.H P.star.U.H => p.lift ((v.ray s).lift i)) D.marked
  unfold Reads
  rw [← D.π.loc_lift, Calibration.retract, hz]
  apply (v.reads s).congr'
  filter_upwards with i
  change _ = (1 - (v.ray s).ray.z i • N.map φ) *
    ((v.change s).val.map φ * (X.P (D.l.lift ((sectionRay D.square v.ray s).lift i))).val)
  rw [hl, per]

include h hu sound per arith in
theorem crossing (D : P.ZeroSection) {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) :
    ∃ A B q, Reads D X N U a A ∧ Reads D X N U b B ∧ p.Homotopic q ∧ Move D X U a b q A B := by
  obtain ⟨q, hq, ⟨w⟩⟩ := sweep D (charts D).some a b p
  obtain ⟨R, G, hc, eq, lim⟩ := regular h hu sound w
  obtain ⟨A, B, ha, hb, mv⟩ := endpoints per arith h.square w R G hc eq lim
  exact ⟨A, B, q, ha, hb, hq, mv⟩

include h hu sound per arith in
theorem move {A B : GL n ℚ} (ha : Reads D X N U a A) (hb : Reads D X N U b B)
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) :
    ∃ q, p.Homotopic q ∧ Move D X U a b q A B := by
  obtain ⟨A', B', q, hA, hB, hq, mv⟩ := crossing h hu sound per arith D a b p
  rw [unique h.square hu ha hA, unique h.square hu hb hB]
  exact ⟨q, hq, mv⟩

omit [Current] in
theorem restore {m : Type} [Fintype m] [DecidableEq m]
    {N : Matrix m m ℚ} (sq : N * N = 0) (z : ℂ) (W : Matrix m m ℂ) :
    W = (1 + z • N.map φ) * ((1 - z • N.map φ) * W) := by
  have h : N.map φ * N.map φ = 0 := by
    rw [← Matrix.map_mul, sq, Matrix.map_zero _ (map_zero _)]
  rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h, smul_zero, sub_zero,
    sub_add_cancel, Matrix.one_mul]

end Ends
end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
