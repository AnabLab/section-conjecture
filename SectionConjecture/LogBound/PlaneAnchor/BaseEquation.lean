import SectionConjecture.LogBound.PlaneAnchor.AdaptedPeriods
import SectionConjecture.LogBound.PlaneAnchor.AlongHit
import SectionConjecture.LogBound.PlaneAnchor.ChartAnalytic
import SectionConjecture.LogBound.PlaneAnchor.PeriodOverlap
import SectionConjecture.LogBound.PlaneAnchor.PlotThrough
import SectionConjecture.LogBound.PlaneAnchor.SheetDerivative
import SectionConjecture.LogBound.PlaneAnchor.TangentCoefficient
import SectionConjecture.LogBound.PlaneAnchor.TangentExpansion
import SectionConjecture.LogBound.PlaneAnchor.CollectFractions
import SectionConjecture.LogBound.PlaneAnchor.TangentTensor
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Restriction of the plane connection along the zero section

For C2.13 of the comparison in trperiod, Lemma `lem:gen`, the plots
vary only in the base. The regular matrix on each plot comes from one
neighbourhood in the plane chart. This gives a common disc on which to
take the time limit of the derivatives. The algebraic one-form realizing
that limit is chosen on the base before the plot.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.BaseSlice

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.IteratedPeriods (HasMatrixDerivAtZero)
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Transport
open scoped Topology KaehlerDifferential

local notation "φ" => algebraMap ℚ ℂ

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} (P : PlaneChart S z f)
    {n : Type} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}

omit [Finite ι] [Finite τ] in
/-- The zero section evaluates time and every free coefficient at zero. -/
private lemma zero_section : ∃ j : Hom S.H P.Y.H, P.x.comp j = Hom.id S.H ∧
    j.ψ.comp P.p.toRingHom =
      MvPolynomial.eval₂Hom (RingHom.id S.A) (splice (fun _ => 0) 0) := by
  obtain ⟨j, hj, ht, hG⟩ := P.sectionAt (fun _ => 0)
  refine ⟨j, hj, MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)⟩
  · rw [MvPolynomial.eval₂Hom_C]
    change j.ψ (P.p (MvPolynomial.C c)) = c
    rw [← P.coeff]
    exact RingHom.congr_fun (congrArg Hom.ψ hj) c
  · rw [MvPolynomial.eval₂Hom_X']
    cases i with
    | none => exact ht
    | some i => exact (hG i).trans (map_zero _)

/-- Clear powers of time, then the localization at `f`, as in
`PlaneChart.face_fraction`. Use the radial polynomials of the numerator
and the power of `f`, with every free coefficient zero. Apply the map
from `P.sectionAt 0` to the unit `P.p f` to see that the constant
coefficient of the latter is a unit. This works under just the section
hypothesis of `PlaneChart`, even if the entire face is unavailable. -/
theorem section_fraction (a : P.star.U.H.A) :
    ∃ (Q H : Polynomial S.H.A) (k : ℕ), IsUnit (H.coeff 0) ∧
      ∀ (g : Plot S.H) (r : ℂ) (p : Plot P.star.U.H),
        P.Along (Hom.id S.H) (fun _ => 0) g r p →
        (Q.map (S.H.eval (g.pt 0))).eval r =
          r ^ k * (H.map (S.H.eval (g.pt 0))).eval r * P.star.U.H.eval (p.pt 0) a := by
  obtain ⟨j, -, hj⟩ := zero_section P
  obtain ⟨k, b, hb⟩ : ∃ (k : ℕ) (b : P.Y.A),
      a * P.star.loc.ψ (P.p (MvPolynomial.X none)) ^ k = P.star.loc.ψ b := by
    let := P.star.loc.ψ.toAlgebra
    have := P.star.inlet.away
    exact IsLocalization.Away.surj (P.p (MvPolynomial.X none)) a
  obtain ⟨m, q, hq, unit⟩ : ∃ (m : ℕ) (q : MvPolynomial (Option τ) S.A),
      b * P.p f ^ m = P.p q ∧ IsUnit (P.p f) := by
    let := P.p.toRingHom.toAlgebra
    have := P.away
    obtain ⟨m, q, hq⟩ := IsLocalization.Away.surj f b
    exact ⟨m, q, hq, IsLocalization.Away.algebraMap_isUnit f⟩
  let e : MvPolynomial (Option τ) S.A →+* Polynomial S.A :=
    MvPolynomial.eval₂Hom Polynomial.C (splice (fun _ => 0) Polynomial.X)
  have constant (q : MvPolynomial (Option τ) S.A) : (e q).coeff 0 = j.ψ (P.p q) := by
    suffices h : Polynomial.constantCoeff.comp e = j.ψ.comp P.p.toRingHom from
      RingHom.congr_fun h q
    rw [hj]
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [e]
    · cases i <;> simp [e, splice]
  have value (s : S.A →+* ℂ) (r : ℂ) (q : MvPolynomial (Option τ) S.A) :
      ((e q).map s).eval r = MvPolynomial.eval₂Hom s (splice (fun _ => 0) r) q := by
    suffices h : ((Polynomial.evalRingHom r).comp (Polynomial.mapRingHom s)).comp e =
        MvPolynomial.eval₂Hom s (splice (fun _ => 0) r) from RingHom.congr_fun h q
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [e]
    · cases i <;> simp [e, splice]
  refine ⟨e q, e (f ^ m), k, ?_, fun g r p hp => ?_⟩
  · rw [constant, map_pow, map_pow]
    exact (unit.map j.ψ).pow m
  let u := P.star.U.H.loc (p.pt 0)
  have hu : P.coords u =
      MvPolynomial.eval₂Hom (S.H.eval (g.pt 0)) (splice (fun _ => 0) r) := by
    have h := hp.self_of_nhds
    simp only [map_zero] at h
    exact h
  have time : u (P.star.loc.ψ (P.p (MvPolynomial.X none))) = r := by
    change P.coords u (MvPolynomial.X none) = r
    simp [hu, splice]
  have hbu : u a * r ^ k = u (P.star.loc.ψ b) := by
    rw [← time, ← map_pow, ← map_mul, hb]
  have hqu : u (P.star.loc.ψ b) * P.coords u (f ^ m) = P.coords u q := by
    change _ * u (P.star.loc.ψ (P.p (f ^ m))) = u (P.star.loc.ψ (P.p q))
    rw [← hq, map_pow, map_mul, map_mul]
  change _ = _ * u a
  rw [value, value, ← hu, ← hqu, ← hbu]
  ring

/-- The constant term of a removable tangential coefficient descends.
We extract it on the section by the same argument as `along_hit`. -/
theorem hit (ω : Ω[P.star.U.H.A⁄ℚ]) :
    ∃ η : Ω[S.H.A⁄ℚ], ∀ (g : Plot S.H) (a : ℂ → ℂ), ContinuousAt a 0 →
      (∀ᶠ r in 𝓝[≠] (0 : ℂ), ∃ p, P.Along (Hom.id S.H) (fun _ => 0) g r p ∧
        p.hit ω = a r) → a 0 = g.hit η := by
  obtain ⟨m, b, ξ, hξ⟩ := P.tangent_expansion (Hom.id S.H) (fun _ => 0) ω
  let Y := {x : Plot S.H × ℂ × Plot P.star.U.H //
    P.Along (Hom.id S.H) (fun _ => 0) x.1 x.2.1 x.2.2}
  obtain ⟨Q, H, k, hu, he⟩ := collect_fractions (fun x : Y => S.H.eval (x.val.1.pt 0))
    (fun x => x.val.2.1) (fun x i => P.star.U.H.eval (x.val.2.2.pt 0) (b i)) (by
      intro i
      obtain ⟨q, h, l, unit, eq⟩ := section_fraction P (b i)
      exact ⟨q, h, l, unit, fun x => eq _ _ _ x.property⟩)
  obtain ⟨η, hη⟩ := tangent_coefficient ξ Q H k hu
  refine ⟨η, fun g a ha hp => hη g a ha ?_⟩
  filter_upwards [hp] with r hr
  obtain ⟨p, h, e⟩ := hr
  rw [← e, hξ g r p h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  exact congrArg (· * g.hit (ξ i)) (he ⟨(g, r, p), h⟩ i)

variable {P}

omit [Finite ι] [Finite τ] in
/-- The coordinates of a point on the zero section. -/
private lemma section_coords {j : Hom S.H P.Y.H} (hj : j.ψ.comp P.p.toRingHom =
      MvPolynomial.eval₂Hom (RingHom.id S.A) (splice (fun _ => 0) 0)) (x : S.H.Pt) :
    (j.pt x).toRingHom.comp P.p.toRingHom =
      MvPolynomial.eval₂Hom x.toRingHom (splice (fun _ => 0) 0) := by
  change x.toRingHom.comp (j.ψ.comp P.p.toRingHom) = _
  rw [hj]
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · cases i <;> simp [splice]

omit [Finite ι] [Finite τ] in
/-- A point of the chart is determined by its coordinates. -/
private lemma point_ext {x y : P.Y.H.Pt}
    (h : x.toRingHom.comp P.p.toRingHom = y.toRingHom.comp P.p.toRingHom) : x = y := by
  let := P.p.toRingHom.toAlgebra
  have : IsLocalization.Away f P.Y.A := P.away
  exact Sol.ext (RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers f) h))

omit [Finite ι] [Finite τ] in
variable (P) in
/-- Near a parameter of time zero, the prescribed base point and time, with every free
coefficient zero, give a point of the chart which varies continuously. -/
private lemma exists_lift {T : Type} [TopologicalSpace T] {b : T → S.H.Pt} {w : T → ℂ} {t₀ : T}
    (hb : ∀ᶠ t in 𝓝 t₀, ContinuousAt b t) (hw : Continuous w) (h₀ : w t₀ = 0) :
    ∃ y : T → P.Y.H.Pt, ∀ᶠ t in 𝓝 t₀, ContinuousAt y t ∧
      (y t).toRingHom.comp P.p.toRingHom =
        MvPolynomial.eval₂Hom (b t).toRingHom (splice (fun _ => 0) (w t)) := by
  let := P.p.toRingHom.toAlgebra
  have : IsLocalization.Away f P.Y.A := P.away
  let ev (t : T) : MvPolynomial (Option τ) S.A →+* ℂ :=
    MvPolynomial.eval₂Hom (b t).toRingHom (splice (fun _ => 0) (w t))
  obtain ⟨O, hO, openO, memO⟩ := eventually_nhds_iff.mp hb
  have cont (q : MvPolynomial (Option τ) S.A) : ContinuousOn (fun t => ev t q) O := by
    refine continuousOn_iff_continuous_domRestrict.mpr (FaceLocation.continuous_eval (S := S)
      (b := fun t : O => b t) (v := fun t : O => splice (fun _ => 0) (w t)) ?_ ?_ q)
    · exact ContinuousOn.domRestrict fun t ht => (hO t ht).continuousWithinAt
    · rintro (_ | i)
      · exact hw.comp continuous_subtype_val
      · exact continuous_const
  have start : ev t₀ f ≠ 0 := by
    obtain ⟨j, -, hj⟩ := zero_section P
    change MvPolynomial.eval₂Hom (b t₀).toRingHom (splice (fun _ => 0) (w t₀)) f ≠ 0
    rw [h₀, ← section_coords hj]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) f).map
      (j.pt (b t₀)).toRingHom).ne_zero
  have lift (t : T) (ht : ev t f ≠ 0) :
      ∃ y : P.Y.H.Pt, y.toRingHom.comp P.p.toRingHom = ev t := by
    have hq : (IsLocalization.Away.lift f ht.isUnit : P.Y.A →+* ℂ).comp P.p.toRingHom = ev t :=
      IsLocalization.Away.lift_comp f ht.isUnit
    refine ⟨⟨IsLocalization.Away.lift f ht.isUnit, fun r => ?_⟩, hq⟩
    rw [← P.p.commutes]
    refine (RingHom.congr_fun hq _).trans ?_
    rw [IsScalarTower.algebraMap_apply E S.A (MvPolynomial (Option τ) S.A)]
    exact (MvPolynomial.eval₂Hom_C _ _ _).trans ((b t).commutes' r)
  have : Nonempty P.Y.H.Pt := ⟨P.Y.a⟩
  choose! y hy using lift
  have openD : IsOpen (O ∩ {t | ev t f ≠ 0}) := (cont f).isOpen_inter_preimage openO isOpen_ne
  refine ⟨y, Filter.mem_of_superset (openD.mem_nhds ⟨memO, start⟩) fun t ht =>
    ⟨ContinuousOn.continuousAt ?_ (openD.mem_nhds ht), hy t ht.2⟩⟩
  refine continuousOn_iff_continuous_domRestrict.mpr ((Sol.continuous_iff _).mpr fun a =>
    continuous_of_away f (fun t : ↥(O ∩ {t | ev t f ≠ 0}) => (y t).toRingHom) (fun q => ?_) a)
  exact ((cont q).mono Set.inter_subset_left).domRestrict.congr fun t =>
    (RingHom.congr_fun (hy t t.2.2) q).symm

omit [Finite ι] [Finite τ] in
/-- At a point of the face, the regular part of an expansion in any rational frame is a rational
multiple of the adapted value at its base point. -/
private lemma regular_face (h : P.Boundary V N U) {x : P.Y.H.Pt}
    (hx : x (P.p (MvPolynomial.X none)) = 0) (B : GL n ℚ) (W : P.Y.H.Pt → Matrix n n ℂ)
    (hW : ∀ᶠ y in 𝓝 x, ContinuousAt W y ∧
      ∀ v, Puiseux.q v = y (P.p (MvPolynomial.X none)) →
        ∃ t, P.star.loc.pt (P.star.U.H.loc t) = y ∧
          B.val.map φ * (V.P t).val = (1 + v • N.map φ) * W y) :
    ∃ g : GL n ℚ, W x = g.val.map φ * U (P.x.pt x) := by
  obtain ⟨C, Z, hz, hZ⟩ := h.expansion x hx
  obtain ⟨d, hd, hd'⟩ := P.time_slice x hx
  have td : Tendsto d (𝓝 0) (𝓝 x) := hd ▸ hd'.self_of_nhds.1.tendsto
  obtain ⟨g, -, e⟩ : ∃ g : GL n ℚ, g.val * N = N * g.val ∧
      (W ∘ d) 0 = g.val.map φ * (Z ∘ d) 0 := by
    apply compare_regular h.square
    filter_upwards [hd', td.eventually hW, td.eventually hZ] with w hw hw₁ hw₂
    refine ⟨hw₁.1.comp hw.1, hw₂.1.comp hw.1, fun v hv => ?_⟩
    obtain ⟨u, hu, eu⟩ := hw₁.2 v (hv.trans hw.2.symm)
    obtain ⟨l, hl, el⟩ := hw₂.2 v (hv.trans hw.2.symm)
    have e := P.star.inj (hl.trans hu.symm)
    simp only [Function.comp_apply, ← eu, ← el]
    refine ⟨(GeneralLinearGroup.map φ C).isUnit.mul (V.P l).isUnit,
      B * V.shift l u e * C⁻¹, ?_⟩
    change (GeneralLinearGroup.map φ B * V.P u).val =
      (GeneralLinearGroup.map φ (B * V.shift l u e * C⁻¹) *
        (GeneralLinearGroup.map φ C * V.P l)).val
    simp only [V.P_eq l u e, map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
  exact ⟨g, by simpa only [Function.comp_apply, hd, hz] using e⟩

/-- A rational change between two continuous families of matrices is constant near zero. -/
private lemma constant_change (A : ℂ → Matrix n n ℂ) (C : ℂ → GL n ℂ)
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), ContinuousAt A t ∧ ContinuousAt (fun t => (C t).val) t ∧
      ∃ R : GL n ℚ, A t = R.val.map φ * (C t).val) :
    ∃ R : GL n ℚ, ∀ᶠ t in 𝓝 (0 : ℂ), A t = R.val.map φ * (C t).val := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  let D := Metric.ball (0 : ℂ) r
  have : PreconnectedSpace D := Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  choose R hR using fun t : D => (hball t t.2).2.2
  have cA : Continuous fun t : D => A t :=
    ContinuousOn.domRestrict fun t ht => (hball t ht).1.continuousWithinAt
  have cC : Continuous fun t : D => (C t).val :=
    ContinuousOn.domRestrict fun t ht => (hball t ht).2.1.continuousWithinAt
  have eq (t : D) : (R t).val.map φ = A t * (C t).val⁻¹ := by
    rw [hR t, Matrix.mul_nonsing_inv_cancel_right _ _
      ((Matrix.isUnit_iff_isUnit_det _).1 (C t).isUnit)]
  have cR : Continuous fun t : D => (R t).val.map φ := by
    simp only [eq]
    exact cA.matrix_mul (Transport.FaceResidue.continuous_inv cC fun t => (C t).isUnit)
  refine ⟨R ⟨0, Metric.mem_ball_self hr⟩, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
  refine (hR ⟨t, ht⟩).trans (congrArg (fun M : Matrix n n ℚ => M.map φ * (C t).val) ?_)
  exact Matrix.ext fun i j => Transport.FaceResidue.eq_of_continuous_ratCast
    (f := fun t => (R t).val i j) (cR.matrix_elem i j) _ _

/-- The base plot and time give a single strip with a constant rational
change at time zero. On a neighbourhood of the origin use the chart with
free coordinates zero, `g.glass.eventually` and `h.expansion`. Absorb the
left rational factor by conjugating the nilpotent and multiplying the
regular part on the left by its inverse. For the zero slice use
`compare_regular` as in `Boundary.base_patches` at each point of the
plot. The ratio to `C.value` is continuous, rational and hence constant
on a small disc. Invertibility at the origin follows from `C.eq`. -/
theorem strip (h : P.Boundary V N U) (C : Continued S.H N U) (g : Plot S.H) :
    ∃ (T : MarkedStrip V ((0 : ℂ), (0 : ℂ)) Prod.snd) (B : GL n ℚ),
      P.Located T.mark (fun z => S.H.loc (g.pt z.1)) (fun _ _ => 0) (0, 0) Prod.snd ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), (C.value (g.pt t)).val = B.val.map φ * T.U (t, 0) := by
  classical
  obtain ⟨j, hx, hj⟩ := zero_section P
  let a (t : ℂ) : P.Y.H.Pt := j.pt (S.H.loc (g.pt t))
  have ha (t : ℂ) : (a t).toRingHom.comp P.p.toRingHom =
      MvPolynomial.eval₂Hom (S.H.loc (g.pt t)).toRingHom (splice (fun _ => 0) 0) :=
    section_coords hj _
  have time (t : ℂ) : a t (P.p (MvPolynomial.X none)) = 0 :=
    (RingHom.congr_fun (ha t) (MvPolynomial.X none)).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  have proj (t : ℂ) : P.x.pt (a t) = S.H.loc (g.pt t) := by
    change (P.x.comp j).pt (S.H.loc (g.pt t)) = _
    rw [hx]
    rfl
  have near : ∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ContinuousAt (fun y : ℂ × ℂ => S.H.loc (g.pt y.1)) y := by
    filter_upwards [(continuous_fst.tendsto ((0 : ℂ), (0 : ℂ))).eventually g.glass.eventually]
      with y hy
    exact S.H.loc.continuous.continuousAt.comp
      (ContinuousAt.comp (f := Prod.fst) hy.cont continuous_fst.continuousAt)
  obtain ⟨y, hy⟩ := exists_lift P near continuous_snd rfl
  have slice : ∀ᶠ t in 𝓝 (0 : ℂ), y (t, 0) = a t := by
    have ht : Tendsto (fun t : ℂ => (t, (0 : ℂ))) (𝓝 0) (𝓝 (0, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hy] with t h
    exact point_ext (h.2.trans (ha t).symm)
  obtain ⟨B, W, hW₀, hW⟩ := h.expansion (a 0) (time 0)
  have ty : Tendsto y (𝓝 (0, 0)) (𝓝 (a 0)) := by
    rw [← slice.self_of_nhds]
    exact hy.self_of_nhds.1
  let ρ : GL n ℚ →* GL n ℂ := GeneralLinearGroup.map φ
  -- The strip in the original marking.
  let mark (y' : ℂ × ℂ) (v : ℂ) : P.star.U.H.Mark := Classical.epsilon fun s =>
    P.star.loc.pt (P.star.U.H.loc s) = y y' ∧
      B.val.map φ * (V.P s).val = (1 + v • N.map φ) * W (y y')
  have hmark : ∀ᶠ y' in 𝓝 ((0 : ℂ), (0 : ℂ)), ∀ v, Puiseux.q v = y'.2 →
      P.star.loc.pt (P.star.U.H.loc (mark y' v)) = y y' ∧
      B.val.map φ * (V.P (mark y' v)).val = (1 + v • N.map φ) * W (y y') := by
    filter_upwards [hy, ty.eventually hW] with y' h₁ h₂ v hv
    refine Classical.epsilon_spec (h₂.2 v (hv.trans ?_))
    exact ((RingHom.congr_fun h₁.2 (MvPolynomial.X none)).trans
      (MvPolynomial.eval₂Hom_X' _ _ _)).symm
  have inv : B.inv.map φ * B.val.map φ = 1 := by
    rw [← Matrix.map_mul, B.inv_val, Matrix.map_one _ (map_zero _) (map_one _)]
  have unitU : IsUnit (U (S.H.loc (g.pt 0))) := by
    refine ((ρ (C.g (g.pt 0))).isUnit_units_mul _).mp ?_
    exact (C.eq (g.pt 0)) ▸ (C.value (g.pt 0)).isUnit
  let T : MarkedStrip V ((0 : ℂ), (0 : ℂ)) Prod.snd :=
    { mark := mark
      N := B.inv * N * B.val
      square := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B.val B.inv, B.val_inv, Matrix.one_mul,
          ← Matrix.mul_assoc N N, h.square, Matrix.zero_mul, Matrix.mul_zero]
      U := fun y' => B.inv.map φ * W (y y')
      unit := by
        rw [slice.self_of_nhds, hW₀, proj]
        exact (ρ B⁻¹).isUnit.mul unitU
      regular := by
        filter_upwards [hy, ty.eventually hW] with y' h₁ h₂
        exact (h₂.1.comp h₁.1).const_mul (B.inv.map φ)
      loc := by
        filter_upwards [hmark] with y' h v hv
        exact P.star.inj ((h v hv).1.trans (h _ ((Puiseux.q_add_one v).trans hv)).1.symm)
      period := by
        filter_upwards [hmark] with y' h v hv
        have e := congrArg (B.inv.map φ * ·) (h v hv).2
        rw [← Matrix.mul_assoc, inv, Matrix.one_mul] at e
        rw [e, Matrix.map_mul, Matrix.map_mul, Matrix.add_mul, Matrix.one_mul,
          Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
          Matrix.smul_mul]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (B.val.map φ) (B.inv.map φ),
          show B.val.map φ * B.inv.map φ = 1 by
            rw [← Matrix.map_mul, B.val_inv, Matrix.map_one _ (map_zero _) (map_one _)],
          Matrix.one_mul] }
  obtain ⟨R, hR⟩ : ∃ R : GL n ℚ, ∀ᶠ t in 𝓝 (0 : ℂ),
      W (a t) = R.val.map φ * (C.value (g.pt t)).val := by
    have ca : ContinuousAt a 0 :=
      (j.pt.continuous.comp S.H.loc.continuous).continuousAt.comp g.cont
    refine constant_change (fun t => W (a t)) (fun t => C.value (g.pt t)) ?_
    filter_upwards [g.glass.eventually, ca.eventually hW.eventually_nhds] with t hg ht
    refine ⟨ht.self_of_nhds.1.comp
      ((j.pt.continuous.comp S.H.loc.continuous).continuousAt.comp hg.cont),
      C.cont.continuousAt.comp hg.cont, ?_⟩
    obtain ⟨R, hR⟩ := regular_face h (time t) B W ht
    refine ⟨R * (C.g (g.pt t))⁻¹, ?_⟩
    rw [hR, proj, C.eq]
    change (ρ R).val * _ = (ρ (R * (C.g (g.pt t))⁻¹)).val * ((ρ (C.g (g.pt t))).val * _)
    rw [← Matrix.mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]
  refine ⟨T, R⁻¹ * B, ?_, ?_⟩
  · unfold Located
    filter_upwards [hmark, hy] with y' h₁ h₂ v hv
    change (P.star.loc.pt (P.star.U.H.loc (mark y' v))).toRingHom.comp P.p.toRingHom = _
    rw [(h₁ v hv).1, h₂.2]
  · filter_upwards [slice, hR] with t ht hr
    change _ = (ρ (R⁻¹ * B)).val * ((ρ B⁻¹).val * W (y (t, 0)))
    rw [ht, hr, ← Matrix.mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel_right, map_inv]
    exact (Units.inv_mul_cancel_left (ρ R) _).symm

omit [Finite ι] [Finite τ] in
/-- Fix a nonzero time. Near each base parameter the periods of the strip, freed of their constant
unipotent factor, satisfy the equation of the connection along a lift of the base plot. -/
private lemma slide (good : X.Good) (per : X.P = V.P) (sound : Continuous V.P)
    (g : Plot S.H) (T : MarkedStrip V ((0 : ℂ), (0 : ℂ)) Prod.snd)
    (loc : P.Located T.mark (fun z => S.H.loc (g.pt z.1)) (fun _ _ => 0) (0, 0) Prod.snd) :
    ∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)), y.2 ≠ 0 → ∃ p : Plot P.star.U.H,
      (∀ᶠ t in 𝓝 (0 : ℂ), P.coords (P.star.U.H.loc (p.pt t)) =
        MvPolynomial.eval₂Hom (S.H.eval (g.pt (y.1 + t))) (splice (fun _ => 0) y.2)) ∧
      HasMatrixDerivAtZero (fun t => T.U (y.1 + t, y.2)) (T.U y * X.omega.map p.hit) := by
  have glass := (continuous_fst.tendsto ((0 : ℂ), (0 : ℂ))).eventually g.glass.eventually
  unfold Located at loc
  filter_upwards [glass.eventually_nhds, loc.eventually_nhds, T.regular.eventually_nhds,
    T.period.eventually_nhds] with y hg hl hr hp hy
  have hy₀ : (y.1 + 0, y.2) = y := by rw [add_zero]
  let d := Complex.log y.2 / (2 * Real.pi * Complex.I)
  have hd : Puiseux.q d = y.2 := by
    have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    rw [Puiseux.q, mul_div_cancel₀ _ hc, Complex.exp_log hy]
  have cy : Continuous fun t : ℂ => (y.1 + t, y.2) := by fun_prop
  have ty : Tendsto (fun t : ℂ => (y.1 + t, y.2)) (𝓝 0) (𝓝 y) := by
    simpa only [hy₀] using cy.tendsto 0
  let s (t : ℂ) := T.mark (y.1 + t, y.2) d
  have coords : ∀ᶠ t in 𝓝 (0 : ℂ), P.coords (P.star.U.H.loc (s t)) =
      MvPolynomial.eval₂Hom (S.H.loc (g.pt (y.1 + t))).toRingHom (splice (fun _ => 0) y.2) :=
    (ty.eventually hl).mono fun t ht => ht d hd
  -- Lift the translated plot through the chosen mark.
  have move : Glass (fun t => g.pt (y.1 + t)) 0 :=
    hg.self_of_nhds.comp_of_eq (f := fun t : ℂ => y.1 + t) (by fun_prop) (add_zero _)
  obtain ⟨ha, hu⟩ := P.chart_analytic (fun t => P.star.U.H.loc (s t))
    (fun t => S.H.loc (g.pt (y.1 + t))) (fun _ _ => 0) (fun _ => y.2) move.hol
    (fun _ => analyticAt_const) analyticAt_const (by
      filter_upwards [move.eventually] with t ht
      exact ⟨S.H.loc.continuous.continuousAt.comp ht.cont, continuousAt_const,
        continuousAt_const⟩) coords
  obtain ⟨p, -, hp'⟩ := plot_through (fun t => P.star.U.H.loc (s t)) (s 0) rfl hu ha
  refine ⟨p, ?_, ?_⟩
  · filter_upwards [hp', coords] with t ht hc
    rw [ht.1]
    exact hc
  let L := T.N.map φ
  have deriv : HasMatrixDerivAtZero (fun t => (1 + d • L) * T.U (y.1 + t, y.2))
      ((1 + d • L) * T.U (y.1 + 0, y.2) * X.omega.map p.hit) := by
    refine sheet_derivative V X.omega (fun g i j => per ▸ good.fits g i j)
      (fun s t e => period_overlap V s t e) p s (fun t => (1 + d • L) * T.U (y.1 + t, y.2)) ?_
    filter_upwards [hp', ty.eventually hp, ty.eventually hr] with t ht hq hc
    exact ⟨ht.1.symm, hq d hd,
      (ContinuousAt.comp (f := fun t : ℂ => (y.1 + t, y.2)) hc
        cy.continuousAt).const_mul (1 + d • L),
      (Units.continuous_val.comp sound).continuousAt.comp ht.2⟩
  have cancel (M : Matrix n n ℂ) : (1 - d • L) * ((1 + d • L) * M) = M := by
    have h : (1 - d • L) * (1 + d • L) = 1 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, T.square_map, smul_zero, smul_zero, add_zero, add_sub_cancel_right]
    rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  refine ((HasMatrixDerivAtZero.const (1 - d • L)).mul deriv).congr
    (Eventually.of_forall fun t => (cancel _).symm) ?_
  rw [Matrix.zero_mul, zero_add, Matrix.mul_assoc, cancel, hy₀]

/-- Work near each point of the bidisc with nonzero time. Choose a
logarithm of that time, constant along the slice. Use the germ of the
translated plot (`g.glass.eventually`), `chart_analytic` and
`plot_through` as in `Located.parallel`. Apply `sheet_derivative` using
`good.P_eq` and `good.fits` transported by `per`. Cancel the constant
unipotent factor. At base parameter zero retain the same lifted plot
for all entries of the connection. -/
theorem parallel (good : X.Good) (per : X.P = V.P) (sound : Continuous V.P)
    (g : Plot S.H) (T : MarkedStrip V ((0 : ℂ), (0 : ℂ)) Prod.snd)
    (loc : P.Located T.mark (fun z => S.H.loc (g.pt z.1)) (fun _ _ => 0) (0, 0) Prod.snd) :
    (∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)), y.2 ≠ 0 → ∀ i j,
      DifferentiableAt ℂ (fun t => T.U (t, y.2) i j) y.1) ∧
    ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∃ p, P.Along (Hom.id S.H) (fun _ => 0) g r p ∧
      HasMatrixDerivAtZero (fun t => T.U (t, r)) (T.U (0, r) * X.omega.map p.hit) := by
  have key := slide good per sound g T loc
  constructor
  · filter_upwards [key] with y hy h i j
    obtain ⟨p, -, hp⟩ := hy h
    have := HasDerivAt.comp_sub_const y.1 y.1 (f := fun t => T.U (y.1 + t, y.2) i j)
      (by simpa only [sub_self] using hp i j)
    simpa only [add_sub_cancel] using this.differentiableAt
  · have ht : Tendsto (fun r : ℂ => ((0 : ℂ), r)) (𝓝[≠] 0) (𝓝 (0, 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [ht.eventually key, self_mem_nhdsWithin] with r h hr
    obtain ⟨p, along, hp⟩ := h hr
    simp only [zero_add] at along hp
    refine ⟨p, ?_, hp⟩
    unfold Along
    simp only [map_zero]
    exact along

/-- Take the limit on a smaller common disc. Joint continuity gives
locally uniform convergence in the first variable as the second tends
to zero. Use the theorem on limits of holomorphic functions and their
derivatives, entry by entry. Define `G r` by multiplying that derivative
at zero on the left by the inverse of `Y (0,r)`. The inverse is continuous
near zero. Derivative uniqueness and cancellation give the last clause. -/
theorem removable (Y : ℂ × ℂ → Matrix n n ℂ)
    (reg : ∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)), ContinuousAt Y y)
    (unit : IsUnit (Y (0, 0)))
    (hol : ∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)), y.2 ≠ 0 → ∀ i j,
      DifferentiableAt ℂ (fun t => Y (t, y.2) i j) y.1) :
    ∃ G : ℂ → Matrix n n ℂ, (∀ i j, ContinuousAt (fun r => G r i j) 0) ∧
      HasMatrixDerivAtZero (fun t => Y (t, 0)) (Y (0, 0) * G 0) ∧
      ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∀ M, HasMatrixDerivAtZero (fun t => Y (t, r)) (Y (0, r) * M) →
        M = G r := by
  obtain ⟨ε, hε, hY⟩ := Metric.eventually_nhds_iff_ball.mp (reg.and hol)
  have mem {t r : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) ε) (hr : r ∈ Metric.ball (0 : ℂ) ε) :
      (t, r) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) ε := by
    rw [← ball_prod_same]
    exact ⟨ht, hr⟩
  have zero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ε := Metric.mem_ball_self hε
  have unif (i j : n) : TendstoLocallyUniformlyOn (fun r t => Y (t, r) i j)
      (fun t => Y (t, 0) i j) (𝓝[≠] 0) (Metric.ball 0 ε) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro t ht
    have hc : Tendsto (fun y => Y y i j) (𝓝 (t, 0)) (𝓝 (Y (t, 0) i j)) :=
      ((continuous_id.matrix_elem i j).tendsto _).comp (hY _ (mem ht zero)).1
    have h₁ : Tendsto Prod.snd (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[Metric.ball 0 ε] t) (𝓝 t) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have h₂ : Tendsto Prod.fst (𝓝[≠] (0 : ℂ) ×ˢ 𝓝[Metric.ball 0 ε] t) (𝓝 (0 : ℂ)) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    exact ((hc.comp (h₁.prodMk_nhds tendsto_const_nhds)).prodMk_nhds
      (hc.comp (h₁.prodMk_nhds h₂))).mono_right (nhds_le_uniformity _)
  have diff (i j : n) : ∀ᶠ r in 𝓝[≠] (0 : ℂ),
      DifferentiableOn ℂ (fun t => Y (t, r) i j) (Metric.ball 0 ε) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hε)] with r hr hb t ht
    exact ((hY _ (mem ht hb)).2 hr i j).differentiableWithinAt
  let D (r : ℂ) : Matrix n n ℂ := .of fun i j => deriv (fun t => Y (t, r) i j) 0
  have hD : Tendsto D (𝓝[≠] 0) (𝓝 (D 0)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      ((unif i j).deriv (diff i j) Metric.isOpen_ball).tendsto_at zero
  have hY₀ : Tendsto (fun r => Y (0, r)) (𝓝[≠] 0) (𝓝 (Y (0, 0))) :=
    (hY _ (mem zero zero)).1.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
  have det : IsUnit (Y (0, 0)).det := (Matrix.isUnit_iff_isUnit_det _).mp unit
  have inv : Tendsto (fun r => (Y (0, r))⁻¹) (𝓝[≠] 0) (𝓝 (Y (0, 0))⁻¹) :=
    (continuousAt_matrix_inv _ (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ det.ne_zero)).tendsto.comp hY₀
  refine ⟨fun r => (Y (0, r))⁻¹ * D r, fun i j => ?_, fun i j => ?_, ?_⟩
  · refine continuousAt_iff_punctured_nhds.mpr ?_
    exact ((continuous_id.matrix_elem i j).tendsto _).comp (inv.mul hD)
  · rw [Matrix.mul_nonsing_inv_cancel_left _ _ det]
    exact (((unif i j).differentiableOn (diff i j) Metric.isOpen_ball).differentiableAt
      (Metric.ball_mem_nhds _ hε)).hasDerivAt
  · filter_upwards [((continuous_id.matrix_det.tendsto _).comp hY₀).eventually_ne det.ne_zero]
      with r hr M hM
    have hd : D r = Y (0, r) * M := Matrix.ext fun i j => (hM i j).deriv
    have hu : IsUnit (Y (0, r)).det := isUnit_iff_ne_zero.mpr hr
    rw [hd, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.BaseSlice
