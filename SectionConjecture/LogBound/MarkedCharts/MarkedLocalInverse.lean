import SectionConjecture.LogBound.MarkedCharts.ReturnLift
import SectionConjecture.LogBound.PeriodFlags.ChartEtale
import SectionConjecture.LogBound.TraceCharts.Centred
import SectionConjecture.LogBound.TraceCharts.EtaleLift
import Mathlib.Analysis.Convex.Contractible

/-!
# Holomorphic ordinary coordinates on a marked desk

An étale chart on a principal open gives a local inverse on the specified
sheet. The coefficients vary through the actual point of the desk, so the
left inverse also holds for nearby marks with algebraic relations.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Filter Topology Metric MvPolynomial

variable {h : ℕ} {H : Hall}

/-- The prescribed ordinary coordinates of a mark. -/
def slotsAt (x : Fin h → H.A) (y : H.Mark) : Fin h → ℂ := fun i => H.eval y (x i)

theorem continuous_slotsAt (x : Fin h → H.A) : Continuous (slotsAt x) :=
  continuous_pi fun i => (Sol.continuous_apply (x i)).comp H.loc.continuous

/-- A continuous inverse whose pullbacks of all regular functions are holomorphic. -/
def MarkedInverse (x : Fin h → H.A) (y : H.Mark) : Prop :=
  ∃ g : (Fin h → ℂ) → H.Mark,
    (∀ᶠ z in 𝓝 (slotsAt x y), slotsAt x (g z) = z ∧ ContinuousAt g z ∧
      ∀ a, AnalyticAt ℂ (fun w => H.eval (g w) a) z) ∧
    ∀ᶠ m in 𝓝 y, g (slotsAt x m) = m

set_option maxHeartbeats 400000 in
private theorem lift_inverse (x : Fin h → H.A) (y : H.Mark)
    (b : (Fin h → ℂ) → H.A →+* ℂ)
    (hb : ∀ᶠ z in 𝓝 (slotsAt x y), (∀ i, b z (x i) = z i) ∧
      ∀ a, AnalyticAt ℂ (fun w => b w a) z)
    (left : ∀ᶠ m in 𝓝 y, b (slotsAt x m) = H.eval m) : MarkedInverse x y := by
  classical
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hb
  let V := ball (slotsAt x y) r
  have zero : slotsAt x y ∈ V := mem_ball_self hr
  haveI : ContractibleSpace V := (convex_ball _ _).contractibleSpace ⟨_, zero⟩
  haveI : LocallyPathConnectedSpace V := isOpen_ball.locallyPathConnectedSpace
  have cont (a : H.A) : Continuous (fun z : V => b z.val a) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((sub z.property).2 a).continuousAt.comp continuous_subtype_val.continuousAt
  obtain ⟨f, ⟨start, proj⟩, -⟩ := return_lift H (RingHom.id _) (fun z : V => b z.val)
    cont ⟨_, zero⟩ y (by rw [RingHom.comp_id]; exact left.self_of_nhds.symm)
  let g (z : Fin h → ℂ) := if hz : z ∈ V then f ⟨z, hz⟩ else y
  have ge (z : V) : g z.val = f z := dif_pos z.property
  have gc : ContinuousOn g V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : V.domRestrict g = f := funext ge
    rw [eq]
    exact f.continuous
  have eval (z) (hz : z ∈ V) : H.eval (g z) = b z := by
    rw [show g z = f ⟨z, hz⟩ from ge ⟨z, hz⟩, proj, RingHom.comp_id]
  have go : g (slotsAt x y) = y := (ge ⟨_, zero⟩).trans start
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds zero] with z hz
    refine ⟨funext fun i => (RingHom.congr_fun (eval z hz) (x i)).trans ((sub hz).1 i),
      gc.continuousAt (isOpen_ball.mem_nhds hz), fun a => ((sub hz).2 a).congr ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact RingHom.congr_fun (eval w hw).symm a
  · obtain ⟨e, hy, he⟩ := H.covering.isLocalHomeomorph y
    have cg : ContinuousAt (g ∘ slotsAt x) y := (gc.continuousAt (isOpen_ball.mem_nhds zero)).comp
      (continuous_slotsAt x).continuousAt
    have hm : (g ∘ slotsAt x) y ∈ e.source := by rwa [Function.comp_apply, go]
    filter_upwards [left, e.open_source.mem_nhds hy, cg.eventually_mem (e.open_source.mem_nhds hm),
      (continuous_slotsAt x).continuousAt.eventually_mem (isOpen_ball.mem_nhds zero)] with m h₁ h₂ h₃ h₄
    apply e.injOn h₃ h₂
    rw [← he]
    exact Sol.ext fun a => RingHom.congr_fun ((eval _ h₄).trans h₁) a

set_option maxHeartbeats 400000 in
/-- The denominator depends only on the generic coordinates, before selecting a return. -/
theorem marked_inverses {K : Type} [Field K] [Algebra ℚ K]
    (f : H.A →+* K) (hf : Function.Injective f) (x : Fin h → H.A)
    (basis : IsTranscendenceBasis ℚ (fun j => f (x j))) :
    ∃ s : H.A, s ≠ 0 ∧ ∀ y : H.Mark, H.eval y s ≠ 0 → MarkedInverse x y := by
  classical
  letI : Algebra.FiniteType ℚ H.A :=
    Algebra.FiniteType.trans (S := H.E) inferInstance inferInstance
  let P := MvPolynomial (Fin h) ℚ
  let m : P →ₐ[ℚ] H.A := aeval x
  letI := m.toRingHom.toAlgebra
  obtain ⟨s, hs, et⟩ := PeriodFlags.ChartField.exists_etale_away f hf x basis
  refine ⟨s, hs, fun y hy => ?_⟩
  let A := Localization.Away s
  let i := algebraMap H.A A
  let v (t : H.Mark) : A →+* ℂ := if ht : H.eval t s ≠ 0 then
      IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr ht)
    else IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hy)
  have lift (t : H.Mark) (ht : H.eval t s ≠ 0) (a : H.A) : v t (i a) = H.eval t a := by
    dsimp only [v]
    rw [dif_pos ht]
    exact IsLocalization.Away.lift_eq s _ a
  have ce (a : H.A) : ContinuousAt (fun t => H.eval t a) y :=
    ((Sol.continuous_apply a).comp H.loc.continuous).continuousAt
  have cv (a : A) : ContinuousAt (fun t => v t a) y := by
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj s a
    refine ((ce r).div ((ce s).pow n) (pow_ne_zero _ hy)).congr_of_eventuallyEq ?_
    filter_upwards [(ce s).eventually_ne hy] with t ht
    apply (eq_div_iff (pow_ne_zero n ht)).mpr
    have eq := congrArg (v t) hr
    rwa [map_mul, map_pow, lift _ ht, lift _ ht] at eq
  let p (z : Fin h → ℂ) := eval₂Hom (algebraMap ℚ ℂ) z
  have hp : ∀ᶠ z in 𝓝 (slotsAt x y), ∀ a, AnalyticAt ℂ (fun w => p w a) z := by
    refine Eventually.of_forall fun z a =>
      TraceCharts.analyticOnNhd_eval₂ (U := Set.univ) (algebraMap ℚ ℂ)
        (u := fun j (w : Fin h → ℂ) => w j) ?_ a z (Set.mem_univ _)
    exact fun j w _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin h => ℂ) j).analyticAt w
  have xi (j : Fin h) : algebraMap P A (X j) = i (x j) := by
    rw [IsScalarTower.algebraMap_apply P H.A A]
    exact congrArg i (aeval_X x j)
  have above (t : H.Mark) (ht : H.eval t s ≠ 0) :
      (v t).comp (algebraMap P A) = p (slotsAt x t) := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) (fun j => ?_)
    rw [RingHom.comp_apply, xi, lift _ ht]
    exact (eval₂Hom_X' (algebraMap ℚ ℂ) (slotsAt x t) j).symm
  obtain ⟨b, -, good, uniq⟩ := TraceCharts.EtaleLift.exists_lift (P := P) (T := A)
    (p := p) hp (v y) (RingHom.congr_fun (above y hy))
  refine lift_inverse x y (fun z => (b z).comp i) ?_ ?_
  · filter_upwards [good] with z hz
    refine ⟨fun j => ?_, fun a => hz.2 (i a)⟩
    rw [RingHom.comp_apply, ← xi, hz.1]
    exact eval₂Hom_X' (algebraMap ℚ ℂ) z j
  · have eq := uniq (slotsAt x) v y (continuous_slotsAt x).continuousAt rfl cv rfl
      (((ce s).eventually_ne hy).mono fun t ht => RingHom.congr_fun (above t ht))
    filter_upwards [eq, (ce s).eventually_ne hy] with t he ht
    rw [← he]
    exact RingHom.ext (lift t ht)

end SectionConjecture.LogBound.MarkedCharts
