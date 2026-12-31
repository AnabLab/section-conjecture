import SectionConjecture.Phase2.AllHigh.AxArc
import SectionConjecture.Phase2.AllHigh.AxExp
import SectionConjecture.Phase2.AllHigh.AxSmooth

/-! # Logarithmic disks from smooth analytic charts -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Filter SAV TopologicalSpace
open OAI.NumberTheory.Transcendence
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection Module
open LogBound.Vertical (model points)

local notation "complexBase" => LogBound.Vertical.base ℂ ℂ

private theorem tangent_pi_kernel_ne {k : Type} [Field k] [Algebra k ℂ]
    {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {A : AbVar k}
    (Z : Fin s → Closeds A.sch.left) (g : (Fin s → LieC A) →ₗ[ℂ] E) (w : Fin s → A.Point k)
    (hker : ¬ ∀ v : Fin s → LieC A, (∀ l, v l ∈ tangentSpaceAt (Z l) (w l)) → g v = 0 → v = 0) :
    ∃ v ∈ Submodule.pi Set.univ (fun i => tangentSpaceAt (Z i) (w i)), g v = 0 ∧ v ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ := not_forall.mp hker
  obtain ⟨hvm, hv⟩ := not_imp.mp hv
  obtain ⟨hgv, hv0⟩ := not_imp.mp hv
  exact ⟨v, Submodule.mem_pi.mpr fun i _ => hvm i, hgv, hv0⟩

private theorem exists_log_disk_of_chart_aux {P : AbVar ℂ} {F E : Type*}
    [AddCommGroup F] [Module ℂ F] [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] {x : X}
    (p : X → (model P).Lie complexBase) (hp : AnalyticAt ℂ p x) (hp0 : p x = 0)
    (L : LieC P →ₗ[ℂ] F) (g : F →ₗ[ℂ] E) (T : X → Submodule ℂ F)
    (hT : ∀ᶠ y in 𝓝 x, LinearMap.range
      ((L.comp (complexLieEquiv P).toLinearMap).comp (fderiv ℂ p y).toLinearMap) = T y)
    (hmax : ∀ᶠ y in 𝓝 x, finrank ℂ ((T y).map g) ≤ finrank ℂ ((T x).map g))
    (hker : ∃ v ∈ T x, g v = 0 ∧ v ≠ 0)
    (Q : P.Point ℂ → Prop) (hQ : ∀ᶠ y in 𝓝 x,
      Q ((points P ℂ).symm ((model P).exp complexBase (p y)))) :
    ∃ (r : ℝ) (q : ℂ → P.Point ℂ) (v : ℂ → LieC P), IsLogDisk r q v ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, g (L (v z)) = 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, Q (q z) := by
  let D := L.comp (complexLieEquiv P).toLinearMap
  obtain ⟨r, hr, c, hc0, hc, d, hd0, hdisk⟩ :=
    exists_analytic_disk_tangent_kernel hp D g T hT hmax hker
  have hto : Tendsto c (𝓝 0) (𝓝 x) := hc0 ▸ hc.tendsto
  obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff.mp (hto.eventually hQ)
  let ε := min r r'
  have hε : 0 < ε := lt_min hr hr'
  have hsub : Metric.ball (0 : ℂ) ε ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (min_le_left r r')
  have hsub' : Metric.ball (0 : ℂ) ε ⊆ Metric.ball 0 r' :=
    Metric.ball_subset_ball (min_le_right r r')
  let q (z : ℂ) := (points P ℂ).symm ((model P).exp complexBase (p (c z)))
  let v (z : ℂ) := complexLieEquiv P (d z)
  have h0 : (p ∘ c) 0 = 0 := (congrArg p hc0).trans hp0
  refine ⟨ε, q, v, IsLogDisk.of_exp (P := P) hε h0 hd0
    (fun z hz => (hdisk z (hsub hz)).1), ?_, fun z hz => hball (hsub' hz)⟩
  intro z hz
  exact (hdisk z (hsub hz)).2

/-- A local logarithmic chart whose differential has the translated tangent spaces as its image
supplies the disk in the constant-rank step of §3, `lem:ax-product`. -/
theorem exists_log_disk_of_chart {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {A : AbVar ℂ} (Z : Fin s → Closeds A.sch.left)
    (g : (Fin s → LieC A) →ₗ[ℂ] E) (w : Fin s → A.Point ℂ)
    (hmax : ∀ w' : Fin s → A.Point ℂ, (∀ l, IsSmoothPoint (Z l) (w' l)) →
      finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w' l)).map g) ≤
        finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w l)).map g))
    (hker : ¬ ∀ v : Fin s → LieC A, (∀ l, v l ∈ tangentSpaceAt (Z l) (w l)) → g v = 0 → v = 0)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (x : X) (p : X → (model (ambientPower A s)).Lie complexBase) (hp : AnalyticAt ℂ p x)
    (hp0 : p x = 0) (a : X → Fin s → A.Point ℂ) (ha : a x = w)
    (hchart : ∀ᶠ y in 𝓝 x, (∀ i, IsSmoothPoint (Z i) (a y i)) ∧
      (∀ i, powerProjection A ℂ i ((points (ambientPower A s) ℂ).symm
        ((model (ambientPower A s)).exp complexBase (p y))) = a y i - w i) ∧
      LinearMap.range (((powerDifferential A s).comp
        (complexLieEquiv (ambientPower A s)).toLinearMap).comp (fderiv ℂ p y).toLinearMap) =
        Submodule.pi Set.univ (fun i => tangentSpaceAt (Z i) (a y i))) :
    ∃ (r : ℝ) (a : ℂ → (ambientPower A s).Point ℂ) (v : ℂ → LieC (ambientPower A s)),
      IsLogDisk r a v ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, g (powerDifferential A s (v z)) = 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ i, image (powerProjection A ℂ i (a z)) ∈
        (shift (w i)).left '' Z i := by
  let P := ambientPower A s
  let D := (powerDifferential A s).comp (complexLieEquiv P).toLinearMap
  let T (y : X) := Submodule.pi Set.univ fun i => tangentSpaceAt (Z i) (a y i)
  have hT : ∀ᶠ y in 𝓝 x, LinearMap.range (D.comp (fderiv ℂ p y).toLinearMap) = T y :=
    hchart.mono fun _ hy => hy.2.2
  have hTx : T x = Submodule.pi Set.univ (fun i => tangentSpaceAt (Z i) (w i)) :=
    congrArg (fun b : Fin s → A.Point ℂ =>
      Submodule.pi Set.univ fun i => tangentSpaceAt (Z i) (b i)) ha
  have hmax' : ∀ᶠ y in 𝓝 x, finrank ℂ ((T y).map g) ≤ finrank ℂ ((T x).map g) := by
    filter_upwards [hchart] with y hy
    rw [hTx]
    exact hmax (a y) hy.1
  have hnonzero : ∃ v ∈ T x, g v = 0 ∧ v ≠ 0 :=
    hTx.symm ▸ tangent_pi_kernel_ne (k := ℂ) Z g w hker
  let Q (q : P.Point ℂ) := ∀ i, image (powerProjection A ℂ i q) ∈ (shift (w i)).left '' Z i
  have hQ : ∀ᶠ y in 𝓝 x, Q ((points P ℂ).symm ((model P).exp complexBase (p y))) := by
    filter_upwards [hchart] with y hy
    intro i
    refine ⟨image (a y i), (hy.1 i).1, ?_⟩
    rw [shift_image]
    exact congrArg image (hy.2.1 i).symm
  exact exists_log_disk_of_chart_aux (P := P) p hp hp0 (powerDifferential A s) g T hT hmax'
    hnonzero Q hQ

end SectionConjecture.Phase2.AllHigh
