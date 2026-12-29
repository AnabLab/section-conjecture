import SectionConjecture.LogBound.TraceCharts.DiskSheets
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Analytic

/-!
# Continuing a marking along the sheets, and evaluated formal markings

Part (I4b) of #2120 (comment 8093571961). Over a polydisk `ball c ρ` the sheets of a finite
étale algebra list every fibre (`DiskSheets`). Two consequences are used for the window of the
cover:
* **Continuation.** A marking `q` at the centre lies on exactly one sheet, `S.b (S.through q)`.
  Every continuous family of points above the base point that passes through `q` at the
  centre is that sheet on the whole polydisk (`eqOn_of_centre`, `eqOn_through`). This is the
  continued sheet `H_j` of oai-miner's plan, with prescribed central value.
* **Evaluated formal markings are sheets.** Let `γ : A →+* Puiseux J K` be a formal marking,
  evaluated at `φ z` for `z` in the polydisk. Suppose the evaluation converges absolutely, also
  at an outer corner of each `φ z`, and lies above the base point. Then the evaluated marking
  is the sheet through its central value (`eval_eq`, `exists_eval_eq`). The proof only uses
  the uniqueness of the sheets (`DiskSheets.lift`): the evaluated marking is holomorphic
  (`Puiseux.Absolute.holomorphic`) and lies above the base point, so it is a sheet. This is
  the endpoint comparison `Γ_j = MovingGates.evalMarkings` of the plan, once both sides are
  known at the centre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Metric OAI.NumberTheory.Transcendence VolumeComparison Puiseux

variable {σ : Type} [Fintype σ] {R : Type} [CommRing R] {A : Type} [CommRing A] [Algebra R A]
  {c : σ → ℂ} {ρ : ℝ} {p : (σ → ℂ) → R →+* ℂ}

namespace DiskSheets

variable (S : DiskSheets A c ρ p)

/-- **A continuous family through a sheet at the centre is that sheet.** -/
theorem eqOn_of_centre (hρ : 0 < ρ) (v : (σ → ℂ) → A →+* ℂ)
    (hv : ∀ a, ContinuousOn (fun z => v z a) (ball c ρ))
    (hp : ∀ z ∈ ball c ρ, ∀ x, v z (algebraMap R A x) = p z x)
    {i : Fin (Module.finrank R A)} (hi : v c = S.b i c) : Set.EqOn v (S.b i) (ball c ρ) := by
  obtain ⟨i', hi', -⟩ := S.lift v hv hp
  have h : i' = i :=
    (S.list c (mem_ball_self hρ)).injOn (Set.mem_univ _) (Set.mem_univ _)
      ((hi' (mem_ball_self hρ)).symm.trans hi)
  exact h ▸ hi'

/-- The index of the sheet through a marking `q` at the centre. -/
def through (hρ : 0 < ρ) (q : A →+* ℂ) (hq : ∀ x, q (algebraMap R A x) = p c x) :
    Fin (Module.finrank R A) :=
  (S.centre hρ hq).choose

theorem b_through (hρ : 0 < ρ) (q : A →+* ℂ) (hq : ∀ x, q (algebraMap R A x) = p c x) :
    S.b (S.through hρ q hq) c = q :=
  (S.centre hρ hq).choose_spec

/-- **Continuation of a marking.** A continuous family of points above the base point that
passes through `q` at the centre is the sheet through `q`. -/
theorem eqOn_through (hρ : 0 < ρ) (v : (σ → ℂ) → A →+* ℂ)
    (hv : ∀ a, ContinuousOn (fun z => v z a) (ball c ρ))
    (hp : ∀ z ∈ ball c ρ, ∀ x, v z (algebraMap R A x) = p z x) :
    Set.EqOn v (S.b (S.through hρ (v c) (hp c (mem_ball_self hρ)))) (ball c ρ) :=
  S.eqOn_of_centre hρ v hv hp (S.b_through hρ _ _).symm

/-- The sheet through `q` lies above the base point and is holomorphic. -/
theorem analyticOnNhd_through (hρ : 0 < ρ) (q : A →+* ℂ)
    (hq : ∀ x, q (algebraMap R A x) = p c x) (a : A) :
    AnalyticOnNhd ℂ (fun z => S.b (S.through hρ q hq) z a) (ball c ρ) :=
  S.holo _ a

variable {J K : Type} [Fintype J] [CommRing K] (σ₀ : K →+* ℂ) (γ : A →+* Puiseux J K)
  {φ : (σ → ℂ) → J → ℂ}

/-- The evaluated formal marking, as a family of points: the evaluation of `γ` at `φ z` where
it converges absolutely, and the sheet `S.b i` elsewhere. -/
def evalFamily (φ : (σ → ℂ) → J → ℂ) (i : Fin (Module.finrank R A)) :
    (σ → ℂ) → A →+* ℂ := by
  classical
  exact fun z => if h : ∀ a, Absolute σ₀ (φ z) (γ a) then
    (evalRingHom σ₀ (φ z)).comp (γ.codRestrict (absoluteRing σ₀ (φ z)) h) else S.b i z

theorem evalFamily_apply (i : Fin (Module.finrank R A)) {z : σ → ℂ}
    (h : ∀ a, Absolute σ₀ (φ z) (γ a)) (a : A) :
    S.evalFamily σ₀ γ φ i z a = eval σ₀ (φ z) (γ a) := by
  unfold evalFamily
  split_ifs with h'
  · rfl
  · exact absurd h h'

variable (hφ : ContinuousOn φ (ball c ρ)) (habs : ∀ z ∈ ball c ρ, ∀ a, Absolute σ₀ (φ z) (γ a))
  (hcorner : ∀ z ∈ ball c ρ, ∀ a, ∃ b : J → ℂ, Absolute σ₀ b (γ a) ∧ ∀ j, ‖φ z j‖ < ‖b j‖)
  (hbase : ∀ z ∈ ball c ρ, ∀ x, eval σ₀ (φ z) (γ (algebraMap R A x)) = p z x)

include hφ habs hcorner in
/-- The evaluated formal marking is continuous on the polydisk. -/
theorem continuousOn_evalFamily (i : Fin (Module.finrank R A)) (a : A) :
    ContinuousOn (fun z => S.evalFamily σ₀ γ φ i z a) (ball c ρ) := by
  intro z hz
  obtain ⟨b, hb, hlt⟩ := hcorner z hz a
  have h₁ : ContinuousAt (fun y => eval σ₀ y (γ a)) (φ z) :=
    (hb.holomorphic hlt (habs z hz a).regular).continuousAt
  exact (h₁.comp_continuousWithinAt (hφ z hz)).congr
    (fun y hy => S.evalFamily_apply σ₀ γ i (habs y hy) a)
    (S.evalFamily_apply σ₀ γ i (habs z hz) a)

include hφ habs hcorner hbase in
/-- **Evaluated formal markings are sheets.** If the evaluation of `γ` at the centre is the
sheet `S.b i` there, then it is `S.b i` on the whole polydisk. -/
theorem eval_eq (hρ : 0 < ρ) {i : Fin (Module.finrank R A)}
    (hi : ∀ a, eval σ₀ (φ c) (γ a) = S.b i c a) {z : σ → ℂ} (hz : z ∈ ball c ρ) (a : A) :
    eval σ₀ (φ z) (γ a) = S.b i z a := by
  have hab : ∀ y ∈ ball c ρ, ∀ x, S.evalFamily σ₀ γ φ i y (algebraMap R A x) = p y x :=
    fun y hy x => by rw [S.evalFamily_apply σ₀ γ i (habs y hy), hbase y hy]
  have hc : S.evalFamily σ₀ γ φ i c = S.b i c := by
    ext a
    rw [S.evalFamily_apply σ₀ γ i (habs c (mem_ball_self hρ)), hi]
  have h := S.eqOn_of_centre hρ _ (S.continuousOn_evalFamily σ₀ γ hφ habs hcorner i) hab hc hz
  rw [← S.evalFamily_apply σ₀ γ i (habs z hz), h]

include hφ habs hcorner hbase in
/-- **Every evaluated formal marking is a sheet**, the sheet through its central value. -/
theorem exists_eval_eq (hρ : 0 < ρ) :
    ∃ i, ∀ z ∈ ball c ρ, ∀ a, eval σ₀ (φ z) (γ a) = S.b i z a := by
  have hc := habs c (mem_ball_self hρ)
  let q := (evalRingHom σ₀ (φ c)).comp (γ.codRestrict (absoluteRing σ₀ (φ c)) hc)
  have hq : ∀ x, q (algebraMap R A x) = p c x := hbase c (mem_ball_self hρ)
  obtain ⟨i, hi⟩ := S.centre hρ hq
  exact ⟨i, fun z hz a => S.eval_eq σ₀ γ hφ habs hcorner hbase hρ
    (fun a => (congrArg (fun f : A →+* ℂ => f a) hi).symm) hz a⟩

include S hφ habs hcorner hbase in
/-- An evaluated formal marking is holomorphic on the polydisk. -/
theorem analyticOnNhd_eval (hρ : 0 < ρ) (a : A) :
    AnalyticOnNhd ℂ (fun z => eval σ₀ (φ z) (γ a)) (ball c ρ) := by
  obtain ⟨i, hi⟩ := S.exists_eval_eq σ₀ γ hφ habs hcorner hbase hρ
  intro z hz
  exact (S.holo i a z hz).congr (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    fun y hy => (hi y hy a).symm)

end DiskSheets

end

end SectionConjecture.LogBound.TraceCharts
