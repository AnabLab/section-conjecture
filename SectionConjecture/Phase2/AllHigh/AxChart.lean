import SectionConjecture.Phase2.AllHigh.AxExp
import SectionConjecture.Phase2.AllHigh.AxFactor
import SectionConjecture.Phase2.AllHigh.AxPointPower
import SectionConjecture.Phase2.AllHigh.AxProjection

/-! # The logarithmic chart of a product of smooth factors -/

set_option autoImplicit false

open SAV AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open OAI.AlgebraicGeometry.Stratification.Basic
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection
open LogBound.Vertical (model points)

local notation "complexBase" => LogBound.Vertical.base ℂ ℂ

private theorem range_chart {s : ℕ} {A : AbVar ℂ} {n : Fin s → ℕ}
    (p : (∀ i, Cn (n i)) → (model (ambientPower A s)).Lie complexBase)
    (q : (∀ i, Cn (n i)) → (ambientPower A s).Point ℂ) (y : ∀ i, Cn (n i))
    (h : ∀ b : (ambientPower A s).sch.left.Raw,
      (ambientPower A s).sch.left.RegAt (image (0 : (ambientPower A s).Point ℂ)) b →
        ∀ u, fderiv ℂ (fun t => (schemePt (q t - q y)).eval b) y u =
          (complexLieEquiv (ambientPower A s) (fderiv ℂ p y u)).raw b)
    (f : ∀ i, Cn (n i) → A.Point ℂ) (w : Fin s → A.Point ℂ)
    (hq : ∀ i t, powerProjection A ℂ i (q t) = f i (t i) - w i)
    (T : Fin s → Submodule ℂ (LieC A)) (L : ∀ i, Cn (n i) ≃ₗ[ℂ] T i)
    (hL : ∀ i, ∀ b : A.sch.left.Raw, A.sch.left.RegAt (image (0 : A.Point ℂ)) b →
      AnalyticAt ℂ (fun t => (schemePt (f i t - f i (y i))).eval b) (y i) ∧
        ∀ u, fderiv ℂ (fun t => (schemePt (f i t - f i (y i))).eval b) (y i) u =
          (L i u).val.raw b) :
    LinearMap.range (((powerDifferential A s).comp
      (complexLieEquiv (ambientPower A s)).toLinearMap).comp (fderiv ℂ p y).toLinearMap) =
      Submodule.pi Set.univ T := by
  rw [LinearMap.comp_assoc]
  exact range_powerDifferential_log (q := q) (y := y)
    ((complexLieEquiv (ambientPower A s)).toLinearMap.comp (fderiv ℂ p y).toLinearMap)
    h f w hq T L hL

/-- Take the logarithm in the ambient abelian power after translating all the factors.
The nearby differential images in projection coordinates are exactly the products of
the corresponding translated tangent spaces (§3, `lem:ax-product`). -/
theorem exists_log_chart_of_smooth {s : ℕ} {A : AbVar ℂ} (Z : Fin s → Closeds A.sch.left)
    (hZi : ∀ l, IsIrreducible (Z l : Set A.sch.left)) (w : Fin s → A.Point ℂ)
    (a₀ : ∀ i, (reducedClosedSubscheme (Z i)).pt ℂ)
    (ha₀ : ∀ i, (reducedClosedSubschemeι (Z i)).pt (a₀ i) = schemePt (w i))
    (hw : ∀ i, (reducedClosedStructureMap A.sch.hom (Z i)).SmoothAt (a₀ i).support) :
    ∃ (n : Fin s → ℕ) (x : ∀ i, Cn (n i))
      (p : (∀ i, Cn (n i)) → (model (ambientPower A s)).Lie complexBase)
      (a : (∀ i, Cn (n i)) → Fin s → A.Point ℂ),
      AnalyticAt ℂ p x ∧ p x = 0 ∧ a x = w ∧
      ∀ᶠ y in 𝓝 x, (∀ i, IsSmoothPoint (Z i) (a y i)) ∧
        (∀ i, powerProjection A ℂ i ((points (ambientPower A s) ℂ).symm
          ((model (ambientPower A s)).exp complexBase (p y))) = a y i - w i) ∧
        LinearMap.range (((powerDifferential A s).comp
          (complexLieEquiv (ambientPower A s)).toLinearMap).comp (fderiv ℂ p y).toLinearMap) =
          Submodule.pi Set.univ (fun i => tangentSpaceAt (Z i) (a y i)) := by
  let n (i : Fin s) := (reducedClosedStructureMap A.sch.hom (Z i)).rdim (a₀ i).support
  let X := ∀ i, Cn (n i)
  choose z C hz hzw hC hnear using fun i =>
    exists_smooth_factor_chart (Z i) (hZi i) (w i) (a₀ i) (ha₀ i) (hw i)
  let x : X := fun i => C i (z i)
  let f (i : Fin s) (t : Cn (n i)) := reducedAnalyticToPoint ((C i).symm t)
  let a (y : X) (i : Fin s) := f i (y i)
  have hax : a x = w := by
    funext i
    change reducedAnalyticToPoint ((C i).symm (C i (z i))) = w i
    rw [(C i).left_inv (hC i), hzw]
  let P := ambientPower A s
  let e := piFinPointEquiv ℂ s (fun _ => A)
  let q (y : X) := e.symm (fun i => a y i - w i)
  have hq (i : Fin s) (y : X) : powerProjection A ℂ i (q y) = f i (y i) - w i :=
    congrFun (e.apply_symm_apply (fun j => a y j - w j)) i
  have hq0 : q x = 0 := by
    change e.symm (fun i => a x i - w i) = 0
    simp only [hax, sub_self, ← Pi.zero_def, map_zero]
  have hhol : HolAt (fun y => points P ℂ (q y)) x := by
    apply holAt_piFinPointEquiv_symm (fun i y => a y i) w
    intro i
    have hπ : HolAt (fun y : X => y i) x := regAt_apply i
    have ht : x i ∈ (C i).target := (C i).map_source (hC i)
    exact RegAt.comp (f := fun t : X => t i) (x := x) (holAt_smooth_factor_chart (C i) ht) hπ
  obtain ⟨p, hp, hp0, he⟩ := exists_local_log_of_holAt (q := q) hq0 hhol
  refine ⟨n, x, p, a, hp, hp0, hax, ?_⟩
  have ht (i : Fin s) : Tendsto (fun y : X => y i) (𝓝 x) (𝓝 (C i (z i))) :=
    (continuous_apply i).continuousAt
  filter_upwards [he, eventually_all.mpr fun i => (ht i).eventually (hnear i)] with y hy hcy
  refine ⟨fun i => (hcy i).2.2, ?_, ?_⟩
  · intro i
    rw [hy.1, AddEquiv.symm_apply_apply]
    exact hq i y
  choose L hL using fun i =>
    exists_smooth_factor_chart_derivative (Z i) (C i) (hcy i).1 (hcy i).2.1
  exact range_chart (n := n) p q y hy.2 f w hq (fun i => tangentSpaceAt (Z i) (a y i)) L hL

end SectionConjecture.Phase2.AllHigh
