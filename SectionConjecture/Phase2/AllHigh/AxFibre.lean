import SectionConjecture.Phase2.AllHigh.AxChart
import SectionConjecture.Phase2.AllHigh.AxDiskChart
import SectionConjecture.Phase2.AllHigh.AxDisk
import SectionConjecture.Phase2.AllHigh.AxSmooth
import SectionConjecture.Phase2.AllHigh.FlagDegeneration

/-! # The constant-rank step at a smooth point -/

set_option autoImplicit false

open SAV AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Stratification.Basic

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection Module

/-- The local constant-rank step of §3, `lem:ax-product` (`03-tangent.tex`, lines 222–228).
Use the logarithmic chart of the ambient power restricted to the product of smooth
loci. Maximality gives constant rank nearby, and the kernel gives a nonzero direction
in the fibre. -/
theorem exists_log_disk_of_smooth {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {A : AbVar ℂ} (Z : Fin s → Closeds A.sch.left)
    (hZi : ∀ l, IsIrreducible (Z l : Set A.sch.left))
    (g : (Fin s → LieC A) →ₗ[ℂ] E) (w : Fin s → A.Point ℂ)
    (a₀ : ∀ i, (reducedClosedSubscheme (Z i)).pt ℂ)
    (ha₀ : ∀ i, (reducedClosedSubschemeι (Z i)).pt (a₀ i) = schemePt (w i))
    (hw : ∀ i, (reducedClosedStructureMap A.sch.hom (Z i)).SmoothAt (a₀ i).support)
    (hmax : ∀ w' : Fin s → A.Point ℂ, (∀ l, IsSmoothPoint (Z l) (w' l)) →
      finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w' l)).map g) ≤
        finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w l)).map g))
    (hker : ¬ ∀ v : Fin s → LieC A, (∀ l, v l ∈ tangentSpaceAt (Z l) (w l)) → g v = 0 → v = 0) :
    ∃ (r : ℝ) (a : ℂ → (ambientPower A s).Point ℂ) (v : ℂ → LieC (ambientPower A s)),
      IsLogDisk r a v ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, g (powerDifferential A s (v z)) = 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ i, image (powerProjection A ℂ i (a z)) ∈
        (shift (w i)).left '' Z i := by
  obtain ⟨_, x, p, a, hp, hp0, ha, hchart⟩ :=
    exists_log_chart_of_smooth Z hZi w a₀ ha₀ hw
  exact exists_log_disk_of_chart Z g w hmax hker x p hp hp0 a ha hchart

/-- Lift the marked points to the reduced factors and restrict the codomain of `g`
to its finite-dimensional range before applying the analytic argument. -/
theorem exists_log_disk_in_fibre {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A : AbVar ℂ} (Z : Fin s → Set A.sch.left) (hZ : ∀ l, IsClosed (Z l))
    (hZi : ∀ l, IsIrreducible (Z l)) (g : (Fin s → LieC A) →ₗ[ℂ] E) (w : Fin s → A.Point ℂ)
    (hw : ∀ l, IsSmoothPoint (Z l) (w l))
    (hmax : ∀ w' : Fin s → A.Point ℂ, (∀ l, IsSmoothPoint (Z l) (w' l)) →
      finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w' l)).map g) ≤
        finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w l)).map g))
    (hker : ¬ ∀ v : Fin s → LieC A, (∀ l, v l ∈ tangentSpaceAt (Z l) (w l)) → g v = 0 → v = 0) :
    ∃ (r : ℝ) (a : ℂ → (ambientPower A s).Point ℂ) (v : ℂ → LieC (ambientPower A s)),
      IsLogDisk r a v ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, g (powerDifferential A s (v z)) = 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ i, image (powerProjection A ℂ i (a z)) ∈
        (shift (w i)).left '' Z i := by
  let D (i : Fin s) : Closeds A.sch.left := ⟨Z i, hZ i⟩
  choose a₀ ha₀ using fun i => exists_reducedClosed_point (D i) (w i) (hw i).1
  have hs := fun i => smoothAt_of_isSmoothPoint (D i) (hZi i) (w i) (hw i) (a₀ i) (ha₀ i)
  have hmax' (w' : Fin s → A.Point ℂ) (hw' : ∀ l, IsSmoothPoint (Z l) (w' l)) :
      finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w' l)).map
        g.rangeRestrict) ≤
      finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w l)).map
        g.rangeRestrict) := by
    rw [finrank_map_rangeRestrict, finrank_map_rangeRestrict]
    exact hmax w' hw'
  have hker' : ¬ ∀ v : Fin s → LieC A, (∀ l, v l ∈ tangentSpaceAt (Z l) (w l)) →
      g.rangeRestrict v = 0 → v = 0 :=
    fun h => hker fun v hv he => h v hv (Subtype.ext he)
  obtain ⟨r, a, v, hd, hg, ha⟩ := exists_log_disk_of_smooth D hZi g.rangeRestrict w
    a₀ ha₀ hs hmax' hker'
  exact ⟨r, a, v, hd, fun z hz => congrArg Subtype.val (hg z hz), ha⟩

end SectionConjecture.Phase2.AllHigh
