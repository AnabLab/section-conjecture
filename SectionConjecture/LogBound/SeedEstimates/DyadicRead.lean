import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
import SectionConjecture.LogBound.JointPlan.Centres.CompletedLattice
import SectionConjecture.LogBound.SeedEstimates.ClearRead
import SectionConjecture.LogBound.SeedEstimates.RouteRead
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Arithmetic routes for the cleared central graph

For #2720 and trmark 7–31. Use the graph comparison on the ordered
sum and the specified output. The common integer from the rational
presentation is put on the input side of the comparison. This identifies
the graph of the cleared columns before restricting the ambient lattice.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport TensorProduct

namespace RationalRead

variable {W I J : Type} [Fintype W]

/-- Extend a rational Betti frame on the original lattice to the dyadic field. -/
def dyadicFrame (i : (J → ℤ) →ₗ[ℤ] (W → ℚ)) :
    ℤ_[2] ⊗[ℤ] (J → ℤ) →ₗ[ℤ_[2]] (W → ℚ_[2]) :=
  (((algebraMap ℚ ℚ_[2]).toAddMonoidHom.toIntLinearMap.compLeft W).comp i).liftBaseChange ℤ_[2]

private theorem frame_std (I : Type) [Fintype I] [DecidableEq I] :
    dyadicFrame (includeZ I) = ((Algebra.linearMap ℤ_[2] ℚ_[2]).compLeft I).comp
      (piScalarRight ℤ ℤ_[2] ℤ_[2] I).toLinearMap := by
  apply (LinearMap.liftBaseChangeEquiv ℤ_[2]).symm.injective
  apply LinearMap.ext
  intro x
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, dyadicFrame,
    LinearMap.liftBaseChange_one_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    piScalarRight_apply, piScalarRightHom_tmul]
  funext j
  change algebraMap ℚ ℚ_[2] (x j : ℚ) =
    algebraMap ℤ_[2] ℚ_[2] (x j • (1 : ℤ_[2]))
  simp

private theorem frame_injective (I : Type) [Fintype I] [DecidableEq I] :
    Function.Injective (dyadicFrame (includeZ I)) := by
  rw [frame_std]
  intro x y hxy
  apply (piScalarRight ℤ ℤ_[2] ℤ_[2] I).injective
  funext j
  apply IsFractionRing.injective ℤ_[2] ℚ_[2]
  exact congrFun hxy j

section Standard

variable [Fintype I] [DecidableEq I]

/-- The given dyadic matrix acting on the completion of the standard lattice. -/
def onCompletion (g : GL I ℤ_[2]) :
    ℤ_[2] ⊗[ℤ] (I → ℤ) ≃ₗ[ℤ_[2]] ℤ_[2] ⊗[ℤ] (I → ℤ) :=
  let b := piScalarRight ℤ ℤ_[2] ℤ_[2] I
  (b.trans (GeneralLinearGroup.toLin g).toLinearEquiv).trans b.symm

theorem frame_onCompletion (g : GL I ℤ_[2]) (x : ℤ_[2] ⊗[ℤ] (I → ℤ)) :
    dyadicFrame (includeZ I) (onCompletion g x) =
      (GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) g).val *ᵥ
        dyadicFrame (includeZ I) x := by
  let b := piScalarRight ℤ ℤ_[2] ℤ_[2] I
  let σ := algebraMap ℤ_[2] ℚ_[2]
  rw [frame_std]
  change σ ∘ b (b.symm (g.val *ᵥ b x)) = g.val.map σ *ᵥ (σ ∘ b x)
  rw [b.apply_symm_apply]
  exact funext (σ.map_mulVec g.val (b x))

end Standard

private theorem extend_matrix {i : (J → ℤ) →ₗ[ℤ] (W → ℚ)} {d : ℤ}
    (T : Matrix I W ℚ) (f : (J → ℤ) →ₗ[ℤ] (I → ℤ))
    (h : ∀ z, includeZ _ (f z) = d • T.mulVecLin (i z))
    (x : ℤ_[2] ⊗[ℤ] (J → ℤ)) :
    T.map (algebraMap ℚ ℚ_[2]) *ᵥ (d • dyadicFrame i x) =
      dyadicFrame (includeZ I) (f.baseChange ℤ_[2] x) := by
  let g := ((T.map (algebraMap ℚ ℚ_[2])).mulVecLin.restrictScalars ℤ_[2]).comp
    (d • dyadicFrame i)
  have eq : g = (dyadicFrame (includeZ I)).comp (f.baseChange ℤ_[2]) := by
    apply (LinearMap.liftBaseChangeEquiv ℤ_[2]).symm.injective
    apply LinearMap.ext
    intro z
    let σ := algebraMap ℚ ℚ_[2]
    change T.map σ *ᵥ (d • dyadicFrame i (1 ⊗ₜ z)) =
      dyadicFrame (includeZ I) (f.baseChange ℤ_[2] (1 ⊗ₜ z))
    rw [LinearMap.baseChange_tmul, dyadicFrame, dyadicFrame,
      LinearMap.liftBaseChange_one_tmul, LinearMap.liftBaseChange_one_tmul]
    change T.map σ *ᵥ (d • (σ ∘ i z)) = σ ∘ includeZ I (f z)
    rw [h, Matrix.mulVec_smul]
    funext j
    change d • (T.map σ *ᵥ (σ ∘ i z)) j = σ (d • (T *ᵥ i z) j)
    rw [map_zsmul, σ.map_mulVec]
  exact LinearMap.congr_fun eq x

variable [Fintype I] [DecidableEq I] {a : RationalRead W I} {i : (J → ℤ) →ₗ[ℤ] (W → ℚ)}

/-- The dyadic graph of the read, expressed on the original integral
coordinates. The denominator acts on the input, before the relation is
tested. In particular we never invert the denominator in the integers. -/
theorem Cleared.dyadic_graph (c : a.Cleared i) (x : ℤ_[2] ⊗[ℤ] (J → ℤ))
    (y : ℤ_[2] ⊗[ℤ] (I → ℤ)) :
    a.Reads (c.d • dyadicFrame i x) (dyadicFrame (includeZ I) y) ↔
      c.equations.rangeRestrict.baseChange ℤ_[2] x = 0 ∧ c.columns.baseChange ℤ_[2] x = y := by
  rw [Reads, extend_matrix a.test c.equations c.test, extend_matrix a.out c.columns c.out,
    (frame_injective I).eq_iff, map_eq_zero_iff _ (frame_injective a.rows)]
  have ker {T : Type} [AddCommGroup T] (f : (J → ℤ) →ₗ[ℤ] T) :
      (f.baseChange ℤ_[2]).ker = f.ker.baseChange ℤ_[2] :=
    Module.Flat.ker_lTensor_eq ℤ_[2] ℤ_[2] f
  rw [← LinearMap.mem_ker, ← LinearMap.mem_ker, ker, ker, LinearMap.ker_rangeRestrict]

end RationalRead

attribute [local instance] Clarity.holds

namespace CentralPlan

open RationalRead JointPlan.Centres.ClearedLattice

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}

/-- An arithmetic route on the two original integral frames acts on the
adjusted model. No compatibility of a left inverse off the solution
space is needed. The same clearing works for all routes. -/
def completedRoute (h : CentralPlan ok D X F s) {J : Type}
    {i : (J → ℤ) →ₗ[ℤ] (s.root.n.α → ℚ)} (c : h.read.Cleared i)
    (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w))
    (e : ℤ_[2] ⊗[ℤ] (J → ℤ) ≃ₗ[ℤ_[2]] ℤ_[2] ⊗[ℤ] (J → ℤ))
    (g : ℤ_[2] ⊗[ℤ] (I → ℤ) ≃ₗ[ℤ_[2]] ℤ_[2] ⊗[ℤ] (I → ℤ))
    (he : ∀ x, dyadicFrame i (e x) = (h.source.tr v w r).val *ᵥ dyadicFrame i x)
    (hg : ∀ y, dyadicFrame (includeZ I) (g y) =
      (X.tr v w r).val *ᵥ dyadicFrame (includeZ I) y) :
    CompletedRoute ℤ_[2] c.equations.rangeRestrict c.columns c.equations.rangeRestrict
      c.columns := by
  refine CompletedRoute.of_graph e g fun x y => ?_
  rw [← c.dyadic_graph, ← c.dyadic_graph, he, hg, ← Matrix.mulVec_smul]
  exact h.route v w r _ _

/-- In the original standard coordinates, integrality of the two panels
already gives both comparison squares on every arithmetic route. -/
def integralRoute (h : CentralPlan ok D X F s)
    (c : h.read.Cleared (includeZ s.root.n.α)) (hs : h.source.Integral) (ht : X.Integral)
    (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w)) :
    CompletedRoute ℤ_[2] c.equations.rangeRestrict c.columns c.equations.rangeRestrict
      c.columns :=
  h.completedRoute c v w r (onCompletion (hs.trZ v w r)) (onCompletion (ht.trZ v w r))
    (fun x => by rw [frame_onCompletion, hs.up_trZ])
    (fun y => by rw [frame_onCompletion, ht.up_trZ])

end CentralPlan

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
