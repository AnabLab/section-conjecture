import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuing a joint marking on a convex parameter domain

Trmark 309–318 and trmean 217–250. Lift a full displacement through
the finite étale cover using OAI's `Sol.isCoveringMap_restrict`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence

/-- Continuously lift a family of complex points through a prescribed
marking. Only the restriction of the lift to `U` is specified. -/
theorem exists_lift_convex {R D : Type} [CommRing R] [CommRing D] [Algebra R D]
    [Module.Finite R D] [Algebra.Etale R D] {U : Set ℂ} (ho : IsOpen U) (hc : Convex ℝ U)
    {z₀ : ℂ} (hz : z₀ ∈ U) (p : ℂ → R →+* ℂ) (hp : ∀ x, ContinuousOn (fun z => p z x) U)
    (q : D →+* ℂ) (hq : ∀ r, q (algebraMap R D r) = p z₀ r) :
    ∃ Q : ℂ → D →+* ℂ, Q z₀ = q ∧ (∀ d, ContinuousOn (fun z => Q z d) U) ∧
      ∀ z ∈ U, ∀ r, Q z (algebraMap R D r) = p z r := by
  let f : C(U, Sol (algebraMap ℤ ℂ) R) :=
    ⟨fun z => ⟨p z, fun _ => by simp⟩, (Sol.continuous_iff _).mpr fun x => (hp x).domRestrict⟩
  let a : Sol (algebraMap ℤ ℂ) D := ⟨q, fun _ => by simp⟩
  have := hc.contractibleSpace ⟨z₀, hz⟩
  have := ho.locallyPathConnectedSpace
  have cov := Sol.isCoveringMap_restrict R (B := D) (ι := algebraMap ℤ ℂ)
  obtain ⟨F, h₀, hF⟩ :=
    (cov.existsUnique_continuousMap_lifts f ⟨z₀, hz⟩ a (Sol.ext hq)).exists
  let Q := Function.extend Subtype.val (fun z : U => (F z).toRingHom) (fun _ => q)
  have hQ (z : U) : Q z = (F z).toRingHom := Subtype.val_injective.extend_apply _ _ z
  refine ⟨Q, (hQ ⟨z₀, hz⟩).trans (congrArg Sol.toRingHom h₀), ?_, ?_⟩
  · intro d
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((Sol.continuous_apply d).comp F.continuous).congr fun z =>
      RingHom.congr_fun (hQ z).symm d
  · intro z h r
    exact (RingHom.congr_fun (hQ ⟨z, h⟩) _).trans (DFunLike.congr_fun (congrFun hF ⟨z, h⟩) r)

end SectionConjecture.LogBound.TraceCharts
