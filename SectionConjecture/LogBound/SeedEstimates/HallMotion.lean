import SectionConjecture.LogBound.SeedEstimates.WireAuxiliaryRay
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
import Mathlib.Topology.Separation.Connected

/-!
# The displaced motion in the full chart

Trmark 164–220 and trcal 193–258. The path of the substituted chart
functions stays over the original embedding of the number field.
Thus it gives a path of points of the hall of this very chart.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet

variable {H : Hall} {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} (wet : w.Wet) (x : Circle)

/-- Each element of the ground field has finitely many conjugates. -/
private theorem fixed (p : unitInterval → H.A →+* ℂ)
    (cont : ∀ r, Continuous (fun z => p z r)) (z : unitInterval) (a : H.E) :
    p z (algebraMap H.E H.A a) = p 0 (algebraMap H.E H.A a) := by
  let f (s : unitInterval) := p s (algebraMap H.E H.A a)
  have hf : (Set.range f).Finite := by
    refine (Set.finite_range (fun g : H.E →ₐ[ℚ] ℂ => g a)).subset ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨((p s).comp (algebraMap H.E H.A)).toRatAlgHom, rfl⟩
  by_contra ne
  exact (isPreconnected_range (show Continuous f from cont _)).infinite_of_nontrivial
    ⟨_, Set.mem_range_self z, _, Set.mem_range_self 0, ne⟩ hf

/-- Identify the wire base with the ring of the chosen hall. The base
at zero is prescribed, and the endpoint and every intermediate value
use all the coordinates of the actual substituted ray. -/
theorem exists_hallRay (base : w.S.A ≃+* H.A) (t : H.Pt)
    (start : t.toRingHom.comp base.toRingHom = σ.comp w.M.q) :
    ∃ μ : unitInterval → H.Pt, Continuous μ ∧ μ 0 = t ∧
      (μ 1).toRingHom.comp base.toRingHom = foot wet x ∧
      (∀ z, (μ z).toRingHom.comp base.toRingHom = baseRay wet x z) ∧
      ∀ z j, μ z (base (w.U.u j)) = σ (w.M.q (w.U.u j)) +
        subPt w.s σ (((z : ℝ) : ℂ) • w.palette (pair x 1)) (some j) := by
  let p (z : unitInterval) := (baseRay wet x z).comp base.symm.toRingHom
  have cont (f : H.A) : Continuous fun z => p z f := baseRay_continuous wet x _
  have zero : p 0 = t.toRingHom := by
    apply RingHom.ext
    intro r
    change baseRay wet x 0 (base.symm r) = _
    rw [baseRay_zero, ← start]
    change t (base (base.symm r)) = _
    rw [base.apply_symm_apply]
    rfl
  let μ (z : unitInterval) : H.Pt := ⟨p z, fun a =>
    (fixed (H := H) p cont z a).trans ((RingHom.congr_fun zero _).trans (t.commutes a))⟩
  have eq (z : unitInterval) : (μ z).toRingHom.comp base.toRingHom = baseRay wet x z := by
    apply RingHom.ext
    intro r
    change baseRay wet x z (base.symm (base r)) = _
    rw [base.symm_apply_apply]
  refine ⟨μ, (Sol.continuous_iff _).mpr cont, Sol.ext (RingHom.congr_fun zero),
    (eq 1).trans (baseRay_one wet x), eq, fun z j => ?_⟩
  exact (RingHom.congr_fun (eq z) _).trans (baseRay_coord wet x z j)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
