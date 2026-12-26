import SectionConjecture.LogBound.SeedEstimates.ArchSlice
import SectionConjecture.LogBound.MovingGates.FullTrack

/-!
# Full arguments of the moving gate

The logarithmic depths record the exact radius in every coordinate.
They give convergence throughout the punctured polydisc, with equality
of radii in particular at every possible pole. The two substituted
markings agree on the entire base before any complex evaluation.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates
open scoped Grid Alphabet Matrix.Norms.L2Operator

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)

def radii : p.A → ℂ := fun j => rad p.e (p.v.h (Transport.Port.arch σ)) j

def depths (x : p.A → ℂ) : p.A → ℝ :=
  fun j => -((p.e j : ℕ) : ℝ) * Real.log ‖x j‖

theorem norm_radii (j : p.A) :
    ‖p.radii j‖ = rad p.e (p.v.h (Transport.Port.arch σ)) j := by
  rw [radii, Complex.norm_real, Real.norm_of_nonneg (rad_pos ..).le]

theorem exact_depth (x : p.A → ℂ) (j : p.A) (hx : x j ≠ 0) :
    rad p.e (p.depths x) j = ‖x j‖ := by
  have ne : ((p.e j : ℕ) : ℝ) ≠ 0 := by positivity
  rw [rad, depths, neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ ne,
    Real.exp_log (norm_pos_iff.mpr hx)]

theorem depth_lower (x : p.A → ℂ) (h : Annular p.radii x) :
    p.v.h (Transport.Port.arch σ) ≤ p.depths x := by
  intro j
  have a := (h j).2
  rw [p.norm_radii, ← p.exact_depth x j (h j).1, rad, rad, Real.exp_lt_exp,
    neg_lt_neg_iff, div_lt_div_iff_of_pos_right (by positivity)] at a
  exact a.le

/-- Equality at each coordinate works for an arbitrary pole vector. -/
theorem inside (x : p.A → ℂ) (h : Annular p.radii x) (m : p.A → ℤ) :
    Puiseux.Inside p.e m (p.depths x) x :=
  ⟨fun j => (p.exact_depth x j (h j).1).symm.le, fun j _ => (p.exact_depth x j (h j).1).symm⟩

theorem lights : Lights p.v p.e (p.s.ι none) p.marks := p.lit.subst p.fits

/-- Absolute convergence at the radius vector and at every interior
argument follows from the zero coefficient of the price for the slide. -/
theorem usable (i : Fin (p.r.n + 1)) : Usable σ p.radii (p.marks i) := by
  have aux (x : p.A → ℂ) (h : p.v.h (Transport.Port.arch σ) ≤ p.depths x)
      (ne : ∀ j, x j ≠ 0) (f : p.M.F.A) : Absolute σ x (p.marks i f) := by
    obtain ⟨u,hu,b⟩ := (p.lights i).2
    obtain ⟨m,o,hb⟩ := b f
    have H := (hb (Transport.Port.arch σ) 0).quote
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hu.center, Transport.Port.arch,
      Arith.Emb.cHom_ofCompleted] at H
    exact H.bulk.absolute_arch rfl H.pole (z := x) (r := p.depths x)
      ⟨fun j => (p.exact_depth x j (ne j)).symm.le,
        fun j _ => (p.exact_depth x j (ne j)).symm⟩ h () ()
  refine ⟨?_, fun x h => aux x (p.depth_lower x h) (fun j => (h j).1)⟩
  have ne (j : p.A) : p.radii j ≠ 0 := norm_pos_iff.mp (by rw [p.norm_radii]; exact rad_pos ..)
  apply aux _ _ ne
  intro j
  have hj := p.exact_depth p.radii j (ne j)
  rw [p.norm_radii, rad, rad, Real.exp_injective.eq_iff, neg_inj, div_left_inj' (by positivity)] at hj
  exact hj.symm.le

/-- The labels can vary in either direction along the route. -/
theorem base_eq (i j : Fin (p.r.n + 1)) (x : p.S.A) :
    p.marks i (Jet.origin p.S.C p.M.F x) = p.marks j (Jet.origin p.S.C p.M.F x) := by
  rw [marks, marks, substMarking_apply, substMarking_apply]
  exact congrArg p.s.run (((p.γ i).2.base x).trans ((p.γ j).2.base x).symm)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
