import SectionConjecture.LogBound.TorusExpansion.RecenterChart
import SectionConjecture.LogBound.TorusExpansion.SamplePrimitive

/-!
# Evaluating the desk expansion at the marked endpoint

Lift the recentered scalar expansion through the étale spread at the
specified point. This compares both the coordinates and the derivatives
on the original tape, without comparing the two generic fields.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSamples.Reserved.Sample

open MvPowerSeries PeriodFlags TorusExpansion TorusExpansion.ComplexGraph
open OAI.NumberTheory.RankCircuits.EC

variable {h : ℕ} {V : Type} {slots : (Fin h ⊕ Fin h) ↪ V}
    {E A R : Type} [CommRing E] [CommRing A] [CommRing R] [Algebra E A] [Algebra.Etale E A]

private theorem seriesAt_affine {w : World} {r : Fin h → ℝ} {y : Fin h → ℂ}
    (hy : y ∈ w.disc r) (c : ℂ) (i : Fin h) :
    w.seriesAt (w.sum (C c + MvPowerSeries.X i)) y = C (c + y i) + MvPowerSeries.X i := by
  obtain ⟨a, ha, he⟩ := w.disc_open hy
  rw [map_add, add_assoc]
  apply World.HasSeriesAt.seriesAt_eq
  refine ((w.hasSeriesAt_C y c).add (w.hasSeriesAt_apply y i)).congr ha ?_
  intro x hx
  rw [(w.converges_C r c).sum_add (w.converges_X r i) (he x hx), w.sum_C, w.sum_X]

set_option maxHeartbeats 400000 in
theorem spread_restored (b : Sample slots) (U : E →+* MvPowerSeries (Fin h) ℂ)
    {r : Fin h → ℝ} (hu : ∀ z, (World.inf (RingEquiv.refl ℂ)).Converges r (U z))
    (F : Fin h → MvPowerSeries (Fin h) ℂ)
    (hc : ∀ l, (World.inf (RingEquiv.refl ℂ)).Converges r (F l))
    (ι : R →+* A) (x : Fin h → R) (ω : Fin h → Fin h → R) (a : Fin h → ℂ)
    (coords : ∀ i, ∃ z : E, ι (x i) = algebraMap E A z ∧ U z = C (a i) + MvPowerSeries.X i)
    (deriv : ∀ j i, ∃ z : E, ι (ω i j) = algebraMap E A z ∧ pderiv i (F j) = U z)
    (q : A →+* ℂ) (φ : R →+* ℂ) (mark : φ = q.comp ι)
    (δ : V → PowerSeries ℂ) (τ : Unit → ℂ) (sample : b.log = shiftedLog δ slots F τ)
    (hp : ∀ j, b.point (slots (.inr j)) - 1 = value δ τ (slots (.inr j)))
    (y : Fin h → ℂ) (hy : y ∈ (World.inf (RingEquiv.refl ℂ)).disc r)
    (ey : y = fun i => value δ τ (slots (.inl i)))
    (point : ∀ i, b.point (slots (.inl i)) = a i + value δ τ (slots (.inl i)))
    (scalar : ∀ z, q (algebraMap E A z) = (World.inf (RingEquiv.refl ℂ)).sum (U z) y) :
    ∃ η : R →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = φ ∧
      (∀ i, η (x i) = C (b.point (slots (.inl i))) + MvPowerSeries.X i) ∧
      ∀ i j, jetPartial i (b.restored j) = η (ω i j) := by
  let w := World.inf (RingEquiv.refl ℂ)
  let ρ := recenterHom (u := U) hu hy
  have comp : q.comp (algebraMap E A) = constantCoeff.comp ρ :=
    RingHom.ext fun z => (scalar z).trans ((hu z).analytic.analyticAt hy).constantCoeff_seriesAt.symm
  obtain ⟨g, hg, _⟩ := TorusCharts.Expansion.existsUnique ρ q comp
  have read (t : R) (z : E) (eq : ι t = algebraMap E A z) :
      (g.comp ι) t = w.seriesAt (w.sum (U z)) y := by
    rw [RingHom.comp_apply, eq]
    exact RingHom.congr_fun hg.1 z
  refine ⟨g.comp ι, by rw [← RingHom.comp_assoc, hg.2, mark], ?_, ?_⟩
  · intro i
    obtain ⟨z, hz, h⟩ := coords i
    rw [read _ _ hz, h, seriesAt_affine hy, point, ey]
  · intro i j
    obtain ⟨z, hz, h⟩ := deriv j i
    have hd : w.Converges r (pderiv i (F j)) := h.symm ▸ hu z
    change pderiv i (b.restored j) = _
    rw [read _ _ hz, b.restored_series δ F τ sample hp j, ← ey,
      pderiv_seriesAt_sum i (hc j) hd hy, h]

end SectionConjecture.LogBound.TorusSamples.Reserved.Sample
