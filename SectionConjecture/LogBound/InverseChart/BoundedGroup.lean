import SectionConjecture.LogBound.InverseChart.AllPlaces
import SectionConjecture.LogBound.InverseChart.ComplexGrowth
import SectionConjecture.LogBound.InverseChart.GroupSeries

/-!
# The group and torus coefficients for the scalar tape

Trperiod 779–815. The fixed formal inverse provides both the
original affine coordinates and the regular functions defining the
torus entries. They meet the radial input estimates for the same
parameters, scaling and field, before varying the multiple.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open SAV AV TorusCharts MvPowerSeries OAI.NumberTheory.Transcendence
open Arith PeriodBounds MovingGates.Radial

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {σ τ : Type} [Fintype σ] [Finite τ] {G : AbVar k} {O : OriginChart G}
  {u : σ → O.R} {V : Values O τ} (P : V.Presentation u)

/-- One bound for the entire family at every place, valid also
for a later enlargement of the prescribed coefficient field. -/
theorem bounded_group (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ (b : Parameters O.origin u) (f : O.R →ₐ[k] b.Series) (hf : b.IsInverse f)
      (D : ArithmeticChart b (groupFunctions P)),
      ∀ (F : IntermediateField ℚ k) [NumberField F], D.ground.field ≤ F →
      ∀ m : ℕ, 0 < m → D.ground.den ∣ m →
      ∃ (L : ℝ) (g : σ ⊕ τ → MvPowerSeries b.J F), 0 ≤ L ∧ ∀ i,
        MvPowerSeries.map F.val.toRingHom (g i) =
          groupValues u V ((scale b.J (m ^ 2 : k)).comp f) (regular_scale hf V _) i ∧
        ∀ (φ : F →+* qbar) (w : ℕ), Ground.Bounded φ w (g i) L := by
  obtain ⟨b, f, hf, D, hD⟩ := group_series P hu
  refine ⟨b, f, hf, D, fun F _ hF m hm hd => ?_⟩
  obtain ⟨g, hg⟩ := hD F hF m hm hd
  let x := (scale b.J (m ^ 2 : k)).comp f
  obtain ⟨L, hL, hc⟩ := D.complex_growth hf (m ^ 2 : k) g (fun i => by
    rw [(hg i).1]
    exact group_relation P x (regular_scale hf V _) i)
  exact ⟨L + 1, g, by positivity, fun i =>
    ⟨(hg i).1, fun φ w => bounded φ w (hg i).2 (fun e => hc e i)⟩⟩

end SectionConjecture.LogBound.InverseChart
