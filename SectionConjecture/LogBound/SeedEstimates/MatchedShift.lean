import SectionConjecture.LogBound.SeedEstimates.IssuedTips
import SectionConjecture.LogBound.SeedEstimates.PricedFeet
import SectionConjecture.LogBound.SeedEstimates.PaidPage

/-!
# The horizontal table after the fixed change of home

Trwindow 92–116, trmark 187–220 and trcal 114–189, 238–258.
Price at the diagonal home. To take this price back to the original
grade, apply the same integral change on the right of each state.
Precompose the horizontal shift with its inverse. This retains all
marks and columns in the original order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds ShearCalibration Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open TorusCharts TraceCharts SAV AV Vertical Filter Topology Matrix HodgeState
open scoped Grid Alphabet UpperHalfPlane

namespace Letters

theorem placed_undo {I : Type} [DecidableEq I] [Fintype I]
    (d₀ d : GL I ℤ_[2]) (z : Smooth I) :
    placed (d₀⁻¹ * d) (placed d₀ z) = placed d z := by
  have eq : (placed d₀ z).moveZ * (d₀⁻¹ * d) = z.moveZ * d := by
    rw [placed_move, mul_assoc, mul_inv_cancel_left]
  exact congrArg (fun g : GL I ℤ_[2] =>
    ({z with m := GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) g} : Smooth I)) eq

end Letters

namespace ReferenceFeet

open Letters

variable {J : Type} {T : J → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {Z : J → Type} {X : Type}
    (V : ∀ j, Set (T j)) (t : ∀ j, X × ℂ → T j) (N : J → Set (X × ℂ))
    {k : ℝ} {a₀ : ThermalData k} {temp : Therm} (W : GridW a₀ temp)
    {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : w.Letters} (wet : w.Wet) (prog : u.Program)
    {B : ∀ j, MarkedBlock (P j) b.n} (c : ∀ j, ShearRoutes (B j).gen (Z j))
    (o : ∀ j, ExcursionOrder (fun i => ((c j).line i).n) w.r.n)
    (a : ∀ j, T j → w.S.A →+* ℂ) (f₀ : ∀ j, Z j → w.S.A)
    (Ddet : ℕ) (D₀ r : ℝ) (q : Circle → X × ℂ) (shift : w.M.G)
    (E : ∀ j, ArchChart (B j)) (fr : ∀ j, (P j).Y → w.M.F.A →+* ℂ)

/-- The arithmetic shift and the change of home are independent of
both angles. The returned bound is against the original grade. -/
theorem matched {N₀ : ℕ} (d₀ : GL b.n ℤ_[2]) (direct diag : Spin → Smooth b.n)
    (home : ∀ z, direct z = placed d₀ (diag z)) (size : ∀ z, (direct z).B.L < N₀)
    (punctured : ∀ j, (P j).Punctured)
    (middle : ∀ i, i ≠ 0 → i ≠ Fin.last w.r.n → w.r.arc i = 0)
    (feet : ∀ x, AtFoot c o a V t N w.r.centre prog.pos f₀ Ddet D₀ r (q x) (foot wet x))
    (columns : ∀ x j, q x ∈ N j → a j (t j (q x)) = foot wet x → t j (q x) ∈ V j →
      ∃ F : u.Frames wet prog x (B j) (t j (q x)), F.fr = fr j ∧ u.Columns wet F (c j).name)
    (returns : ∀ x j, q x ∈ N j → a j (t j (q x)) = foot wet x → t j (q x) ∈ V j →
      ∀ θ, ∃ v : Smooth b.n, v.Regular ∧ v.B = (diag (pair x θ)).B ∧
        dist (recenter (diag (pair x θ)) W b.R) (recenter v W b.R) ≤ 4 * Real.exp (-k/4) ∧
        ∀ F : u.Frames wet prog x (B j) (t j (q x)), F.fr = fr j →
          u.Return wet shift F (E j) θ v) :
    ∃ d : GL b.n ℤ_[2], reduceP b.R (d₀ * d) = prog.down shift ∧
      ∃ v : Spin → Smooth b.n, (∀ z, (v z).Regular ∧ (v z).B.L < N₀) ∧
        (∀ z, dist (recenter (direct z) W b.R) (recenter (v z) W b.R) ≤
          4 * Real.exp (-k/4)) ∧
        u.OnReserved wet (c := c) E (placed d ∘ v)
          (fun z => (HodgeState.labels (placed d (v z)) b.R).toEquiv) V Ddet D₀ r := by
  obtain ⟨d, down, use⟩ := prog.reserved (wet := wet) (c := c) (E := E) (V := V) shift
  let price (z : Spin) (v : Smooth b.n) :=
    v.Regular ∧ v.B = (diag z).B ∧
    dist (recenter (diag z) W b.R) (recenter v W b.R) ≤ 4 * Real.exp (-k/4)
  obtain ⟨v, hv, actual⟩ := priced V t N wet prog c o a f₀ Ddet D₀ r q shift E price fr
    feet columns (by
      intro x j near atFoot mem θ
      obtain ⟨y, ok, hb, pay, read⟩ := returns x j near atFoot mem θ
      exact ⟨y, ⟨ok, hb, pay⟩, read⟩)
  refine ⟨d₀⁻¹ * d, by rw [mul_inv_cancel_left, down], placed d₀ ∘ v, ?_, ?_, ?_⟩
  · intro z
    refine ⟨placed_regular _ _ (hv z).1, ?_⟩
    have hs := size z
    rw [home] at hs
    change (v z).B.L < N₀
    rw [(hv z).2.1]
    exact hs
  · intro z
    rw [home, Function.comp_apply, RootedSweep.placed_dist]
    exact (hv z).2.2
  · have same : placed (d₀⁻¹ * d) ∘ (placed d₀ ∘ v) = placed d ∘ v :=
      funext fun _ => placed_undo ..
    simp only [same, Function.comp_apply, placed_undo]
    exact use v Ddet D₀ r punctured middle actual

end ReferenceFeet
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
