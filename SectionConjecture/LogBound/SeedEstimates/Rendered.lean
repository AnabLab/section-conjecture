import SectionConjecture.LogBound.SeedEstimates.WireLoops
import SectionConjecture.LogBound.SeedEstimates.MarkedLoops

/-!
# Calibrating a signal from its rendered tour

A change of frame at an interior vertex can change both of the
incident edges. Compare the full rendered tour on both sectors
after the changes have cancelled, before taking averages.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open scoped Grid Alphabet UpperHalfPlane

namespace HodgeState

open Transport.PeriodCalibration

variable {k : ℝ} {a : ThermalData k} {t : Therm} {J e H r : ℝ}
variable {B : Type} [Fintype B] {ι : B → Type}
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {K : Type} [Field K]
    {φ : K →+* qbar} {η D δ : ℝ} {L : ℕ}
    {P : Pool} {o : Extras} {d : ℕ}
    {z : B × Fin N}

local notation "span" => Transport.TensorBand.span

/-- The two endpoint inequalities before squaring, together with
the actual paths starting at the unrenamed grid state. -/
structure Rendered (W : GridW a t) (v : Marks ι R) (r η : ℝ) (L : ℕ) (D δ : ℝ)
    (z : B × Fin N) (w : (band ι p z).Signal) (θ : Spin) where
  low : t.width * √(width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.high 0))) ≤
    dist (home W (selected p v z θ) (p.bin z).r) (a.c.fuel.A.anchor _ t.l) +
      t.width * (r * √(Real.log k))
  high : t.width * √(width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.low 0))) ≤
    dist (home W (selected p v z θ) (p.bin z).r) (a.c.fuel.A.anchor _ t.u) +
      t.width * (r * √(Real.log k))
  route : CircuitPath a.c.fuel η t D (δ*η) L
    (home W (selected p v z θ) (p.bin z).r) (witness (band ι p z) W)
  read (n : ℕ) : ∀ᶠ (i : ℕ) in a.c.pod.b.U,
    w θ (span n) i (TensorBand.tone k η n i) =
      (render (labels (selected p v z θ) (p.bin z).r).toEquiv
        (fun rev => route.legs.play rev n i)).val

attribute [local instance] instAddCommGroupXRegister instAddCommGroupLRegister
  instAddCommGroupHRegister instAlphabetLRegister instAlphabetHRegister

variable [OriginalSpaceLaws] [Arena.Facts] {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {W : GridW a t} {v : Marks ι R}
    {w : (band ι p z).Signal}

/-- On the sampled pages the doubled render of the tour is exactly
the signal at the original scalar register. -/
theorem rendered_loops (paths : ∀ u, MarkedPath.Family P o d (band ι p u))
    (ℓ : PrescribedBranch K) (σ : qbar →+* ℂ)
    (hJ : 0 ≤ J) (hj : J ≤ H) (size : width (p.M ι z) ≤ H * Real.log k)
    (banked : bank (band ι p z) W J ≤ e/5 * √(Real.log k))
    (rate : 0 ≤ r) (small : t.width * (2 * H + t.width) * (2 * √H * r) ≤ (e/2)^2)
    (walk : ∀ θ, Nonempty (Rendered (p := p) W v r η L D δ z w θ)) :
    ∀ θ, ∃ u : AverageRule a.c.fuel η (p.M ι z) (p.M ι z),
      Nonempty (CalibratedSides.Pair (register ℓ (σ.comp φ)
        ((pathMesh paths).gates φ k η) I (songs W v) J t.width z) θ t L D e δ u) ∧
      ∀ n, ∀ᶠ i in a.c.pod.b.U, w θ (span n) i (TensorBand.tone k η n i) = (u n i).val := by
  intro θ
  obtain ⟨q⟩ := walk θ
  let route := q.route
  let label := labels (selected p v z θ) (p.bin z).r
  let u : AverageRule a.c.fuel η (p.M ι z) (p.M ι z) :=
    fun n i => render label.toEquiv (fun rev => route.legs.play rev n i)
  have hc := route.caps
  have hk : 1 < k := lt_of_lt_of_le (by norm_num) a.c.large
  obtain ⟨cost, low, high, energy⟩ := normalized hc.1 hk hj size
    (width_nonneg _) (width_nonneg _) (band ι p z).rack.width_low_high rate small q.low q.high
  refine ⟨u, ⟨⟨_, _, label.toEquiv, cost, ⟨hc.1, low, ?_⟩, energy,
    ?_, hc.2, near_marker _ W hJ banked, route.legs.play, route.trails,
    fun _ => .of_forall fun _ => rfl⟩⟩, ?_⟩
  · have hwidth := (band ι p z).rack.width_low_high
    rw [← add_sub_cancel_right (width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.low 0))) (width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.high 0))), ← hwidth] at high
    exact high
  · change thaw I.G J (recenter (selected p v z θ) W (p.bin z).r) = _
    rw [home_eq]
    exact thaw_debut I.G hJ label hc.1
  · exact q.read

end HodgeState
end
end SectionConjecture.LogBound.SeedEstimates
