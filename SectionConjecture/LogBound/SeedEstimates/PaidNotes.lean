import SectionConjecture.LogBound.SeedEstimates.FramePage

/-!
# The marked family at the actual root angles

Trcal 87–102 and 114–189. A single frame change throughout both
angles suffices for each grade. Its cancellation takes place on
the source of the original pattern, before the disk comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration VolumeComparison
open DiagramBounds FourierGates HodgeState Matrix Schanuel Circuit
open scoped Grid Alphabet Real

variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, DecidableEq (ι b)]
    [∀ b, Fintype (ι b)] {k J ε : ℝ} (v : Moving ι k J ε)
    {a : ThermalData k} (W : GridW a v.temp)
    (d : ∀ b (K : Region), v.R b K.len → GL (ι b) ℤ_[2])

/-- The wires, the shape, the order and the price are fixed. -/
def reframe : Moving ι k J ε :=
  { v with m := M5.FrameReset.sample d v.m }

local notation "v₀" => v.reframe d

theorem paid_notes [Arena.Facts] {N₀ : ℕ} {C : ℝ} (he : 0 < ε)
    (ok : Ready k v.m v.p)
    (direct : ℂ → ℝ → Flags ι v.R) (paid : Spin → Flags ι v.R)
    (arg : Spin → ℝ) (angle : ∀ θ, arg θ = (v.ℓ.d : ℕ) * Complex.arg (θ false))
    (y : ℂ → a.c.fuel.A v.Y)
    (spec : SpecAt v.temp.width k (v.ℓ.S true) C (ε/32)
      (fun z α => v.m.sample v.temp.width (v.reads W direct z α)) y (Set.range arg))
    (bound : √(Nat.card v.m.src.J : ℝ) * (4 * Real.exp (-k/4)) ≤ ε/32 * √(Real.log k))
    (cost : ∀ θ b K q, dist (recenter (direct (swirl (v.ℓ.S true) θ) (arg θ) b K q) W K)
      (recenter (paid θ b K q) W K) ≤ 4 * Real.exp (-k/4))
    (fits : ∀ θ b K q, let x := paid θ b K q
      x.Regular ∧ x.B.L < N₀) :
    Ready k (v₀).m (v₀).p ∧ ∃ notes : ℂ → ℝ → Flags ι v.R,
      ((v₀).marks notes arg =
        fun θ b K q => Wire.Letters.placed (d b K q) (paid θ b K q)) ∧
      (∀ θ b K q, let x := (v₀).marks notes arg θ b K q
        x.Regular ∧ x.B.L < N₀) ∧
      SpecAt (v₀).temp.width k ((v₀).ℓ.S true) C (ε/16)
        (fun z α => (v₀).m.sample (v₀).temp.width ((v₀).reads W notes z α)) y (Set.range arg) := by
  have inj : Function.Injective (fun θ => (swirl (v.ℓ.S true) θ, arg θ)) := by
    simp_rw [angle]
    exact RootedSweep.matched_injective _ _
  obtain ⟨ready, notes, hv, hs⟩ :=
    M5.FrameReset.disk d v.m W ok he direct paid arg inj y spec bound cost
  have e : (v₀).marks notes arg =
      fun θ b K q => Wire.Letters.placed (d b K q) (paid θ b K q) := by
    funext θ b K q
    exact hv θ b K q
  refine ⟨ready, notes, e, ?_, hs⟩
  rw [e]
  exact fun θ b K q => ⟨Wire.Letters.placed_regular _ _ (fits θ b K q).1, (fits θ b K q).2⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
