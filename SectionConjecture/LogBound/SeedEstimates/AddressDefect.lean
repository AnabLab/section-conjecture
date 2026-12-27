import SectionConjecture.LogBound.SeedEstimates.MarkedLoops

/-!
# Uniform defect over the addresses of the transported family

Trcal 114–189. Keep the block coordinates fixed while the addresses,
angle, grade and smooth marking all vary. The grid is sampled
on the selected antidiagonal. The number of addresses
does not enter the estimate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.HodgeState

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags Transport Filter HodgeBounds
open HodgeBounds.FourierGates
open scoped Grid Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable {α : Type} {A : Batch α} [A.VanishingBatch] {t : Therm}
    {B : Type} [Fintype B] {ι : B → Type}
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {Addr : α → Type} {R : ∀ i, Addr i → B → ℕ → Type}

/-- Use the actual mark at each address. In the liveness argument
the address is part of the grade, so the eventual event is common
to all choices, even for lists growing with the height. -/
theorem grid_at_addresses {K : LogScale A.U} (tr : A.Trace K)
    {G : Square A t} {N L : ℕ} {P : PairGauge} {s : ℕ → ℝ}
    (hg : PeriodBounds.Grid.Core P K N s G)
    (b : ℤ) (wide : |b| + L ≤ (N : ℤ))
    (start : ∀ i j, Nonempty (Σ u, R i u j 0))
    (x : ∀ i u, Marks ι (R i u))
    (hx : ∀ i u θ j r g, (x i u θ j r g).Regular)
    (size : ∀ᶠ i in A.U, ∀ u θ j r g, (x i u θ j r g).B.L ≤ L)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in A.U, ∀ u θ,
      let song : BlockStates ι (R i u) (A.arena i) :=
        fun j r g => recenter (x i u θ j r g) (fun l => G.raw (l, b - l) i) r
      song.Still t.width (η * Real.log (K.height i)) := by
  let R' := fun i j l => Σ u, R i u j l
  let y : ∀ i, Marks ι (R' i) := fun i θ j r g => x i g.1 θ j r g.2
  have h := grid tr hg b wide (Θ := fun _ => Spin) (fun _ => inferInstance)
    (R := R') start (x := y) (fun i θ j r g => hx i g.1 θ j r g.2)
    (size.mono fun i hi θ j r g => hi g.1 θ j r g.2) hη
  filter_upwards [h] with i hi u θ song j r g
  exact hi θ j r ⟨u, g⟩

end
end SectionConjecture.LogBound.SeedEstimates.HodgeState
