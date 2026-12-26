import SectionConjecture.LogBound.SeedEstimates.HodgeState
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Definition

/-!
# The two self-defects of the marked states

Pass from the full Hodge state to the actual digit band, use its
binary marking, and translate to the issued interval. The same
bound applies at every phase of every block. In particular, it
allows the phase and the band to vary together.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags Transport Filter HodgeBounds
open scoped Grid Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds


namespace HodgeState
variable {α : Type} {A : Batch α} [A.VanishingBatch] {t : Therm}
    {W : ℤ → ComplexBandFamily A t Unit} {L : ℕ}
    {I : Type} [DecidableEq I] [Fintype I]

/-- Mark the finite state with the actual integral matrix, then
shift the lower endpoint to zero. -/
def recenter {a : Arena} (x : Smooth I) (w : ℤ → ComplexState a t Unit) (r : Region) :
    a (I × Bool → Word r) :=
  a.shift (x.rawSong w r) (-t.l)

/-- Restriction to a varying band, the binary marking and the
common temperature translation preserve both self-defect tests. -/
theorem live (good : ∀ j : ℤ, |j| ≤ L → (W j).Good)
    {x : α → Smooth I} (hx : ∀ i, (x i).Regular)
    (bounds : ∀ᶠ i in A.U, (x i).B.L ≤ L) (r : α → Region) :
    let u : Raw A (fun i => I × Bool → Word (r i)) :=
      fun i => recenter (x i) (fun j => W j i) (r i)
    Raw.Caps 0 t.width u ∧ u.Live := by
  let w : ComplexBandFamily A t I := fun i => (x i).roll (fun j => W j i)
  let cut (i : α) := (r i).all (I × Bool)
  let e i := renameP (r i) (x i).moveZ⁻¹
  have hw : w.Good := roll good hx bounds
  have cap : Raw.Caps t.l t.u (w.restrict cut) :=
    .of_forall fun _ => StateSpace.caps_restrict ..
  have hc := (cap.run e).shift (-t.l)
  rw [add_neg_cancel, ← sub_eq_add_neg] at hc
  exact ⟨hc, (((hw.shows.restrict cut).live.run e).shift (-t.l))⟩

variable {B : Type} [Fintype B] {ι : B → Type}
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {Θ : α → Type} {R : α → B → ℕ → Type}

variable (W R) in
/-- The actual state used on one wire of the marked plan.
The band and grade are chosen by the plan and may vary with
the phase, including after the cloud is fixed. -/
def blocks (x : ∀ i, Θ i → ∀ b (r : Region), R i b r.len → Smooth (ι b)) :
    ∀ i, Θ i → BlockStates ι (R i) (A.arena i) :=
  fun i θ b r g => recenter (x i θ b r g) (fun j => W j i) r

/-- Uniform defect control for every choice of phase, sector,
grade, marking and band. The number of such choices contributes
no multiplicative term. -/
theorem still {K : LogScale A.U} (tr : A.Trace K)
    (good : ∀ j : ℤ, |j| ≤ L → (W j).Good)
    (hθ : ∀ i, Nonempty (Θ i)) (hR : ∀ i b, Nonempty (R i b 0))
    {x : ∀ i, Θ i → ∀ b (r : Region), R i b r.len → Smooth (ι b)}
    (hx : ∀ i θ b r g, (x i θ b r g).Regular)
    (size : ∀ᶠ i in A.U, ∀ θ b r g, (x i θ b r g).B.L ≤ L)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in A.U, ∀ θ, (blocks W R x i θ).Still t.width (η * Real.log (K.height i)) := by
  refine eventually_still tr hη hθ hR ?_
  intro b θ r g
  exact live good (fun i => hx i (θ i) b (r i) (g i))
    (size.mono fun i hi => hi (θ i) b (r i) (g i)) r

/-- Take the actual antidiagonal in the Hodge grid. The width
assumption includes the second coordinate at the extreme weight. -/
theorem grid {K : LogScale A.U} (tr : A.Trace K)
    {G : Square A t} {N : ℕ} {P : PairGauge} {s : ℕ → ℝ}
    (grid : PeriodBounds.Grid.Core P K N s G)
    (b : ℤ) (wide : |b| + L ≤ (N : ℤ))
    (hθ : ∀ i, Nonempty (Θ i)) (hR : ∀ i j, Nonempty (R i j 0))
    {x : ∀ i, Θ i → ∀ j (r : Region), R i j r.len → Smooth (ι j)}
    (hx : ∀ i θ j r g, (x i θ j r g).Regular)
    (size : ∀ᶠ i in A.U, ∀ θ j r g, (x i θ j r g).B.L ≤ L)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in A.U, ∀ θ, (blocks (fun j => G.raw (j, b - j)) R x i θ).Still
      t.width (η * Real.log (K.height i)) := by
  refine still tr (L := L) ?_ hθ hR hx size hη
  intro j hj
  refine grid.good ?_
  change (-(N : ℤ) ≤ j ∧ j ≤ N) ∧ (-(N : ℤ) ≤ b - j ∧ b - j ≤ N)
  have u := abs_le.mp hj
  have v := abs_le.mp (le_refl |b|)
  omega

end HodgeState
end
end SectionConjecture.LogBound.SeedEstimates
