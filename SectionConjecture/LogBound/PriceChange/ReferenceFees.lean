import SectionConjecture.LogBound.PriceChange.ReferenceGate

/-!
# Error and rate in the original logarithmic coordinates

Trcal 449–495 and pojunction 154–201. The endpoint permutations have
zero rate in both directions. Undoing the last permutation also
preserves the error on the very same two input cells.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance
open Equiv (Perm)
open scoped Kronecker

attribute [local instance] Run.fin Run.dec

variable {s : Shape} {n : ℕ} [NeZero n] {μ : AbsoluteValue ℂ ℝ} {o x : Vertex s n}

namespace Schedule

open Filter CAT ShiftedLattice

variable {m : ℕ} {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (r : ℕ)
    (Y : ThermalReg c.pod.W.thermalScale)
    (p : ∀ j, GL s.Wire (ZMod n) →* Perm (Y j))
    (v : Fin (m + 2) → ℕ → s.Q → ℂ)
    (a b : ∀ t j, Endpoint n (point (v t j)))

local notation "M₀" j:max => Safe.post (transportModes c orders r j)
local notation "raw₀" => (M₀ 0 ◇ Y ⇝ M₀ 0 ◇ Y)

private theorem perm_fee {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale} {a : ℝ}
    (f d : ∀ i, Perm (X i)) {T : X ⇝ X} (h : ArchDecay.Within (W := W) T a) :
    ArchDecay.Within (W := W) ((MatrixIso.perm f ⨟ T) ⨟ invG (MatrixIso.perm d)) a := by
  rw [MatrixIso.perm_invG]
  simpa only [add_zero] using (h.mul_perm f).seq (ArchDecay.perm (fun i => (d i).symm))

private theorem change_dist {ι : Type} {W : Env ι} [InterpolationSystem]
    {M X : ThermalReg W.thermalScale} (T : M ◇ X ⇝ M ◇ X)
    (u d : X ⇝ X) (base : Stable (Cell W) M) (x z : Stable (Cell W) X) :
    dist (run (((idG ⨷ u) ⨟ T) ⨟ invG (idG ⨷ d)) (base ⊠ x)) (base ⊠ z) =
      dist (run T (base ⊠ run u x)) (base ⊠ run d z) := by
  rw [run_seq, run_seq, run_par, run_id, ← dist_run (idG (A := M) ⨷ d),
    run_inv', run_par, run_id]

/-- No extra matrix or inverse budget is needed for either endpoint. -/
theorem referenceGate_within (g : Bool → Fin (m + 1) → raw₀) (arc : Bool) {fee : ℝ}
    (rate : ArchDecay.Within (W := c.pod.W) (gate c orders r Y (g arc) (m := m) id) fee) :
    ArchDecay.Within (W := c.pod.W) (referenceGate c orders r Y p v a b g arc) fee := by
  let f (t : Fin (m + 2)) := fun j =>
    pageTurn c orders r j Y (p j) m (marking n (v t j)) (roots arc (vertex v a b j t))
  exact perm_fee (W := c.pod.W) (X := M₀ m ◇ Y) (a := fee)
    (T := gate c orders r Y (g arc) (m := m) id)
    (f (Fin.last (m + 1))) (f 0) rate

/-- The measured displacement in reference coordinates equals the one
previously paid for the two prescribed markings. -/
theorem referenceGate_dist [InterpolationSystem] (g : Bool → Fin (m + 1) → raw₀) (arc : Bool)
    (x z : Stable (Cell c.pod.W) Y) :
    let base := basePt (M₀ m)
    let change := fun t => turn p (v t) (fun j => roots arc (vertex v a b j t))
    dist (run (referenceGate c orders r Y p v a b g arc) (base ⊠ x)) (base ⊠ z) =
      dist (run (gate c orders r Y (g arc) (m := m) id)
        (base ⊠ run (change (Fin.last (m + 1))) x)) (base ⊠ run (change 0) z) := by
  intro base change
  rw [referenceGate, endpointTurn_eq, endpointTurn_eq]
  exact change_dist (gate c orders r Y (g arc) (m := m) id)
    (change (Fin.last (m + 1))) (change 0) base x z

end Schedule
end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
