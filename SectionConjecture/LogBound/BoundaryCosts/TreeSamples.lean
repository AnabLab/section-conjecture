import SectionConjecture.LogBound.BoundaryCosts.TemplateSpool
import SectionConjecture.LogBound.FinitePanels.Factors

/-!
# The full moving operand on a prescribed tray

Proof-TemplateProducts §§2, 6. Put the template tree itself in
the moving field of the finite program. Allow column errors in
the comparison with the completed chart, independently of the
identification of that tree in the arithmetic program.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FinitePanels.Factors

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks BoundaryCosts.Physical

local instance : InterpolationSystem := recovery.sky

variable {P d : ℕ} {r : Regime} {k : ℝ} {γ : Type}
    {c : ProductDisks.Chart r k P d} (p : Factors c) (z : UnitAddTorus (Fin d))

local notation "turns" => fun i j => c.α z * c.τ i * sample j

/-- The witness required by array uniqueness for an exactly
sampled finite operand. -/
theorem array_of_columns {x : Batch.Index c.w.all → Hall c.F.C (c.X ◇ p.t.reg)}
    (sp : StageSpool (c.w.Belt c.F) x p.x)
    (h : ∀ j, c.s.place p.t (x j) = pick c.F.b.U c.w.all (turns) (c.f z) j) :
    ArrayOf (c.w.Belt c.F) (pick c.F.b.U c.w.all (turns) (c.f z)) (c.s.bends p.t p.x) :=
  array_of_spool (board := c.w) (ρ := fun i => c.α z * c.τ i) p.t sp h

/-- On exact agreement the full operand equals the one used to
define the window cost, before applying any Fourier change. -/
theorem bends_eq_of_array
    (h : ArrayOf (c.w.Belt c.F) (pick c.F.b.U c.w.all (turns) (c.f z)) (c.s.bends p.t p.x)) :
    c.s.bends p.t p.x = c.A z :=
  (eq_of_columns c.samples.1 c.many (c.expression z) h).symm

/-- An exact presentation of each gated leaf, at the same
rotations and on one tray. -/
structure TreeSamples (E : SignalTerms.Tree γ) (f : γ → Circle → c.s.P c.X) where
  columns : γ → Batch.Index c.w.all → Hall c.F.C (c.X ◇ p.t.reg)
  leaves : γ → Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ p.t.reg)
  full : p.x = E.value leaves
  continuous (l) : Continuous (f l)
  spool (l) : StageSpool (c.w.Belt c.F) (columns l) (leaves l)
  placed (l j) : c.s.place p.t (columns l j) = pick c.F.b.U c.w.all (turns) (f l) j

variable {p z} {E : SignalTerms.Tree γ} {f : γ → Circle → c.s.P c.X}

/-- The whole geodesic tree is captured by the prescribed finite
operand. In particular the leaf spools need no joint approximation. -/
theorem TreeSamples.array (u : TreeSamples p z E f) :
    ArrayOf (c.w.Belt c.F) (pick c.F.b.U c.w.all (turns)
      (fun θ => E.value (fun l => f l θ))) (c.s.bends p.t p.x) := by
  rw [u.full]
  apply (built_tree (ρ := fun i => c.α z * c.τ i) (m := f) (board := c.w)
    p.t E (y := u.leaves) (fun l => built_of_spool p.t (u.continuous l)
      (u.spool l) (u.placed l))).captures c.samples.1 c.many |>.2

/-- Exact placement on the sample circle gives the chart array. -/
theorem TreeSamples.exact_array (u : TreeSamples p z E f)
    (h : ∀ θ, E.value (fun l => f l θ) = c.f z θ) :
    ArrayOf (c.w.Belt c.F) (pick c.F.b.U c.w.all (turns) (c.f z)) (c.s.bends p.t p.x) := by
  rw [← funext h]
  exact u.array

/-- The error on the whole moving array is at most the common
error at one phase, independently of the number of windows. -/
theorem TreeSamples.moving (u : TreeSamples p z E f) {ε : ℝ}
    (h : ∀ θ, dist (E.value (fun l => f l θ)) (c.f z θ) ≤ ε) :
    dist (c.s.bends p.t p.x) (c.A z) ≤ ε :=
  (arrayLaws _ _ _ c.samples.1).dist_le u.array
    ((c.expression z).captures c.samples.1 c.many).2 (fun _ => h _)

/-- A single bound on the discrepancy at each individual leaf
suffices, with no factor for the number of gates or windows. -/
theorem TreeSamples.moving_of_leaves (u : TreeSamples p z E f) {ε : ℝ}
    {g : γ → Circle → c.s.P c.X}
    (target : ∀ θ, E.value (fun l => g l θ) = c.f z θ)
    (close : ∀ l θ, dist (f l θ) (g l θ) ≤ ε) :
    dist (c.s.bends p.t p.x) (c.A z) ≤ ε := by
  refine u.moving fun θ => ?_
  rw [← target θ]
  exact E.perturb fun l => close l θ

/-- The two source errors and the two target errors pay the stage
cost. In particular exact scalar and moving placements leave only
the target errors. -/
theorem TreeSamples.cost (u : TreeSamples p z E f) {ε δ : ℝ}
    (h : ∀ θ, dist (E.value (fun l => f l θ)) (c.f z θ) ≤ ε)
    (ha : dist (c.v.place p.q p.a) (c.scalar z) ≤ δ) :
    p.program.cost z ≤ (ε + δ) +
      (dist c.target (c.s.place p.t p.y) + dist c.split (c.v.place p.q p.b)) :=
  (p.cost z).trans (add_le_add (add_le_add (u.moving h) ha) le_rfl)

/-- Form the finite operand by putting each gated template on
the belt and interpolating there. Its leaf gates are in sample
coordinates, before the Fourier conjugation. -/
def TreeSamples.of_gates
    (x : γ → Hall c.F.C (c.X ◇ p.t.reg))
    (u : γ → Batch.Index c.w.all → (c.X ◇ p.t.reg) ⇝ (c.X ◇ p.t.reg))
    (v : γ → (c.w.Belt c.F ◇ c.X ◇ p.t.reg) ⇝ (c.w.Belt c.F ◇ c.X ◇ p.t.reg))
    (M : γ → ∀ i, c.w.all i →
      Matrix ((c.X ◇ p.t.reg) i) ((c.X ◇ p.t.reg) i) ℂ)
    (hu : ∀ l j i, (u l j).mat i = M l i (j i))
    (hv : ∀ l i, (v l).mat i = OAI.Analysis.MatrixNorm.rowBlockDiagonal (M l i))
    (hx : p.x = E.value fun l => run (v l) (hallO c.F.C (c.w.Belt c.F) ⊠ x l))
    (hf : ∀ l, Continuous (f l))
    (h : ∀ l j, c.s.place p.t (run (u l j) (x l)) =
      pick c.F.b.U c.w.all (turns) (f l) j) :
    TreeSamples p z E f where
  columns l j := run (u l j) (x l)
  leaves l := run (v l) (hallO c.F.C (c.w.Belt c.F) ⊠ x l)
  full := hx
  continuous := hf
  spool l := spool_of_gate (x l) (u l) (v l) (M l) (hu l) (hv l)
  placed := h

end
end SectionConjecture.LogBound.FinitePanels.Factors
