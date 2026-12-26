import SectionConjecture.LogBound.BoundaryCosts.PrivateAngle

/-!
# Paid charts from the two cast estimates

Proof-NativePanel §4, Supplement 3, Proposition 15. Intersect the moving
and constant estimates before choosing the realization. Keep this
one cast of the marks for both diagram calculations. The same
clipped disk works on every matching board at this replica.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks

local instance : InterpolationSystem := recovery.sky


open HodgeBounds
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws]
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {P : SeedTable}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {y : ℂ → c.fuel.A Y} {ε : ℝ}
    {b : (fest I M).Cast}
    {w : Regime} {n m p : ℕ}

attribute [local instance] Sampling.full

variable {Y' : Type} [PeriodBounds.Alphabet Y'] [AddCommGroup Y'] {P' : SeedTable}
  {K' : Type} [Field K'] {ℓ' : PrescribedBranch K'} {σ' : K' →+* ℂ} {M' : ℕ → Reg ℕ}
  {g' : ∀ n, (counter k M' n).GateEvaluation P' (Fleet Bool K')}
  {d' : SeedPreparation P' Y'} {q' : Probe Y'} {J' t' : ℝ}
  {y' : c.fuel.A Y'}

/-- The conclusions of `SeedEstimates.realization` and
`SeedEstimates.constant` give all four chart costs on the common
cast. Any further eventual conditions can be imposed at the
same time. No independence of the two root projections is required. -/
theorem eventually_paid
    (moving : ∀ᶠ b in I.season.L, Nonempty (SeedEstimates.Disk ℓ σ g d q J t I y w.L w.C ε b))
    (fixed : ∀ᶠ b in I.season.L, Excess (hue Bool)
      (fun θ => dist (Aface ℓ' σ' g' d' q' J' t' I b.n θ)
        ((fest I M').target d' J' b y') / uMac k b.n) 0 ε) :
    ∀ᶠ b in I.season.L,
      ∃ D : SeedEstimates.Disk ℓ σ g d q J t I y w.L w.C ε b,
      ∀ r : ℕ, b.n = r + 3 → ∀ p n m m' : ℕ,
      ∀ v : Sampling w k (ℓ.S true) (signal k b.n) p n,
      ∀ (put : (fest I M).hall d b.n → v.s.P v.X) (hw : WMap put)
        (C : ℝ) (hb : Supply.Bills put C) (u : Roots n m) (j : Fin m),
      (∀ x : UnitAddTorus (Fin n) × Circle,
        v.f x.1 x.2 = put (Aface ℓ σ g d q J t I b.n (angles u j x))) →
      ∀ (put' : (fest I M').hall d' b.n → v.v.P v.Y)
        (C' : ℝ) (_ : Supply.Bills put' C') (u' : Roots n m') (j' : Fin m') (θ : Circle),
      v.split = put' ((fest I M').target d' J' b y') →
      (∀ x, v.scalar x =
        put' (Aface ℓ' σ' g' d' q' J' t' I b.n (angles u' j' (x, θ)))) →
      (∀ x x' : Torus, x false = x' false →
        ∀ z, act ℓ' σ' g' I x b.n z = act ℓ' σ' g' I x' b.n z) →
      (v.chart D put hw hb).R = signal k (r + 3) ∧ Cost.Paid (v.chart D put hw hb) ε := by
  filter_upwards [moving, fixed] with b hm hf
  obtain ⟨D⟩ := hm
  refine ⟨D, ?_⟩
  intro r he p n m m' v put hw C hb u j hv put' C' hb' u' j' θ hc hs hi
  refine ⟨congrArg (signal k) he, (v.install D put hw hb hv).paid ?_⟩
  exact scalar (v.chart D put hw hb) u' j' θ rfl put' hb' hc hs
    (fun x x' hx => private_gates b.n (hi x x' hx)) hf

/-- When there are several marked charts, first intersect their
requirements in the season, then choose *one* cast at each paired
replica. The family can include additional requirements such as the
realization of the centre points. The index set is fixed at this
scale, before the replica. -/
theorem common_cast {A : Type*} [Finite A] {P : A → (fest I M).Cast → Prop}
    (h : ∀ a, ∀ᶠ b in I.season.L, P a b) :
    ∀ᶠ r : ℕ in atTop, ∃ b : (fest I M).Cast, b.n = r + 3 ∧ ∀ a, P a b :=
  (tendsto_add_atTop_nat 3).eventually (I.season.showtime (eventually_all.mpr h))

end
end SectionConjecture.LogBound.BoundaryCosts
