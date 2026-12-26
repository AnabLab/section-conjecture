import SectionConjecture.LogBound.BoundaryCosts.PaidChart

/-!
# One cast for all grouped charts

Proof-NativePanel §4, Supplement 3, Proposition 15. This is E1.3 of #2721.
Every marked chart of every request and test carries its own two seeds. Intersect all their
estimates and all realization requirements in the season, then choose *one* cast at each
paired replica (`common_cast`). On that cast `eventually_paid` pays every chart at the same
accuracy, and every chart has the scale `signal k (r + 3)`. This gives the field `hc` of
`JointInputs.NativeReplica.of_menu` and the field `scale` of `PassiveWindows.NativeSource`.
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

variable [Digit] [OriginalSpaceLaws] {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {ε : ℝ}

attribute [local instance] Sampling.full

variable (I M w ε) in
/-- The two seeds of one marked chart at the common shift `I` and level `M`: the moving seed,
installed on the clipped disk, and the constant seed of the scalar. Their estimates at the
accuracy `ε` hold eventually in the season. -/
structure Seeds where
  Y : Type
  [alphabet : PeriodBounds.Alphabet Y]
  [group : AddCommGroup Y]
  P : SeedTable
  K : Type
  [field : Field K]
  ℓ : PrescribedBranch K
  σ : K →+* ℂ
  g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)
  d : SeedPreparation P Y
  q : Probe Y
  J : ℝ
  t : ℝ
  y : ℂ → c.fuel.A Y
  Y' : Type
  [alphabet' : PeriodBounds.Alphabet Y']
  [group' : AddCommGroup Y']
  P' : SeedTable
  K' : Type
  [field' : Field K']
  ℓ' : PrescribedBranch K'
  σ' : K' →+* ℂ
  M' : ℕ → Reg ℕ
  g' : ∀ n, (counter k M' n).GateEvaluation P' (Fleet Bool K')
  d' : SeedPreparation P' Y'
  q' : Probe Y'
  J' : ℝ
  t' : ℝ
  y' : c.fuel.A Y'
  moving : ∀ᶠ b in I.season.L, Nonempty (SeedEstimates.Disk ℓ σ g d q J t I y w.L w.C ε b)
  fixed : ∀ᶠ b in I.season.L, Excess (hue Bool)
    (fun θ => dist (Aface ℓ' σ' g' d' q' J' t' I b.n θ)
      ((fest I M').target d' J' b y') / uMac k b.n) 0 ε

attribute [instance] Seeds.alphabet Seeds.group Seeds.field Seeds.alphabet' Seeds.group'
  Seeds.field'

namespace Seeds

variable (s : Seeds I M w ε)

/-- The moving disks of the seed at the cast `b`. -/
abbrev Disk (b : (fest I M).Cast) : Type 1 :=
  SeedEstimates.Disk s.ℓ s.σ s.g s.d s.q s.J s.t I s.y w.L w.C ε b

/-- The sampling data of one marked chart at the cast `b`: the board, the phases and the
arithmetic expression (`Sampling`), the installation of the moving seed through a private
root, and the installation of the constant seed in the scalar factor. The scalar expression
ignores the auxiliary coordinate of its private angle. -/
structure Realized (b : (fest I M).Cast) (p n : ℕ) where
  v : Sampling w k (s.ℓ.S true) (signal k b.n) p n
  put : (fest I M).hall s.d b.n → v.s.P v.X
  wmap : WMap put
  C : ℝ
  bills : Supply.Bills put C
  m : ℕ
  u : Roots n m
  j : Fin m
  moves : ∀ x : UnitAddTorus (Fin n) × Circle,
    v.f x.1 x.2 = put (Aface s.ℓ s.σ s.g s.d s.q s.J s.t I b.n (angles u j x))
  put' : (fest I s.M').hall s.d' b.n → v.v.P v.Y
  C' : ℝ
  bills' : Supply.Bills put' C'
  m' : ℕ
  u' : Roots n m'
  j' : Fin m'
  θ : Circle
  split : v.split = put' ((fest I s.M').target s.d' s.J' b s.y')
  scalar : ∀ x, v.scalar x =
    put' (Aface s.ℓ' s.σ' s.g' s.d' s.q' s.J' s.t' I b.n (angles u' j' (x, θ)))
  private_eq : ∀ x x' : Torus, x false = x' false →
    ∀ z, act s.ℓ' s.σ' s.g' I x b.n z = act s.ℓ' s.σ' s.g' I x' b.n z

variable {s} {b : (fest I M).Cast} {p n : ℕ}

/-- The chart of a realization, with the clipped disk `D` installed. -/
def Realized.chart (x : s.Realized b p n) (D : s.Disk b) : Chart w k p n :=
  x.v.chart D x.put x.wmap x.bills

end Seeds

/-- **E1.3: one cast for all grouped charts.** Index the marked charts by a finite type `A`
(the requests and tests) and the markings `Fin (m a)` of each index. Each chart has its own
seeds and its own realization requirement `T`. Eventually in the paired replicas there is
one cast at which every chart is realized with `T`. On that cast every chart has the scale
`signal k (r + 3)` and is paid at the accuracy `ε`. -/
theorem grouped_paid {A : Type} [Finite A] {m P : A → ℕ} {n : ℕ}
    (s : ∀ a, Fin (m a) → Seeds I M w ε)
    (T : ∀ a l (b : (fest I M).Cast), (s a l).Realized b (P a) n → Prop)
    (real : ∀ a l, ∀ᶠ b in I.season.L, ∃ x : (s a l).Realized b (P a) n, T a l b x) :
    ∀ᶠ r : ℕ in atTop, ∃ b : (fest I M).Cast, b.n = r + 3 ∧
      ∃ (x : ∀ a l, (s a l).Realized b (P a) n) (D : ∀ a l, (s a l).Disk b),
        ∀ a l, T a l b (x a l) ∧ ((x a l).chart (D a l)).R = signal k (r + 3) ∧
          Cost.Paid ((x a l).chart (D a l)) ε := by
  have h (i : Σ a, Fin (m a)) := ((eventually_paid (s i.1 i.2).moving
    (s i.1 i.2).fixed).and (real i.1 i.2))
  filter_upwards [common_cast h] with r ⟨b, hb, hi⟩
  choose D hD using fun a l => (hi ⟨a, l⟩).1
  choose x hx using fun a l => (hi ⟨a, l⟩).2
  refine ⟨b, hb, x, D, fun a l => ⟨hx a l, ?_⟩⟩
  let y := x a l
  exact hD a l r hb (P a) n y.m y.m' y.v y.put y.wmap y.C y.bills y.u y.j y.moves y.put'
    y.C' y.bills' y.u' y.j' y.θ y.split y.scalar y.private_eq

/-- The grouped charts of one index on the common cast, with the arithmetic list of markings
and windows. -/
def Seeds.grouped {m P : ℕ} {n : ℕ} {s : Fin m → Seeds I M w ε} {b : (fest I M).Cast}
    (x : ∀ l, (s l).Realized b P n) (D : ∀ l, (s l).Disk b) (pos : 0 < m) (N : ℕ)
    (order : Fin N ≃ Fin m × Fin P) : Grouped w k n :=
  ⟨P, m, pos, fun l => (x l).chart (D l), N, order⟩

/-- **The field `hc` of `NativeReplica.of_menu`.** Group the charts of every index on the
common cast. Every chart of every group is paid at the accuracy `ε` and has the scale
`signal k (r + 3)`. -/
theorem grouped_menu {A : Type} [Finite A] {m P N : A → ℕ} {n : ℕ}
    (pos : ∀ a, 0 < m a) (order : ∀ a, Fin (N a) ≃ Fin (m a) × Fin (P a))
    (s : ∀ a, Fin (m a) → Seeds I M w ε)
    (T : ∀ a l (b : (fest I M).Cast), (s a l).Realized b (P a) n → Prop)
    (real : ∀ a l, ∀ᶠ b in I.season.L, ∃ x : (s a l).Realized b (P a) n, T a l b x) :
    ∀ᶠ r : ℕ in atTop, ∃ b : (fest I M).Cast, b.n = r + 3 ∧
      ∃ (x : ∀ a l, (s a l).Realized b (P a) n) (D : ∀ a l, (s a l).Disk b),
        (∀ a l, T a l b (x a l)) ∧
        let Q a := Seeds.grouped (x a) (D a) (pos a) (N a) (order a)
        (∀ a l, Cost.Paid ((Q a).v l) ε) ∧ ∀ a l, ((Q a).v l).R = signal k (r + 3) := by
  filter_upwards [grouped_paid s T real] with r ⟨b, hb, x, D, h⟩
  exact ⟨b, hb, x, D, fun a l => (h a l).1, fun a l => (h a l).2.2, fun a l => (h a l).2.1⟩

end
end SectionConjecture.LogBound.BoundaryCosts
