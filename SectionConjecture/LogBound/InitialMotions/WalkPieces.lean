import SectionConjecture.LogBound.InitialMotions.InitialPiece
import SectionConjecture.LogBound.InitialMotions.WalkLogs

/-!
# Price the raw steps in the order of an ordinary day

Pojunction 146–164. The ramp occupies position zero in physical
register order. The pure steps have a single source per coordinate,
and the marked gate comparison reads all steps on the same walk.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InitialMotions

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Arith PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate)
open TorusActions TorusCovariance PriceChange.TerminalBudget
open Equiv (Perm)

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [NumberField K]
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {S : Shape} {n d : ℕ} [NeZero n]
    (order : Fin d ≃ S.Q) (pc : GL S.Wire (ZMod n) →* Perm Λ) (e : L → ℕ+)
    (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {R : L → ℝ}
    (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (R j))
    (arc : Bool) (x z : Vertex S n) (ν : AbsoluteValue ℂ ℝ)

/-- Pointwise form of the all-route conclusion of the marked transport. -/
def AtStep (i : S.Q) (c : S.Code) (M : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) : Prop :=
  ∀ A : Route n i x.y z.y, M = (A.port pc ν c D (Schedule.roots arc x) (Schedule.roots arc z)).val

variable (u : S.Q → Source L K) (ramp : Piece K e (Fin D × Λ))

/-- Construct the actual arithmetic pieces, retaining the initial
diagonal orders and the supplied ramp cost. -/
def pieces : Fin (d + 1) → Piece K e (Fin D × Λ) :=
  Fin.cons ramp fun i => (u (order i)).piece pc (order i) e D hζ hρ
    (Schedule.roots arc x) (visited order i.succ)

/-- The cost of the first register is the single ramp. The other
registers each use the coordinate source of their own slot. -/
theorem pieces_cost :
    let w := pieces order pc e D hζ hρ arc x u ramp
    (w 0).cost = ramp.cost ∧
      ∀ i : Fin d, (w i.succ).cost = (u (order i)).fare e D hρ n := by
  intro w
  constructor
  · rfl
  · intro i
    rfl

theorem pieces_read (φ : K →+* qbar) (p : Port L K .arch) (hv : Radicals.Tame n ν)
    (hg : p.σ ζ = (Schedule.roots arc x).ζ)
    {h : L → ℝ} (hz : ∀ j, ‖p.z j‖ < rad e h j)
    (ha : ∀ i, (u i).Priced e n ρ)
    (hu : ∀ i, (u i).Reaches (v := none) i e p.σ p.z (RingHom.id ℂ) (Schedule.roots arc x) h)
    {a : S.Q} {c : S.Code} (A : Route n a x.y z.y)
    (hr : ramp.Reads p (A.port pc ν c D (Schedule.roots arc x) (Schedule.roots arc z)).val)
    (raw : Fin (d + 1) → Matrix (Fin D × Λ) (Fin D × Λ) ℂ)
    (marked : ∀ j, AtStep pc D arc (walk order x z j.succ) (walk order x z j.castSucc) ν
      (Fin.cons (α := fun _ => S.Q) a order j)
      (Fin.cons (α := fun _ => S.Code) c (fun _ => 0) j) (raw j)) :
    ∀ j, (pieces order pc e D hζ hρ arc x u ramp j).Reads p (raw j) := by
  intro j
  cases j using Fin.cases with
  | zero =>
    have hm : AtStep pc D arc x z ν a c (raw 0) := by
      simpa only [Fin.castSucc_zero, (walk_ramp order x z).1,
        (walk_ramp order x z).2, Fin.cons_zero] using marked 0
    rw [hm A]
    exact hr
  | succ i =>
    let s := visited order i.succ
    have hm : AtStep pc D arc (vertex x s) (vertex x (insert (order i) s))
        ν (order i) 0 (raw i.succ) := by
      simpa only [(walk_pure order x z i).1, (walk_pure order x z i).2,
        Fin.cons_succ] using marked i.succ
    rw [hm (enter (Schedule.roots arc x) s (order i))]
    cases arc <;> exact Source.piece_reads pc (order i) e D hζ hρ _ s φ p ν
      (visited_fresh order i) hv hg hz (ha _) (hu _)

end
end SectionConjecture.LogBound.InitialMotions
