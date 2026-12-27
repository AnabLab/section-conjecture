import SectionConjecture.LogBound.PassiveWindows.CopiedSource
import SectionConjecture.LogBound.OperandTests.Physical

/-!
# The signed complex program at each issued slot

Proof-PrescribedRows §§8–9 and trchoice 407–425. Match the original
complex program before taking prices. Both directions survive the
copy order and the individual enumeration of windows in each chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows.MarkedSource

noncomputable section
open ProductDisks OperandTests Construction Volume
open OAI.NumberTheory.Transcendence PeriodBounds
open HodgeBounds.FourierGates
local instance : InterpolationSystem := recovery.sky
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open Output.Family (weight)
open JointPlan Flags Volume Hubs UnitGrid Planning Realization Construction
local instance : Presentation.Sound := Presentation.Sound.holds
local instance [HasFullValueGroup] : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {l N n p h d m i j : ℕ} [Fact p.Prime] {σ : ℝ} {a : Test}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {c : Catalogue w} {b : Pair c s r m j a N σ}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d} {e : WindowCopies N n}
  [HasFullValueGroup] {d₀ : ℕ} {Γ : Type} {r₀ : Regime} {k β ε : ℝ}
  {q : Grouped r₀ k d₀} {z : UnitAddTorus (Fin d₀)} {X : Γ → ℝ}
  {op : Operands.{1} n}

variable (A : OperandTests.Physical e b L u ν)

private theorem price_of_programs
    {α : Type} {x y : Term α} {D : ℕ} [NeZero D]
    (t : Fin n → Reverse.Arch x y D) (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ)
    (terms : (⟨A.β, A.x, A.y⟩ : Σ α : Type, Term α × Term α) = ⟨α, x, y⟩)
    (width : A.D = D) (prog : HEq A.src t) (scale : b.Rc = ρ) :
    WindowPrice.operands (fun i => (t i).forward) hn hρ = A.source := by
  obtain ⟨hα, hxy⟩ := Sigma.mk.inj terms
  subst α
  obtain ⟨hx, hy⟩ := Prod.mk.inj (eq_of_heq hxy)
  subst x y D ρ
  have ht := eq_of_heq prog
  subst t
  rfl

variable (W : MarkedSource q m z X op β ε)

/-- Retain the actual chart, permutation, lift and all its estimates
when entering the signed source program of the physical test. -/
def at_physical
    (terms : (⟨A.β, A.x, A.y⟩ : Σ α : Type, Term α × Term α) = ⟨W.α, W.u, W.v⟩)
    (width : A.D = q.P)
    (prog : letI := W.nz; HEq A.src (programs W.a W.e))
    (scale : b.Rc = signal k m) : MarkedSource q m z X A.source β ε :=
  letI := W.nz
  { W with same := price_of_programs A (programs W.a W.e) W.hn W.hr terms width prog scale }

private theorem program_at
    {α : Type} {x y : Term α} {D : ℕ} [NeZero D]
    (t : Fin n → Reverse.Arch x y D)
    (terms : (⟨A.β, A.x, A.y⟩ : Σ α : Type, Term α × Term α) = ⟨α, x, y⟩)
    (width : A.D = D) (prog : HEq A.src t) (i : Fin n) : HEq (A.src i) (t i) := by
  obtain ⟨hα, hxy⟩ := Sigma.mk.inj terms
  subst α
  obtain ⟨hx, hy⟩ := Prod.mk.inj (eq_of_heq hxy)
  subst x y D
  exact heq_of_eq (congrFun (eq_of_heq prog) i)

/-- This equality compares the whole signed program, including the board
position of its window, before extracting either direction. -/
theorem physical_at_copy (copy : WindowCopies N q.n)
    (terms : (⟨A.β, A.x, A.y⟩ : Σ α : Type, Term α × Term α) = ⟨W.α, W.u, W.v⟩)
    (width : A.D = q.P)
    (prog : letI := W.nz; HEq A.src (programs W.a W.e)) (i : Fin N) :
    letI : NeZero (q.pad copy).P := W.nz
    HEq (A.src (e.index i))
      (programs (q := q.pad copy) (p := fun j => W.p (q.original copy j))
        (fun j => W.a (q.original copy j)) (e.matching copy W.e) i) := by
  let := W.nz
  exact (program_at A (programs W.a W.e) terms width prog (e.index i)).trans
    (heq_of_eq (W.programs_pad e copy i).symm)

end
end SectionConjecture.LogBound.PassiveWindows.MarkedSource
