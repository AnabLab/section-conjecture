import SectionConjecture.LogBound.JointPlan.Catalogue
import SectionConjecture.LogBound.Planning.Reading
import SectionConjecture.LogBound.Reverse.Programs
import SectionConjecture.LogBound.Reverse.Place

/-!
# Two ordered tests from the same compiled windows

Lemma 22.1 (`lem:compile5`), Lemma 22.2 (`lem:pivot`)
and Corollary 23.5 (`cor:orduse`). The place, arithmetic
tests and full mesh precede specialization at the common tuple.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open Output.Family (weight)
open Flags Volume Hubs UnitGrid Planning Realization Construction
local instance : Presentation.Sound := Presentation.Sound.holds
local instance [HasFullValueGroup] : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {l n p h d m i j : ℕ} [Fact p.Prime] {σ : ℝ} {a : Test}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {c : Catalogue w} {b : Pair c s r m j a n σ} {C : ComplexList w.B.d}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {ν : Request h d} {z : Window n}

/-- One list of compiled geometric windows for both directions.
The arithmetic row hypotheses are separate in the two directions
and refer to the blocks on the original list. -/
structure Comparison [HasFullValueGroup] (b : Pair c s r m j a n σ)
    (C : ComplexList w.B.d) (L : Lists p h d r.cloud (r.ok m))
    (u : ∀ i ν, Torus p (L.dim i ν)) (ν : Request h d) (z : Window n) where
  α : Type
  β : Type
  f : Term α
  g : Term α
  x : Term β
  y : Term β
  P : ℕ
  D : ℕ
  [localSize : NeZero P]
  [complexSize : NeZero D]
  recv : Fin n → Reverse.Local f g P
  src : Fin n → Reverse.Arch x y D
  many : 0 < n
  finite : 0 < b.Rp
  infinite : 0 < b.Rc
  same : weight f g P = weight x y D
  plus : ∀ q, b.forward.weight q = weight f g P
  minus : ∀ q, b.reverse.weight q = weight f g P
  direct : ∀ q : b.t.mesh.Q, Nonempty
    (ValuedWindow.Rows L j u ν a (b.forward.block q) (fun i => (recv i).forward)
      (fun i => (src i).forward) (b.Rp * q) (b.Rc * q))
  inverse : ∀ q : b.t.mesh.Q, Nonempty
    (ValuedWindow.Rows L j u ν a (b.reverse.block q) (fun i => (recv i).backward)
      (fun i => (src i).backward) (b.Rp * q) (b.Rc * q))
  tailP : ∃ i, ∀ k, WireDecay.Covered (b.tails i) b.Rp (recv k).forward
  tailC : ∃ i, ∀ k, ArchDecay.Covered (b.tails i) b.Rc (src k).forward
  approxP : z.finiteApprox =
    (ValuedWindow.operands (fun i => (recv i).forward) many finite).distances
  approxC : z.infiniteApprox =
    (WindowPrice.operands (fun i => (src i).forward) many infinite).distances
  first : Move z.actual z.finiteApprox
  second : Move z.infiniteApprox z.infinite
  third : Move z.infinite z.geometric
  atP : first.Check (fun e => rms e ≤ σ)
  atC : second.Check (fun e => rms e ≤ σ)
  geometry : third.Check (Reference C (Planning.angle w s r j) σ)

attribute [local instance] Comparison.localSize Comparison.complexSize

/-- The finite valuations and physical coordinates now agree in
both directions. Only the original order needs a tail estimate. -/
def Comparison.read [HasFullValueGroup] (π : LocalPriceExtension p)
    (e : Comparison b C L u ν z) : Planning.Reading b.orders C L u ν z where
  P := ValuedWindow.operands (fun i => (e.recv i).forward) e.many e.finite
  C := WindowPrice.operands (fun i => (e.src i).forward) e.many e.infinite
  finite := rfl
  infinite := rfl
  approxP := e.approxP
  approxC := e.approxC
  first := e.first
  second := e.second
  third := e.third
  atP := e.atP
  atC := e.atC
  geometry := e.geometry
  forward := Reverse.direct π e.recv e.src e.many e.finite e.infinite
    e.same e.plus e.direct
  reverse := Reverse.inverse π e.recv e.src e.many e.finite e.infinite
    e.same e.minus e.inverse
  listed := ⟨e.tailP, e.tailC⟩

variable {D : Lifts h d}

/-- One choice of the listed trials for a private phase. Its
test weights, lifts and orders are specified before the unit
tuple. Every chosen tuple must work at every request. -/
structure AtPhase (place : Reverse.Place p) (c : Catalogue w)
    (s : ℕ → ℕ) (r : (w.T.retain s).experiment.Outcome) (m : ℕ)
    (D : Lifts h d) (i : ℕ) (C : ComplexList w.B.d)
    (L : Lists p h d r.cloud (r.ok m)) (j : ℕ) (σ : ℝ) where
  n : Request h d → ℕ
  pairs : ∀ ν a, Pair c s r m j a (n ν) σ
  realize :
    let _ := place.valuation
    ∀ u, L.Chosen j u → ∀ ν, ∃ t : Table D i ν, t.Exact ∧
      ∃ e : t.move.arc.n = n ν, ∀ a,
        Nonempty (Comparison (pairs ν a) C L u ν (e ▸ t.data a))

/-- At the one fixed place every target is computed on the
prescribed window transport for its request. -/
def AtPhase.joint {place : Reverse.Place p} (v : AtPhase place c s r m D i C L j σ) :
    Planning.Joint w s r m D i C L j σ where
  n := v.n
  orders ν a := (v.pairs ν a).orders
  matchings := by
    let _ := place.valuation
    intro u hu ν
    obtain ⟨t, ht, e, h⟩ := v.realize u hu ν
    exact ⟨t, ht, e, fun a => (h a).map (Comparison.read place.localPrice)⟩

/-- One retained replica of the original stage. Only private
angles passing the fixed list are used for comparison. -/
structure AtReplica (place : Reverse.Place p) (c : Catalogue w)
    (s : ℕ → ℕ) (r : (w.T.retain s).experiment.Outcome) (m : ℕ)
    (D : Lifts h d) (i : ℕ) (σ : ℝ) where
  C : ComplexList w.B.d
  L : Lists p h d r.cloud (r.ok m)
  positions : ∀ j, C.Good (Planning.angle w s r j) →
    Nonempty (AtPhase place c s r m D i C L j σ)

/-- Fix the simultaneous list of geometric and arithmetic tests
at the actual rotation of the retained experiment. -/
def AtReplica.pairing {place : Reverse.Place p} (v : AtReplica place c s r m D i σ) :
    Construction.Pairing p (w.T.retain s).action r m D i σ where
  C := v.C
  L := v.L
  rows j hj := (v.positions j hj).map fun z => z.joint.specialize hj

end
end SectionConjecture.LogBound.JointPlan
