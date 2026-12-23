import SectionConjecture.LogBound.Realization.Receiver
import SectionConjecture.LogBound.Construction.Programs

/-!
# Specialization of the signed rows on one list of receivers

Lemma 22.2 (`lem:pivot`), Corollary 23.5 (`cor:orduse`) and
§§23.7–23.8. The row lists at a private orbit position are set
before any unit choice. The two ordered tests share the operands.
At H the positive receiver pivot is only bounded from above.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open Filter Topology

open Flags Volume Hubs UnitGrid Realization

variable {p h d n j i : ℕ} [Fact p.Prime]
  {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Lists p h d U ok} {D : Lifts h d} {σ : ℝ}
  {u : ∀ i ν, Torus p (L.dim i ν)} {ν : Request h d} {a : Test}

/-- The arithmetic row list and both signal scales. The mesh is
the same for both orders in §23.7. All costs at this position are
bounds on the original cloud rows, prior to specialization. -/
structure Ledger (U : Ultrafilter ℕ) (ok : ℕ → ℕ → Prop) (j : ℕ) (a : Test)
    (n : ℕ) (σ : ℝ) where
  I : Type
  tails : I → Decay
  t : Thresholds tails σ
  r : ℝ
  s : ℝ
  forward : Signed.Trials n t
  reverse : Signed.Trials n t
  paid : ∀ᶠ i in U, ok i j → ∀ q,
    forward.cost a r s q i ≤ 1 ∧ reverse.cost a r s q i ≤ 1

/-- Operands and matched evaluations at the chosen tuple. The endpoint
estimates are on the finite family in its actual order. -/
structure Prices (b : Ledger U ok j a n σ) (L : Lists p h d U ok)
    (u : ∀ i ν, Torus p (L.dim i ν)) (ν : Request h d) (w : Window n) where
  P : Operands.{1} n
  C : Operands.{1} n
  finite : P.R = b.r
  infinite : C.R = b.s
  approxP : w.finiteApprox = P.distances
  approxC : w.infiniteApprox = C.distances
  first : Endpoints w.actual w.finiteApprox σ
  second : Endpoints w.infiniteApprox w.infinite σ
  third : Endpoints w.infinite w.geometric σ
  tailP : ∃ i, P.Controlled (b.tails i)
  tailC : ∃ i, C.Controlled (b.tails i)
  revP : ∃ i, P.reverse.Controlled (b.tails i)
  revC : ∃ i, C.reverse.Controlled (b.tails i)
  forward : Programs b.forward L j u ν a P C
  reverse : Programs b.reverse L j u ν a P.reverse C.reverse

/-- The same event pays for the two integrated inequalities. -/
theorem Prices.rows {b : Ledger U ok j a n σ} {w : Window n}
    (c : Prices b L u ν w) (hu : L.Chosen j u) : w.Rows a σ := by
  refine b.t.rows c.approxP c.approxC c.first c.second c.third
    c.tailP c.tailC c.revP c.revC (b.forward.tests hu (c.forward.realized hu) ?_)
    (b.reverse.tests hu (c.reverse.realized hu) ?_)
  · rw [c.finite, c.infinite]
    exact b.paid.mono fun _ h ho q => (h ho q).1
  · change ∀ᶠ i in U, ok i j → ∀ q, b.reverse.cost a c.P.R c.C.R q i ≤ 1
    rw [c.finite, c.infinite]
    exact b.paid.mono fun _ h ho q => (h ho q).2

/-- Each request fixes one index count and one transport for all five
tests. All requests take their geometric data from the same lift law.
The quantification over units follows the choice of the ledgers. -/
structure Specialization (D : Lifts h d) (i : ℕ) (L : Lists p h d U ok) (j : ℕ) (σ : ℝ) where
  n : Request h d → ℕ
  rows : ∀ ν a, Ledger U ok j a (n ν) σ
  realize : ∀ u, L.Chosen j u → ∀ ν, ∃ b : Table D i ν, b.Exact ∧
    ∃ e : b.move.arc.n = n ν, ∀ a, Nonempty (Prices (rows ν a) L u ν (e ▸ b.data a))

private theorem rows_of_cast {m : ℕ} (e : m = n) (w : Window m)
    (h : (e ▸ w : Window n).Rows a σ) : w.Rows a σ := by
  cases e
  exact h

/-- A request can choose its own receiver transport. Its four
common readings use the same change of markings. -/
theorem Specialization.observe (z : Specialization D i L j σ) (hu : L.Chosen j u) :
    Nonempty (Observations (D.target i) σ) := by
  choose b he h using z.realize u hu
  refine ⟨observations b he fun ν a => ?_⟩
  obtain ⟨e, hν⟩ := h ν
  obtain ⟨c⟩ := hν a
  exact rows_of_cast e _ (c.rows hu)


end
end SectionConjecture.LogBound.Construction
