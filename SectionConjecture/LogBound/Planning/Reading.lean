import SectionConjecture.LogBound.Planning.Phase
import SectionConjecture.LogBound.Planning.Orders
import SectionConjecture.LogBound.ArchDecay.Programs
import SectionConjecture.LogBound.Construction.Replicas

/-!
# Reading the registered comparisons at a single orbit position

Equations (21.4), (22.2), Lemma 22.1 (`lem:compile5`)
and §§23.7–23.8. Both changes of operands and the comparison
to the geometric reference are read on one list. Only the forward
realization supplies the four directed tail estimates.
-/

namespace SectionConjecture.LogBound.Planning

noncomputable section

open Flags Volume Hubs UnitGrid Realization Construction
variable {p h d i n l m j : ℕ} [Fact p.Prime] {σ : ℝ} {ν : Request h d} {a : Test}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome}
  {L : Lists p h d r.cloud (r.ok m)} {u : ∀ i ν, Torus p (L.dim i ν)}
  {D : Lifts h d} {c : ComplexList w.B.d}

/-- The private angle at the selected translate, independent of
the index in the cloud and of all unit choices. -/
def angle {l : ℕ} (w : Setup l) (s : ℕ → ℕ)
    (r : (w.T.retain s).experiment.Outcome) (j : ℕ) : UnitAddTorus (Fin w.B.d) :=
  (w.T.retain s).action.angle ((w.T.retain s).experiment.shift^[j] r.phase)

/-- Raw operands and their replacements at one request. The two
last programs can differ, but the reverse prices must see the
same operands in reverse order. -/
structure Reading (b : Orders w s r m j a n σ) (c : ComplexList w.B.d)
    (L : Lists p h d r.cloud (r.ok m)) (u : ∀ i ν, Torus p (L.dim i ν))
    (ν : Request h d) (z : Window n) where
  P : Operands.{1} n
  C : Operands.{1} n
  finite : P.R = b.Rp
  infinite : C.R = b.Rc
  approxP : z.finiteApprox = P.distances
  approxC : z.infiniteApprox = C.distances
  first : Move z.actual z.finiteApprox
  second : Move z.infiniteApprox z.infinite
  third : Move z.infinite z.geometric
  atP : first.Check (fun e => rms e ≤ σ)
  atC : second.Check (fun e => rms e ≤ σ)
  geometry : third.Check (Reference c (angle w s r j) σ)
  forward : Programs b.forward L j u ν a P C
  reverse : Programs b.reverse L j u ν a P.reverse C.reverse
  listed : ArchDecay.Listed forward

/-- Use the chosen phase and the two directional tail comparisons
to obtain the complete data for the pivot calculation. -/
def Reading.prices {b : Orders w s r m j a n σ} {z : Window n}
    (e : Reading b c L u ν z) (hc : c.Good (angle w s r j)) :
    Prices b.ledger L u ν z where
  P := e.P
  C := e.C
  finite := e.finite
  infinite := e.infinite
  approxP := e.approxP
  approxC := e.approxC
  first := e.first.close e.atP
  second := e.second.close e.atC
  third := e.third.phase e.geometry b.t.positive hc
  tailP := e.listed.controls.1
  tailC := e.listed.controls.2.1
  revP := e.listed.controls.2.2.1
  revC := e.listed.controls.2.2.2
  forward := e.forward
  reverse := e.reverse

/-- Both comparisons evaluate their lists at the identical private
angle, including at cloud indices where the tests are used only
via the ultrafilter. -/
theorem observed_angle (w : Setup l) (s : ℕ → ℕ) (r : (w.T.retain s).experiment.Outcome)
    (m i j : ℕ) (a : Fin l) :
    observed w s r m i j a = ((w.tests m (s (r.index i))).price a).cost
      ((w.T.retain s).pair r i, angle w s r j) := by
  rw [angle, Rotation.iterate]
  rfl

/-- The registered orders are fixed before observing the tuple.
Each request receives a single transport usable for all its
common readings and the arc. -/
structure Joint (w : Setup l) (s : ℕ → ℕ) (r : (w.T.retain s).experiment.Outcome)
    (m : ℕ) (D : Lifts h d) (i : ℕ) (c : ComplexList w.B.d)
    (L : Lists p h d r.cloud (r.ok m)) (j : ℕ) (σ : ℝ) where
  n : Request h d → ℕ
  orders : ∀ ν a, Orders w s r m j a (n ν) σ
  matchings : ∀ u, L.Chosen j u → ∀ ν, ∃ t : Table D i ν, t.Exact ∧
    ∃ e : t.move.arc.n = n ν, ∀ a, Nonempty (Reading (orders ν a) c L u ν (e ▸ t.data a))

/-- At a good geometric phase all subsequent specializations
of this joint table give both ledger inequalities. -/
def Joint.specialize (v : Joint w s r m D i c L j σ) (hc : c.Good (angle w s r j)) :
    Specialization D i L j σ where
  n := v.n
  rows ν a := (v.orders ν a).ledger
  realize := by
    intro u hu ν
    obtain ⟨t, ht, e, h⟩ := v.matchings u hu ν
    exact ⟨t, ht, e, fun a => (h a).map fun g => g.prices hc⟩

end
end SectionConjecture.LogBound.Planning
