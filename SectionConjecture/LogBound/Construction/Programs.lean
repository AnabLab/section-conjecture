import SectionConjecture.LogBound.ValuedWindow.Joint
import OAI.NumberTheory.Transcendence.Schanuel.Proof
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeComparison

/-!
# Reading the two ordered pivot programs

Equation (22.2) (`eq:tworows`), Lemma 22.2 (`lem:pivot`)
and §23.7. The native coordinates for a price can have a
different presentation from those used in the comparison.
Allow their identification by a change of present at each entry.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel Schanuel.Presentation
open Schanuel.ShiftedLattice Schanuel.Pairing PadicSchanuel.LocalWeights
open Output.Family (weight)
open Flags Volume Hubs UnitGrid Filter Topology
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced
local instance : Presentation.Sound := Presentation.Sound.holds
local instance [HasFullValueGroup] : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {p h d n j : ℕ} [Fact p.Prime]
  {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Lists p h d U ok} {I : Type} {A : I → Decay} {σ : ℝ}
  {u : ∀ i ν, Torus p (L.dim i ν)} {ν : Request h d} {a : Test}
  {t : Thresholds A σ} {T : Signed.Trials n t} {P C : Operands.{1} n}

/-- An identification on the present. In the reversed program
the transfer can go the other way. Only the volume difference
is invariant under a common change of basis. -/
structure Present (P C : Operands.{1} n) where
  scale : P.R = C.R
  e : ∀ i, P.X i ≃o C.X i
  first : ∀ i, e i (P.x i) = C.x i
  second : ∀ i, e i (P.y i) = C.y i
  translates : ∀ i x r, e i (shift x r) = shift (e i x) r
  volume : ∀ i x y, vol (e i x) - vol (e i y) = vol x - vol y

/-- Apply the tested pivot identity in the coordinates of the window. -/
theorem Present.pivots (c : Present P C) {v : Terms n} {r q : ℝ}
    (h : v.Pivots P r q) : v.Pivots C r q := by
  intro i
  refine Eq.trans ?_ (h i)
  rw [← c.volume, c.scale, OrderIso.map_sup, c.translates, c.first, c.second]

/-- Prices of one ordering obtained from the actual programs at
the two places. The arithmetic trials and their weights precede
the choice of units. For each place the unshifted readings are
shared over the whole mesh. -/
structure Programs (T : Signed.Trials n t) (L : Lists p h d U ok) (j : ℕ)
    (u : ∀ i ν, Torus p (L.dim i ν)) (ν : Request h d) (a : Test)
    (P C : Operands.{1} n) where
  [valuation : HasFullValueGroup]
  place : LocalPriceExtension p
  α : Type
  β : Type
  f : Term α
  g : Term α
  x : Term β
  y : Term β
  m : ℝ
  l : ℝ
  finite : 0 < m
  infinite : 0 < l
  same : weight f g m = weight x y l
  weights : ∀ q, T.weight q = weight f g m
  receiver : Fin n → ValuedWindow.Reading f g m
  source : Fin n → WindowPrice.Reading x y l
  toP : Present (ValuedWindow.operands receiver P.pos P.positive) P
  toC : Present (WindowPrice.operands source C.pos C.positive) C
  rows : ∀ q : t.mesh.Q, Nonempty
    (ValuedWindow.Rows L j u ν a (T.block q) receiver source (P.R * q) (C.R * q))

/-- Apply the finite and infinite pivot evaluations at the same
unit tuple and translate to the operands in this order. -/
theorem Programs.realized (z : Programs T L j u ν a P C) (hu : L.Chosen j u) :
    T.Realized L j u ν a P C := by
  let _ := z.valuation
  intro q
  obtain ⟨E, hp, hc⟩ := ValuedWindow.realized T P.pos P.positive C.positive
    z.finite z.infinite z.same z.weights hu z.rows q
  exact ⟨E, z.toP.pivots hp, z.toC.pivots hc⟩

end
end SectionConjecture.LogBound.Construction
