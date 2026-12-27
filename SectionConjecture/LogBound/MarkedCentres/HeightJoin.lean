import SectionConjecture.LogBound.LocalSplitting.CentreHeight
import SectionConjecture.LogBound.LocalSplitting.InverseBudget
import SectionConjecture.LogBound.MarkedCentres.Centre
import SectionConjecture.LogBound.MarkedJets.Uniform

/-!
# Fixed cover functions at the two H centres

Trchoice 42–60. Bound the actual divided centre after the packet's
coefficient change. All constants precede the packet and its labels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCentres

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCharts LocalSplitting Receiver Receiver.Pullback
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra
attribute [local instance] Packet.ground Packet.tower PairPatch.ring PairPatch.alg

/-- The inverse at the origin has one budget for the entire fixed fibre,
including all choices of the ground embedding. -/
theorem fixed_inverse_budget {S : Bottom} (W : Coords S) {k R I Z : Type}
    [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [CommRing R] [Fintype I] [Fintype Z]
    [Algebra (MvPolynomial I k) R] [Algebra.Etale (MvPolynomial I k) R]
    (π : S.A →+* R) (η : I → Option Z) {A : Type} [Finite A] (x : A → R →+* k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : k →+* qbar) (a : A) (L : Receiver.Lift k (χ.comp (x a)) η),
      Emb.Budget (L.feasible W π).lowest.val C := by
  obtain ⟨F, K, _, hb⟩ := Receiver.Lift.lowest_budget (k := k) W π η
  let cost (a : A) := K * (1 + affineHeight (fun t : F => x a t.val))
  obtain ⟨C, hc⟩ := (Set.finite_range cost).bddAbove
  refine ⟨max 0 C, le_max_left .., fun χ a L => (hb _ L).mono ?_⟩
  change K * (1 + affineHeight (fun t : F => χ (x a t.val))) ≤ _
  rw [affineHeight_map χ (fun t : F => x a t.val)]
  exact (hc (Set.mem_range_self a)).trans (le_max_right ..)

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)] [Algebra.IsAlgebraic ℚ k]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} [Finite σ] [Finite ρ] {u : σ → l.T.R} {z : ρ → l.T.R}
  {T : Tower l.sectionAtZero u} {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {X Y : Type} [Finite X] {idx : X → σ} {δ : Y → l.T.R} {den : l.T.R}
  (patch : PairPatch l.T den (u ∘ idx) δ)
  (N : Type) [CommRing N] [Algebra (Localization.Away den) N]
  [Algebra.Etale (Localization.Away den) N]

local notation "ringC" => Pullback.Cover patch.plus.toRingHom N
local notation "inc" => algebraMap patch.A ringC

set_option maxHeartbeats 400000 in
/-- Fixed functions on the pair cover, on the precise left and right
restrictions of ReferencePairs. The last map is the coefficient change. -/
theorem common_cover_height (r : Stages f C₁) (he : e ≤ C₁) (H : D.ListOnOpen z α K e)
    {τ : Type} [Finite τ] (w : τ → ringC) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
      {W : Set (D.S → ℂ_[p])} {t i d : ℕ} (P : Packet r E D B W t i d)
      {a : P.Label} (c₀ : Centre P a H) (χ : k →+* qbar) (q : ringC →+* qbar)
      (γ : qbar →+* qbar),
      q.comp ((inc).comp patch.left.toRingHom) =
        χ.comp (c₀.g.q (r.level i)).toRingHom →
      q.comp ((inc).comp patch.right.toRingHom) = χ.comp l.T.origin.toRingHom →
      1 + affineHeight ((γ.comp q) ∘ w) ≤
        C * ((r.round.k i : ℝ) ^ (r.window.τ₁ / 4) *
          (1 + affineHeight (r.closedTuple E i P.point.Z.B P.point.C.sample.s))) := by
  obtain ⟨A, hA, ha⟩ := patch.centre_height N w
  obtain ⟨B₀, hB, hb⟩ := MarkedJets.uniform r he H 0
  refine ⟨A * B₀, one_le_mul_of_one_le_of_one_le hA hB, ?_⟩
  intro E B W t i d P a c₀ χ q γ hl hr
  have hi : 1 < r.round.k i := by exact_mod_cast P.size
  have h := hb c₀.g 0 hi.le
  have hs : affineHeight (c₀.g.q (r.level i) ∘ u ∘ idx) ≤
      affineHeight (MarkedJets.entries c₀.g (r.level i)) :=
    affineHeight_comp_le (Set.finite_range (MarkedJets.entries c₀.g (r.level i)))
      (fun j : X => Sum.inl (idx j))
  change 1 + affineHeight (fun j => γ ((q ∘ w) j)) ≤ _
  rw [affineHeight_map γ (q ∘ w), mul_assoc A B₀]
  refine (ha χ _ q hl hr).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hA))
  rw [← mul_assoc]
  exact (add_le_add_right hs 1).trans ((le_add_of_nonneg_right (affineHeight_nonneg _)).trans h)

set_option maxHeartbeats 400000 in
/-- In particular use the exact feasible slope in the common repeated
menu. The polynomial algebra here may use the coordinates of RightData. -/
theorem common_inverse_budget (r : Stages f C₁) (he : e ≤ C₁) (H : D.ListOnOpen z α K e)
    {S : Bottom} (Wc : Coords S) {I Z : Type} [Fintype I] [Fintype Z]
    [Algebra (MvPolynomial I k) ringC] [Algebra.Etale (MvPolynomial I k) ringC]
    (π : S.A →+* ringC) (η : I → Option Z) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
      {W : Set (D.S → ℂ_[p])} {t i d : ℕ} (P : Packet r E D B W t i d)
      {a : P.Label} (c₀ : Centre P a H) (χ : k →+* qbar) (q : ringC →+* qbar)
      (γ : qbar →+* qbar),
      q.comp ((inc).comp patch.left.toRingHom) =
        χ.comp (c₀.g.q (r.level i)).toRingHom →
      q.comp ((inc).comp patch.right.toRingHom) = χ.comp l.T.origin.toRingHom →
      ∀ L : Receiver.Lift k (γ.comp q) η,
        Emb.Budget (L.feasible Wc π).lowest.val
          (C * ((r.round.k i : ℝ) ^ (r.window.τ₁ / 4) *
            (1 + affineHeight (r.closedTuple E i P.point.Z.B P.point.C.sample.s)))) := by
  obtain ⟨F, A, hA, ha⟩ := Receiver.Lift.lowest_budget (k := k) Wc π η
  obtain ⟨B₀, hB, hb⟩ := common_cover_height patch N r he H (fun t : F => t.val)
  refine ⟨A * B₀, one_le_mul_of_one_le_of_one_le hA hB, ?_⟩
  intro E B W t i d P a c₀ χ q γ hl hr L
  rw [mul_assoc A B₀]
  exact (ha _ L).mono (mul_le_mul_of_nonneg_left (hb P c₀ χ q γ hl hr) (zero_le_one.trans hA))

end SectionConjecture.LogBound.MarkedCentres

/- Usage (uncompiled sketch, pending the two imports).

Take he := (Nat.le_add_left e α.exponent).trans h where h : α.exponent + e ≤ C₁.
For the common menu instantiate common_inverse_budget patch N₁ r he H
(U₀ i) ((fromCover patch.plus.toRingHom N₁).comp R.coverBase) freeze
with the polynomial algebra from rightData.args. In the result take
c₀ := C a, γ := g.toRingEquiv.toRingHom, χ := g.symm.toRingEquiv.toRingHom.comp c₀.ext.toQ,
x := (pair a).symm ((rb a).base j), q := qb a x, hypotheses hl x, hr x
from ReferencePairs and L := lb a j. Take the maximum of the fixed block
constants before multiplying by the displayed packet expression.

For routeCost use common_cover_height with the fixed list of functions
fromCover ... (R.coverBase y) for y in F and for all traversal differences.
The third restriction hb x of ReferencePairs gives the evaluation identity
after applying γ and cancelling g with its inverse. The group and arc
summands are separate. Obtain the common ink from OverSpread.lit_family
(or lit_route_budget). FamilyPrice supplies the arc ink only.

For arc take x z := ((Pullback.fibre m p₀ hm).symm z).toRingHom over
the fixed origin fibre in fixed_inverse_budget and η := some. The arc
ink bound comes from PairPrices and OverSpread.routeCost_level.
Neither side is summed across packet labels or higher frame markings.
-/
