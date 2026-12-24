import SectionConjecture.LogBound.RegisterMatch.Complete

/-!
# Agreement at every restriction level of the ordered products

Proposition `prop:scajunction` and Lemma `lem:fixD`.
The terminal markings of one scalar calculation and a pair
of marked roots determine the same change on all tests other
than H. The target return may be any element of the residual
group.
-/

namespace SectionConjecture.LogBound.RegisterMatch

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

namespace Layout

variable (b : Layout Z S I d₀)

open NominatedFrames JointFlags
variable (R : Ingress Z K h d) (r a c : Chart Z K h S Y y)
    {m j W s : ℕ} {ν : Request h d}
  {x f : PathCoordinates.Mark h (2 ^ (j + m)) Y} {T : A}
  (hx : PathReadings.Paired m j x T ν) (hf : f.root = T)
  (eq : 2 ^ (j + m) = W * 2 ^ K.len) (hw : W ≠ 0)
  (ha : a.path = PathLifts.cut x eq hw (by positivity))
  (hc : c.path = PathLifts.cut f eq hw (by positivity))
  (hlen : ∀ i : ℕ, i ≤ s → Even.cut s K.len (i+1) - Even.cut s K.len i ≤ m)

open Matrix TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec
variable (J : Type) [Fintype J]
  {v : AbsoluteValue ℂ ℝ} {o : Vertex b.shape (2 ^ K.len)}

include hx hf ha hc hlen

/-- The actual comparison of products, with a single choice of
indexing for which the change on the repeated labels induces
a bijection of the restricted labels at every level. -/
theorem junction (q : Ordered v o (b.vertex a.torus c.torus))
    (hv : Radicals.Tame (2 ^ K.len) v) (he : o.first = o.second) :
    let t := q.products (TorusCovariance.dual J b.shape (2 ^ K.len))
    let g := between (s := b.shape) a.torus c.torus
    let l := (view b.dup R r a).central.registers s ν
    let l' := (view b.dup R r c).central.registers s (origin h d)
    t.arc = matrix (t.act g) * t.common ∧
      ∃ (B : Type) (e : t.labels ≃ B × Labels (b.shape.Wire → Word K) J),
      (∀ i, (e (t.act g i)).1 = (e i).1) ∧
      ∀ (M : Set (Move l')) (w : ((view b.dup R r c).central.shared s (origin h d)).Γ M)
        (j : Test), j ≠ .H → ∀ k : ℕ,
      ∃ p : Labels (l.reference j k) J ≃ Labels (l'.reference j k) J,
      ∀ (u : Labels (Columns Z.moving.α K) J) (i : t.labels),
        p (restrict (l.reference j k) (b.read u (e i).2)) =
          restrict (l'.reference j k) (b.finish R r a c e (t.act g) M w u i) := by
  intro t g l l'
  obtain ⟨hprod, B, e, hact⟩ := b.ordered a.torus c.torus J q hv he
  refine ⟨hprod, B, e, fun i => (hact i).1, ?_⟩
  intro M w j hj k
  have h := NominatedFrames.aligned b.dup R r a c (b.others a.torus c.torus)
    hx hf eq hw ha hc hlen
  obtain ⟨p, hp⟩ := (b.step R r a c).simultaneous h J M w j hj k
  refine ⟨p, fun u i => ?_⟩
  rw [b.complete (ν := ν) R r a c e (t.act g) M w u i ((hact i).2 (a.raw c) u)]
  exact hp _

end Layout

end
end SectionConjecture.LogBound.RegisterMatch
