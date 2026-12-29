import SectionConjecture.LogBound.SeedEstimates.CapWalk

/-!
# Expansion and passive transports on the same cap

Trmark 189–211 and 426–433. Compare the expansion prefixes on the
arithmetic walk, then continue the target prefix over the passive
path. At neither step do we identify different marked lifts from a
coincidence of field evaluations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Tangent Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems
open RootedSweep

variable {D Z : Hall} {O : VariationTuple} (d : SectionPorts D O)
    {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    [Current] {a₀ a : Ray E.A} {b₀ b : R →+* ℂ} {u₀ u : W →+* ℂ}
    {I : Type} [Fintype I] [DecidableEq I]
    (V : TensorPresentation O I) (ports : ∀ j, Pass Z (O.U j))
    (sq : ∀ j, UnitSquare E (O.B j).edge)
    (m : Z.A →+* W) (maps : ∀ j, m.comp (ports j).ψ = (sq j).openMap)
    (h₀ : E.Runs a₀ b₀ u₀) (h : E.Runs a b u)
    {x y : Z.Mark} (i : u₀.comp m = (Z.loc x).toRingHom) (k : u.comp m = (Z.loc y).toRingHom)

include maps in
/-- The matrix on the arithmetic leg uses the two corrected marks
at the expansion point, before the passive displacement. -/
theorem expansion_square (q : EmbeddingReturn D)
    (s : Origin (withArcs O (d.arcs q.x))) (t : Origin (withArcs O (d.arcs q.y)))
    (hs : AtOrigin (O := O) sq b₀ a₀ (α := d.arcs q.x) s)
    (ht : AtOrigin (O := O) sq b a (α := d.arcs q.y) t)
    (sx : s.mark = projected O ports x) (ty : t.mark = projected O ports y)
    (e : q.φ.comp b₀ = b)
    {U : EmbeddingReturn D → PointComparison I}
    (tr : Motion.liftTurn (V.tr (d.route q)) = (U q).move 0)
    {z : EmbeddingReturn D} {P : ℤ → GL I ℤ_[2]} (showing : Motion.Shows U 1 z q P) :
    (composite_integral V ports).trZ x y (send m i k (E.up h₀ h (via q.φ e))) *
      V.tr s.prefix = V.tr t.prefix * P 0 := by
  refine Eq.trans ?_ (d.issued_square q s t V tr showing).2
  rw [cap_walk sq V ports m maps h₀ h i k hs ht sx ty]
  apply congrArg (fun A => A * V.tr s.prefix)
  apply congrArg V.tr
  funext j
  exact congrArg ((O.B j).edge.up (s.runs j) (t.runs j))
    (Tangent.send_via (sq j).face (hs.face j) (ht.face j) q.φ e)

include maps in
/-- Equality of prefixes along a passive motion. Require the actual
paths of the open marks and the projected face marks. -/
theorem passive_prefix {v w : D.Mark}
    (s : Origin (withArcs O (d.arcs v))) (t : Origin (withArcs O (d.arcs w)))
    (hs : AtOrigin (O := O) sq b₀ a₀ (α := d.arcs v) s)
    (ht : AtOrigin (O := O) sq b a (α := d.arcs w) t)
    (sx : s.mark = projected O ports x) (ty : t.mark = projected O ports y)
    (r : Tangent.Route b₀ b) (γ : Path.Homotopic.Quotient x y)
    (leg : send m i k (E.up h₀ h r) = Z.sail (γ.map Z.loc))
    (path : ∀ j, Path.Homotopic.Quotient ((d.face j).lift v) ((d.face j).lift w))
    (overFace : ∀ j, send (sq j).face (hs.face j) (ht.face j) r =
      (O.B j).D.sail ((path j).map (O.B j).D.loc)) :
    V.tr s.prefix = V.tr t.prefix := by
  let r₀ : O.Route s.mark t.mark := fun j => (O.B j).edge.up
    (s.runs j) (t.runs j) (send (sq j).face (hs.face j) (ht.face j) r)
  let r₁ : O.Route (d.home v) (d.home w) := fun j => (O.B j).edge.up
    (d.arcs v j).runs (d.arcs w j).runs (send (sq j).face (hs.face j) (ht.face j) r)
  have leg₀ : V.tr r₀ = 1 := by
    refine (cap_walk sq V ports m maps h₀ h i k hs ht sx ty r).symm.trans ?_
    rw [leg]
    apply ArithmeticSystem.Integral.up_injective
    rw [(composite_integral V ports).up_trZ, (compositeSystem V ports).tr_sail, map_one]
  have leg₁ : V.tr r₁ = 1 := by
    apply V.tr_sail
    intro j
    refine ⟨(path j).map (d.near j).funnel.lift, ?_⟩
    dsimp only [r₁]
    rw [overFace]
    exact (d.near j).funnel.up_sail (path j)
  have eq : V.tr r₀ * V.tr s.prefix = V.tr t.prefix * V.tr r₁ :=
    d.prefix_along s t V (fun j => send (sq j).face (hs.face j) (ht.face j) r)
  rwa [leg₀, leg₁, one_mul, mul_one] at eq

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
