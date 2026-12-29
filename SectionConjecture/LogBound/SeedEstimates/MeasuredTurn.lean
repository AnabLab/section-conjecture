import SectionConjecture.LogBound.SeedEstimates.CapMotion
import SectionConjecture.LogBound.SeedEstimates.StationaryTurn
import SectionConjecture.LogBound.SeedEstimates.PassiveMarks

/-!
# One integral turn through the expansion and passive path

Trmark 194–212 and 426–433. Keep the turn at the expansion point.
Each face mark is the projection of the same path in the desk. The
intermediate corrected origin is read at the mark obtained from the
prescribed stationary endpoint.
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
/-- Use the corrected marks of the opening and the measured source.
The middle prefix occurs twice and cancels. -/
theorem measured_turn {a₁ : Ray E.A} {b₁ : R →+* ℂ} {u₁ : W →+* ℂ}
    (h₁ : E.Runs a₁ b₁ u₁)
    (q : EmbeddingReturn D) {w : D.Mark}
    (s : Origin (withArcs O (d.arcs q.x))) (t : Origin (withArcs O (d.arcs w)))
    (hs : AtOrigin (O := O) sq b₀ a₀ (α := d.arcs q.x) s)
    (ht : AtOrigin (O := O) sq b a (α := d.arcs w) t)
    (sx : s.mark = projected O ports x) (ty : t.mark = projected O ports y)
    (e : q.φ.comp b₀ = b₁) (θ : Path b₁ b) (ψ : Path q.y w)
    (along : ∀ l j, (θ l).comp (sq j).face = (d.arcs (ψ l) j).base.toRingHom)
    (leg : ∃ (p : Z.Mark) (first : u₁.comp m = (Z.loc p).toRingHom)
      (γ : Path.Homotopic.Quotient p y),
      send m first k (E.up h₁ h (sail θ)) = Z.sail (γ.map Z.loc))
    (middle : ∀ p : Z.Mark, u₁.comp m = (Z.loc p).toRingHom →
      ∃ o : Origin (withArcs O (d.arcs q.y)),
        AtOrigin (O := O) sq b₁ a₁ (α := d.arcs q.y) o ∧ o.mark = projected O ports p)
    {U : EmbeddingReturn D → PointComparison I}
    (tr : Motion.liftTurn (V.tr (d.route q)) = (U q).move 0)
    {z : EmbeddingReturn D} {P : ℤ → GL I ℤ_[2]} (showing : Motion.Shows U 1 z q P) :
    (composite_integral V ports).trZ x y
      (send m i k (E.up h₀ h ((via q.φ e).trans (sail θ)))) *
      V.tr s.prefix = V.tr t.prefix * P 0 := by
  obtain ⟨p, first, γ, path⟩ := leg
  obtain ⟨o, ho, op⟩ := middle p first
  have square := d.expansion_square V ports sq m maps h₀ h₁ i first q s o hs ho sx op e tr showing
  refine RoomCap.stationary_turn (composite_integral V ports) m h₀ h₁ h i first k q.φ e θ γ path
    square ?_
  exact d.passive_prefix V ports sq m maps h₁ h first k o t ho ht op ty (sail θ) γ path
    (fun j => .mk (ψ.map (d.face j).lift.continuous)) (fun j =>
      RoomCap.marked_sail (sq j).face (ho.face j) (ht.face j) θ (ψ.map (d.face j).lift.continuous)
        (fun l => along l j))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
