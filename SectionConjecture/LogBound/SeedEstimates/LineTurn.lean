import SectionConjecture.LogBound.SeedEstimates.StationaryLeg
import SectionConjecture.LogBound.SeedEstimates.StationaryOrigin
import SectionConjecture.LogBound.SeedEstimates.MeasuredTurn

/-!
# The stationary turn on the actual punctured line

Trmark 194–212, 426–433. The passive segment uses a single path
of desk marks. Its initial disk is read at the mark obtained from
the measured endpoint by lifting the passive path backwards.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Availability Tangent Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems
open RootedSweep CuspLine

variable {D J : Hall} {O : VariationTuple} (d : SectionPorts D O)
    {C : Cage J} {hc : C.cusp} {n : ℕ+} [Current]
    {I : Type} [Fintype I] [DecidableEq I]
    (V : TensorPresentation O I) (ports : ∀ j, Pass C.W (O.U j))
    (arms : ∀ j, Arm (rooted C hc n) (O.B j) n)
    (maps : ∀ j, (projection C hc n).comp (ports j).ψ = (arms j).sq.openMap)


include maps in
/-- The turn needed by the ticket comparison, with the original
corrected prefix on the right of the arithmetic transport. -/
theorem line_turn
    {a₀ a : Ray (rooted C hc n).A} {b₀ b₁ b : J.A →+* ℂ}
    {u₀ u : (edge C hc).Deck n →+* ℂ}
    (h₀ : (rooted C hc n).Runs a₀ b₀ u₀) (h : (rooted C hc n).Runs a b u)
    {x y : C.W.Mark}
    (i : u₀.comp (projection C hc n) = (C.W.loc x).toRingHom)
    (k : u.comp (projection C hc n) = (C.W.loc y).toRingHom)
    (q : EmbeddingReturn D) {w : D.Mark}
    (s : Origin (withArcs O (d.arcs q.x))) (t : Origin (withArcs O (d.arcs w)))
    (hs : AtOrigin (O := O) (fun j => (arms j).sq) b₀ a₀ (α := d.arcs q.x) s)
    (ht : AtOrigin (O := O) (fun j => (arms j).sq) b a (α := d.arcs w) t)
    (sx : s.mark = projected O ports x) (ty : t.mark = projected O ports y)
    (e : q.φ.comp b₀ = b₁) (θ : Path b₁ b) (ψ : Path q.y w)
    (along : ∀ l, StationaryAt (O := O) (θ l) (d.arcs (ψ l)) ports arms)
    {τ : ℂ}
    (steady : ∀ t j, a.point t (passive C hc n j) = b j)
    (log : ∀ t, a.z t = rayLog τ t / (n.val : ℂ))
    {U : EmbeddingReturn D → PointComparison I}
    (tr : Motion.liftTurn (V.tr (d.route q)) = (U q).move 0)
    {z : EmbeddingReturn D} {P : ℤ → GL I ℤ_[2]} (showing : Motion.Shows U 1 z q P) :
    (composite_integral V ports).trZ x y
      (send (projection C hc n) i k ((rooted C hc n).up h₀ h ((via q.φ e).trans (sail θ)))) *
      V.tr s.prefix = V.tr t.prefix * P 0 := by
  have start := along 0
  rw [θ.source, ψ.source] at start
  obtain ⟨a₁, u₁, τ₁, h₁, fixed, arg, _, middle⟩ := start
  have leg := stationary_leg C hc n h₁ h θ k fixed steady arg log
  refine d.measured_turn V ports (fun j => (arms j).sq) _ maps h₀ h i k h₁ q s t hs ht sx ty e θ ψ
    ?_ leg middle tr showing
  intro l
  obtain ⟨_, _, _, _, _, _, face, _⟩ := along l
  exact face

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
