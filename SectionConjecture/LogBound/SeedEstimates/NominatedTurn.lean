import SectionConjecture.LogBound.SeedEstimates.LineTurn
import SectionConjecture.LogBound.SeedEstimates.SectionSegment
import SectionConjecture.LogBound.SeedEstimates.PairedRays
import SectionConjecture.LogBound.SeedEstimates.Rearc

/-!
# The integral turn of the actual nominated source

Trmark 194–212 and 426–433. Keep the opening and its prefix fixed
before selecting the measured nomination. Use that nomination's
projection squares and endpoint for the entire comparison.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Availability Tangent Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems
open RootedSweep CuspLine GeneratingLine OrderedTuple
open ArchSlice HodgeBounds HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux LocalSplitting MarkedCharts HallFrames
open scoped Grid Alphabet

local instance nominationTurnDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {D J : Hall} {O : VariationTuple} (d : SectionPorts D O)
    {C : Cage J} {hc : C.cusp} {I : Type} [Fintype I] [DecidableEq I]
    (V : TensorPresentation O I) (ports : ∀ j, Pass C.W (O.U j))
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {letters : w.Letters}
    {α : letters.Program} {n : ℕ}
    {levels : ∀ k : ℕ, Torsor C.W.A (GL I (ZMod (2 ^ k)))}
    (full : ∀ k, LevelTorsors.IsFrameTorsor (composite_integral V ports).onAnchorZ k (levels k))

local notation "edge₀" => rooted C hc ℓ.d
local notation "proj₀" => projection C hc ℓ.d
local notation "band₀" => TensorBand.mk (FI.of I) K

set_option maxHeartbeats 400000 in
/-- Use the actual home and every passive projection of the issued
source. The same path on the base will be used for the closed ticket. -/
theorem nominated_turn
    {a₀ a : Ray (edge₀).A} {b₀ b₁ b : J.A →+* ℂ}
    {u₀ u : (edge C hc).Deck ℓ.d →+* ℂ}
    (h₀ : (edge₀).Runs a₀ b₀ u₀) (h : (edge₀).Runs a b u)
    {x : C.W.Mark} (i : u₀.comp (proj₀) = (C.W.loc x).toRingHom)
    (q : EmbeddingReturn D) {y : D.Mark}
    (s : Origin (withArcs O (d.arcs q.x)))
    (hs : ∀ arms : ∀ j, Arm (edge₀) (O.B j) ℓ.d,
      (∀ j, (proj₀).comp (ports j).ψ = (arms j).sq.openMap) →
      AtOrigin (O := O) (fun j => (arms j).sq) b₀ a₀ (α := d.arcs q.x) s)
    (sx : s.mark = projected O ports x)
    (e : q.φ.comp b₀ = b₁) (θ : Path b₁ b) (ψ : Path q.y y)
    (along : ∀ t, StationaryFor (C := C) (O := O) hc (θ t) (d.arcs (ψ t)) ports)
    {U : EmbeddingReturn D → PointComparison I}
    (tr : Motion.liftTurn (V.tr (d.route q)) = (U q).move 0)
    {z : EmbeddingReturn D} {P : ℤ → GL I ℤ_[2]} (showing : Motion.Shows U 1 z q P)
    {A : Extension (edge₀)}
    (src : RootedSweep.Source (L := band₀) (integral := composite_integral V ports) A h
      (onArcs V (d.arcs y)) (chosen full) n α)
    (ty : src.o.mark = projected O ports src.y₀)
    (map : src.map = (proj₀))
    {face : w.S.A →+* J.A}
    (rays : src.PairedRays (O := withArcs O (d.arcs y)) (ports := ports)
      (A₀ := onArcs V (d.arcs y)) full face (RingHom.id ℂ) b) :
    let j : u.comp (proj₀) = (C.W.loc src.y₀).toRingHom :=
      (congrArg (fun m => u.comp m) map.symm).trans src.i
    (composite_integral V ports).trZ x src.y₀
      (send (proj₀) i j ((edge₀).up h₀ h ((via q.φ e).trans (sail θ)))) *
      V.tr s.prefix = V.tr src.o.prefix * P 0 := by
  obtain ⟨arms, r, τ, f, corr, p, steady, log, origin, legs, projected₀,
    clear, size, cap, _⟩ := rays
  have maps (j) : (proj₀).comp (ports j).ψ = (arms j).sq.openMap := by
    exact (congrArg (fun f : C.W.A →+* (edge C hc).Deck ℓ.d => f.comp (ports j).ψ) map.symm).trans
      ((projected₀ j).trans (congrFun legs j))
  have ht : AtOrigin (O := O) (fun j => (arms j).sq) b a (α := d.arcs y) src.o := by
    rw [origin]
    exact at_origin _ p h clear size cap
  exact d.line_turn V ports arms maps h₀ h i _ q s src.o (hs arms maps) ht sx ty e θ ψ
    (fun l => along l arms maps) steady log tr showing

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
