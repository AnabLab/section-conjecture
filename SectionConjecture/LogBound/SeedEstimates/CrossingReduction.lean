import SectionConjecture.LogBound.SeedEstimates.FrameVisits
import SectionConjecture.LogBound.SeedEstimates.MotionPath
import SectionConjecture.LogBound.SeedEstimates.NominatedReduction

/-!
# The marked reduction on an actual paid crossing

Trmark 194–212 and 370–395. Both projections of the passive
segment start at the same measured expansion. Use the crossing's
own hit to test its nominated source, at its actual endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.FrameCover

open OAI.AlgebraicGeometry.ZilberPink Availability Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix
open ArchSlice GeneratingLine OrderedTuple CuspLine MarkedCharts HallFrames
open HodgeBounds HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux LocalSplitting RoomCap
open TraceCharts DiagramBounds CircleSeed.GeometricTree CircleSeed.GeometricTree.Ordinary
open CircleSeed.GeometricTree.Ordinary.SectionPorts
open HodgeBounds.PuiseuxBounds (Room)
open scoped Grid Alphabet

local instance crossingReductionDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {a : TablePoint F.G w} {wet : w.Wet}
    {k : ℝ} {fuel : ThermalData k} {temp : Therm} {W : GridW fuel temp}
    {D : ℝ} {diag : Spin → Smooth I} (x : Crossing a wet W D diag)

local notation "edge₀" => rooted F.C F.G.cusp ℓ.d
local notation "proj₀" => projection F.C F.G.cusp ℓ.d
local notation "wire₀" => LetterTable.write w a.rows
local notation "prog₀" => LetterTable.program w a.rows
local notation "start₀" => RingHom.comp (x.move.q x.move.z₀) x.atEnd.ev
local notation "end₀" => x.atEnd.χ.comp x.atEnd.ev

set_option maxHeartbeats 400000 in
/-- The matrix used for the central grade can be tested before the
registered changes and the cost are extracted from this crossing. -/
theorem Crossing.reduction_at {H : Hall} (d : SectionPorts H F.O)
    (q : EmbeddingReturn H) (y : H.Mark) (arcs : x.atEnd.α = d.arcs y)
    {ray : Ray (edge₀).A} {b : F.J.A →+* ℂ}
    {u : (edge F.C F.G.cusp).Deck ℓ.d →+* ℂ}
    (h : (edge₀).Runs ray b u)
    {p : F.C.W.Mark} (i : u.comp (proj₀) = (F.C.W.loc p).toRingHom)
    (s : Origin (withArcs F.O (d.arcs q.x)))
    (hs : ∀ arms : ∀ j, Arm (edge₀) (F.O.B j) ℓ.d,
      (∀ j, (proj₀).comp (F.f j).ψ = (arms j).sq.openMap) →
      AtOrigin (O := F.O) (fun j => (arms j).sq) b ray (α := d.arcs q.x) s)
    (sx : s.mark = projected F.O F.f p)
    (e : q.φ.comp b = start₀) (θ : Path (start₀) (end₀)) (ψ : Path q.y y)
    (leg : ∀ t, θ t = (x.move.q ((1 - (t : ℝ)) • x.move.z₀ + (t : ℝ) • x.move.z₁)).comp x.atEnd.ev)
    (along : ∀ t, StationaryFor (C := F.C) (O := F.O) F.G.cusp (θ t) (d.arcs (ψ t)) F.f)
    {U : EmbeddingReturn H → PointComparison I}
    (tr : CircleSeed.GeometricTree.Motion.liftTurn (F.A.tr (d.route q)) = (U q).move 0)
    {z : EmbeddingReturn H} {P : ℤ → GL I ℤ_[2]} (showing : CircleSeed.GeometricTree.Motion.Shows U 1 z q P)
    (r : Room w.S.c w.M.F w.M.e) [ConnectedSpace (PrimeSpectrum r.D)]
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)
    (raw issued : ArchSlice.Wire.Ticket (wire₀))
    (written : raw.central.1 = (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking)
    (whole : FullRoom r) (reads : RoomCap.Reads r)
    (room : w.Room) (B G : GL I ℤ_[2])
    (change : ∀ F' Q, reduceP K (Q * (G * F')⁻¹) * issued.matrix (prog₀) =
      reduceP K (Q * F'⁻¹) * raw.matrix (prog₀))
    (j : r.D →+* (edge₀).A)
    (hj : j.comp (algebraMap (Polynomial w.S.A) r.D) = rail F.C F.G.cusp ℓ.d a.table.base.toRingHom)
    {σ₀ : qbar →+* ℂ} (ext : q.φ.comp σ₀ = σ)
    (carry : CarriesOpening (E := edge₀) a.table r j (proj₀) δ h σ₀ i
      ((chosen F.G.full).frame a.n p) (F.A.tr s.prefix) B)
    (ξ η : Circle)
    (shift : w.M.G)
    (nom : Nomination (O := withArcs F.O x.atEnd.α) (A₀ := onArcs F.A x.atEnd.α)
      (w := wire₀) (F.G.on_arcs x.atEnd.α).full F.G.cusp (prog₀) a.table.base.toRingHom
      a.table.read.toRingHom a.table.deck.toMonoidHom (RingHom.id ℂ) (end₀) shift) :
    reduceP K (P 0 * (G * B)⁻¹) * issued.matrix (prog₀) = a.rows.down shift := by
  let i₀ : ArchSlice.Wire.Ticket w := ⟨raw.central, raw.step, raw.carries⟩
  obtain ⟨origin, path, above, inside⟩ := x.move.room_path room x.atEnd.zero θ leg r
    whole reads δ hδ i₀ written j hj
  have hit := x.atEnd.hits ξ η
  rw [arcs] at hit nom
  obtain ⟨t, τ, angles, f, _⟩ := hit
  refine d.nominated_reduction (w := wire₀) (α := prog₀) F.A F.f F.G.full h i q s hs sx
    e θ ψ along tr showing a.table r δ hδ raw issued written whole reads room wet
    origin a.hole a.at_cusp B G change j hj ext carry path above ?_ angles f shift nom
  intro t g
  obtain ⟨v, hv, smaller⟩ := inside t g
  refine ⟨v, hv, ?_⟩
  rintro (_ | c)
  · exact smaller none
  · exact smaller (some c)

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.FrameCover
