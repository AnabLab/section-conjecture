import SectionConjecture.LogBound.SeedEstimates.NominatedTurn
import SectionConjecture.LogBound.SeedEstimates.TicketFromOpening
import SectionConjecture.LogBound.SeedEstimates.TupleIssued

/-!
# Compare the issued change at the nominated source

Trmark 194–212 and 370–395. The change is computed at the
prescribed expansion return. Its reduction is checked at the
displaced landing of the issued wire.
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

local instance nominationReductionDigit : Digit := ⟨2, Nat.prime_two⟩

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

open TraceCharts RootedSweep.RoomCap DiagramBounds
open HodgeBounds.PuiseuxBounds (Room)

set_option maxHeartbeats 400000 in
/-- The test at a registered crossing uses the actual opening and
one measured return. All ray data come from its nomination. -/
theorem nominated_reduction
    {a₀ : Ray (edge₀).A} {b₀ b₁ b : J.A →+* ℂ}
    {u₀ : (edge C hc).Deck ℓ.d →+* ℂ}
    (h₀ : (edge₀).Runs a₀ b₀ u₀)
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
    (tbl : TableLevel w.M C (levels n))
    (r : Room w.S.c w.M.F w.M.e) [ConnectedSpace (PrimeSpectrum r.D)]
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)
    (raw issued : ArchSlice.Wire.Ticket w)
    (written : raw.central.1 = (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking)
    (whole : FullRoom r) (reads : RootedSweep.RoomCap.Reads r)
    (room : w.Room) (wet : w.Wet)
    (origin : w.M.q (w.U.u 0) = 0) (cusp : w.S.c ∈ w.S.C.holes)
    (hcusp : tbl.base w.S.c = 0)
    (B G : GL I ℤ_[2])
    (change : ∀ F Q, reduceP K (Q * (G * F)⁻¹) * issued.matrix α =
      reduceP K (Q * F⁻¹) * raw.matrix α)
    (j : r.D →+* (edge₀).A)
    (hj : j.comp (algebraMap (Polynomial w.S.A) r.D) = rail C hc ℓ.d tbl.base.toRingHom)
    {σ₀ : qbar →+* ℂ} (ext : q.φ.comp σ₀ = σ)
    (carry : CarriesOpening (E := edge₀) tbl r j (proj₀) δ h₀ σ₀ i
      ((chosen full).frame n x) (V.tr s.prefix) B)
    (path : Path ((σ.comp δ).comp (algebraMap r.D r.E)) ((b.comp (edge₀).base).comp j))
    (above : ∀ t, (path t).comp (algebraMap (Polynomial w.S.A) r.D) =
      Polynomial.eval₂RingHom ((θ t).comp tbl.base.toRingHom) 0)
    (inside : ∀ t, Inside (w := w) (RoomEndpoint.liftThrough w.M w.U r δ hδ)
      (displacement w ((path t).comp (algebraMap (Polynomial w.S.A) r.D))))
    {ξ η : Circle} {t τ : ℂ} (angles : RootedSweep.Source.AtAngles ℓ ξ η t τ)
    (f : (withArcs O (d.arcs y)).RayLift (RingHom.id ℂ) t τ)
    (shift : w.M.G)
    (nom : Nomination (O := withArcs O (d.arcs y)) (A₀ := onArcs V (d.arcs y)) (w := w)
      (ports := ports) full hc α tbl.base.toRingHom tbl.read.toRingHom tbl.deck.toMonoidHom
      (RingHom.id ℂ) b shift) :
    reduceP K (P 0 * (G * B)⁻¹) * issued.matrix α = α.down shift := by
  obtain ⟨b', u, a, h, A, M, src, base, mark, map, read, _, rfl, _, push, all, seen,
    cap, rays⟩ := nom
  change b' = b at base
  subst b'
  have turn := d.nominated_turn V ports full h₀ h i q s hs sx e θ ψ along tr showing
    src mark map rays
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, visit⟩ := rays
  obtain ⟨β, hβ, clear, _, start, axis, pass, _⟩ := visit angles f
  exact src.ticket_from_opening r δ hδ tbl raw issued written whole reads room wet all seen
    push cap origin cusp hcusp map read h₀ i (V.tr s.prefix) B (P 0) G change j hj carry
    ext e θ path above turn inside angles β hβ clear start axis pass

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
