import SectionConjecture.LogBound.SeedEstimates.SharedRay
import SectionConjecture.LogBound.SeedEstimates.StationaryTicket

/-!
# Read the ticket on the same ray as the issued source

Trmark 197–212, 370–395. Compare the actual closed sheet with the
stationary marking after the passive motion. The same ray and root
then read both markings on the open.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts LocalSplitting Specialize HallFrames RoomCap
open Matrix EtalePathAction
open HodgeBounds.PuiseuxBounds (Room)
open scoped Alphabet

local instance ticketOnRayDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {l : w.Letters}
    {H : Hall} {D : Cage H} {hc : D.cusp}
    {X : ArithmeticSystem 2 D.W L.n} {hX : X.Integral}
    {T : ∀ k : ℕ, Torsor D.W.A (GL L.n (ZMod (2 ^ k)))}
    {full : ∀ k, LevelTorsors.IsFrameTorsor hX.onAnchorZ k (T k)}
    {O : VariationTuple} {φ : Transit.Move} {b₀ : H.A →+* ℂ}

local notation "E" => CuspLine.rooted D hc ℓ.d

variable {u₀ : (CuspLine.edge D hc).Deck ℓ.d →+* ℂ} {a₀ : Ray (CuspLine.rooted D hc ℓ.d).A}
    {h₀ : (CuspLine.rooted D hc ℓ.d).Runs a₀ b₀ u₀}
    {V : TensorPresentation O L.n} {n : ℕ} {α : l.Program}
    {C : Extension (CuspLine.rooted D hc ℓ.d)} {M : w.M.RoomLift w.U}
    {face : w.S.A →+* H.A}
    (d : Source C h₀ V (chosen full) n α) (r : Room w.S.c w.M.F w.M.e)
    [ConnectedSpace (PrimeSpectrum r.D)]
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)

local notation "M₀" => RoomEndpoint.liftThrough w.M w.U r δ hδ
local notation "rail₀" => CuspLine.rail D hc ℓ.d face

/-- The measured comparison at the prescribed ticket, with the two
prefixes carried in the equation for the actual stationary transport. -/
theorem Source.ticket_on_ray (i : Wire.Ticket w) (written : i.central.1 = (M₀).marking)
    (all : FullRoom r) (see : Reads r) (room : w.Room) (wet : w.Wet)
    (whole : FullRoom M.r) (reads : Reads M.r)
    (nom : w.M.F.push d.shift (w.γ 0).1 = M.marking)
    (run : d.OnCap hc full h₀ M face (RingHom.id ℂ) b₀)
    (origin : w.M.q (w.U.u 0) = 0) (cusp : w.S.c ∈ w.S.C.holes)
    (line : w.S.C.B →+* D.W.A)
    (line_base : ∀ a, line (algebraMap w.S.A w.S.C.B a) = algebraMap H.A D.B (face a))
    (time : line w.S.C.w = D.w) (hcusp : face w.S.c = 0)
    (mapD : d.map = CuspLine.projection D hc ℓ.d)
    (square : d.read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap D.W.A (T n)).comp line)
    {z : D.W.Mark} (q : D.W.Route (D.W.loc z) (D.W.loc d.y₀)) (F A P : GL L.n ℤ_[2])
    (turn : hX.trZ z d.y₀ q * A = V.tr d.o.prefix * P)
    (j : r.D →+* (E).A) (hj : j.comp (algebraMap (Polynomial w.S.A) r.D) = rail₀)
    (path : _root_.Path ((σ.comp δ).comp (algebraMap r.D r.E)) (compC j (b₀.comp (E).base)))
    (first : let p := path.trans (h₀.path.map (compC j).continuous)
      let t := sol (sail p) (RoomCap.issuedFace (A := r.D) σ δ)
      ∃ ht, ((T n).push (ArithmeticSystem.toDigitRing n (F * A⁻¹))
        (q.sol ((chosen full).frame n z)).toRingHom).comp d.read = RoomMarks.mark r t.toRingHom ht)
    (inside : ∀ t : unitInterval, Inside (w := w) M₀ (displacement w
      ((path t).comp (algebraMap (Polynomial w.S.A) r.D))))
    {x θ : Circle} {s τ : ℂ} (angles : Source.AtAngles ℓ x θ s τ)
    (β : unitInterval → H.A →+* ℂ) (hβ : Continuous β) (clear : CuspLine.Clear D β τ)
    (start : β 0 = b₀)
    (axis : ∀ t : unitInterval, β t (face (w.U.u 0)) = (t : ℝ) * s)
    (pass : ∀ t (i : Fin w.U.g), β t (face (w.U.u i.succ)) = σ (w.M.q (w.U.u i.succ)) +
      subPt w.s σ (w.palette (pair x θ)) (some i.succ)) :
    reduceP L.R (P * F⁻¹) * i.matrix α = α.down d.shift := by
  let := (E).connected
  cases start
  obtain ⟨m, he, along, root⟩ := d.shared_ray whole reads nom M₀ all see i.step
    (i.carries.trans written) room origin angles β hβ clear run axis pass
  refine d.stationary_ticket r δ hδ i written all see room wet cusp rail₀
    (CuspLine.rail_X ..) line ?_ ?_ square q F A P turn j hj path first he ?_ root
  · intro a
    rw [mapD]
    exact CuspLine.rail_base D hc ℓ.d face line line_base a
  · rw [mapD, ← RoomCap.wire_order w]
    exact CuspLine.rail_time D hc ℓ.d face line time hcusp
  · have ok (u : unitInterval) :
        Inside (w := w) M₀ (displacement w ((compC j
          ((CuspLine.cap D hc ℓ.d hβ clear).runs.path u)).comp
          (algebraMap (Polynomial w.S.A) r.D))) := by
      change Inside (w := w) M₀ (displacement w
        ((((CuspLine.cap D hc ℓ.d hβ clear).runs.path u).comp j).comp _))
      rw [RingHom.comp_assoc, hj]
      exact along u
    intro t
    rw [_root_.Path.trans_apply]
    split
    · exact inside _
    · exact ok _

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
