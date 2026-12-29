import SectionConjecture.LogBound.SeedEstimates.TicketOnRay
import SectionConjecture.LogBound.SeedEstimates.IssuedOpening
import SectionConjecture.LogBound.SeedEstimates.TranslatedOpening

/-!
# The reduction at the issued opening

Trmark 194–212 and 370–395. Use the stationary transport and its
two prefixes on the actual chart. The closed sheet fixes the raw
frame and the ticket translation acts on that frame on the left.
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

local instance fromOpeningDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {l : w.Letters}
    {H : Hall} {D : Cage H} {hc : D.cusp}
    {X : ArithmeticSystem 2 D.W L.n} {hX : X.Integral}
    {T : ∀ k : ℕ, Torsor D.W.A (GL L.n (ZMod (2 ^ k)))}
    {full : ∀ k, LevelTorsors.IsFrameTorsor hX.onAnchorZ k (T k)}
    {O : VariationTuple} {φ : Transit.Move} {b₀ : H.A →+* ℂ}

local notation "edge₁" => CuspLine.rooted D hc ℓ.d

variable {u₀ : (CuspLine.edge D hc).Deck ℓ.d →+* ℂ} {a₀ : Ray (CuspLine.rooted D hc ℓ.d).A}
    {h₀ : (CuspLine.rooted D hc ℓ.d).Runs a₀ b₀ u₀}
    {V : TensorPresentation O L.n} {n : ℕ} {α : l.Program}
    {C : Extension (CuspLine.rooted D hc ℓ.d)} {M : w.M.RoomLift w.U}
    (d : Source C h₀ V (chosen full) n α) (r : Room w.S.c w.M.F w.M.e)
    [ConnectedSpace (PrimeSpectrum r.D)]
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)

local notation "M₀" => RoomEndpoint.liftThrough w.M w.U r δ hδ

local notation "proj₀" => CuspLine.projection D hc ℓ.d

set_option maxHeartbeats 400000 in
/-- Read the return of the prescribed ticket on the continued
section, using the opening chosen before the observation. -/
theorem Source.ticket_from_opening (a : TableLevel w.M D (T n))
    (raw issued : Wire.Ticket w) (written : raw.central.1 = (M₀).marking)
    (all : FullRoom r) (see : Reads r) (room : w.Room) (wet : w.Wet)
    (whole : FullRoom M.r) (reads : Reads M.r)
    (nom : w.M.F.push d.shift (w.γ 0).1 = M.marking)
    (run : d.OnCap hc full h₀ M a.base.toRingHom (RingHom.id ℂ) b₀)
    (origin : w.M.q (w.U.u 0) = 0) (cusp : w.S.c ∈ w.S.C.holes)
    (hcusp : a.base w.S.c = 0)
    (mapD : d.map = proj₀) (read : d.read = a.read.toRingHom)
    {z : D.W.Mark} {u : (CuspLine.edge D hc).Deck ℓ.d →+* ℂ}
    {ray : Ray (edge₁).A} {b c : H.A →+* ℂ} (h : (edge₁).Runs ray b u)
    (eu : u.comp (proj₀) = (D.W.loc z).toRingHom)
    (A B P G : GL L.n ℤ_[2])
    (change : ∀ F Q, reduceP L.R (Q * (G * F)⁻¹) * issued.matrix α =
      reduceP L.R (Q * F⁻¹) * raw.matrix α)
    (j : r.D →+* (edge₁).A)
    (hj : j.comp (algebraMap (Polynomial w.S.A) r.D) = CuspLine.rail D hc ℓ.d a.base.toRingHom)
    {σ₀ : qbar →+* ℂ}
    (carry : CarriesOpening (E := edge₁) a r j (proj₀) δ h σ₀ eu ((chosen full).frame n z) A B)
    (ext : φ.comp σ₀ = σ) (moved : φ.comp b = c)
    (θ₀ : _root_.Path c b₀)
    (path : _root_.Path ((σ.comp δ).comp (algebraMap r.D r.E)) ((b₀.comp (edge₁).base).comp j))
    (above : ∀ t, (path t).comp (algebraMap (Polynomial w.S.A) r.D) =
      Polynomial.eval₂RingHom ((θ₀ t).comp a.base.toRingHom) 0)
    (turn : let ev : u₀.comp (proj₀) = (D.W.loc d.y₀).toRingHom :=
        (congrArg (fun m => u₀.comp m) mapD.symm).trans d.i
      hX.trZ z d.y₀ (send (proj₀) eu ev ((edge₁).up h h₀ ((via φ moved).trans (sail θ₀)))) *
        A = V.tr d.o.prefix * P)
    (inside : ∀ t : unitInterval, Inside (w := w) M₀ (displacement w
      ((path t).comp (algebraMap (Polynomial w.S.A) r.D))))
    {x θ : Circle} {s τ : ℂ} (angles : Source.AtAngles ℓ x θ s τ)
    (β : unitInterval → H.A →+* ℂ) (hβ : Continuous β) (clear : CuspLine.Clear D β τ)
    (start : β 0 = b₀)
    (axis : ∀ t : unitInterval, β t (a.base (w.U.u 0)) = (t : ℝ) * s)
    (pass : ∀ t (i : Fin w.U.g), β t (a.base (w.U.u i.succ)) = σ (w.M.q (w.U.u i.succ)) +
      subPt w.s σ (w.palette (pair x θ)) (some i.succ)) :
    reduceP L.R (P * (G * B)⁻¹) * issued.matrix α = α.down d.shift := by
  have ev : u₀.comp (proj₀) = (D.W.loc d.y₀).toRingHom :=
    (congrArg (fun m => u₀.comp m) mapD.symm).trans d.i
  have first := carry φ σ ext moved θ₀ path above h₀ ev
  rw [change]
  refine d.ticket_on_ray r δ hδ raw written all see room wet whole reads nom run origin cusp
    a.line a.line_base a.coord hcusp mapD ?_ _ B A P turn j hj path ?_ inside angles β hβ
    clear start axis pass
  · rw [read]
    exact a.on_line
  · rw [read]
    exact first

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
