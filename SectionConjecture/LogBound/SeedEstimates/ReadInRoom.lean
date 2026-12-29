import SectionConjecture.LogBound.SeedEstimates.CapRestriction
import SectionConjecture.LogBound.SeedEstimates.RoomTicket

/-!
# Reading the reset on the actual closed room

Trmark 197–212, 298–318 and 426–433. The arithmetic change is
measured on the stationary cap after the passive movement. On the
sample cap transport the same closed point and read the initial
sheet at the prescribed root. This suffices to identify the deck
element before any reduction of the ticket.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts EtalePathAction Specialize
open HodgeBounds.PuiseuxBounds (Room)
open scoped Alphabet

local instance readInRoomDigit : Digit := ⟨2, Nat.prime_two⟩

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    [ConnectedSpace (PrimeSpectrum E.A)] [Current]
    {b : R →+* ℂ} {u₀ u : W →+* ℂ} {a₀ a : Ray E.A}
    {C : Extension E} {h₀ : E.Runs a₀ b u₀} {h : E.Runs a b u}
    {O : VariationTuple} {L : TensorBand} {V : TensorPresentation O L.n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {l : w.Letters} {wet : w.Wet} {α : l.Program}
    {Z : Hall} {X : ArithmeticSystem 2 Z L.n} {integral : X.Integral}
    {tower : ArithmeticSystem.TorsorFrame integral} {n : ℕ}
    (d : Source C h₀ V tower n α) (r : Room w.S.c w.M.F w.M.e)
    [ConnectedSpace (PrimeSpectrum r.D)]
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)

local notation "M₀" => RoomEndpoint.liftThrough w.M w.U r δ hδ

/-- The open map reads the nominated frame after undoing the proposed
change. Its restriction on the stationary ray is tested at the actual
issued point, continued through the passive displacement. -/
theorem read_in_room (i : Wire.Ticket w) (written : i.central.1 = (M₀).marking)
    (D : GL L.n ℤ_[2]) (j : r.D →+* E.A) (op : r.M →+* C.K)
    (comm : (op.comp (algebraMap r.E r.M)).comp (algebraMap r.D r.E) =
      (algebraMap W C.K).comp (E.loc.comp j))
    (read : op.comp r.take = (d.lift.comp d.read).comp
      ((w.M.F.act (d.deck (ArithmeticSystem.toDigitRing n D))).toAlgHom.toRingHom))
    (path : _root_.Path ((σ.comp δ).comp (algebraMap r.D r.E)) (compC j (b.comp E.base)))
    (first : let p := path.trans (h₀.path.map (compC j).continuous)
      (sol (sail p) (RoomCap.issuedFace (A := r.D) σ δ)).toRingHom =
        d.m₀.toRingHom.comp (op.comp (algebraMap r.E r.M)))
    (full : FullRoom r) (reads : RoomCap.Reads r) (room : w.Room) (wet : w.Wet)
    {x θ : Circle} {m : Sol u C.K} (he : d.Evaluates h x θ m (RingHom.id ℂ))
    (inside : ∀ t : unitInterval, RoomCap.Inside (w := w) M₀ (RoomCap.displacement w
      (((path.trans (h.path.map (compC j).continuous)) t).comp
        (algebraMap (Polynomial w.S.A) r.D))))
    (root : RoomCap.displacement w
      (((m.toRingHom.comp op).comp (algebraMap r.E r.M)).comp r.rail) =
      subPt w.s σ (w.palette (DiagramBounds.pair x θ))) :
    reduceP L.R D * i.matrix α = α.down d.shift := by
  let := E.conn
  let v := sol (sail path) (RoomCap.issuedFace (A := r.D) σ δ)
  dsimp only at first
  rw [sail_trans, sol_trans, Equiv.trans_apply] at first
  have through := restrict_change_of_ray h₀ h j _ comm v d.m₀ first
  have end_eq : sol (E.up h₀ h (.refl _)) d.m₀ = m := by
    have eq := C.arrive h₀ h (show (RingHom.id ℂ).comp b = b from rfl) he.1
    rwa [via_id] at eq
  rw [end_eq] at through
  have hit := RoomCap.issued_on_open (w := w) r δ hδ
    (path.trans (h.path.map (compC j).continuous)) inside i written full reads room
    wet (m.toRingHom.comp op) (by rw [sail_trans, sol_trans]; exact through.symm) root
  let g := d.deck (ArithmeticSystem.toDigitRing n D)
  let tip := Wire.lift wet x θ 0
  have start : w.M.F.push d.shift tip = m.toRingHom.comp (d.lift.comp d.read) := by
    ext f
    have val := he.2 f
    rw [← d.initial_shift] at val
    exact val
  have equal : w.M.F.push (g * i.step) tip = w.M.F.push d.shift tip := by
    rw [Torsor.push_mul, ← hit, RingHom.comp_assoc, read, start]
    have rev : (m.toRingHom.comp ((d.lift.comp d.read).comp
        ((w.M.F.act g).toAlgHom.toRingHom))) = w.M.F.push g⁻¹ (m.toRingHom.comp (d.lift.comp d.read)) := by
      conv => rhs; unfold Torsor.push; rw [inv_inv]
      rfl
    rw [rev]
    rw [← Torsor.push_mul, mul_inv_cancel, Torsor.push_one]
  have same : tip.comp (algebraMap w.S.C.B w.M.F.A) =
      (w.M.F.push d.shift tip).comp (algebraMap w.S.C.B w.M.F.A) :=
    RingHom.ext fun z => (congrArg tip ((w.M.F.act d.shift⁻¹).commutes z)).symm
  have := CompositeHeights.countable_cage w.S.C
  have eq := (w.M.F.unique_push tip _ same).unique equal rfl
  exact (congrArg (fun u => u * i.matrix α) (d.reduce D).symm).trans
    ((map_mul α.down g i.step).symm.trans (congrArg α.down eq))

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source
