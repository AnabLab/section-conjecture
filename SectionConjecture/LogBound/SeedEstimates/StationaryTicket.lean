import SectionConjecture.LogBound.SeedEstimates.AlgebraicCap
import SectionConjecture.LogBound.SeedEstimates.StationaryFrame
import SectionConjecture.LogBound.SeedEstimates.ReadInRoom

/-!
# The ticket read from the stationary visit

Trmark 197–212 and 426–433. Use the fixed room over the cusp
throughout. Its frame on the stationary ray is the one carried by
the arithmetic return followed by the passive motion. The prescribed
change of frame at issuance is independent of the measurement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts EtalePathAction Specialize
open HodgeBounds.PuiseuxBounds (Room shade)
open scoped Alphabet

local instance stationaryTicketDigit : Digit := ⟨2, Nat.prime_two⟩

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

/-- Recover the prescribed reduction at this source. The frame reading
at the first visit is taken on the same continuation of the closed
sheet that is used to evaluate the ticket. -/
theorem stationary_ticket (i : Wire.Ticket w) (written : i.central.1 = (M₀).marking)
    (full : FullRoom r) (reads : RoomCap.Reads r) (room : w.Room) (wet : w.Wet)
    (cusp : w.S.c ∈ w.S.C.holes) (rail : Polynomial w.S.A →+* E.A)
    (root₀ : rail Polynomial.X = E.t) (line : w.S.C.B →+* Z.A)
    (base : ∀ a, d.map (line (algebraMap w.S.A w.S.C.B a)) = E.loc (rail (Polynomial.C a)))
    (coord : d.map (line w.S.C.w) =
      E.loc (rail (Polynomial.C w.S.c + Polynomial.X ^ w.M.e.val)))
    (square : d.read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap Z.A (tower.T n)).comp line)
    {z : Z.Mark} (q : Z.Route (Z.loc z) (Z.loc d.y₀)) (F A P : GL L.n ℤ_[2])
    (turn : integral.trZ z d.y₀ q * A = V.tr d.o.prefix * P)
    (j : r.D →+* E.A) (hj : j.comp (algebraMap (Polynomial w.S.A) r.D) = rail)
    (path : _root_.Path ((σ.comp δ).comp (algebraMap r.D r.E)) (compC j (b.comp E.base)))
    (first : let p := path.trans (h₀.path.map (compC j).continuous)
      let t := sol (sail p) (RoomCap.issuedFace (A := r.D) σ δ)
      ∃ ht, ((tower.T n).push (ArithmeticSystem.toDigitRing n (F * A⁻¹))
        (q.sol (tower.frame n z)).toRingHom).comp d.read = RoomMarks.mark r t.toRingHom ht)
    {x θ : Circle} {m : Sol u C.K} (he : d.Evaluates h x θ m (RingHom.id ℂ))
    (inside : ∀ t : unitInterval, RoomCap.Inside (w := w) M₀ (RoomCap.displacement w
      (((path.trans (h.path.map (compC j).continuous)) t).comp
        (algebraMap (Polynomial w.S.A) r.D))))
    (root : RoomCap.displacement w ((u.comp E.loc).comp rail) =
      subPt w.s σ (w.palette (DiagramBounds.pair x θ))) :
    reduceP L.R (P * F⁻¹) * i.matrix α = α.down d.shift := by
  obtain ⟨j', along, extend⟩ := RoomCap.on_issued_room r reads cusp rail root₀
    (d.map.comp line) base coord
  have eq : j' = j := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (shade w.S.C w.S.c w.M.e))
    exact (RingHom.ext along).trans hj.symm
  subst j'
  let g := d.deck (ArithmeticSystem.toDigitRing n (P * F⁻¹))
  let v := (d.lift.comp d.read).comp (w.M.F.act g).toAlgHom.toRingHom
  have hv (a) : v (algebraMap w.S.C.B w.M.F a) = algebraMap W C.K (d.map (line a)) := by
    exact (congrArg (d.lift.comp d.read) ((w.M.F.act g).commutes a)).trans
      ((congrArg d.lift (RingHom.congr_fun square a)).trans (RingHom.congr_fun d.map_lift (line a)))
  obtain ⟨op, comm, take⟩ := extend v hv
  have restricts {u' : W →+* ℂ} (s : Sol u' C.K) (a : r.D) :
      s (op (algebraMap r.E r.M (algebraMap r.D r.E a))) = u' (E.loc (j a)) :=
    (congrArg s.toRingHom (RingHom.congr_fun comm a)).trans (s.commutes _)
  refine d.read_in_room r δ hδ i written (P * F⁻¹) j op comm take path ?_
    full reads room wet he inside ?_
  · intro p
    let t := sol (sail p) (RoomCap.issuedFace (A := r.D) σ δ)
    obtain ⟨ht, mark⟩ := first
    let b₀ := RoomMarks.punct r t.toRingHom ht
    have eq₀ : b₀.comp (algebraMap r.E r.M) = t.toRingHom :=
      RingHom.ext (RoomMarks.punct_algebraMap r t.toRingHom ht)
    have compare : b₀ = d.m₀.toRingHom.comp op := by
      apply full.ext
      · intro a
        exact (RingHom.congr_fun eq₀ (r.rail a)).trans
          ((t.commutes _).trans (restricts d.m₀ _).symm)
      · intro f
        have hpre : d.m₀.toRingHom.comp v =
            w.M.F.push g⁻¹ (d.m₀.toRingHom.comp (d.lift.comp d.read)) := by
          conv => rhs; unfold Torsor.push; rw [inv_inv]
          rfl
        have key : (d.m₀.toRingHom.comp op).comp r.take = b₀.comp r.take := by
          rw [RingHom.comp_assoc, take, hpre, d.stationary_frame q F A P turn]
          exact mark
        exact (RingHom.congr_fun key f).symm
    exact eq₀.symm.trans (congrArg (fun a => RingHom.comp a (algebraMap r.E r.M)) compare)
  · have last : ((m.toRingHom.comp op).comp (algebraMap r.E r.M)).comp r.rail =
        (u.comp E.loc).comp rail := RingHom.ext fun a =>
      (restricts m (algebraMap (Polynomial w.S.A) r.D a)).trans
        (congrArg (u.comp E.loc) (RingHom.congr_fun hj a))
    rw [last, root]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source
