import SectionConjecture.LogBound.SeedEstimates.AlgebraicCap
import SectionConjecture.LogBound.SeedEstimates.CapEvaluation
import SectionConjecture.LogBound.SeedEstimates.CapNomination
import SectionConjecture.LogBound.SeedEstimates.RoomFace
import SectionConjecture.LogBound.SeedEstimates.OrderedReturn

/-!
# One source on the ordered level for both angles

Trmark 155–174 and 187–220. Fix the point of the full frame torsor
determined by the prefix before lifting the passive displacement.
Read its continuation on that same level at every prescribed winding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit HodgeBounds PuiseuxBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts LocalSplitting Specialize
open scoped Alphabet

open Matrix HallFrames
open RoomCap

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {b₀ b : R →+* ℂ} {u₀ : W →+* ℂ} {a₀ : Ray E.A}
    {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {φ : Transit.Move}
    [ConnectedSpace (PrimeSpectrum E.A)]

/-- Back up from the prescribed open point and identify its position
on the zero face of the room using the closed square. -/
theorem RoomCap.nominate_on_face (r : Room w.S.c w.M.F w.M.e)
    [ConnectedSpace (PrimeSpectrum r.D)] (C : Extension E)
    (h₀ : E.Runs a₀ b₀ u₀) (base : φ.comp b₀ = b) (m₀ : Sol u₀ C.K)
    (centre : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (cusp : w.S.c ∈ w.S.C.holes)
    (rail : Polynomial w.S.A →+* E.A) (root : rail Polynomial.X = E.t)
    (cap : r.E →+* C.J) (closed : cap.comp r.rail = (algebraMap E.A C.J).comp rail)
    (π : unitInterval → w.S.A →+* ℂ) (cont : Continuous π)
    (zero : π 0 = σ.comp w.M.q)
    (last : π 1 = (b.comp E.base).comp (rail.comp Polynomial.C)) :
    ∃ (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ) (g : w.M.G),
      let M := RoomEndpoint.liftThrough w.M w.U r δ hδ
      let a := EtalePathAction.sol (sail h₀.path).symm (C.over m₀)
      let ξ := (φ.comp a.toRingHom).comp cap
      w.M.F.push g (w.γ 0).1 = M.marking ∧
        ((∀ t, Inside (w := w) M (displacement w (Polynomial.eval₂RingHom (π t) 0))) →
        ∀ f, eval σ (displacement w (ξ.comp r.rail)) (RoomEndpoint.series M f) = ξ f) := by
  let a := EtalePathAction.sol (sail h₀.path).symm (C.over m₀)
  let ξ := (φ.comp a.toRingHom).comp cap
  obtain ⟨q, hq, eq⟩ := face_path (w := w) r cusp π (continuous_points.mp cont)
  have start : (q 0).comp (algebraMap (Polynomial w.S.A) r.D) =
      Polynomial.eval₂RingHom (σ.comp w.M.q) 0 := by rw [eq, zero]
  have end_eq : ξ.comp (algebraMap r.D r.E) = q 1 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (shade w.S.C w.S.c w.M.e))
    rw [eq, last]
    change ((φ.comp a.toRingHom).comp cap).comp r.rail = _
    have ha : (φ.comp a.toRingHom).comp (algebraMap E.A C.J) = b.comp E.base := by
      have h : a.toRingHom.comp (algebraMap E.A C.J) = b₀.comp E.base := RingHom.ext a.commutes
      rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, base]
    rw [RingHom.comp_assoc, closed, ← RingHom.comp_assoc, ha]
    refine Polynomial.ringHom_ext (fun x => ?_) ?_
    · simp
    · simp [root, E.zero]
  obtain ⟨δ, hδ, g, hg, hs⟩ :=
    nominate (w := w) r ξ q centre arc (continuous_points.mpr hq) start end_eq
  refine ⟨δ, hδ, g, hg, fun hi => hs (fun t => ?_)⟩
  rw [eq]
  exact hi t

local instance oneReturnDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {O : VariationTuple} {l : w.Letters}
    {H : Hall} {D : Cage H}
    {X : ArithmeticSystem 2 D.W L.n} {hX : X.Integral}
    {T : ∀ k : ℕ, Torsor D.W.A (GL L.n (ZMod (2 ^ k)))}
    (full : ∀ k, LevelTorsors.IsFrameTorsor hX.onAnchorZ k (T k))

variable [ConnectedSpace (PrimeSpectrum W)]
    [IsDomain w.S.A]

/-- One source on the given level, before either angle. The absolute
convergence conditions refer to the selected lift, on both paths. -/
theorem Source.one_return (h₀ : E.Runs a₀ b₀ u₀) (base : φ.comp b₀ = b)
    (V : TensorPresentation O L.n) (n : ℕ) (α : l.Program)
    (centre : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (cusp : w.S.c ∈ w.S.C.holes)
    (rail : Polynomial w.S.A →+* E.A) (root : rail Polynomial.X = E.t)
    (line : w.S.C.B →+* D.W.A) (map : D.W.A →+* W)
    (line_base : ∀ a, map (line (algebraMap w.S.A w.S.C.B a)) =
      E.loc (rail (Polynomial.C a)))
    (coord : map (line w.S.C.w) =
      E.loc (rail (Polynomial.C w.S.c + Polynomial.X ^ (ℓ.d : ℕ))))
    (read : w.M.F.A →+* T n)
    (hread : read.comp (algebraMap w.S.C.B w.M.F.A) =
      (algebraMap D.W.A (T n)).comp line)
    (deck : GL L.n (ZMod (2 ^ n)) →* w.M.G) (faithful : Function.Injective deck)
    (push : ∀ g (v : T n →+* ℂ),
      w.M.F.push (deck g) (v.comp read) = ((T n).push g v).comp read)
    (size : L.R.len ≤ n) (down : α.down.comp deck = LevelTorsors.reduce size)
    (o : Origin O) (y₀ : D.W.Mark)
    (i : u₀.comp map = (D.W.loc y₀).toRingHom)
    (leg : ∀ j, (O.U j).A →+* W) (start : ∀ j, u₀.comp (leg j) = O.loc o.mark j)
    (π : unitInterval → w.S.A →+* ℂ) (cont : Continuous π)
    (zero : π 0 = σ.comp w.M.q)
    (last : π 1 = (b.comp E.base).comp (rail.comp Polynomial.C)) :
  ∃ (C : Extension E) (M : w.M.RoomLift w.U) (d : Source C h₀ V (chosen full) n α),
    d.o = o ∧ d.y₀ = y₀ ∧ d.map = map ∧ d.leg = leg ∧ d.read = read ∧ d.deck = deck ∧
    d.nom.1 = M.marking ∧ w.M.F.push d.shift (w.γ 0).1 = M.marking ∧
    TraceCharts.FullRoom M.r ∧ RoomCap.Reads M.r ∧
    ((∀ t, Inside (w := w) M (displacement w (Polynomial.eval₂RingHom (π t) 0))) →
  ∀ (x θ : Circle) {s τ : ℂ}, Source.AtAngles ℓ x θ s τ →
    ∀ {u : W →+* ℂ} {a : Ray E.A} (h : E.Runs a b u),
    a.z 1 = τ / ((ℓ.d : ℕ) : ℂ) →
    (∀ i, u (E.loc (rail (Polynomial.C (w.U.u i)))) =
      σ (w.M.q (w.U.u i)) + subPt w.s σ (w.palette (DiagramBounds.pair x θ)) (some i)) →
    (∀ t, Inside (w := w) M (displacement w ((h.path t).comp rail))) →
    (∀ f, RunConv w.s σ (w.palette (DiagramBounds.pair x θ)) (M.marking f)) →
    d.Evaluates h x θ (EtalePathAction.sol (E.up h₀ h (via φ base)) d.m₀) φ) := by
  obtain ⟨r, hr, C, cap, op, lift, hfull, hreads, closed, punct, read_op, map_lift, surj⟩ :=
    construction (E := E) w (chosen full) n cusp rail root line map line_base coord
      read hread deck faithful push
  have pull := surj u₀ y₀ i
  let m₀ := (start_frame V (chosen full) n o y₀ lift pull).choose
  obtain ⟨δ, hδ, g, hg, hs⟩ := nominate_on_face (w := w) r C h₀ base m₀ centre arc
    cusp rail root cap closed π cont zero last
  let M := RoomEndpoint.liftThrough w.M w.U r δ hδ
  have reduce {m : ℕ} (le : m ≤ n) (p : w.M.G →* GL L.n (ZMod (2 ^ m)))
      (he : p.comp deck = LevelTorsors.reduce le) (A : GL L.n ℤ_[2]) :
      p (deck (ArithmeticSystem.toDigitRing n A)) = ArithmeticSystem.toDigitRing m A := by
    rw [← MonoidHom.comp_apply, he]
    exact ArithmeticSystem.toSpool_low le A
  let d := Source.of_level full C h₀ V n α o y₀ map i leg start lift map_lift pull
    read deck push reduce size down ⟨M.marking, M.isMixed⟩ g hg
  refine ⟨C, M, d, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hg, hfull, hreads, fun hi => ?_⟩
  exact d.evaluates_of_cap M rfl rail root cap op closed punct read_op base (hs hi)

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
