import SectionConjecture.LogBound.SeedEstimates.AlgebraicCap
import SectionConjecture.LogBound.SeedEstimates.FaceTransfer
import SectionConjecture.LogBound.MarkedCharts.RootedSquare
import SectionConjecture.LogBound.TraceCharts.RoomDeckMark

/-!
# Compare the two openings on the same rooted transport

Trmark 194–212 and 299–318. Compare the actual closed sheets on
the projected route and the frame torsor on the open route. The
two ray prefixes are restored before restricting the level.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open Matrix OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems EtalePathAction
open HodgeBounds PuiseuxBounds MarkedCharts TraceCharts

local instance roomSquareDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {A W : Type} [CommRing A] [CommRing W] {E : Edge A W}
    {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {D : PuncturedLineData A} {F : Torsor D.B (GL I (ZMod (2 ^ n)))}
    {S : Bottom} {M : MarkedChart S}
    (a : TableLevel M D F) (r : Room S.c M.F M.e)
    [ConnectedSpace (PrimeSpectrum r.D)] [ConnectedSpace (PrimeSpectrum D.B)]
    {x y : A →+* ℂ} {u v : W →+* ℂ} {a₀ a₁ : Ray E.A}
    (h : E.Runs a₀ x u) (k : E.Runs a₁ y v)

local notation "red" => ArithmeticSystem.toDigitRing n

set_option maxHeartbeats 400000 in
/-- At full level the leaf commutes with transport. The deck on the
limiting side must relate the two specified central solutions on this
route, before opening the final ray (trmark 194–212 and 299–318).
(reserved: worker-2) -/
theorem room_square (full : FullRoom r) (hr : Reads r)
    (rail : Polynomial S.A →+* E.A) (root : rail Polynomial.X = E.t)
    (j : r.D →+* E.A) (hj : j.comp (algebraMap (Polynomial S.A) r.D) = rail)
    (m : D.B →+* W)
    (base : ∀ b, m (a.line (algebraMap S.A S.C.B b)) = E.loc (rail (Polynomial.C b)))
    (coord : m (a.line S.C.w) = E.loc (rail (Polynomial.C S.c + Polynomial.X ^ M.e.val)))
    {u' v' : D.B →+* ℂ} (eu : u.comp m = u') (ev : v.comp m = v')
    (q : Tangent.Route x y) (s : Sol (x.comp (E.base.comp j)) r.E)
    (t : Sol (y.comp (E.base.comp j)) r.E)
    (w : Sol u' F.A) (w' : Sol v' F.A) (P Z A₀ A₁ B₀ B₁ : GL I ℤ_[2])
    (square : Z * A₀ = A₁ * P)
    (frame : F.push (red Z) (sol (send m eu ev (E.up h k q)) w).toRingHom = w'.toRingHom)
    (first : let z := sol (sail (h.path.map (compC j).continuous)) s
      ∃ hz, (F.push (red (B₀ * A₀⁻¹)) w.toRingHom).comp a.read.toRingHom =
        RoomMarks.mark r z.toRingHom hz)
    (last : let z := sol (sail (k.path.map (compC j).continuous)) t
      ∃ hz, (F.push (red (B₁ * A₁⁻¹)) w'.toRingHom).comp a.read.toRingHom =
        RoomMarks.mark r z.toRingHom hz)
    (L : M.G) (τ : r.E →ₐ[r.D] r.E) (η : r.M →+* r.M)
    (extend : ∀ z, η (algebraMap r.E r.M z) = algebraMap r.E r.M (τ z))
    (take : ∀ f : M.F, η (r.take f) = r.take (M.F.act L⁻¹ f))
    (closed : (sol (send (E.base.comp j) rfl rfl q) s).comp τ = t) :
    red B₁ * red P = a.deck.symm L * red B₀ := by
  sorry

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
