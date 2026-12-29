import SectionConjecture.LogBound.SeedEstimates.OpeningCode
import SectionConjecture.LogBound.SeedEstimates.OpeningRail

/-!
# The opened sheet after removing the constant path

Trmark 194–211. The issued marking is defined on a closed room.
Move its base along the face equality and follow the actual opening
ray. This retains both the original point and its full prefix.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open Matrix OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems EtalePathAction
open HodgeBounds PuiseuxBounds MarkedCharts TraceCharts Groups
open Transport.PeriodCalibration DiagramBounds HodgeState
open scoped Grid Alphabet

local instance openedSheetDigit : Digit := ⟨2, Nat.prime_two⟩

variable {A W : Type} [CommRing A] [CommRing W] {E : Edge A W}
    {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {D : PuncturedLineData A} {F : Torsor D.B (GL I (ZMod (2 ^ n)))}
    {S : Bottom} {M : MarkedChart S}
    {a : TableLevel M D F} {r : Room S.c M.F M.e}

section
variable [Current] [ConnectedSpace (PrimeSpectrum r.D)] [ConnectedSpace (PrimeSpectrum D.B)]
    {j : r.D →+* E.A} {m : D.B →+* W} {δ : r.E →+* qbar}
    {u : W →+* ℂ} {x : A →+* ℂ} {a₀ : Ray E.A} {h : E.Runs a₀ x u}
    {σ₀ : qbar →+* ℂ} {x' : D.B →+* ℂ} {eu : u.comp m = x'}
    {w : Sol x' F.A} {P B : GL I ℤ_[2]}

omit [Current] in
private theorem move_cast {R R₁ : Type} [CommRing R] [CommRing R₁] [Algebra R R₁]
    [ConnectedSpace (PrimeSpectrum R)] [Algebra.Etale R R₁] [Module.Finite R R₁]
    {x y z : R →+* ℂ} (e : x = y) (p : _root_.Path x z) (t : Sol y R₁) :
    sol (sail (((_root_.Path.refl x).cast e.symm rfl).trans p)) t =
      sol (sail p) (t.ofEq e.symm) := by
  subst y
  change sol (sail ((_root_.Path.refl x).trans p)) t = sol (sail p) t
  rw [sail_trans, sail_refl, Site.FPath.refl_trans]

/-- Specialize the continuation at the initial face. In particular the
closed point is the one supplied to the original ticket. -/
theorem CarriesOpening.opened_sheet (c : CarriesOpening a r j m δ h σ₀ eu w P B)
    (rail : Polynomial S.A →+* E.A) (root : rail Polynomial.X = E.t)
    (hj : j.comp (algebraMap (Polynomial S.A) r.D) = rail)
    (face : (x.comp E.base).comp (rail.comp Polynomial.C) = x.comp a.base.toRingHom)
    (hδ : r.Over M.q δ) (base : x.comp a.base.toRingHom = σ₀.comp M.q) :
    ∃ e : Sol ((x.comp E.base).comp j) r.E, e.toRingHom = σ₀.comp δ ∧
      let z := sol (sail (h.path.map (compC j).continuous)) e
      ∃ hz, (F.push (ArithmeticSystem.toDigitRing n (B * P⁻¹)) w.toRingHom).comp
        a.read.toRingHom = RoomMarks.mark r z.toRingHom hz := by
  have at₀ := at_closed_point (E := E) a r rail root j hj x σ₀ δ face hδ base
  have zero := along_face (E := E) a r rail root j hj x face
  let t := issuedFace (A := r.D) σ₀ δ
  refine ⟨t.ofEq at₀.symm, rfl, ?_⟩
  dsimp only
  erw [← move_cast at₀ (h.path.map (compC j).continuous) t]
  exact c.initial at₀ zero

end
end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
