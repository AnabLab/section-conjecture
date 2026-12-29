import SectionConjecture.LogBound.SeedEstimates.AlgebraicCap
import SectionConjecture.LogBound.SeedEstimates.FaceTransfer
import SectionConjecture.LogBound.SeedEstimates.RoomTicket

/-!
# The same marked frame after the return and displacement

Trmark 194–212, 370–395 and 426–433. The initial change of frame is
fixed at the opening of the closed sheet. Transport this frame to the
stationary end, retaining the original point and the chosen embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport.PeriodCalibration HodgeBounds PuiseuxBounds
open TraceCharts EtalePathAction

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    [Current] [ConnectedSpace (PrimeSpectrum W)]
    {a b : Ray E.A} {u v : W →+* ℂ} {x y z : R →+* ℂ}
    {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
    {c : A} {e : ℕ+} {F : Torsor C.B G}

/-- The same full change of frame reads the prescribed ticket at the
stationary end, including the passive path on the face. -/
theorem closed_transfer (r : Room c F e) [ConnectedSpace (PrimeSpectrum r.D)]
    (full : FullRoom r) (hr : Reads r)
    (rail : Polynomial A →+* E.A) (root : rail Polynomial.X = E.t)
    (i : r.D →+* E.A) (hi : i.comp (algebraMap (Polynomial A) r.D) = rail)
    {B H : Type} [CommRing B] [Group H] [ConnectedSpace (PrimeSpectrum B)]
    (T : Torsor B H) (m : B →+* W) (line : C.B →+* B) (read : F →+* T)
    (cover : read.comp (algebraMap C.B F) = (algebraMap B T).comp line)
    (base : ∀ a, m (line (algebraMap A C.B a)) = E.loc (rail (Polynomial.C a)))
    (coord : m (line C.w) = E.loc (rail (Polynomial.C c + Polynomial.X ^ e.val)))
    {u' v' : B →+* ℂ} (eu : u.comp m = u') (ev : v.comp m = v')
    (h : E.Runs a x u) (k : E.Runs b y v)
    (δ : r.E →+* qbar) (σ₀ σ : qbar →+* ℂ)
    (at₀ : (x.comp E.base).comp i = (σ₀.comp δ).comp (algebraMap r.D r.E))
    (at₁ : (z.comp E.base).comp i = (σ.comp δ).comp (algebraMap r.D r.E))
    (p : _root_.Path ((σ₀.comp δ).comp (algebraMap r.D r.E)) (u.comp (E.loc.comp i)))
    (hp : ∀ t, (h.path t).comp i = p t)
    (φ : ℂ →+* ℂ) (moved : φ.comp x = z) (ext : φ.comp σ₀ = σ)
    (θ : _root_.Path z y)
    (l : _root_.Path ((σ.comp δ).comp (algebraMap r.D r.E)) ((y.comp E.base).comp i))
    (hl : ∀ t, (θ t).comp (E.base.comp i) = l t)
    (g : H) (w : Sol u' T)
    (start : let s := sol (sail p) (issuedFace (A := r.D) σ₀ δ)
      ∃ hs, (T.push g w.toRingHom).comp read = RoomMarks.mark r s.toRingHom hs) :
    let q := send m eu ev (E.up h k ((via φ moved).trans (sail θ)))
    let t := sol (sail (l.trans (k.path.map (compC i).continuous)))
      (issuedFace (A := r.D) σ δ)
    ∃ ht, (T.push g (sol q w).toRingHom).comp read = RoomMarks.mark r t.toRingHom ht := by
  obtain ⟨hs, first⟩ := start
  have pin : φ.comp (σ₀.comp δ) = σ.comp δ := by rw [← RingHom.comp_assoc, ext]
  have ends := carried_sail i h k at₀ at₁ p hp φ moved θ l hl
    (issuedFace (A := r.D) σ₀ δ) (issuedFace (A := r.D) σ δ) pin
  have tr := projected_frame r full hr rail root i hi m line read cover base coord eu ev
    (E.up h k ((via φ moved).trans (sail θ))) (T.pushSol g w)
    (sol (sail p) (issuedFace (A := r.D) σ₀ δ)) hs first
  dsimp only at tr
  rw [ends] at tr
  intro q t
  have move : sol q (T.pushSol g w) = T.pushSol g (sol q w) :=
    sol_comp q w (T.act g⁻¹).toAlgHom
  obtain ⟨ht, readout⟩ := tr
  rw [move, Torsor.pushSol_toRingHom] at readout
  exact ⟨ht, readout⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
