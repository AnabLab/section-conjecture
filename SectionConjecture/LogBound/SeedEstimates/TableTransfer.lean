import SectionConjecture.LogBound.SeedEstimates.OpeningRail

/-!
# Read one issued frame at every stationary landing

Trmark 194–212, 370–395. The frame B at the opening precedes
all choices of the measured embedding, passive path and second ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open Matrix OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems EtalePathAction
open HodgeBounds PuiseuxBounds MarkedCharts TraceCharts

local instance tableTransferDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {A W : Type} [CommRing A] [CommRing W] {E : Edge A W}
    {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {D : PuncturedLineData A} {F : Torsor D.B (GL I (ZMod (2 ^ n)))}
    {S : Bottom} {M : MarkedChart S}
    (a : TableLevel M D F) (r : Room S.c M.F M.e) [ConnectedSpace (PrimeSpectrum r.D)]
    [ConnectedSpace (PrimeSpectrum D.B)]
    (rail : Polynomial S.A →+* E.A) (root : rail Polynomial.X = E.t)
    (j : r.D →+* E.A) (hj : j.comp (algebraMap (Polynomial S.A) r.D) = rail)

/-- Fix a level frame and a corrected opening before observing the
embedding. Transport of the face and of the open frame must agree
for every measured continuation and its actual final ray. -/
def CarriesOpening (m : D.B →+* W) (δ : r.E →+* qbar)
    {u : W →+* ℂ} {x : A →+* ℂ}
    {a₀ : Ray E.A} (h : E.Runs a₀ x u)
    (σ₀ : qbar →+* ℂ)
    {x' : D.B →+* ℂ} (eu : u.comp m = x')
    (w : Sol x' F.A) (P B : GL I ℤ_[2]) : Prop :=
  ∀ (φ : ℂ →+* ℂ) (σ : qbar →+* ℂ), φ.comp σ₀ = σ →
      ∀ {y z : A →+* ℂ} (moved : φ.comp x = z)
        (θ : _root_.Path z y)
        (l : _root_.Path ((σ.comp δ).comp (algebraMap r.D r.E)) ((y.comp E.base).comp j)),
      (∀ t, (l t).comp (algebraMap (Polynomial S.A) r.D) =
        Polynomial.eval₂RingHom ((θ t).comp a.base.toRingHom) 0) →
      ∀ {v : W →+* ℂ} {b : Ray E.A} (k : E.Runs b y v)
        {y' : D.B →+* ℂ} (ev : v.comp m = y'),
        let q := send m eu ev (E.up h k ((via φ moved).trans (sail θ)))
        let t := sol (sail (l.trans (k.path.map (compC j).continuous)))
          (issuedFace (A := r.D) σ δ)
        ∃ ht, (F.push (ArithmeticSystem.toDigitRing n (B * P⁻¹))
          (sol q w).toRingHom).comp a.read.toRingHom = RoomMarks.mark r t.toRingHom ht

include root hj in
/-- Compare at the fitted level of the actual table, without choosing
a new lift of the frame at each measured landing. -/
theorem table_transfer (full : FullRoom r) (hr : Reads r)
    (cusp : S.c ∈ S.C.holes)
    (m : D.B →+* W)
    (base : ∀ b, m (a.line (algebraMap S.A S.C.B b)) = E.loc (rail (Polynomial.C b)))
    (coord : m (a.line S.C.w) = E.loc (rail (Polynomial.C S.c + Polynomial.X ^ M.e.val)))
    (face : ∀ x : A →+* ℂ, (x.comp E.base).comp (rail.comp Polynomial.C) = x.comp a.base.toRingHom)
    (δ : r.E →+* qbar) (hδ : r.Over M.q δ)
    {u : W →+* ℂ} {x : A →+* ℂ}
    {a₀ : Ray E.A} (h : E.Runs a₀ x u)
    (σ₀ : qbar →+* ℂ) (start : x.comp a.base.toRingHom = σ₀.comp M.q)
    {x' : D.B →+* ℂ} (eu : u.comp m = x')
    (w : Sol x' F.A) (P : GL I ℤ_[2]) :
    ∃ B : GL I ℤ_[2], CarriesOpening a r j m δ h σ₀ eu w P B := by
  let := E.conn
  have at₀ := at_closed_point a r rail root j hj x σ₀ δ (face x) hδ start
  let p := (h.path.map (compC j).continuous).cast at₀.symm rfl
  let s := sol (sail p) (issuedFace (A := r.D) σ₀ δ)
  obtain ⟨B, hs, first⟩ := initial_frame a r rail root j hj cusp m base coord u eu s w P
  refine ⟨B, ?_⟩
  unfold CarriesOpening
  intro φ σ ext y z moved θ l hl v b k y' ev
  have at₁ : z.comp a.base.toRingHom = σ.comp M.q := by
    rw [← moved, RingHom.comp_assoc, start, ← RingHom.comp_assoc, ext]
  refine closed_transfer r full hr rail root j hj F m a.line a.read.toRingHom
    a.on_line base coord eu ev h k δ σ₀ σ at₀
    (at_closed_point a r rail root j hj z σ δ (face z) hδ at₁)
    p (fun _ => rfl) φ moved ext θ l (fun t => ?_)
    (ArithmeticSystem.toDigitRing n (B * P⁻¹)) w ⟨hs, first⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers (shade S.C S.c M.e))
  exact (along_face a r rail root j hj (θ t) (face _)).trans (hl t).symm

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
