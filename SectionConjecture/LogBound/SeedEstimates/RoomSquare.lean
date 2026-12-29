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

private theorem transport_square {R T : Type} [CommRing R] [CommRing T]
    [Algebra R T] [Algebra.Etale R T] [Module.Finite R T]
    [ConnectedSpace (PrimeSpectrum R)] {a b c d : R →+* ℂ}
    (p : Tangent.Route a b) (q : Tangent.Route b d)
    (f : Tangent.Route a c) (g : Tangent.Route c d)
    (e : p.trans q = f.trans g) (s : Sol a T) :
    sol q (sol p s) = sol g (sol f s) := by
  have h := congrArg (fun u : Tangent.Route a d => sol (A := T) u) e
  rw [sol_trans, sol_trans] at h
  exact DFunLike.congr_fun h s

section

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    [Current] [ConnectedSpace (PrimeSpectrum W)]
    {a b : Ray E.A} {u v : W →+* ℂ} {x y : R →+* ℂ}
    {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
    {c : A} {e : ℕ+} {F : Torsor C.B G}

private theorem project_sheet (r : Room c F e) [ConnectedSpace (PrimeSpectrum r.D)]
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
    (p : _root_.Path (x.comp (E.base.comp i)) (u.comp (E.loc.comp i)))
    (hp : ∀ t, (h.path t).comp i = p t) (q : Tangent.Route x y)
    (s : Sol (x.comp (E.base.comp i)) r.E) (g : H) (w : Sol u' T)
    (start : let z := sol (sail p) s
      ∃ hs, (T.push g w.toRingHom).comp read = RoomMarks.mark r z.toRingHom hs) :
    let z := sol (sail (k.path.map (compC i).continuous))
      (sol (send (E.base.comp i) rfl rfl q) s)
    ∃ ht, (T.push g (sol (send m eu ev (E.up h k q)) w).toRingHom).comp read =
      RoomMarks.mark r z.toRingHom ht := by
  obtain ⟨hs, first⟩ := start
  have open_eq := project_opening i h k (x₀ := x.comp (E.base.comp i)) rfl p hp q
  have ends := transport_square _ _ _ _ open_eq s
  have tr := projected_frame r full hr rail root i hi m line read cover base coord eu ev
    (E.up h k q) (T.pushSol g w) (sol (sail p) s) hs first
  dsimp only at tr
  rw [ends] at tr
  let Q := send m eu ev (E.up h k q)
  have move : sol Q (T.pushSol g w) = T.pushSol g (sol Q w) :=
    sol_comp Q w (T.act g⁻¹).toAlgHom
  obtain ⟨ht, readout⟩ := tr
  rw [move, Torsor.pushSol_toRingHom] at readout
  exact ⟨ht, readout⟩

end

variable [Current] {A W : Type} [CommRing A] [CommRing W] {E : Edge A W}
    {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {D : PuncturedLineData A} {F : Torsor D.B (GL I (ZMod (2 ^ n)))}
    {S : Bottom} {M : MarkedChart S}
    (a : TableLevel M D F) (r : Room S.c M.F M.e)
    [ConnectedSpace (PrimeSpectrum r.D)] [ConnectedSpace (PrimeSpectrum D.B)]
    {x y : A →+* ℂ} {u v : W →+* ℂ} {a₀ a₁ : Ray E.A}
    (h : E.Runs a₀ x u) (k : E.Runs a₁ y v)

local notation "red" => ArithmeticSystem.toDigitRing n

omit [Current] in
private theorem tip_square {u' v' : D.B →+* ℂ} {b c : r.D →+* ℂ}
    (p : _root_.Path b c) (s t : Sol b r.E) (Q : Tangent.Route u' v')
    (w : Sol u' F.A) (w' : Sol v' F.A) (P Z A₀ A₁ B₀ B₁ : GL I ℤ_[2])
    (square : Z * A₀ = A₁ * P)
    (frame : F.push (red Z) (sol Q w).toRingHom = w'.toRingHom)
    (start : let z := sol (sail p) s
      ∃ hz, (F.push (red (B₀ * A₀⁻¹)) (sol Q w).toRingHom).comp a.read.toRingHom =
        RoomMarks.mark r z.toRingHom hz)
    (last : let z := sol (sail p) t
      ∃ hz, (F.push (red (B₁ * A₁⁻¹)) w'.toRingHom).comp a.read.toRingHom =
        RoomMarks.mark r z.toRingHom hz)
    (L : M.G) (τ : r.E →ₐ[r.D] r.E) (η : r.M →+* r.M)
    (extend : ∀ z, η (algebraMap r.E r.M z) = algebraMap r.E r.M (τ z))
    (take : ∀ f : M.F, η (r.take f) = r.take (M.F.act L⁻¹ f))
    (closed : s.comp τ = t) :
    red B₁ * red P = a.deck.symm L * red B₀ := by
  obtain ⟨ht, carried⟩ := start
  obtain ⟨he, finish⟩ := last
  apply a.rooted_square (sol Q w) (red P) (red Z)
    (red A₀) (red A₁) (red B₀) (red B₁) L (by rw [← map_mul, square, map_mul])
  rw [frame, ← map_inv, ← map_inv, ← map_mul, ← map_mul, carried, finish]
  exact RoomMarks.deck_after_sail r L τ η extend take p
    _ _ closed ht he

set_option maxHeartbeats 400000 in
/-- At full level the leaf commutes with transport. The deck on the
limiting side must relate the two specified central solutions on this
route, before opening the final ray. -/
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
  let := E.conn
  have sheet := project_sheet r full hr rail root j hj F m a.line a.read.toRingHom a.on_line
    base coord eu ev h k (h.path.map (compC j).continuous) (fun _ => rfl) q s
    (red (B₀ * A₀⁻¹)) w first
  exact tip_square a r (k.path.map (compC j).continuous)
    (sol (send (E.base.comp j) rfl rfl q) s) t (send m eu ev (E.up h k q)) w w'
    P Z A₀ A₁ B₀ B₁ square frame sheet last L τ η extend take closed

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
