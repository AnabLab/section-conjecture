import SectionConjecture.LogBound.SeedEstimates.CapTransport
import SectionConjecture.LogBound.TraceCharts.RoomMarks

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.RoomMarks

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

/-- On a path avoiding the peg, carrying the original frame agrees with
carrying the selected room point and then restricting to the frame. -/
theorem sail_mark {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
    {c : A} {F : Torsor C.B G} {e : ℕ+} (r : Room c F e)
    [ConnectedSpace (PrimeSpectrum r.D)] [ConnectedSpace (PrimeSpectrum C.B)]
    {x y : r.D →+* ℂ} {a b : C.B →+* ℂ} (p : _root_.Path x y) (q : _root_.Path a b)
    (s : Sol x r.E) (u : Sol a F.A)
    (base : ∀ t z, q t (algebraMap A C.B z) =
      p t (algebraMap (Polynomial A) r.D (Polynomial.C z)))
    (coord : ∀ t, q t C.w =
      p t (algebraMap (Polynomial A) r.D (Polynomial.C c + Polynomial.X ^ e.val)))
    (open_peg : ∀ t, p t (algebraMap (Polynomial A) r.D (notch C c)) ≠ 0)
    (hs : s r.peg ≠ 0) (first : u.toRingHom = mark r s.toRingHom hs) :
    ∃ h : EtalePathAction.sol (sail p) s r.peg ≠ 0,
      (EtalePathAction.sol (sail q) u).toRingHom =
        mark r (EtalePathAction.sol (sail p) s).toRingHom h := by
  obtain ⟨v, start, last, cont, along⟩ := SeedEstimates.RootedSweep.track_sail p s
  have peg (t) : v t r.peg ≠ 0 :=
    (along t (algebraMap (Polynomial A) r.D (notch C c))).trans_ne (open_peg t)
  have h : EtalePathAction.sol (sail p) s r.peg ≠ 0 := by
    have := peg 1
    rwa [last] at this
  have same {pt pt' : r.E →+* ℂ} (e : pt = pt') (h₁ : pt r.peg ≠ 0) (h₂ : pt' r.peg ≠ 0) :
      mark r pt h₁ = mark r pt' h₂ := by
    subst e
    rfl
  have proj (t) : (mark r (v t) (peg t)).comp (algebraMap C.B F) = q t := by
    refine C.hom_ext (fun z => ?_) ?_
    · rw [RingHom.comp_apply, mark_base, Room.rail, RingHom.comp_apply, along, base]
    · rw [RingHom.comp_apply, mark_line, Room.rail, RingHom.comp_apply, along, coord]
  have cont_mark (f : F) : Continuous fun t => mark r (v t) (peg t) f := by
    obtain ⟨n, k, hn⟩ := exists_mark_eq_div r f
    exact ((cont n).div ((cont r.peg).pow k) fun t => pow_ne_zero _ (peg t)).congr
      fun t => (hn _ _).symm
  have fin : mark r (v 1) (peg 1) = mark r (EtalePathAction.sol (sail p) s).toRingHom h :=
    same last _ _
  let tip : Sol b F.A := ⟨mark r (EtalePathAction.sol (sail p) s).toRingHom h, fun z => by
    rw [← fin, ← q.target]
    exact RingHom.congr_fun (proj 1) z⟩
  exact ⟨h, congrArg Sol.toRingHom (Transit.tracks q u tip (fun t => mark r (v t) (peg t))
    ((same start _ _).trans first.symm) fin cont_mark fun t z => RingHom.congr_fun (proj t) z)⟩

end SectionConjecture.LogBound.TraceCharts.RoomMarks
