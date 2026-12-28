import SectionConjecture.LogBound.GeneratingLine.LiftedBase

/-!
# Pull an ordered family back to the common spread

Trmark 95–110 and 155–182. Once the order of the punctures is fixed,
a further base change must keep that order and the whole zero section.
Only the moving neighbourhood changes. The base of the new family
is definitionally the chosen spread, before taking any descent data.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.LiftedBase

open MarkedCharts Polynomial

variable {k E R T Ω : Type} [Field Ω] [Field k] [CommRing E] [CommRing R] [CommRing T]
    {g : ℕ} {f : MvPolynomial (Fin g) k →+* E}
    {p : E[X] →+* R} {q : R →+* E} {z : E →+* Ω}
    {j : R →+* T} {y : T →+* Ω}
    (L : LiftedBase f p q z j y) {B : Type} [CommRing B] [IsDomain B] (h : L.B →+* B)

/-- A neighbourhood of the entire new section inside the pullback
of the original moving chart. -/
structure Pullback where
  S : Type
  [ring : CommRing S]
  [dom : IsDomain S]
  param : B[X] →+* S
  etale : param.Etale
  zero : S →+* B
  fixed : zero.comp param = evalRingHom 0
  incl : L.S →+* S
  moved : incl.comp L.param = param.comp (mapRingHom h)
  section_eq : zero.comp incl = h.comp L.zero

attribute [instance] Pullback.ring Pullback.dom

/-- Take the component containing the section after the change of
base. This step does not require a choice of a point above the mark. -/
theorem pullback (chart : ((h.comp L.base).comp f).Etale) :
    Nonempty (Pullback L h) := by
  have square : (h.comp L.zero).comp L.param = (evalRingHom 0).comp (mapRingHom h) := by
    rw [RingHom.comp_assoc, L.fixed]
    ext r
    · simp
    · simp
  obtain ⟨U, _, b, r, w, hb, hr, hw, he⟩ :=
    etale_at_square L.param L.etale (mapRingHom h) (h.comp L.zero) (evalRingHom 0) square
  obtain ⟨I, s, hI, hi, hs, hz⟩ :=
    domain_neighbourhood ((h.comp L.base).comp f) chart b hb w hw
  let i := Ideal.Quotient.mk I
  refine ⟨⟨U ⧸ I, i.comp b, hi, s, hz, i.comp r, ?_, ?_⟩⟩
  · rw [RingHom.comp_assoc, hr, RingHom.comp_assoc]
  · rw [← RingHom.comp_assoc, show s.comp i = w from hs, he]

namespace Pullback

variable {L h} (D : Pullback L h)

omit [IsDomain B] in
theorem order (b : B →+* Ω) (hb : b.comp h = L.point) :
    b.comp (D.zero.comp (D.incl.comp L.incl)) = y := by
  rw [← RingHom.comp_assoc _ _ D.zero, D.section_eq, RingHom.comp_assoc, ← RingHom.comp_assoc _ _ b,
    hb, L.lifted]

/-- Supply the old order and its chosen point to the descent on the
new base. In particular the ring on which the vertices are requested
is exactly `B`. -/
def atPoint (hf : f.Etale) (a : E →+* B) (ha : a.Etale) (e : h.comp L.base = a)
    (b : B →+* Ω) (hb : b.comp h = L.point) : LiftedBase f p q z j y where
  B := B
  base := a
  base_etale := ha
  chart := RingHom.Etale.stableUnderComposition _ _ hf ha
  point := b
  lies := by rw [← e, ← RingHom.comp_assoc, hb, L.lies]
  S := D.S
  param := D.param
  etale := D.etale
  zero := D.zero
  fixed := D.fixed
  incl := D.incl.comp L.incl
  moved := by
    rw [← e, RingHom.comp_assoc, L.moved, ← RingHom.comp_assoc, D.moved, RingHom.comp_assoc]
    exact congrArg D.param.comp (by ext <;> simp)
  section_eq := by
    rw [RingHom.comp_assoc _ _ D.incl, ← RingHom.comp_assoc _ _ D.zero, D.section_eq,
      RingHom.comp_assoc, L.section_eq, ← RingHom.comp_assoc, e]
  lifted := D.order b hb

end Pullback

/-- The same base ring, scalar map and point can be used for every
member of a family. The moving neighbourhood retains the prescribed
ordering even when the comparison map `h` depends on that member. -/
def rebase (hf : f.Etale) (a : E →+* B) (ha : a.Etale) (e : h.comp L.base = a)
    (b : B →+* Ω) (hb : b.comp h = L.point) : LiftedBase f p q z j y :=
  let D := (L.pullback h (by rw [e]; exact RingHom.Etale.stableUnderComposition _ _ hf ha)).some
  D.atPoint hf a ha e b hb

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.LiftedBase
