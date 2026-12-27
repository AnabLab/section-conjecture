import SectionConjecture.LogBound.GeneratingLine.EtaleSquare
import SectionConjecture.LogBound.MarkedCharts.EtaleComponent

/-!
# Lifting the moving base through the ordered chart

Choose the component of the zero fibre through the distinguished point.
Pull the moving chart back along this new base before taking its component.
The second choice then retains a whole section, including every function
pulled back from the original moving family.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open MarkedCharts Polynomial

variable {k E R T Ω : Type} [Field Ω] [Field k] [CommRing E] [CommRing R] [CommRing T]
    {g : ℕ} {f : MvPolynomial (Fin g) k →+* E}
    {p : E[X] →+* R} {q : R →+* E} {z : E →+* Ω}
    {j : R →+* T} {y : T →+* Ω}

/-- Horizontal base and moving neighbourhood after the ordering. -/
structure LiftedBase (f : MvPolynomial (Fin g) k →+* E)
    (p : E[X] →+* R) (q : R →+* E) (z : E →+* Ω)
    (j : R →+* T) (y : T →+* Ω) where
  B : Type
  [ring : CommRing B]
  [dom : IsDomain B]
  base : E →+* B
  base_etale : base.Etale
  chart : (base.comp f).Etale
  point : B →+* Ω
  lies : point.comp base = z
  S : Type
  [ringS : CommRing S]
  [domS : IsDomain S]
  param : B[X] →+* S
  etale : param.Etale
  zero : S →+* B
  fixed : zero.comp param = evalRingHom 0
  incl : T →+* S
  moved : incl.comp (j.comp p) = param.comp (mapRingHom base)
  section_eq : zero.comp (incl.comp j) = base.comp q
  lifted : point.comp (zero.comp incl) = y

attribute [instance] LiftedBase.ring LiftedBase.dom LiftedBase.ringS LiftedBase.domS

private theorem over_zero (hf : f.Etale) (hj : j.Etale)
    (hy : y.comp j = z.comp q) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B)
      (a : E →+* B) (e : T →+* B) (v : B →+* Ω),
      a.Etale ∧ e.comp j = a.comp q ∧ v.comp a = z ∧ v.comp e = y := by
  obtain ⟨U, _, b, r, w, hb, hr, hw, hw'⟩ := etale_at_square j hj q y z hy
  have h : (algebraMap k (MvPolynomial (Fin g) k)).Smooth :=
    RingHom.smooth_algebraMap.mpr inferInstance
  have sm := (h.comp ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp hf).2).comp
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp hb).2
  obtain ⟨I, v, hI, hi, hv⟩ := domain_component _ sm w
  let i := Ideal.Quotient.mk I
  refine ⟨_, _, hI, i.comp b, i.comp r, v, RingHom.Etale.stableUnderComposition _ _ hb hi,
    ?_, ?_, ?_⟩
  · rw [RingHom.comp_assoc, hr, RingHom.comp_assoc]
  · rw [← RingHom.comp_assoc, show v.comp i = w from hv, hw]
  · rw [← RingHom.comp_assoc, show v.comp i = w from hv, hw']

/-- Lift an étale ordering through a specified point of the zero fibre.
The base is allowed to change by an étale map. Both new algebras are
domains and all the displayed maps are over the original spread. -/
theorem lift_moving (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (hj : j.Etale) (hy : y.comp j = z.comp q) :
    Nonempty (LiftedBase f p q z j y) := by
  obtain ⟨B, _, _, a, e, v, ha, he, hv, hv'⟩ := over_zero hf hj hy
  have hm : e.comp (j.comp p) = (evalRingHom 0).comp (mapRingHom a) := by
    rw [← RingHom.comp_assoc, he, RingHom.comp_assoc, hq]
    ext r
    · simp
    · simp
  obtain ⟨U, _, b, r, w, hb, hr, hw, hw'⟩ := etale_at_square (j.comp p)
    (RingHom.Etale.stableUnderComposition _ _ hp hj) (mapRingHom a) e (evalRingHom 0) hm
  have haf := RingHom.Etale.stableUnderComposition _ _ hf ha
  obtain ⟨I, s, hI, hi, hs, hs'⟩ := domain_neighbourhood (a.comp f) haf b hb w hw
  let i := Ideal.Quotient.mk I
  have se : s.comp (i.comp r) = e := by
    rw [← RingHom.comp_assoc, show s.comp i = w from hs, hw']
  refine ⟨⟨B, a, ha, haf, v, hv, U ⧸ I, i.comp b, hi, s, hs', i.comp r, ?_, ?_, ?_⟩⟩
  · rw [RingHom.comp_assoc, hr, RingHom.comp_assoc]
  · rw [← RingHom.comp_assoc, se, he]
  · rw [se, hv']

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
