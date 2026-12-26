import SectionConjecture.LogBound.LegendreBlock.Moving
import SectionConjecture.LogBound.MarkedCharts.EtaleComponent

/-!
# The domain neighbourhood for the moving Legendre sections

Keep the component through the zero section. Localize first at the
Legendre denominators and then at the differences of the sections.
Both opens retain the whole spread at zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Sections

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open PeriodFlags TorusCharts.GenericData MarkedCharts Polynomial

variable {F Ω K A J B N : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K] [Algebra K Ω] [CommRing A] [CommRing B] [CommRing N]
    {h d r : ℕ} {S : FlagData F h}
    {T : FrameData S d r} {σ : F →+* Ω} {xb : J → Ω}
    {ρ : A →+* K} {base : A →+* B}
    {e : B →+* markingField K (entries T σ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J (Index h)) A)}
    (v : Reading ρ (entries T σ xb) base e τ)
    (sub : lineTests (listed h d r J A) 1 ⊆ τ)

/-- The moving line on a domain, with the original coordinate lifts
carried through the component and both localizations. -/
theorem domain_line {k : Type} [Field k] {g : ℕ} [IsDomain B]
    (a : MvPolynomial (Fin g) k →+* B) (ha : a.Etale)
    (p : B[X] →+* N) (hp : p.Etale) (q : N →+* B) (hq : q.comp p = evalRingHom 0)
    (Y : Fin h → N) (eq : ∀ i, q (Y i) = coord v i) :
    ∃ (R : Type) (_ : CommRing R) (ι : N →+* R) (ev : R →+* B) (Q : PuncturedLineData R),
      IsDomain R ∧ (ι.comp p).Etale ∧ ev.comp ι = q ∧ ev.comp (ι.comp p) = evalRingHom 0 ∧
      ev '' (Q.holes : Set R) = (line v sub).holes ∧ Holes Q (ι ∘ Y) := by
  obtain ⟨P, q', hd, he, heq, _⟩ := domain_neighbourhood a ha p hp q hq
  let π := Ideal.Quotient.mk P
  let Y' := π ∘ Y
  have eq' (i : Fin h) : q' (Y' i) = coord v i :=
    (RingHom.congr_fun heq (Y i)).trans (eq i)
  have hunit := map_product q' Y' eq' (holes v sub)
  have : IsDomain (Ring Y') :=
    IsLocalization.Away.isDomain _ (show product Y' ≠ 0 from
      fun hz => hunit.ne_zero (by rw [hz, map_zero]))
  obtain ⟨L, _, _, hL⟩ := moving v sub q' Y' eq'
  let ι := L.ι.comp ((inc Y').comp π)
  have hι : L.ev.comp ι = q := RingHom.ext fun y =>
    (L.ev_ι (inc Y' (π y))).trans ((read_inc q' Y' eq' (holes v sub) (π y)).trans
      (RingHom.congr_fun heq y))
  exact ⟨L.R, inferInstance, ι, L.ev, L.line, L.isDomain, L.etale (etale Y' he), hι,
    by rw [← RingHom.comp_assoc, hι, hq], L.ev_holes, hL⟩

end
end SectionConjecture.LogBound.LegendreBlock.Sections
