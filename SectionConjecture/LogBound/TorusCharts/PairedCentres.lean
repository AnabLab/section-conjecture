import SectionConjecture.LogBound.JointPlan.Centres.PairingPlaces
import SectionConjecture.LogBound.TorusCharts.PairedPullback
import SectionConjecture.LogBound.TorusCharts.CentredSpread

/-!
# Paired representatives on the chosen marking cover

For trmark 119–160 take the translated common argument and the origin
on the entire pullback in the same row. The original common index
enumerates both full fibres at infinity as required by trsync 179–186.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre

noncomputable section

open AV Vertical MvPolynomial JointPlan.Centres

variable {k : Type} [Field k] [IsAlgClosed k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] (B : Centre U N K L)
  {O : OriginChart G} {s : V.family.Normalized O} (P : B.chart.Pullback s)

/-- The hypotheses on the algebra of the paired frame hold on the entire
translated marking cover, including when it has several components. -/
theorem cover_properties :
    Module.Free (Localization.Away P.d) (P.Cover B.ring) ∧
    Module.Finite (Localization.Away P.d) (P.Cover B.ring) ∧
    Algebra.Etale (Localization.Away P.d) (P.Cover B.ring) ∧
    Nontrivial (P.Cover B.ring) := by
  let : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  let : IsDomain B.ring := B.M.domain
  exact ⟨P.free B.ring, P.finite B.ring, P.etale B.ring, P.nontrivial_cover B.ring⟩

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] {F : Type} [Field F] [CharZero F]

/-- At every prescribed place, the original common index runs exactly once
over the common lifts on the spread and exactly once over the lifts of the
torsion centre. Both lists evaluate the functions of the translated cover.
The choice here is unrestricted by any rank condition. -/
theorem exists_paired_lifts (b : ℕ → Localization.Away P.d →+* k)
    (ι : F →+* k) (σ : ℕ → F →+* ℂ) :
    ∃ (Q : LiftPairing (S := Localization.Away P.d) (P.Cover B.ring) k)
      (v : ℕ → k →+* ℂ)
      (c : ∀ i, Q.Γ i ≃ Sol ((b i).comp P.ψ.toRingHom) B.ring)
      (t : ∀ i, Q.Γ i ≃ B.Fibre),
      Q.common = b ∧ Q.arc = (fun _ => P.zeroPoint) ∧
      (∀ i, (v i).comp ι = σ i) ∧
      ∀ i (x : Q.Γ i) (f : B.ring),
        x.map (v i) (P.fromSpread B.ring f) = v i (c i x f) ∧
        (Q.pair i x).map (v i) (P.fromSpread B.ring f) = v i (t i x f) := by
  let : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  obtain ⟨⟨c, a, e⟩, v, hc, ha, hv⟩ := exists_pairing_at_places (E := B.ring)
    (fun i => (b i).comp P.ψ.toRingHom) (fun _ => B.chart.centre.toRingHom) ι σ
  change c = _ at hc
  change a = _ at ha
  subst c a
  exact ⟨P.pairAtOrigin B.ring b e, v, fun i => P.fibreAt B.ring (b i),
    fun i => (P.fibreAt B.ring (b i)).trans (e i), rfl, rfl, hv,
    fun i => P.pairAtOrigin_values B.ring b e (v i) i⟩

end
end SectionConjecture.LogBound.TorusCharts.Centre
