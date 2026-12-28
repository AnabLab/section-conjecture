import SectionConjecture.LogBound.TorusCharts.PairedCentres
import OAI.NumberTheory.Transcendence.Curves.SolMaps

/-!
# Complex reference fibre of the translated marking cover

Trmark 93–160. A tag on the original torsion fibre must specify the
very same marked point at the start of the translated complex sheet.
Preserve the evaluation map on the full spread, before restricting it
to the rational chart or choosing the passive increments.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.Centre

open SAV OAI.NumberTheory.Transcendence
open AV Vertical MvPolynomial

variable {k : Type} [Field k] [IsAlgClosed k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L] (B : Centre U N K L)
  {O : OriginChart G} {s : V.family.Normalized O} (P : B.chart.Pullback s)

/-- The whole complex reference fibre is indexed by the original lifts,
with the value of every regular function specified at each lift. -/
theorem reference_fibre (σ : k →+* ℂ) :
    let o : Sol (algebraMap ℤ ℂ) (Localization.Away P.d) :=
      ⟨σ.comp P.zeroPoint, fun _ => by simp⟩
    ∃ e : B.Fibre ≃ {y : Sol (algebraMap ℤ ℂ) (P.Cover B.ring) //
        y.restrict (Localization.Away P.d) = o},
      ∀ x, (e x).val.toRingHom.comp (P.fromSpread B.ring) = σ.comp x.toRingHom := by
  intro o
  obtain ⟨free, finite, etale, _⟩ := B.cover_properties P
  let e := P.fibreEquiv B.ring
  let v := JointPlan.Centres.liftsAt (E := P.Cover B.ring) P.zeroPoint σ
  refine ⟨e.symm.trans (v.trans (Sol.restrictFiberEquiv (P.Cover B.ring) o).symm), ?_⟩
  intro x
  apply RingHom.ext
  intro a
  change σ (e (e.symm x) a) = σ (x a)
  rw [Equiv.apply_symm_apply]

end SectionConjecture.LogBound.TorusCharts.Centre
