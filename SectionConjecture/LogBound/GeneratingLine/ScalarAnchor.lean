import SectionConjecture.LogBound.GeneratingLine.TupleCentre

/-!
# The original scalar embedding on a marking spread

Trperiod 1092–1157 and trmark 95–119. The extension used for
the generic desk reads constants on the chart of the first spread
through the prescribed embedding of the ground field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.Centre

open SAV OAI.NumberTheory.Transcendence
open Vertical AV MvPolynomial

variable {k : Type} [Field k] {G : AbVar k} {g N : ℕ} {V : Universal G g}
    {U : ScalarOpen V.family} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra k K]
    [IsScalarTower k (MvPolynomial (Fin g) U.C.R) K] {L : IntermediateField K Ω}

theorem generic_constants (B : Centre U N K L) (τ : Ω →+* ℂ)
    {e : K →+* ℂ} {σ : k →+* ℂ}
    (ext : τ.comp (algebraMap K Ω) = e)
    (he : ∀ a : k, e (algebraMap k K a) = σ a) (a : k) :
    (τ.comp B.M.genericPoint) (B.spreadChart (C a)) = σ a := by
  rw [B.spreadChart_scalar, RingHom.comp_apply _ _ (C a), eval₂Hom_C,
    ← RingHom.comp_apply, RingHom.comp_assoc, B.M.generic_scalar, ← RingHom.comp_assoc,
    ext, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, he]

end SectionConjecture.LogBound.TorusCharts.Centre
