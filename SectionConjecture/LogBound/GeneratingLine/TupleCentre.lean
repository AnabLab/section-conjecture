import SectionConjecture.LogBound.GeneratingLine.OrderCentre
import SectionConjecture.LogBound.GeneratingLine.RebaseOrder
import SectionConjecture.LogBound.GeneratingLine.OrderedTuple
import SectionConjecture.LogBound.TorusCharts.SpreadLine

/-!
# The replacements of all tuple origins on one scalar spread

Trmark 95–119, 155–186. Start from the generic point of the first
spread in the complex numbers. Adjoin the orderings before choosing
the final torsion point. All replacement families then use the very
ring in which we will interpolate the vertices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.Centre

open SAV OAI.NumberTheory.Transcendence
open Vertical AV MvPolynomial

variable {k : Type} [Field k] {G : AbVar k} {g N : ℕ} {V : Universal G g}
    {U : ScalarOpen V.family} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] {L : IntermediateField K Ω}

/-- These polynomial coordinates come from the original open, independently
of the choice of the torsion point or subsequent denominator. -/
theorem spreadChart_scalar (B : Centre U N K L) :
    B.spreadChart = B.M.scalar.comp (eval₂Hom (algebraMap k (MvPolynomial (Fin g) U.C.R)) U.z) := by
  rw [Spread.Model.scalar, RingHom.comp_assoc, comp_eval₂Hom, ← IsScalarTower.algebraMap_eq]
  rfl

end SectionConjecture.LogBound.TorusCharts.Centre

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TupleOrigin

open SAV OAI.NumberTheory.Transcendence
open Vertical AV TorusCharts MvPolynomial
open scoped Polynomial

variable {k : Type} [Field k] {G : AbVar k} {g N N₀ : ℕ} {V : Universal G g}
    {U : ScalarOpen V.family} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra K ℂ]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] {L₀ : IntermediateField K Ω}
    (B : Centre U N₀ K L₀) (τ : Ω →+* ℂ)
    {R J : Type} [CommRing R] {p : B.ring[X] →+* R} {q : R →+* B.ring}
    (o : J → TupleOrigin B.spreadChart p q (τ.comp B.M.genericPoint))

/-- All comparisons have one common restriction to the first spread. -/
abbrev Comparisons {L : IntermediateField K ℂ} (H : Centre U N K L) :=
  OrderMaps B.M.scalar (τ.comp B.M.genericPoint)
    (fun j => (o j).base.base) (fun j => (o j).base.point) H.M.scalar H.M.genericPoint

variable {B τ o} {L : IntermediateField K ℂ} {H : Centre U N K L}

/-- Use the same point and same scalar map, including the fixed order
of every tuple. In particular `(onCentre m j).B` is `H.ring`. -/
abbrev onCentre (m : Comparisons B τ o H) (j : J) : (o j).Lift :=
  letI := H.M.domain
  (o j).base.rebase (m.lift j) B.spreadChart_etale m.incl m.etale (m.under j)
    H.M.genericPoint (m.lift_point j)

theorem onCentre_chart (m : Comparisons B τ o H) (j : J) :
    (onCentre m j).base.comp B.spreadChart = H.spreadChart := by
  change m.incl.comp B.spreadChart = H.spreadChart
  refine (congrArg m.incl.comp B.spreadChart_scalar).trans ?_
  rw [H.spreadChart_scalar, ← RingHom.comp_assoc, m.base]

variable (B τ o) [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [CharZero K] [IsFractionRing (MvPolynomial (Fin g) U.C.R) K] [Finite J]

/-- We can choose additional tests in the enlarged field after
ordering the tuples, before selecting the final centre. -/
theorem common_centre {P : V.family.B k} (regular : U.At P) (hN : 0 < N)
    (extendsK : τ.comp (algebraMap K Ω) = algebraMap K ℂ) :
    ∃ L : IntermediateField K ℂ, FiniteDimensional K L ∧
      ∀ t : Set L, t.Finite → ∃ H : Centre U N K L,
        Nonempty (Comparisons B τ o H) ∧
        t ⊆ Set.range H.M.e ∧ (∀ y ∈ t, y ≠ 0 → ∃ u : H.ringˣ, H.M.e u = y) ∧
        Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L := by
  apply order_centre B.M.scalar (τ.comp B.M.genericPoint)
    (fun j => (o j).base.base) (fun j => (o j).base.point) regular hN B.M.scalar_etale
    _ (fun j => (o j).base.base_etale) (fun j => (o j).base.lies)
  rw [RingHom.comp_assoc, B.M.generic_scalar, ← RingHom.comp_assoc, extendsK]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TupleOrigin
