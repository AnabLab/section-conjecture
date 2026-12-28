import SectionConjecture.LogBound.SeedEstimates.DeskAlternatives
import SectionConjecture.LogBound.TorusCharts.SeparatedCentre

/-!
# Choose one separated centre after registering all the desk opens

The other systems keep their original polynomial tests in the first
summand. The second summand contains only a finite set of values.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSelection

open SAV AV Vertical TorusCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open SeedEstimates.CircleSeed.GeometricTree.Ordinary
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {K Ω : Type} [Field K] [CharZero K]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

set_option maxHeartbeats 400000 in
/-- Each generic embedding is preserved on the whole desk. Consequently
the level overlap and the ground-field test use the same centre for all
the alternatives, regardless of which copy the retained place selects. -/
theorem Setup.desk_spread (e : Setup l) (a : U.At 0)
    (one : ∀ i, evaluate a.χ (U.t.values 0) (U.z i) = 1)
    {I : Type} [Finite I] {F : I → IntermediateField ℚ ℂ} (D : ∀ i, Desk (F i))
    (τ : I → K →+* ℂ) (alg : ∀ i, letI := (τ i).toAlgebra; ∀ z : F i, IsAlgebraic K z.val)
    (S : ∀ i, Set (D i).A) (fin : ∀ i, (S i).Finite)
    {J : Type} [Finite J] (x₀ : J → Ω)
    (tests : Set (MvPolynomial J (MvPolynomial (Fin f.π.a) U.C.R))) (ht : tests.Finite) :
    ∃ s : Set Ω, s.Finite ∧
      let x : J ⊕ s → Ω := Sum.elim x₀ Subtype.val
      let checks : Set (MvPolynomial (J ⊕ s) (MvPolynomial (Fin f.π.a) U.C.R)) :=
        rename Sum.inl '' tests ∪ Set.range (fun z : s => MvPolynomial.X (.inr z))
      let L := markingField K x
      ∀ i₀, ∃ (B : Centre U (2 * p) K L)
        (_ : GenericData.Reading (algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K)
          x (baseMap x B) B.M.e checks),
        B.T ≠ 0 ∧ IsUnit ((B.chart.y i₀).val - 1) ∧
        Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
        ∀ i, ∃ (j : L →+* ℂ) (ι : (D i).A →+* B.ring),
          (∀ r : K, j (algebraMap K L r) = τ i r) ∧
          (∀ z, j (B.M.e (ι z)) = ((D i).val z).val) ∧
          ∀ z ∈ S i, z ≠ 0 → IsUnit (ι z) := by
  choose j σ base read using fun i => DeskList.lift_place (Ω := Ω) (τ i) (F i) (alg i)
  obtain ⟨s, fs, use⟩ := DeskList.simultaneous D σ S fin
  letI : Finite s := fs.to_subtype
  refine ⟨s, fs, ?_⟩
  intro x checks L i₀
  have small : checks.Finite := (ht.image _).union (Set.finite_range _)
  obtain ⟨B, v, ne, unit, hf, card, _⟩ :=
    e.separated_spread (K := K) x checks a one (fun i => Algebra.IsAlgebraic.isAlgebraic (x i)) small i₀
  let q : ℚ →+* B.ring := (baseMap x B).comp
    ((algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)).comp (algebraMap ℚ k))
  obtain ⟨ι, eq, units⟩ := use q v (fun z hz =>
    ⟨.inr ⟨z, hz⟩, rfl, Or.inr ⟨⟨z, hz⟩, rfl⟩⟩)
  refine ⟨B, v, ne, unit, hf, card, fun i =>
    ⟨(j i).comp L.val.toRingHom, ι i, base i, ?_, units i⟩⟩
  intro z
  exact (congrArg (j i) (eq i z)).trans (read i _)

end SectionConjecture.LogBound.TorusSelection
