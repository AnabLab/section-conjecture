import SectionConjecture.LogBound.TorusCharts.PolynomialLine
import SectionConjecture.LogBound.TorusCharts.SeparatedCentre

/-!
# Simultaneous tests for the individual scalar coordinates

For the per-coordinate pairs of trperiod 1098–1118 use the three
sections 0, 1 and the actual coordinate of the torus chart. The
constant 2 is available as auxiliary section since every coordinate
has value 1 at the initial point. The common spread includes the
separations for all coordinates before choosing the torsion centre.
-/

set_option autoImplicit false
noncomputable section

open SAV OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace SectionConjecture.LogBound.TorusCharts.ScalarOpen

open AV Vertical Vertical.Family Division MvPolynomial GenericData MarkedCharts
open scoped Classical

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {V : Family G n}
  (U : ScalarOpen V) (I : Type)

/-- One line per scalar coordinate. -/
def pairHoles (i : Fin (n + (model G).dim)) :
    Finset (MvPolynomial I (MvPolynomial (Fin n) U.C.R)) :=
  {0, 1, MvPolynomial.C (U.z i)}

/-- All these lines can use the same test list. -/
def pairTests : Set (MvPolynomial I (MvPolynomial (Fin n) U.C.R)) :=
  ⋃ i, lineTests (U.pairHoles I i) 2

theorem pairTests_finite : (U.pairTests I).Finite :=
  Set.finite_iUnion fun _ => lineTests_finite _ _

variable {U I} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {ρ : MvPolynomial (Fin n) U.C.R →+* K}
  {x : I → Ω} (inj : Function.Injective ρ)
  (a : U.At 0) (one : ∀ i, evaluate a.χ (U.t.values 0) (U.z i) = 1)

include inj one in
/-- None of the prescribed constants is generically equal to the coordinate. -/
theorem pair_generic [CharZero k] (i : Fin (n + (model G).dim)) :
    generic ρ x (MvPolynomial.C (U.z i)) ≠ 0 ∧ generic ρ x (MvPolynomial.C (U.z i)) ≠ 1 ∧
      generic ρ x (MvPolynomial.C (U.z i)) ≠ 2 := by
  let j := (algebraMap K Ω).comp ρ
  have hj : Function.Injective j := (algebraMap K Ω).injective.comp inj
  rw [generic, eval₂Hom_C]
  have hz : U.z i ≠ 0 := by
    intro h
    have h0 := one i
    rw [h, map_zero] at h0
    exact zero_ne_one h0
  have ht : U.z i ≠ 2 := by
    intro h
    have h2 := one i
    rw [h, map_ofNat] at h2
    norm_num at h2
  exact ⟨fun h => hz (hj (h.trans (map_zero j).symm)),
    fun h => U.coordinate_ne_one a i (hj (h.trans (map_one j).symm)),
    fun h => ht (hj (h.trans (map_ofNat j 2).symm))⟩

variable {B : Type} [CommRing B] {base : MvPolynomial (Fin n) U.C.R →+* B}
    {e : B →+* markingField K x}
    {tests : Set (MvPolynomial I (MvPolynomial (Fin n) U.C.R))}
    (v : GenericData.Reading ρ x base e tests)
    (sub : U.pairTests I ⊆ tests)

include inj one sub v in
/-- Recover all the coordinate lines on this particular reading, including
the unit separating the endpoints on the entire spread. -/
theorem pair_lines [CharZero k] [CharZero Ω] (i : Fin (n + (model G).dim)) :
    ∃ Q : PuncturedLineData B, Q.holes = {0, 1, base (U.z i)} ∧
      Q.aux = 2 ∧ IsUnit (base (U.z i)) ∧ IsUnit (base (U.z i) - 1) := by
  have hs : lineTests (U.pairHoles I i) 2 ⊆ tests :=
    fun _ h => sub (Set.mem_iUnion.mpr ⟨i, h⟩)
  obtain ⟨h0, h1, h2⟩ := pair_generic (x := x) inj a one i
  have ha : generic ρ x 2 ∉
      generic ρ x '' (U.pairHoles I i : Set (MvPolynomial I (MvPolynomial (Fin n) U.C.R))) := by
    rintro ⟨p, hp, he⟩
    simp only [pairHoles, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [map_ofNat] at he
      norm_num at he
    · rw [map_ofNat] at he
      norm_num at he
    · exact h2 (he.trans (map_ofNat _ 2))
  refine ⟨v.line _ _ ha hs, ?_, ?_, ?_, ?_⟩
  · change (U.pairHoles I i).image (eval₂Hom base v.coord) = _
    simp [pairHoles]
  · exact map_ofNat (eval₂Hom base v.coord) 2
  · have hm : MvPolynomial.C (U.z i) ∈ U.pairHoles I i := by simp [pairHoles]
    simpa using v.unit _ (hs (.inl (.inr hm))) h0
  · have hm : MvPolynomial.C (U.z i) ∈ U.pairHoles I i := by simp [pairHoles]
    have hn : (MvPolynomial.C (U.z i) : MvPolynomial I (MvPolynomial (Fin n) U.C.R)) ≠ 1 :=
      fun he => h1 (by rw [he, map_one])
    have ht := hs (show MvPolynomial.C (U.z i) - 1 ∈ lineTests (U.pairHoles I i) 2 from
      .inr ⟨_, .inr hm, 1, by simp [pairHoles], hn, rfl⟩)
    have hu := v.unit _ ht (by rw [map_sub, map_one, sub_ne_zero]; exact h1)
    simpa using hu

end SectionConjecture.LogBound.TorusCharts.ScalarOpen
