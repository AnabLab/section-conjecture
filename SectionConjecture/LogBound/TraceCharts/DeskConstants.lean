import SectionConjecture.LogBound.MarkedCharts.ChartHall

/-!
# Desk constants on the translated spread

Trmark 189–211. One marked point over a fibre lift identifies the
constant field on the whole integral spread.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open TorusCharts SAV AV Vertical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : AbVar k}
  {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family} {K L : Type}
  [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L}

/-- A desk function coming from its number field is already a ground
scalar on the whole spread. Read which scalar it is at one point. -/
theorem desk_constants (D : Hall) (δ : D.A →+* B.ring)
    (σ : k →+* ℂ) (u : B.Fibre) (m : D.Pt)
    (hm : m.toRingHom = σ.comp (u.toRingHom.comp δ)) (x : D.E) :
    ∃ a : k, σ a = x ∧ δ (algebraMap D.E D.A x) = B.spreadChart (MvPolynomial.C a) := by
  let ι : k →+* L := B.M.e.comp (B.spreadChart.comp MvPolynomial.C)
  letI := ι.toAlgebra
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let φ := B.M.e.comp (δ.comp (algebraMap D.E D.A))
  have hℚ : IsIntegral ℚ (φ x) := (IsIntegral.of_finite ℚ x).map φ.toRatAlgHom
  have hk : IsIntegral k (φ x) := hℚ.tower_top
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one k _
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hk))
  have h : δ (algebraMap D.E D.A x) = B.spreadChart (MvPolynomial.C a) :=
    B.M.injective ha.symm
  refine ⟨a, ?_, h⟩
  calc
    σ a = (σ.comp u.toRingHom) (B.spreadChart (MvPolynomial.C a)) :=
      (fibre_point_spreadChart (σ := σ) u a).symm
    _ = m.toRingHom (algebraMap D.E D.A x) := by rw [← h, hm]; rfl
    _ = x := m.commutes x

end SectionConjecture.LogBound.TraceCharts
