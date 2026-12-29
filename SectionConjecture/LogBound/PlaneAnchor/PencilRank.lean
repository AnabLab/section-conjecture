import SectionConjecture.LogBound.PlaneAnchor.AdjointLabels
import SectionConjecture.LogBound.PlaneAnchor.PencilFamily
import SectionConjecture.LogBound.PlaneAnchor.FermatCharts
import SectionConjecture.LogBound.PlaneAnchor.FermatChart
import SectionConjecture.LogBound.PlaneAnchor.FermatRestriction
import SectionConjecture.LogBound.PlaneAnchor.MarkedPull

/-!
# The size of the integral marking on the working pencil

Pass to a marking of the universal smooth family before constructing
the measured coefficient. Its basis at the Fermat point has the same
index type. The Fermat point need not lift to the working pencil.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial Module
open OAI.NumberTheory.Transcendence Analytic Betti PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {d : ℕ} {n : Type} [Fintype n]

/-- The cells of the universal family all have the same marked
rank. Read it on the compact Fermat fibre. -/
theorem universal_marking_rank [Current] (A : Plain E (Terms d)) (hd : 3 ≤ d)
    (ht : A.poly = test d E) (m : Marking A.H n (Cell.single (universal A)) 1) :
    Fintype.card n ≤ (d - 1) * (d - 2) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A', p, ht', he⟩ := exists_fermat E hd
  have eq : A' = A := by
    cases A'
    cases A
    rw [Plain.mk.injEq]
    exact ht'.trans ht.symm
  subst A'
  obtain ⟨s, rfl⟩ := A.H.surjective p
  obtain ⟨j, hj⟩ := FermatChart.exists_chart_at A (A.H.loc s) he
  let Y := model A.X
  let t := A.H.seat (A.H.loc s)
  have sm : Smooth Y.π := smooth_universal A hd ht
  have hZ {y : CP (Fin 3)} {v : Fin 3 → ℂ} (h : PSpace.Rep y v) :
      y ∈ Y.image t ↔ v 2 ^ d + v 0 ^ d - v 1 ^ d = 0 := by
    rw [mem_fibre A (A.H.loc s) h, he, map_sub, map_add, map_pow, map_pow, map_pow,
      eval_X, eval_X, eval_X]
  let b := (m.b s).map (Cell.singleB t ℚ 1 (universal A))
  have : FiniteDimensional ℚ (cohom ℚ (Y.π.An t) 1) := Module.Finite.of_basis b
  rw [← finrank_eq_card_basis b]
  apply FermatGraph.compact_rank (Z := Y) (s := t) hd hZ j hj
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  refine FermatRestriction.chart_detects hZ j hj (NeZero.ne d) c ?_
  intro q₀ q
  have h := loopValue_pull j q c
  rw [hc, map_zero] at h
  exact h.symm

variable [Current] {J : Hall} {ι R : Type} [Finite ι] [CommRing R]
    {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}

/-- Bound the given marking on the actual smooth curve via the
cartesian square of the same coefficient vector. -/
theorem PencilFamily.marking_rank [BettiMarkingLaws] {z : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)
    (hd : 3 ≤ d)
    (m : Marking L.P.star.U.H n
      (Cell.single (model (L.P.star.loc.ψ ∘ pencil L.P (p ∘ a) b)).sft) 1) :
    Fintype.card n ≤ (d - 1) * (d - 2) := by
  obtain ⟨f, hf⟩ := Hom.exists_pass L.c
  have sm : Smooth (universal L.A).π := smooth_universal L.A hd L.poly
  have : IsProper (universal L.A).π := inferInstanceAs (IsProper (model L.A.X).π)
  have stiff := BettiMarkingLaws.solid (Compatible.single (SnPair.compact (universal L.A)))
  obtain ⟨t, -⟩ := plane_cart f.ψ L.A.X (L.P.star.loc.ψ ∘ pencil L.P (p ∘ a) b)
    (by rw [show f.ψ = L.c.ψ from congrArg Hom.ψ hf]; exact L.coeff)
  obtain ⟨m', -⟩ := MarkedPull.exists_marking_pullsTo stiff (f := f)
    (Cell.Along.isCart_singleCart t) m
  exact universal_marking_rank L.A hd L.poly m'

/-- Keep the adapted integral marking and index its de Rham columns
by the two adjoint halves. The lower bound is the independent affine
reading at a single smooth mark. -/
theorem PencilFamily.adjoint_indices [BettiMarkingLaws] {z : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)
    (hd : 3 ≤ d)
    (m : Marking L.P.star.U.H n
      (Cell.single (model (L.P.star.loc.ψ ∘ pencil L.P (p ∘ a) b)).sft) 1)
    (lo : Fintype.card (Terms (d - 3) ⊕ Terms (d - 3)) ≤ Fintype.card n) :
    Nonempty (n ≃ Terms (d - 3) ⊕ Terms (d - 3)) := by
  refine ⟨Fintype.equivOfCardEq (le_antisymm ?_ lo)⟩
  rw [Fintype.card_sum, ← two_mul, PlaneTest.twice_card_adjoints d hd]
  exact L.marking_rank hd m

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
