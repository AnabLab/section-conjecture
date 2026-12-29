import SectionConjecture.LogBound.PlaneAnchor.ConnectedMarks
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveLineOne
import SectionConjecture.LogBound.PlaneAnchor.MarkedRank

/-!
# The joining component at every marked fibre

In the pencil of trperiod, Lemma `lem:gen`, the original projection
identifies the joining line at the distinguished fibre. Transport only
the Betti ranks needed to bound the smooth marking at other points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Module OAI.NumberTheory.Transcendence Analytic Betti
open PeriodBounds MarkedSystems GeometricFamilies IteratedPeriods.Etale

/-- Read degree zero and degree one on each fibre from the original line. -/
theorem line_at_mark [Cell.HBFinite] [BettiMarkingLaws] {H : Hall} (V : SchFT H.A)
    (h : BettiStiff (Cell.single V)) (e : V.pt (H.seat (H.loc H.zero)) ≃ₜ CP (Fin 2))
    (x : H.Pt) :
    PathConnectedSpace (V.pt (H.seat x)) ∧ Subsingleton (cohom ℚ (V.pt (H.seat x)) 1) := by
  obtain ⟨pc, ht⟩ := projective_line_one
  let : PathConnectedSpace (V.pt (H.seat (H.loc H.zero))) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  have h₀ : Subsingleton (cohom ℚ (V.pt (H.seat (H.loc H.zero))) 1) :=
    (pullH_bijective ℚ ⟨e.symm, e.symm.continuous⟩ e.symm.isHomeomorph 1).injective.subsingleton
  obtain ⟨path, rank⟩ := connected_marks V h x
  let := Betti.finite_pt ℚ V (H.seat x) 1
  refine ⟨path, (Module.finrank_zero_iff (R := ℚ)).mp ?_⟩
  rw [← (Cell.singleB _ ℚ 1 V).finrank_eq, rank,
    (Cell.singleB _ ℚ 1 V).finrank_eq, finrank_zero_of_subsingleton]

/-- The topological normalization keeps this same joining component. -/
theorem Normalization.bound_at_mark [Cell.HBFinite] {H : Hall} {G B X : Type}
    [Fintype G] [Fintype B] [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    [TopologicalSpace X] {node : C(Option G, X)}
    (V J : SchFT H.A) (x : H.Pt) {k : C(V.pt (H.seat x), X)}
    (m : Normalization node k) (meets : ∀ e, node e ∈ Set.range k)
    (tree : node none ∈ Set.range (m.π.comp (m.inc false)))
    (fibres : ∀ e, ∃ a b : m.N, ∀ y, m.π y = node e → y = a ∨ y = b)
    (line : m.J ≃ₜ J.pt (H.seat x)) (sub : Subsingleton (cohom ℚ (J.pt (H.seat x)) 1))
    (hc : finrank ℚ ((Cell.single V).HB (H.seat x) ℚ 1) ≤ Fintype.card B) :
    FiniteDimensional ℚ (cohom ℚ X 1) ∧
      finrank ℚ (cohom ℚ X 1) ≤ Fintype.card G + Fintype.card B := by
  let := Betti.finite_pt ℚ V (H.seat x) 1
  have hJ : Subsingleton (cohom ℚ m.J 1) :=
    (pullH_bijective ℚ ⟨line.symm, line.symm.continuous⟩
      line.symm.isHomeomorph 1).injective.subsingleton
  rw [(Cell.singleB _ ℚ 1 V).finrank_eq] at hc
  exact m.central_bound (G := G) (B := B) meets none tree (m.branch_count fibres) hJ
    (by rw [Nat.card_eq_fintype_card, Fintype.card_option]) hc

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
