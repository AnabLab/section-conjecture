import SectionConjecture.LogBound.PlaneAnchor.CentralBound
import OAI.NumberTheory.Transcendence.Geo.Betti.Projective
import Mathlib.Data.Fintype.Option

/-! # Rank bound for the marked smoothing with a joining projective line -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Normalization

open AlgebraicGeometry Module OAI.NumberTheory.Transcendence Betti

variable {G B X : Type} [Fintype G] [Fintype B]
    [TopologicalSpace (Option G)] [DiscreteTopology (Option G)] [TopologicalSpace X]
    {node : C(Option G, X)} {T : Scheme.{0}} [Cell.HBFinite]

/-- The original component can be taken over the complex point. The
identification of the joining component is only needed up to homeomorphism. -/
theorem marked_bound (V : SFT T) (s : T.pt ℂ) {k : C(V.pt s, X)}
    (m : Normalization node k)
    (meets : ∀ e, node e ∈ Set.range k)
    (tree : node none ∈ Set.range (m.π.comp (m.inc false)))
    (fibres : ∀ e, ∃ a b : m.N, ∀ y, m.π y = node e → y = a ∨ y = b)
    (line : m.J ≃ₜ (PSpace.rel (Fin 2) T).pt s)
    (proj : ProjectiveData s)
    (hc : finrank ℚ ((Cell.single V).HB s ℚ 1) ≤ Fintype.card B) :
    FiniteDimensional ℚ (cohom ℚ X 1) ∧
      finrank ℚ (cohom ℚ X 1) ≤ Fintype.card G + Fintype.card B := by
  let := Betti.finite_pt ℚ V s 1
  let : Subsingleton (cohom ℚ ((PSpace.rel (Fin 2) T).pt s) 1) :=
    proj.subsingleton (ι := Fin 2) 1 (by simp only [Int.even_iff]; omega)
  have hJ := (pullH_bijective ℚ ⟨line.symm, line.symm.continuous⟩ line.symm.isHomeomorph 1).injective.subsingleton
  rw [(Cell.singleB s ℚ 1 V).finrank_eq] at hc
  exact m.central_bound (G := G) (B := B) meets none tree (m.branch_count fibres) hJ
    (by rw [Nat.card_eq_fintype_card, Fintype.card_option]) hc

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Normalization
