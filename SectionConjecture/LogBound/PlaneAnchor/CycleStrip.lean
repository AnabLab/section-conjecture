import SectionConjecture.LogBound.PlaneAnchor.CycleBlocks

/-!
# The strip from the reference pairings of the given cycles

Use the corrected graph entries after cancellation of all cut values.
The two remaining matrices are indexed by the component cycles and by
the non-tree edges. Neither depends on a choice of logarithm for a cut.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.CycleBlocks

open Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open Smoothing Necks PlaneTest

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {q : Z} {G B : Type} {join : G → Prop} [DecidablePred join]
    [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    {H : Hall} {s : X → ℂ → H.Mark} (D : CycleBlocks B join x w q)

/-- Test the prescribed generator and jump columns. The first matrix has
only exterior periods and the second has the form tested by graph duality. -/
theorem strip [Comparison] {Q : Panel 2 H (G ⊕ B ⊕ G)}
    (P : MarkedPlane H (G ⊕ B ⊕ G))
    (real : Realizes (Cell.singleMap P.j) P.m P.a P.readings Q)
    (sheets : ∀ᶠ y in 𝓝 x, ∀ τ, Complex.exp (Node.spin * τ) = w y →
      P.Subdivides (k := fun i => (D.row i).size) (s y τ) (fun i => (D.row i).forms y τ) ∧
      P.OneTurn (logRows B (Loops.incidence join)) (s y τ) (s y (τ + 1)))
    (c : Module.Basis G ℚ (LinearMap.ker (Loops.incidenceQ join).mulVecLin))
    (e : (G ⊕ B ⊕ G) ≃ G ⊕ B ⊕ G)
    (ρ : G → (G ⊕ B ⊕ G) → ℂ)
    (waist : ∀ i j, (D.waist i).total j q = Node.spin * ρ i j)
    (residue : ∀ i j, ρ i (e.symm (.inl j)) = -algebraMap ℚ ℂ ((c j).val (some i)))
    (zero : ∀ i j, ρ i (e.symm (.inr j)) = 0)
    (δ : G → Option G → ℂ)
    (exactCols : ∀ j, D.Exact (e.symm (.inr (.inr j))) (δ j))
    (component : IsUnit (Matrix.of fun i j : B =>
      (D.component i).total (e.symm (.inr (.inl j))) q))
    (jump : IsUnit (Matrix.of fun i j : G =>
      δ j (some i) - (Loops.incidence join i : ℂ) * δ j none)) :
    ∃ L : MarkedStrip Q x w, L.mark = s ∧ L.N = logRows B (Loops.incidence join) ∧
      L.U = assemble (k := fun i => (D.row i).size) (fun i => (D.row i).finitePart) ∧
      L.U x = D.matrix ∧ ∀ i j, AnalyticAt ℂ (fun y => L.U y i j) x := by
  refine P.strip_of_rows join (s := s) (k := fun i => (D.row i).size)
    (F := fun i => (D.row i).density) (U := fun i => (D.row i).finitePart)
    (D := fun i => (D.row i).slope) (V := fun i => (D.row i).reference) (x₀ := q)
    real sheets (fun i => (D.row i).expansion) (fun i => (D.row i).agree)
    c e ρ waist residue zero component ?_ (fun i j => (exactCols j).closed i)
  have he : (reindex (Equiv.refl _) e D.matrix).toBlocks₂₂.toBlocks₂₂ =
      Matrix.of fun i j : G => δ j (some i) - (Loops.incidence join i : ℂ) * δ j none :=
    Matrix.ext fun i j => D.graph_entry (exactCols j) i
  exact he.symm ▸ jump

end SectionConjecture.LogBound.PlaneAnchor.CycleBlocks
