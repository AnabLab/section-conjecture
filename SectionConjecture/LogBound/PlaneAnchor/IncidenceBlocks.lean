import SectionConjecture.LogBound.PlaneAnchor.AdaptedCollapse
import SectionConjecture.LogBound.PlaneAnchor.WaistCoordinates
import SectionConjecture.LogBound.PlaneAnchor.WaistMatrix
import SectionConjecture.LogBound.PlaneAnchor.Smoothing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The actual non-tree waist rows of the limiting period matrix

The incidence matrix counts the end of each oriented edge positively.
The positive angular parameter instead reads the starting branch, hence
the minus sign when the given residue flows use the terminal branch.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops

open Module Matrix

variable {G : Type} [Fintype G] [DecidableEq G] (join : G → Prop) [DecidablePred join]

/-- The matrix on the two components in the orientation of the graph loops. -/
abbrev incidenceQ : Matrix Bool (Option G) ℚ :=
  (Graph.twoIncidence (incidence join)).map (↑)

/-- The cycle through i, with its signed return on the tree edge. -/
private def testFlow (i : G) : LinearMap.ker (incidenceQ join).mulVecLin :=
  ⟨fun e => (Graph.crossingColumns (incidence join) e i : ℚ), by
    apply LinearMap.mem_ker.mpr
    rw [Matrix.mulVecLin_apply]
    ext b
    cases b <;> simp [incidenceQ, Matrix.mulVec, dotProduct, Graph.twoIncidence,
      Graph.crossingColumns, Fintype.sum_option, Int.cast_ite, mul_ite]⟩

/-- The classes of the individual non-tree seams form the required basis.
In those rows the pairing reads the corresponding coordinate of any flow. -/
theorem non_tree_waists (c : Basis G ℚ (LinearMap.ker (incidenceQ join).mulVecLin)) :
    ∃ w : Basis G ℚ ((Option G → ℚ) ⧸ LinearMap.range (incidenceQ join).transpose.mulVecLin),
      ∀ i (z : LinearMap.ker (incidenceQ join).mulVecLin),
        Graph.evaluateFlow z (w i) = z.val (some i) := by
  let R := LinearMap.range (incidenceQ join).transpose.mulVecLin
  let W := fun i : G => R.mkQ (Pi.single (some i) (1 : ℚ))
  have hW (i : G) (z : LinearMap.ker (incidenceQ join).mulVecLin) :
      Graph.evaluateFlow z (W i) = z.val (some i) := by
    change Pi.single (some i) (1 : ℚ) ⬝ᵥ z.val = _
    exact single_one_dotProduct _ _
  have hi : LinearIndependent ℚ W :=
    LinearIndependent.of_pairwise_dual_eq_zero_one W
      (fun i => Graph.evaluateFlow (testFlow join i))
      (by intro i j hij; rw [hW]; simp [testFlow, Graph.crossingColumns, hij.symm])
      (by intro i; rw [hW]; simp [testFlow, Graph.crossingColumns])
  obtain ⟨e, -⟩ := Graph.waist_equiv (incidenceQ join) (fun _ => 1) (fun _ => one_pos)
  have hr : Fintype.card G = finrank ℚ ((Option G → ℚ) ⧸ R) :=
    (finrank_eq_card_basis c).symm.trans e.finrank_eq
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' W hi hr, ?_⟩
  intro i z
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using hW i z

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The rows are in the order of Loops.based. The inputs rho are the
first-axis densities in Reading.waist_origin. The flow basis c records
residues at the positive, terminal branches of the incidence map. -/
def blocks_of_incidence
    (c : Basis G ℚ (LinearMap.ker (incidenceQ join).mulVecLin))
    (M : Matrix (G ⊕ B ⊕ G) (G ⊕ B ⊕ G) ℂ)
    (e : (G ⊕ B ⊕ G) ≃ G ⊕ B ⊕ G)
    (rho : G → (G ⊕ B ⊕ G) → ℂ)
    (waist : ∀ i j, M (.inl i) j = Node.spin * rho i j)
    (residue : ∀ i j, rho i (e.symm (.inl j)) =
      -algebraMap ℚ ℂ ((c j).val (some i)))
    (zero : ∀ i j, rho i (e.symm (.inr j)) = 0)
    (component : IsUnit (reindex (Equiv.refl _) e M).toBlocks₂₂.toBlocks₁₁)
    (jump : IsUnit (reindex (Equiv.refl _) e M).toBlocks₂₂.toBlocks₂₂)
    (exact_on_components : ∀ j k, M (.inr (.inl j)) (e.symm (.inr (.inr k))) = 0) :
    FaceBlocks M (Equiv.refl _) e := by
  let w := (non_tree_waists join c).choose
  have hw : ∀ i (z : LinearMap.ker (incidenceQ join).mulVecLin),
      Graph.evaluateFlow z (w i) = z.val (some i) := (non_tree_waists join c).choose_spec
  refine FaceBlocks.of_flows (incidenceQ join) (c.map (LinearEquiv.neg ℚ)) w M
    (Equiv.refl _) e ?_ component jump ?_ exact_on_components
  · intro i j
    change M (.inl i) (e.symm (.inl j)) = _
    rw [waist, residue, hw, Basis.map_apply, LinearEquiv.neg_apply]
    change Node.spin * _ = Node.spin * algebraMap ℚ ℂ (-((c j).val (some i)))
    rw [map_neg]
  · intro i j
    change M (.inl i) (e.symm (.inr j)) = 0
    rw [waist, zero, mul_zero]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops
