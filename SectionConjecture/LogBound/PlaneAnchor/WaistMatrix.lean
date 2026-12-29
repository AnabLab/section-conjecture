import SectionConjecture.LogBound.PlaneAnchor.LimitingPeriod
import Mathlib.LinearAlgebra.Matrix.Basis
import SectionConjecture.LogBound.PlaneAnchor.GraphPairing

/-!
# The matrix of the waist pairing in chosen bases
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Graph

open Module Matrix

/-- The weighted crossings of the graph cycles form a basis of waist classes.
The columns are indexed by the cycle basis and the rows by the waist basis. -/
theorem waist_matrix {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq I]
    (B : Matrix V E ℚ) (d : E → ℚ) (hd : ∀ i, 0 < d i)
    (c : Basis I ℚ (LinearMap.ker B.mulVecLin))
    (w : Basis I ℚ ((E → ℚ) ⧸ LinearMap.range B.transpose.mulVecLin)) :
    IsUnit (Matrix.of (fun i j => w.repr
      (Submodule.Quotient.mk (fun e => d e * (c j).val e)) i) : Matrix I I ℚ) := by
  obtain ⟨e, he⟩ := waist_equiv B d hd
  let _ := w.invertibleToMatrix (c.map e)
  convert isUnit_of_invertible (w.toMatrix (c.map e)) using 1
  ext i j
  rw [Matrix.of_apply, Basis.toMatrix_apply, Basis.map_apply, he]

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq I]
    {B : Matrix V E ℚ}

/-- A flow pairs only with the class of a waist, since it has zero
divergence on the components. -/
def evaluateFlow (z : LinearMap.ker B.mulVecLin) :
    ((E → ℚ) ⧸ LinearMap.range B.transpose.mulVecLin) →ₗ[ℚ] ℚ :=
  (LinearMap.range B.transpose.mulVecLin).liftQ
    { toFun := fun a => a ⬝ᵥ z.val
      map_add' := fun a b => add_dotProduct a b _
      map_smul' := fun a b => smul_dotProduct a b _ } (by
        rintro _ ⟨a, rfl⟩
        change (B.transpose *ᵥ a) ⬝ᵥ z.val = 0
        have hz : B *ᵥ z.val = 0 := z.property
        rw [dotProduct_comm, dotProduct_transpose_mulVec, hz, dotProduct_zero])

/-- The period block pairs a waist basis with the residue flows.
Its entries are the residues read on the chosen waist classes. -/
theorem residue_pairing (B : Matrix V E ℚ)
    (c : Basis I ℚ (LinearMap.ker B.mulVecLin))
    (w : Basis I ℚ ((E → ℚ) ⧸ LinearMap.range B.transpose.mulVecLin)) :
    IsUnit (Matrix.of (fun i j => evaluateFlow (c j) (w i)) : Matrix I I ℚ) := by
  classical
  let M := Matrix.of (fun i j => evaluateFlow (c j) (w i))
  apply mulVec_injective_iff_isUnit.mp
  intro x y he
  let flow (x : I → ℚ) := ∑ j, x j • c j
  have read (x : I → ℚ) (i : I) :
      evaluateFlow (flow x) (w i) = (M *ᵥ x) i := by
    obtain ⟨a, ha⟩ := (LinearMap.range B.transpose.mulVecLin).mkQ_surjective (w i)
    rw [← ha]
    change a ⬝ᵥ (flow x).val = ∑ j, evaluateFlow (c j) (w i) * x j
    simp only [flow, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      dotProduct_sum, dotProduct_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ha, mul_comm]
    rfl
  have e : evaluateFlow (flow x) = evaluateFlow (flow y) := by
    apply w.ext
    intro i
    rw [read, read]
    exact congrFun he i
  have eq : flow x = flow y := by
    ext i
    have t := LinearMap.congr_fun e (Submodule.Quotient.mk (Pi.single i 1))
    change Pi.single i (1 : ℚ) ⬝ᵥ (flow x).val = Pi.single i (1 : ℚ) ⬝ᵥ (flow y).val at t
    simpa using t
  exact c.equivFun.symm.injective (by simpa only [Basis.equivFun_symm_apply] using eq)

end SectionConjecture.LogBound.PlaneAnchor.Graph

namespace SectionConjecture.LogBound.PlaneAnchor.FaceBlocks

open Module Matrix

/-- Assemble the face data when the node residues are a basis of flows.
The component and corrected jump pairings are supplied by the normalization. -/
def of_flows {V E I J K n : Type} [Fintype V] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (B : Matrix V E ℚ)
    (c : Basis I ℚ (LinearMap.ker B.mulVecLin))
    (w : Basis I ℚ ((E → ℚ) ⧸ LinearMap.range B.transpose.mulVecLin))
    (M : Matrix n n ℂ) (e e' : n ≃ I ⊕ (J ⊕ K))
    (waist : ∀ i j, M (e.symm (.inl i)) (e'.symm (.inl j)) =
      (2 * Real.pi * Complex.I) * algebraMap ℚ ℂ (Graph.evaluateFlow (c j) (w i)))
    (component : IsUnit (reindex e e' M).toBlocks₂₂.toBlocks₁₁)
    (jump : IsUnit (reindex e e' M).toBlocks₂₂.toBlocks₂₂)
    (zero_residue : ∀ i j, M (e.symm (.inl i)) (e'.symm (.inr j)) = 0)
    (exact_on_components : ∀ j k, M (e.symm (.inr (.inl j))) (e'.symm (.inr (.inr k))) = 0) :
    FaceBlocks M e e' where
  residue := Matrix.of fun i j => Graph.evaluateFlow (c j) (w i)
  perfect := Graph.residue_pairing B c w
  waist := Matrix.ext waist
  component := component
  jump := jump
  zero_residue := zero_residue
  exact_on_components := exact_on_components

end SectionConjecture.LogBound.PlaneAnchor.FaceBlocks
