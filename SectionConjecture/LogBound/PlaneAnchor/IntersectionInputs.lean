import SectionConjecture.LogBound.PlaneAnchor.LoopLattice
import Mathlib.Data.Matrix.Block

/-!
# The three blocks of loop readings and integral representatives

Assemble the measured entries of the intersection matrix. Its lower
off-diagonal blocks retain their actual readings. After a rational dual
basis and integral loop coordinates have been obtained, keep integral
representatives of these very columns for the central-fibre comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Integral

open OAI.NumberTheory.Transcendence Betti Module

variable {Y : Type} [TopologicalSpace Y] {x : Y}

/-- Rows are the based waists, component cycles and graph lifts, in order.
Only the entries on or above the three diagonal blocks are prescribed. -/
theorem intersection_inputs {G B : Type} [DecidableEq G] [Fintype B] [DecidableEq B]
    (w : G → Path x x) (c : B → Path x x) (l : G → Path x x)
    (χw : G → (Additive (FundamentalGroup Y x) →+ ℤ))
    (χc : B → (Additive (FundamentalGroup Y x) →+ ℤ))
    (χl : G → (Additive (FundamentalGroup Y x) →+ ℤ))
    (J : Matrix B B ℤ) (hJ : IsUnit J)
    (hww : ∀ i j, χw j (loopClass (w i)) = if i = j then 1 else 0)
    (hwc : ∀ i j, χc j (loopClass (w i)) = 0)
    (hwl : ∀ i j, χl j (loopClass (w i)) = 0)
    (hcc : ∀ i j, J i j = χc j (loopClass (c i)))
    (hcl : ∀ i j, χl j (loopClass (c i)) = 0)
    (hll : ∀ i j, χl j (loopClass (l i)) = if i = j then 1 else 0) :
    let p := Sum.elim w (Sum.elim c l)
    let χ := Sum.elim χw (Sum.elim χc χl)
    let M : Matrix (G ⊕ B ⊕ G) (G ⊕ B ⊕ G) ℤ := Matrix.of fun i j => χ j (loopClass (p i))
    (∀ i j, M i j = χ j (loopClass (p i))) ∧
      M.toBlocks₁₁ = 1 ∧ M.toBlocks₁₂ = 0 ∧
      IsUnit M.toBlocks₂₂.toBlocks₁₁ ∧ M.toBlocks₂₂.toBlocks₁₂ = 0 ∧
      M.toBlocks₂₂.toBlocks₂₂ = 1 := by
  intro p χ M
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.one_apply]
    exact hww i j
  · ext i j
    cases j with
    | inl j => exact hwc i j
    | inr j => exact hwl i j
  · have h : M.toBlocks₂₂.toBlocks₁₁ = J := Matrix.ext fun i j => (hcc i j).symm
    rw [h]
    exact hJ
  · exact Matrix.ext fun i j => hcl i j
  · ext i j
    rw [Matrix.one_apply]
    exact hll i j

/-- Transport the dual basis to singular cohomology by the given comparison.
Every column has an integral representative and is still dual over the integers.
For the marked fibre take the comparison to be `Cell.singleB s ℚ 1 X`. -/
theorem integral_dual_columns [PathConnectedSpace Y]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Type} [AddCommGroup V] [Module ℚ V]
    (p : ι → Path x x) (e : V ≃ₗ[ℚ] cohom ℚ Y 1) (b : Basis ι ℚ V)
    (dual : ∀ i j, loopValue (p i) (e (b j)) = if j = i then 1 else 0)
    (span : ∀ q : Path x x, ∃ a : ι → ℤ, ∀ u : cohom ℚ Y 1,
      loopValue q u = ∑ i, (a i : ℚ) * loopValue (p i) u) :
    ∃ d : ι → cohom ℤ Y 1,
      (∀ j, (post Y (Int.castRingHom ℚ).toAddMonoidHom).H 1 (d j) = b.map e j) ∧
      ∀ i j, loopValue (p i) (d j) = if j = i then 1 else 0 := by
  have lift (j : ι) : ∃ v : cohom ℤ Y 1,
      (post Y (Int.castRingHom ℚ).toAddMonoidHom).H 1 v = b.map e j := by
    obtain ⟨v, hv⟩ := LoopLattice.exists_extendH_eq x (e (b j)) fun q => by
      obtain ⟨a, ha⟩ := span q
      exact ⟨a j, by simp [ha, dual]⟩
    rw [extendH_apply] at hv
    exact ⟨v, hv⟩
  choose d hd using lift
  refine ⟨d, hd, fun i j => ?_⟩
  have h := dual i j
  rw [← Basis.map_apply b e, ← hd j, loopValue_post] at h
  change ((loopValue (p i) (d j) : ℤ) : ℚ) = if j = i then 1 else 0 at h
  apply Int.cast_injective (α := ℚ)
  by_cases hji : j = i <;> simpa [hji] using h

end SectionConjecture.LogBound.PlaneAnchor.Integral
