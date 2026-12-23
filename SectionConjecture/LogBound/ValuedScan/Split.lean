import SectionConjecture.LogBound.ValuedScan.Scan

/-!
# Split the valued volume at a permutation of the coordinates

Equations (21.4) and (22.1). For the decomposition into a
present and its future, the combined row action is a permutation.
This permits the [S] valued splitting law without an estimate on
the determinant or an assumption about general unitary matrices.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedScan

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open Gain (Cut)
open scoped Classical Kronecker

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι}
  {X Y Z A B X' Y' A' : Frame ι} [ValuedLatticeLaws]

open Schanuel.Window

omit [HasFullValueGroup] [ValuedLatticeLaws] in
/-- A coordinate read indexed by a bijection is a permutation matrix. -/
theorem permutation {I J : Type} [DecidableEq I] (f : J → I) (hf : Function.Bijective f) :
    rd f = (Equiv.ofBijective f hf).symm.pmat ℂ := by
  ext a b
  rw [rd_apply, Equiv.pmat_apply]
  rfl

/-- Pushing along any bijective read preserves volume, at the original bulk. -/
theorem vol_read (z : ValuedLattice W d Z) (X : Presentation.Frame ι) (M : Mats X Z)
    (hs : ∀ i, Surj (M i)) (f : ∀ i, X i → Z i)
    (hf : ∀ i, Function.Bijective (f i)) (e : ∀ i, M i = rd (f i)) :
    vol (z.push X M hs) = vol z := by
  let s := fun i => (Equiv.ofBijective (f i) (hf i)).symm
  rw [← ValuedLattice.vol_reindex z X s]
  apply congrArg vol
  exact ValuedLattice.push_congr z (.of_forall fun i => (e i).trans (permutation _ (hf i)))

/-- Splitting in the order specified by a permutation. The first block
is a projection and the second block a restriction. -/
theorem vol_split (z : ValuedLattice W d Z) (X Y : Presentation.Frame ι)
    (M : Mats X Z) (N : Mats Z Y) (hs : ∀ i, Surj (M i)) (hi : ∀ i, Inj (N i))
    (f : ∀ i, X i ⊕ Y i → Z i) (hf : ∀ i, Function.Bijective (f i))
    (e : ∀ i, fromRows (M i) (N i)ᴴ = rd (f i)) :
    vol (z.push X M hs) + vol (z.pull Y N hi) = vol z := by
  let U : Mats (X.sum Y) Z := fun i => fromRows (M i) (N i)ᴴ
  have h (i) : U i * (U i)ᴴ = 1 := by
    dsimp only [U]
    rw [e]
    exact rd_epi _ (hf i).injective
  have k (i) : (U i)ᴴ * U i = 1 := by
    dsimp only [U]
    rw [e]
    exact rd_iso _ (hf i)
  have hu (i) := Surj.of_right (h i)
  rw [← vol_read z _ U hu f hf e, ← ValuedLattice.vol_split]
  congr 1
  · rw [ValuedLattice.push_push]
    simp [U, fromCols_mul_fromRows]
  · rw [ValuedLattice.push_eq_pull z _ U (fun i => (U i)ᴴ) hu
      (fun i => Inj.of_left (h i)) h k, ValuedLattice.pull_pull]
    simp [U, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

end
end SectionConjecture.LogBound.ValuedScan
