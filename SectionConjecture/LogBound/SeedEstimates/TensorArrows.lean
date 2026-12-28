import SectionConjecture.LogBound.SeedEstimates.OrdinaryModel
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorProjectors

/-!
# Tensor arrows and weights on the ordinary desk

Step 4 of #2721, trperiod 1129–1155. A marked arrow controls the generic
de Rham rank by its period square at the zero mark. Tensor products retain
the actual comparisons, including the logarithm at intermediate vertices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport MatrixApprox Function
open scoped LaurentSeries Kronecker

variable {R P : Type} [CommRing R] {i j k : FI} {φ : P → R →+* ℂ}
  {X : P → PointComparison i} {Y : P → PointComparison j}
  {U : ModuleFlag ℚ i} {V : ModuleFlag ℚ j}

theorem WeightAt.tensor (a : WeightAt X U) (b : WeightAt Y V) :
    WeightAt (n := FI.of (i.α × j.α)) (fun z => (X z).tensor (Y z)) (U.tensor V) := by
  intro z n
  rw [scale_tensor]
  change convSub vecTensor _ _ n = convSub vecTensor (X z).M.W (Y z).M.W (-n)
  apply le_antisymm
  · apply convSub_le
    intro l m e
    rw [a z l, b z m]
    exact le_convSub _ _ _ (by omega)
  · apply convSub_le
    intro l m e
    have t := le_convSub vecTensor (U.vecScale (Rat.castHom ℂ))
      (V.vecScale (Rat.castHom ℂ)) (show -l + -m = n by omega)
    rwa [a z, b z, neg_neg, neg_neg] at t

theorem WeightAt.good (h : WeightAt X U) (z : P) : U.Good := by
  apply (ModuleFlag.scale_good (Rat.castHom ℂ) _).mp
  refine ⟨fun a b hab => ?_, ?_, ?_⟩
  · rw [h z a, h z b]
    exact (X z).M.opposed.monoW (neg_le_neg hab)
  · obtain ⟨n, hn⟩ := (X z).M.opposed.topW
    exact ⟨-n, by rw [h z, neg_neg, hn]⟩
  · obtain ⟨n, hn⟩ := (X z).M.opposed.botW
    exact ⟨-n, by rw [h z, neg_neg, hn]⟩

/-- The tensor with the identity in both coordinates. -/
def Arrow.tensorRight (f : Arrow R i j) (k : FI) :
    Arrow R (FI.of (i.α × k.α)) (FI.of (j.α × k.α)) :=
  ⟨f.dr ⊗ₖ (1 : Matrix k k R), f.betti ⊗ₖ (1 : Matrix k k ℚ)⟩

theorem Arrow.agrees.tensorRight {f : Arrow R i j} (h : f.agrees φ X Y)
    (Z : P → PointComparison k) :
    (f.tensorRight k).agrees φ (fun z => (X z).tensor (Z z))
      (fun z => (Y z).tensor (Z z)) := by
  intro z
  refine ⟨?_, ?_, isHom_of_intertwine _ (fun t => ?_), ?_⟩
  · simp only [Arrow.tensorRight, PointComparison.tensor, map_kron, glTens_val,
      Matrix.map_one _ (map_zero _) (map_one _), ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, (h z).P]
  · simp only [Arrow.tensorRight, PointComparison.tensor, map_kron, glTens_val,
      Matrix.map_one _ (map_zero _) (map_one _), ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, (h z).tr]
  · simp only [Arrow.tensorRight, PointComparison.tensor, map_kron, MHS.tens_action, glTens_val,
      Matrix.map_one _ (map_zero _) (map_one _), ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, (h z).M.comm t]
  · simp only [Arrow.tensorRight, PointComparison.tensor, Matrix.mul_add, Matrix.add_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, (h z).N]

section Generic

variable {K : IntermediateField ℚ ℂ} {D : Desk K}
  {A : EmbeddingReturn D → PointComparison i} {B : EmbeddingReturn D → PointComparison j}
  {f : Arrow D.A i j}

theorem Arrow.agrees.generic_mono
    (h : f.agrees (fun p : EmbeddingReturn D => D.eval p.y) A B)
    (m : Injective f.betti.mulVec) : Injective (castL (f.dr.map D.val)).mulVec := by
  let z : EmbeddingReturn D := ⟨D.zero, D.zero, RingHom.id _, rfl⟩
  apply (injective_mulVec_map_iff ..).mpr
  apply (injective_mulVec_map_iff _ (algebraMap K ℂ)).mp
  rw [Desk.embed_matrix]
  apply minj_of_mul (A := (B z).P.val)
  rw [show D.zero = z.y from rfl, (h z).P]
  exact minj_mul ((injective_mulVec_map_iff ..).mpr m) (minj_gl _)

theorem Arrow.agrees.generic_epi
    (h : f.agrees (fun p : EmbeddingReturn D => D.eval p.y) A B)
    (m : Surjective f.betti.mulVec) : Surjective (castL (f.dr.map D.val)).mulVec := by
  let z : EmbeddingReturn D := ⟨D.zero, D.zero, RingHom.id _, rfl⟩
  apply (surjective_mulVec_map_iff ..).mpr
  apply (surjective_mulVec_map_iff _ (algebraMap K ℂ)).mp
  rw [Desk.embed_matrix]
  apply (msurj_mul_iff_right (mbij_gl (B z).P)).mp
  rw [show D.zero = z.y from rfl, (h z).P]
  exact msurj_mul ((surjective_mulVec_map_iff ..).mpr m) (msurj_gl _)

end Generic

/-- A change of the ordered index set in a diagram of marked comparisons. -/
structure TensorPermutation (X : P → PointComparison i) (Y : P → PointComparison j)
    (e : i.α ≃ j.α) : Prop where
  period (p : P) : ReindexedEntries e (X p).P.val (Y p).P.val
  motion (p : P) : ReindexedEntries e (X p).tr.val (Y p).tr.val
  action (p : P) (u : HT) :
    ReindexedEntries e ((X p).M.action u).val ((Y p).M.action u).val
  log (p : P) : ReindexedEntries e (X p).N (Y p).N

namespace TensorPermutation

variable {e : i.α ≃ j.α}

theorem symm (h : TensorPermutation X Y e) : TensorPermutation Y X e.symm :=
  ⟨fun p => (h.period p).symm, fun p => (h.motion p).symm,
    fun p u => (h.action p u).symm, fun p => (h.log p).symm⟩

theorem agrees (h : TensorPermutation X Y e) (φ : P → R →+* ℂ) :
    (⟨basisMap R e, basisMap ℚ e⟩ : Arrow R i j).agrees φ X Y := by
  intro z
  refine ⟨?_, ?_, isHom_of_intertwine _ (fun u => ?_), (h.log z).square⟩
  · rw [basisMap_map, basisMap_map]
    exact (h.period z).square.symm
  · rw [basisMap_map]
    exact (h.motion z).square.symm
  · rw [basisMap_map]
    exact (h.action z u).square

theorem weight (h : TensorPermutation X Y e) (hu : WeightAt X U) :
    WeightAt Y (U.map (basisMap ℚ e)) := by
  intro z k
  have hm := isHom_of_intertwine (M := (X z).M) (N := (Y z).M)
    (basisMap ℚ e) (fun u => by rw [basisMap_map]; exact (h.action z u).square)
  rw [ModuleFlag.scale_map, ModuleFlag.map, hu z]
  exact hm.triple.strictW_surj (X z).M.opposed (Y z).M.opposed
    ((surjective_mulVec_map_iff ..).mpr (mbij_basisMap _).2) (-k)

variable (X Y)

theorem swap : TensorPermutation (i := FI.of (i.α × j.α)) (j := FI.of (j.α × i.α))
    (fun p => (X p).tensor (Y p)) (fun p => (Y p).tensor (X p))
    (Equiv.prodComm ..) where
  period _ := ReindexedEntries.swap _ _
  motion _ := ReindexedEntries.swap _ _
  action _ _ := by
    simp only [PointComparison.tensor, MHS.tens_action, glTens_val]
    exact ReindexedEntries.swap _ _
  log z := by
    rintro ⟨x,y⟩ ⟨x',y'⟩
    change (X z).N x x' * (1 : Matrix j j ℚ) y y' + (1 : Matrix i i ℚ) x x' * (Y z).N y y' =
      (Y z).N y y' * (1 : Matrix i i ℚ) x x' + (1 : Matrix j j ℚ) y y' * (X z).N x x'
    ring

theorem distribute (Z : P → PointComparison k) :
    TensorPermutation (i := FI.of ((i.α ⊕ j.α) × k.α))
      (j := FI.of ((i.α × k.α) ⊕ (j.α × k.α)))
      (fun p => ((X p).sum (Y p)).tensor (Z p))
      (fun p => ((X p).tensor (Z p)).sum ((Y p).tensor (Z p)))
      (Equiv.sumProdDistrib ..) where
  period _ := ReindexedEntries.distribute _ _ _
  motion _ := ReindexedEntries.distribute _ _ _
  action _ _ := by
    simp only [PointComparison.tensor, PointComparison.sum, MHS.tens_action,
      MHS.sum_action, glTens_val]
    exact ReindexedEntries.distribute _ _ _
  log _ := by
    rintro ⟨x | y,z⟩ ⟨x' | y',z'⟩ <;>
      simp [PointComparison.tensor, PointComparison.sum, Matrix.one_apply]

end TensorPermutation

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
