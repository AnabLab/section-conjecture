import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Twisting a topological representation by a finite free representation

In coordinates a tensor with a free module of rank `d` is a product of `d`
copies. This gives it the product topology even for a completed group ring.
See draft §5, Lemma 5.2 (`lem:approx`).
-/

noncomputable section

namespace SectionConjecture.PartI.Approximation

variable {G R S : Type} [Group G] [CommRing R] [TopologicalSpace R]
  [CommRing S] [TopologicalSpace S] {d : ℕ}

private def act (A : G →* Matrix (Fin d) (Fin d) R) (X : TopRep.{0} R G)
    (g : G) : (Fin d → X) →L[R] (Fin d → X) where
  toFun x i := ∑ j, A g i j • X.ρ g (x j)
  map_add' x y := by
    ext i
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext i
    simp [Finset.smul_sum, smul_comm r]
  cont := continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    ((X.ρ g).continuous.comp (continuous_apply j)).const_smul _

/-- The diagonal action on `X ⊗ Rᵈ`, using the standard basis of the second factor. -/
def twist (A : G →* Matrix (Fin d) (Fin d) R) (X : TopRep.{0} R G) : TopRep.{0} R G :=
  TopRep.of (ContRepresentation.ofMonoidHom {
    toFun := act A X
    map_one' := by
      ext x i
      change ∑ j, A 1 i j • X.ρ 1 (x j) = x i
      simp [Matrix.one_apply]
    map_mul' := by
      intro g h
      ext x i
      change ∑ k, A (g * h) i k • X.ρ (g * h) (x k) =
        ∑ j, A g i j • X.ρ g (∑ k, A h j k • X.ρ h (x k))
      simp only [map_mul, Matrix.mul_apply, Finset.sum_smul, mul_smul, map_sum,
        map_smul, Finset.smul_sum, mul_apply_eq_comp]
      rw [Finset.sum_comm] })

/-- In coordinates the action is the matrix action following the action on each summand. -/
theorem twist_apply (A : G →* Matrix (Fin d) (Fin d) R) (X : TopRep.{0} R G)
    (g : G) (x : Fin d → X) (i : Fin d) :
    (twist A X).ρ g x i = ∑ j, A g i j • X.ρ g (x j) := rfl

variable {σ : R →+* S} {X : TopRep.{0} R G} {Y : TopRep.{0} S G}

/-- Apply the same coefficient map to each copy of a representation. -/
def twistMap (A : G →* Matrix (Fin d) (Fin d) R) (f : X →SL[σ] Y) :
    twist A X →SL[σ] twist (σ.mapMatrix.toMonoidHom.comp A) Y where
  toFun x i := f (x i)
  map_add' x y := funext fun i ↦ map_add f (x i) (y i)
  map_smul' r x := funext fun i ↦ map_smulₛₗ f r (x i)
  cont := continuous_pi fun i ↦ f.continuous.comp (continuous_apply i)

/-- A semilinear equivariant map remains equivariant after a twist. -/
theorem twistMap_equivariant (A : G →* Matrix (Fin d) (Fin d) R)
    (f : X →SL[σ] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x))
    (g : G) (x : twist A X) :
    twistMap A f ((twist A X).ρ g x) =
      (twist (σ.mapMatrix.toMonoidHom.comp A) Y).ρ g (twistMap A f x) := by
  refine funext fun i ↦ ?_
  change f (∑ j, A g i j • X.ρ g (x j)) = ∑ j, σ (A g i j) • Y.ρ g (f (x j))
  simp only [map_sum, map_smulₛₗ, hf]

end SectionConjecture.PartI.Approximation
