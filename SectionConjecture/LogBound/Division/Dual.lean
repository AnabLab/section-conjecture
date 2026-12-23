import SectionConjecture.LogBound.Equations.Pullback
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A tangent criterion for the pullback in Lemma 12.2

If a displacement cannot be recovered modulo the equations and the
square of the displacement ideal, separate it by a linear functional.
This functional is the infinitesimal part of a dual-number point.
Consequently injectivity on tangent vectors gives exactly the
first-order hypothesis of `Equations.Jet.Pullback`.
-/

open MvPolynomial TrivSqZeroExt

namespace SectionConjecture.LogBound.Division

noncomputable section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

/-- Dual numbers, with the tangent component in the base field. -/
abbrev Dual (k : Type) := TrivSqZeroExt k k

/-- Reduction at the centre modulo the displacement ideal. -/
structure Centre (k A : Type) [Field k] [CommRing A] [Algebra k A] (I : Ideal A) where
  eval : A →ₐ[k] k
  reduce : ∀ z, z - algebraMap k A (eval z) ∈ I

namespace Centre

variable {I : Ideal A} (c : Centre k A I) (l : A →ₗ[k] k)
  (hconst : ∀ u, l (algebraMap k A u) = 0)
  (hsq : ∀ w ∈ I ^ 2, l w = 0)

include hconst hsq in
/-- Killing constants and products of displacements implies Leibniz. -/
theorem rule (x y : A) : l (x * y) = c.eval x * l y + l x * c.eval y := by
  have he := hsq _ (show (x - algebraMap k A (c.eval x)) *
      (y - algebraMap k A (c.eval y)) ∈ I ^ 2 by
    rw [sq]
    exact Ideal.mul_mem_mul (c.reduce x) (c.reduce y))
  rw [sub_mul, mul_sub, mul_sub, mul_comm x (algebraMap k A (c.eval y)),
    ← map_mul, ← Algebra.smul_def, ← Algebra.smul_def, map_sub, map_sub, map_sub,
    hconst, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  linear_combination he

/-- The associated dual-number point. -/
def tangent (c : Centre k A I) (l : A →ₗ[k] k)
    (hconst : ∀ u, l (algebraMap k A u) = 0) (hsq : ∀ w ∈ I ^ 2, l w = 0) :
    A →ₐ[k] Dual k where
  toFun x := ⟨c.eval x, l x⟩
  map_one' := by
    have h := hconst 1
    rw [map_one] at h
    exact TrivSqZeroExt.ext (map_one _) h
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul c.eval x y
    · exact c.rule l hconst hsq x y
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)
  commutes' u := by
    rw [algebraMap_eq_inl]
    exact TrivSqZeroExt.ext (c.eval.commutes u) (hconst u)

variable {σ τ ι : Type} (x : σ → A) (y : τ → A) (v : ι → A)

/-- Every tangent on which the equation rows and the target
coordinates are stationary fixes the source coordinates. -/
def Rigid : Prop :=
  ∀ f : A →ₐ[k] Dual k, (∀ z, (f z).fst = c.eval z) →
    (∀ i, (f (y i)).snd = 0) → (∀ i, (f (v i)).snd = 0) → ∀ j, (f (x j)).snd = 0

/-- Recover all the source coordinates to first order. No
independence or minimality of the source rows is needed. -/
theorem recover (hr : c.Rigid x y v) (j : σ) :
    ∃ p : MvPolynomial ι k, x j - aeval v p ∈ Ideal.span (Set.range y) ⊔ I ^ 2 := by
  let J := Ideal.span (Set.range y) ⊔ I ^ 2
  let B := Algebra.adjoin k (Set.range v)
  let S := B.toSubmodule ⊔ J.restrictScalars k
  have hx : x j ∈ S := by
    by_contra hj
    obtain ⟨l, hl, hl'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
    have hz (z) (h : z ∈ S) : l z = 0 := by
      change l z ∈ (⊥ : Submodule k k)
      rw [← hl']
      exact ⟨z, h, rfl⟩
    have hb (z) (h : z ∈ B) : l z = 0 := hz z (Submodule.mem_sup_left h)
    have hd (z) (h : z ∈ J) : l z = 0 := hz z (Submodule.mem_sup_right h)
    have hc (a : k) : l (algebraMap k A a) = 0 := hb _ (B.algebraMap_mem a)
    have hs (z) (h : z ∈ I ^ 2) : l z = 0 := hd z (Submodule.mem_sup_right h)
    apply hl
    apply hr (c.tangent l hc hs) (fun _ => rfl) _ _ j
    · exact fun i => hd _ (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_range_self i)))
    · exact fun i => hb _ (Algebra.subset_adjoin (Set.mem_range_self i))
  obtain ⟨w, hw, u, hu, he⟩ := Submodule.mem_sup.mp hx
  change w ∈ Algebra.adjoin k (Set.range v) at hw
  rw [Algebra.adjoin_range_eq_range_aeval] at hw
  obtain ⟨p, rfl⟩ := hw
  refine ⟨p, ?_⟩
  change aeval v p + u = x j at he
  rw [← he, add_sub_cancel_left]
  exact hu

/-- The pullback needed by the rank calculation, from the condition
on dual numbers and the pullback identities for the equations. -/
def pullback {h : ℕ} (E : Equations.Relations.System k ι h) (a : ι → k)
    (hc : ∀ j, c.eval (v j) = a j)
    (hv : ∀ j, aeval v (E.poly j) ∈ Ideal.span (Set.range y))
    (hr : c.Rigid x y v) : Equations.Jet.Pullback I x y E a where
  value := v
  at_centre j := by rw [← hc j]; exact c.reduce (v j)
  vanish := hv
  recover := c.recover x y v hr

end Centre

end
end SectionConjecture.LogBound.Division
