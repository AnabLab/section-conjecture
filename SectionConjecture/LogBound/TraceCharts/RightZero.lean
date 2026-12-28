import SectionConjecture.LogBound.Specialize.Basic

/-!
# Two evaluations for the matching of finite markings

At the common point set the unobserved variables to zero. The convergence
test for each generator may use its own tuple in the unobserved variables.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence.VolumeComparison
open Puiseux Specialize

variable {A B K W : Type} [Fintype A] [Fintype B] [Field K] [NormedField W]
    (σ : K →+* W) (a : A → W)

/-- The two evaluations only use regular functions. -/
def RightZero (σ : K →+* W) (a : A → W) :
    Subring (Puiseux (A ⊕ B) K) :=
  absoluteRing σ (Sum.elim a (0 : B → W)) ⊓ absoluteRing σ 0

variable [CompleteSpace W]

/-- The value at the corrected argument with the right variables zero. -/
def rightZero : RightZero (B := B) σ a →+* W :=
  (evalRingHom σ (Sum.elim a (0 : B → W))).comp (Subring.inclusion inf_le_left)

/-- The value at the arc origin on the very same ring. -/
def atOrigin : RightZero (B := B) σ a →+* W :=
  (evalRingHom σ (0 : A ⊕ B → W)).comp (Subring.inclusion inf_le_right)

/-- A regular deformation agreeing with an absolutely convergent series on
all terms of right degree zero belongs to the joint evaluation ring. -/
theorem read_right_zero {f g : Puiseux (A ⊕ B) K}
    (hg : ∀ i ∈ g.support, 0 ≤ i)
    (he : ∀ m : A → ℤ, g.coeff (Sum.elim m 0) = f.coeff (Sum.elim m 0))
    {b : B → W} (hf : Absolute σ (Sum.elim a b) f) :
    ∃ h : g ∈ RightZero σ a, atOrigin σ a ⟨g, h⟩ = σ (g.coeff 0) ∧
      rightZero σ a ⟨g, h⟩ = (spec σ a f).coeff 0 := by
  have vanish {J : Type} [Fintype J] (i : J → ℤ) (hi : i ≠ 0) :
      mon (0 : J → W) i = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    change i j ≠ 0 at hj
    rw [mon, Finset.prod_eq_zero (Finset.mem_univ j)]
    exact zero_zpow _ hj
  have origin {J L : Type} [Fintype J] [Field L] (τ : L →+* W) (v : Puiseux J L) :
      eval τ 0 v = τ (v.coeff 0) := by
    rw [eval, tsum_eq_single 0]
    · simp [term]
    · intro i hi
      rw [term, vanish i hi, mul_zero]
  have hz : Absolute σ 0 g := by
    refine ⟨fun i hi j _ => hg i hi j, ?_⟩
    apply summable_of_ne_finset_zero (s := {0})
    intro i hi
    rw [term, vanish i (by simpa using hi), mul_zero, norm_zero]
  have ha : Absolute σ (Sum.elim a (0 : B → W)) g := by
    refine ⟨fun i hi j _ => hg i hi j, ?_⟩
    refine hf.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    obtain ⟨⟨k, m⟩, rfl⟩ := (splitExp (A := A) (B := B)).surjective i
    change ‖term σ (Sum.elim a (0 : B → W)) g (Sum.elim m k)‖ ≤
      ‖term σ (Sum.elim a b) f (Sum.elim m k)‖
    simp only [term, mon_elim_elim]
    by_cases hk : k = 0
    · exact le_of_eq (by rw [hk, he, mon_zero, mon_zero])
    · rw [vanish k hk, mul_zero, mul_zero, norm_zero]
      exact norm_nonneg _
  refine ⟨⟨ha, hz⟩, origin σ g, ?_⟩
  change eval σ (Sum.elim a (0 : B → W)) g = (spec σ a f).coeff 0
  rw [← eval_spec ha, origin, RingHom.id_apply, coeff_spec', coeff_spec']
  exact tsum_congr fun m => by rw [he]

end SectionConjecture.LogBound.TraceCharts
