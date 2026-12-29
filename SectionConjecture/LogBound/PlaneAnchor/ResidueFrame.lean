import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinates of a kernel adapted to selected rows

The two matrix identities make the construction stable under specialization,
including at points where the original choice of pivots might have changed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Matrix

variable {G n R : Type} [Fintype G] [Fintype n] [DecidableEq n] [CommRing R]

/-- The columns of W span the kernel of M with coordinate map T. The
high coordinates of T ignore the low entries of the original vector. -/
structure ResidueFrame (M : Matrix G n R) (low : Set n) (m : ℕ) where
  W : Matrix n (Fin m) R
  T : Matrix (Fin m) n R
  Z : Matrix n G R
  first : Set (Fin m)
  vanish : M * W = 0
  left : T * W = 1
  span : W * T + Z * M = 1
  forward : ∀ j ∈ first, ∀ i ∉ low, W i j = 0
  backward : ∀ j ∉ first, ∀ i ∈ low, T j i = 0

/-- Choose a basis of the kernel beginning with a basis of its
intersection with the coordinate subspace on low. Extend the coordinate
functionals of the remaining columns through the projection off low,
and extend the others arbitrarily. Since 1 − W T kills the kernel,
it factors through M. The rows of M need not be independent.
See trperiod, Lemma `lem:gen`. -/
theorem residue_frame {K : Type} [Field K] (M : Matrix G n K) (low : Set n) :
    ∃ m, Nonempty (ResidueFrame M low m) := by
  classical
  -- Split the projection off the low coordinates on the kernel.
  let N := LinearMap.ker M.mulVecLin
  let p : (n → K) →ₗ[K] n → K := LinearMap.pi fun i => if i ∈ low then 0 else LinearMap.proj i
  let g : N →ₗ[K] n → K := p ∘ₗ N.subtype
  let A := N ⊓ LinearMap.ker p
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  replace hs (r) : g.rangeRestrict (s r) = r := LinearMap.congr_fun hs r
  obtain ⟨ρ, hρ⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  replace hρ (v : N) : ρ v = v := LinearMap.congr_fun hρ v
  obtain ⟨π, hπ⟩ := (LinearMap.range g).subtype.exists_leftInverse_of_injective
    (LinearMap.range g).ker_subtype
  replace hπ (v : N) : π (p v) = g.rangeRestrict v := LinearMap.congr_fun hπ (g.rangeRestrict v)
  let k : N →ₗ[K] A :=
    (N.subtype ∘ₗ (LinearMap.id - s ∘ₗ g.rangeRestrict)).codRestrict A fun v =>
      ⟨((LinearMap.id - s ∘ₗ g.rangeRestrict : N →ₗ[K] N) v).2, by
        have h : g.rangeRestrict (v - s (g.rangeRestrict v)) = 0 := by rw [map_sub, hs, sub_self]
        exact congrArg Subtype.val h⟩
  have k_apply (v : N) : (k v : n → K) = v - s (g.rangeRestrict v) := rfl
  -- The two bases, the first one inside the low coordinates, and their coordinates.
  let b₀ := Module.finBasis K A
  let b₁ := Module.finBasis K (LinearMap.range g)
  let u (j) : N := ⟨b₀ j, (b₀ j).2.1⟩
  have gu (j) : g.rangeRestrict (u j) = 0 := Subtype.ext (b₀ j).2.2
  let w : Fin _ ⊕ Fin _ → N := Sum.elim u fun j => s (b₁ j)
  let t : Fin _ ⊕ Fin _ → (n → K) →ₗ[K] K :=
    Sum.elim (fun j => b₀.coord j ∘ₗ k ∘ₗ ρ) fun j => b₁.coord j ∘ₗ π ∘ₗ p
  have dual (i j) : t i (w j) = if j = i then 1 else 0 := by
    rcases i with i | i <;> rcases j with j | j
    · have h : k (u j) = b₀ j := Subtype.ext (by rw [k_apply, gu, map_zero]; exact sub_zero _)
      change b₀.repr (k (ρ (u j))) i = _
      rw [hρ, h, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [Sum.inl.injEq]
    · have h : k (s (b₁ j)) = 0 := Subtype.ext (by rw [k_apply, hs]; exact sub_self _)
      change b₀.repr (k (ρ (s (b₁ j)))) i = _
      rw [hρ, h, map_zero]
      simp
    · change b₁.repr (π (p (u j))) i = _
      rw [hπ, gu, map_zero]
      simp
    · change b₁.repr (π (p (s (b₁ j)))) i = _
      rw [hπ, hs, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [Sum.inr.injEq]
  have total (v : N) (i : n) : ∑ j, (w j : n → K) i * t j v = (v : n → K) i := by
    have h₀ : ∑ j, b₀.repr (k v) j • (b₀ j : n → K) = k v := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg A.subtype (b₀.sum_repr (k v))
    have h₁ : ∑ j, b₁.repr (g.rangeRestrict v) j • (s (b₁ j) : n → K) =
        s (g.rangeRestrict v) := by
      simpa only [map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply] using
        congrArg (N.subtype ∘ₗ s) (b₁.sum_repr (g.rangeRestrict v))
    have h := congrFun (congrArg₂ (· + ·) h₀ h₁) i
    rw [k_apply] at h
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sub_add_cancel] at h
    rw [Fintype.sum_sum_type, ← h]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
    · change (b₀ j : n → K) i * b₀.repr (k (ρ v)) j = _
      rw [hρ, mul_comm]
    · change (s (b₁ j) : n → K) i * b₁.repr (π (p v)) j = _
      rw [hπ, mul_comm]
  -- What is left of each coordinate vanishes on the kernel, so it is a combination of rows.
  have rows (i : n) : ∃ c : G → K, ∀ v : n → K,
      ∑ j, (w j : n → K) i * t j v + ∑ l, c l * (M *ᵥ v) l = v i := by
    let r : (n → K) →ₗ[K] K := LinearMap.proj i - ∑ j, (w j : n → K) i • t j
    have r_apply (v) : r v = v i - ∑ j, (w j : n → K) i * t j v := by simp [r]
    have hr : ⨅ l, LinearMap.ker (LinearMap.proj l ∘ₗ M.mulVecLin) ≤ LinearMap.ker r := by
      intro v hv
      have hv : v ∈ N := funext fun l => (Submodule.mem_iInf _).mp hv l
      exact (r_apply v).trans (sub_eq_zero.mpr (total ⟨v, hv⟩ i).symm)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (mem_span_of_iInf_ker_le_ker hr)
    refine ⟨c, fun v => ?_⟩
    have h := (LinearMap.congr_fun hc v).trans (r_apply v)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, mulVecLin_apply, smul_eq_mul] at h
    rw [h, add_sub_cancel]
  choose c hc using rows
  let e := finSumFinEquiv (m := Module.finrank K A) (n := Module.finrank K (LinearMap.range g))
  refine ⟨_, ⟨{
    W := .of fun i j => (w (e.symm j) : n → K) i
    T := .of fun j i => t (e.symm j) (Pi.single i 1)
    Z := .of c
    first := {j | (e.symm j).isLeft}
    vanish := ?_
    left := ?_
    span := ?_
    forward := ?_
    backward := ?_ }⟩⟩
  · ext l j
    exact congrFun (w (e.symm j)).2 l
  · ext i j
    have h := (LinearMap.pi_apply_eq_sum_univ (t (e.symm i)) (w (e.symm j))).symm.trans
      (dual (e.symm i) (e.symm j))
    simp only [e.symm.injective.eq_iff] at h
    have swap : (1 : Matrix _ _ K) i j = if j = i then 1 else 0 := by
      simp only [Matrix.one_apply, eq_comm]
    rw [swap, ← h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [of_apply, of_apply, smul_eq_mul, mul_comm]
    congr 2
    ext l'
    simp [Pi.single_apply, eq_comm]
  · ext i l
    have h := hc i (Pi.single l 1)
    rw [← e.symm.sum_comp] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply] using h
  · intro j hj i hi
    obtain ⟨l, hl⟩ := Sum.isLeft_iff.mp hj
    have h := congrFun (b₀ l).2.2 i
    rw [LinearMap.pi_apply, ite_eq_right hi] at h
    rw [of_apply, hl]
    exact h
  · intro j hj i hi
    obtain ⟨l, hl⟩ := Sum.isRight_iff.mp (Sum.not_isLeft.mp hj)
    have h : p (Pi.single i 1) = 0 := by
      ext l
      rw [LinearMap.pi_apply]
      split_ifs with hl
      · rfl
      · exact Pi.single_eq_of_ne (fun h : l = i => hl (h.symm ▸ hi)) 1
    rw [of_apply, hl]
    change b₁.repr (π (p (Pi.single i 1))) l = 0
    rw [h, map_zero, map_zero]
    rfl

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
