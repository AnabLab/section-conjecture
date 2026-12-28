import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Avoiding a constructible family of linear kernels

A constructible family of matrices of full row rank `m`, parametrized by a set of dimension
less than `m`, has a common nonvanishing vector: a general vector `u` satisfies
`M t *ᵥ u ≠ 0` for every parameter `t`. The incidence set `{(t, u) | M t *ᵥ u = 0}` has
fibres of dimension `card ι - m` over the parameters, so its projection to the space of
vectors is not Zariski dense.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Projection

open OAI.NumberTheory.Transcendence.Groups Set

variable {ι : Type} [Fintype ι]

/-- The kernel of a surjective matrix is the image of a regular map from a coordinate space
of dimension `card ι - m`, so it has dimension at most that. -/
private theorem exists_kernel_param {m : ℕ} (A : Matrix (Fin m) ι ℂ)
    (hA : Function.Surjective A.mulVec) :
    ∃ (r : ℕ) (B : Matrix ι (Fin r) ℂ), r + m = Fintype.card ι ∧
      ∀ u : ι → ℂ, A.mulVec u = 0 → ∃ k, B.mulVec k = u := by
  classical
  let b := Module.finBasis ℂ (LinearMap.ker A.mulVecLin)
  refine ⟨_, Matrix.of fun j i => (b i : ι → ℂ) j, ?_, fun u hu => ?_⟩
  · have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [LinearMap.range_eq_top.mpr hA, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card] at hr
    omega
  · have hk : u ∈ LinearMap.ker A.mulVecLin := hu
    refine ⟨b.repr ⟨u, hk⟩, funext fun j => ?_⟩
    have e := congrArg (fun v : LinearMap.ker A.mulVecLin => (v : ι → ℂ) j)
      (b.sum_repr ⟨u, hk⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at e
    rw [← e]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Each point of a constructible family imposes more independent linear
conditions than the dimension of the family. -/
theorem avoid_kernels {T : Type} [Preaffine T] [Affine T]
    {Z : Set T} (hz : ZConstructible Z) {m : ℕ} (hd : zdim Z < m)
    (M : T → Matrix (Fin m) ι ℂ) (hm : ∀ i j, Regular fun t => M t i j)
    (hs : ∀ t ∈ Z, Function.Surjective (M t).mulVec) :
    ∃ U : Set (ι → ℂ), ZOpen U ∧ U.Nonempty ∧
      ∀ u ∈ U, ∀ t ∈ Z, (M t).mulVec u ≠ 0 := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨univ, zOpen_univ, univ_nonempty, fun _ _ _ h => h.elim⟩
  obtain ⟨r, -, hr, -⟩ := exists_kernel_param (M t₀) (hs t₀ ht₀)
  let I : Set (T × (ι → ℂ)) := {p | p.1 ∈ Z ∧ (M p.1).mulVec p.2 = 0}
  have hreg : Regular fun p : T × (ι → ℂ) => (M p.1).mulVec p.2 := by
    refine regular_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact regular_finsetSum _ fun j _ =>
      ((hm i j).comp regular_fst).mul ((regular_apply j).comp regular_snd)
  have hI : ZConstructible I :=
    (hz.preimage regular_fst).inter (hreg.zClosed_eq regular_const).zConstructible
  -- Each fibre of `I` over `T` lies in the image of a coordinate space of dimension `r`.
  have hfib : ∀ t ∈ Prod.fst '' I, zdim (I ∩ Prod.fst ⁻¹' {t}) ≤ r := by
    rintro t ⟨⟨t', u⟩, ⟨ht, -⟩, rfl⟩
    obtain ⟨r', B, hr', hB⟩ := exists_kernel_param (M t') (hs t' ht)
    have hrr : r' = r := by omega
    subst hrr
    have hg : Regular fun k : Fin r' → ℂ => (t', B.mulVec k) := by
      refine regular_const.prodMk (regular_pi fun i => ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact regular_finsetSum _ fun j _ => regular_const.mul (regular_apply j)
    have hsub : I ∩ Prod.fst ⁻¹' {t'} ⊆ (fun k => (t', B.mulVec k)) '' univ := by
      rintro ⟨t'', v⟩ ⟨⟨-, hv⟩, rfl⟩
      obtain ⟨k, rfl⟩ := hB v hv
      exact ⟨k, trivial, rfl⟩
    calc zdim (I ∩ Prod.fst ⁻¹' {t'})
      _ ≤ zdim ((fun k => (t', B.mulVec k)) '' univ) := zdim_mono hsub
      _ ≤ zdim (univ : Set (Fin r' → ℂ)) := hg.zdim_image_le
      _ = r' := by rw [zdim_univ_pi_complex, Nat.card_fin]
  have hdI : zdim I < Fintype.card ι := by
    have h1 := regular_fst.zdim_le_image_add hI hfib
    have h2 : zdim (Prod.fst '' I) ≤ zdim Z :=
      zdim_mono (image_subset_iff.mpr fun _ hp => hp.1)
    omega
  have hdS : zdim (Prod.snd '' I) < Fintype.card ι :=
    regular_snd.zdim_image_le.trans_lt hdI
  refine ⟨(zClosure (Prod.snd '' I))ᶜ, zClosed_zClosure.compl, ?_, ?_⟩
  · by_contra hne
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    have e := congrArg zdim hne
    rw [zdim_zClosure, zdim_univ_pi_complex, Nat.card_eq_fintype_card] at e
    omega
  · intro u hu t ht h0
    exact hu (subset_zClosure ⟨(t, u), ⟨ht, h0⟩, rfl⟩)

end SectionConjecture.LogBound.PlaneAnchor.Projection
