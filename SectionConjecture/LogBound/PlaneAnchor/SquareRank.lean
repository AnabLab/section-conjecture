import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.FermatGraph

/-- A family of arrays with zero row, column and cyclic diagonal sums
has at most the dimension of the projective Fermat cohomology. -/
theorem square_rank {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (L : V →ₗ[ℚ] ZMod d → ZMod d → ℚ) (inj : Function.Injective L)
    (hrow : ∀ v i, (∑ j, L v i j) = 0)
    (hcol : ∀ v j, (∑ i, L v i j) = 0)
    (hdiag : ∀ v j, (∑ i, L v i (j + i)) = 0) :
    Module.finrank ℚ V ≤ (d - 1) * (d - 2) := by
  -- `E` extends a function on the nonzero residues by zero.
  let E := Function.ExtendByZero.linearMap ℚ (Subtype.val : {x : ZMod d // ¬x = 0} → ZMod d)
  have hE0 : ∀ g, E g 0 = 0 := fun g =>
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => a.2 ha
  have hE : ∀ g s, E g s.1 = g s := fun g s => Subtype.val_injective.extend_apply g 0 s
  -- The map `(v, f, g, h) ↦ L v i j + f i + E g j + E h (j - i)` is injective.
  let Φ : (V × (ZMod d → ℚ) × ({x : ZMod d // ¬x = 0} → ℚ) × ({x : ZMod d // ¬x = 0} → ℚ))
      →ₗ[ℚ] (ZMod d → ZMod d → ℚ) :=
    { toFun := fun x i j => L x.1 i j + x.2.1 i + E x.2.2.1 j + E x.2.2.2 (j - i)
      map_add' := fun x y => by
        ext i j
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
        ring
      map_smul' := fun r x => by
        ext i j
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  have hΦ : Function.Injective Φ := by
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, f, g, h⟩ hx
    have hx' : ∀ i j, L v i j + f i + E g j + E h (j - i) = 0 := fun i j =>
      congrFun (congrFun hx i) j
    have sub_right : ∀ (u : ZMod d → ℚ) i, ∑ j, u (j - i) = ∑ j, u j := fun u i =>
      (Equiv.subRight i).sum_comp u
    have sub_left : ∀ (u : ZMod d → ℚ) j, ∑ i, u (j - i) = ∑ i, u i := fun u j =>
      (Equiv.subLeft j).sum_comp u
    have add_left : ∀ (u : ZMod d → ℚ) k, ∑ i, u (k + i) = ∑ i, u i := fun u k =>
      Equiv.sum_comp (Equiv.addLeft k) u
    -- Sum over a row, a column and a diagonal.
    have row : ∀ i, (d : ℚ) * f i + ∑ j, E g j + ∑ j, E h j = 0 := fun i => by
      simpa [Finset.sum_add_distrib, hrow, sub_right] using Fintype.sum_eq_zero _ (hx' i)
    have col : ∀ j, ∑ i, f i + (d : ℚ) * E g j + ∑ i, E h i = 0 := fun j => by
      simpa [Finset.sum_add_distrib, hcol, sub_left] using
        Fintype.sum_eq_zero _ fun i => hx' i j
    have diag : ∀ k, ∑ i, f i + ∑ i, E g i + (d : ℚ) * E h k = 0 := fun k => by
      simpa [Finset.sum_add_distrib, hdiag, add_left] using
        Fintype.sum_eq_zero _ fun i => hx' i (k + i)
    -- Subtract the column and the diagonal through zero, where `E g` and `E h` vanish.
    have hg : ∀ j, E g j = 0 := fun j => by
      have h0 := col 0
      rw [hE0, mul_zero, add_zero] at h0
      have : (d : ℚ) * E g j = 0 := by linarith [col j]
      exact (mul_eq_zero.mp this).resolve_left hd0
    have hh : ∀ k, E h k = 0 := fun k => by
      have h0 := diag 0
      rw [hE0, mul_zero, add_zero] at h0
      have : (d : ℚ) * E h k = 0 := by linarith [diag k]
      exact (mul_eq_zero.mp this).resolve_left hd0
    have hf : ∀ i, f i = 0 := fun i => by simpa [hg, hh, hd0] using row i
    have hv : L v = 0 := by
      ext i j
      simpa [hf, hg, hh] using hx' i j
    simp only [Prod.mk_eq_zero]
    exact ⟨inj (hv.trans (map_zero L).symm), funext hf,
      funext fun s => (hE g s).symm.trans (hg s), funext fun s => (hE h s).symm.trans (hh s)⟩
  -- Count dimensions.
  have key := LinearMap.finrank_le_finrank_of_injective hΦ
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq] at key
  have h1 : 1 ≤ d := by omega
  have h2 : 2 ≤ d := by omega
  zify [h1, h2] at key ⊢
  linarith

end SectionConjecture.LogBound.PlaneAnchor.FermatGraph
