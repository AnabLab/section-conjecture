import Mathlib

/-!
# Restricting a coordinate flag to a subquotient

T8(b) in the Kummer panel construction (#2721). A triangular change of
coordinates preserves the first two layers. On their quotient by the
bottom layer, only the middle diagonal block acts.
-/

set_option autoImplicit false

open Matrix

/-- Restrict the transported coordinate flag to layers zero and one and
then pass to the quotient by layer zero. This gives the flag transported
by the middle block, for any integer weights and threshold. -/
theorem map_pi_subquotient {R I : Type*} [Field R] [Fintype I] [DecidableEq I]
    (c : I → Fin 3) (g : Matrix I I R) (hg : IsUnit g)
    (htri : ∀ i j, c j < c i → g i j = 0) (d : I → ℤ) (p : ℤ) :
    ((Submodule.pi {i | d i < p} (fun _ => ⊥)).map g.mulVecLin ⊓
        Submodule.pi {i | 1 < c i} (fun _ => ⊥)).map
        (LinearMap.funLeft R R (Subtype.val : {i // c i = 1} → I)) =
      (Submodule.pi {i : {i // c i = 1} | d i.1 < p} (fun _ => ⊥)).map
        (g.submatrix (Subtype.val : {i // c i = 1} → I) Subtype.val).mulVecLin := by
  let U : Submodule R (I → R) := Submodule.pi {i | 1 < c i} (fun _ => ⊥)
  have stable (x : I → R) (hx : x ∈ U) : g.mulVecLin x ∈ U := by
    intro i hi
    change 1 < c i at hi
    change ∑ j, g i j * x j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : 1 < c j
    · rw [show x j = 0 from hx j hj, mul_zero]
    · rw [htri i j (lt_of_le_of_lt (le_of_not_gt hj) hi), zero_mul]
  have reflect (x : I → R) (hx : g.mulVecLin x ∈ U) : x ∈ U := by
    let f : U →ₗ[R] U := g.mulVecLin.restrict stable
    have hg' : Function.Injective g.mulVecLin := mulVec_injective_iff_isUnit.mpr hg
    have hf : Function.Injective f :=
      fun _ _ h => Subtype.ext (hg' (congrArg Subtype.val h))
    obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hf) ⟨_, hx⟩
    have he : z.val = x := hg' (congrArg Subtype.val hz)
    exact he ▸ z.property
  let e := (Subtype.val : {i // c i = 1} → I)
  have middle (x : I → R) (hx : x ∈ U) :
      (g.mulVecLin x) ∘ e = (g.submatrix e e).mulVecLin (x ∘ e) := by
    funext i
    change ∑ j, g i.val j * x j = ∑ j : {i // c i = 1}, g i.val j.val * x j.val
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => c j = 1) (fun j => g i.val j * x j)]
    apply add_eq_left.mpr
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_or_gt_of_ne j.property with hj | hj
    · rw [htri _ _ (hj.trans_eq i.property.symm), zero_mul]
    · rw [show x j.val = 0 from hx j.val hj, mul_zero]
  ext v
  constructor
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, h⟩, rfl⟩
    exact ⟨x ∘ e, fun i hi => hx i.val hi, (middle x (reflect x h)).symm⟩
  · rintro ⟨y, hy, rfl⟩
    let x (i : I) := if h : c i = 1 then y ⟨i, h⟩ else 0
    have hU : x ∈ U := by
      intro i hi
      change 1 < c i at hi
      exact dite_eq_right (ne_of_gt hi)
    have hxy : x ∘ e = y := funext fun i => dite_eq_left i.property
    refine ⟨g.mulVecLin x, ⟨⟨x, ?_, rfl⟩, stable x hU⟩, ?_⟩
    · intro i hi
      by_cases h : c i = 1
      · simpa only [x, dite_eq_left h] using hy ⟨i, h⟩ hi
      · exact dite_eq_right h
    · exact (middle x hU).trans (congrArg (g.submatrix e e).mulVecLin hxy)
