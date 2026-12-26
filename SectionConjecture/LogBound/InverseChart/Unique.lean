import SectionConjecture.LogBound.InverseChart.Quadratic
import SectionConjecture.LogBound.InverseChart.Inverse

/-!
# Uniqueness of the formal branch through the origin

Trperiod 779–795 and 982–1013. Two centred formal points which
agree on the selected parameters agree to every degree. This also
identifies pullbacks in additional displacement variables.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart.Parameters

noncomputable section

open MvPowerSeries

variable {k R σ T : Type} [Field k] [CommRing R] [Algebra k R]
  {q : R →ₐ[k] k} {u : σ → R} (b : Parameters q u)
  {x y : R →ₐ[k] MvPowerSeries T k}

private theorem square_step (hx : ∀ a, constantCoeff (x a) = q a)
    (hy : ∀ a, constantCoeff (y a) = q a) {n : ℕ} (hn : ∀ a, (n : ℕ∞) ≤ (x a - y a).order)
    {r : R} (hr : r ∈ aug q ^ 2) :
    (n : ℕ∞) + 1 ≤ (x r - y r).order := by
  rw [sq] at hr
  refine Submodule.smul_induction_on hr ?_ ?_
  · intro a ha c hc
    have ha' : 1 ≤ (x a).order := one_le_order_iff_constCoeff_eq_zero.mpr ((hx a).trans ha)
    have hc' : 1 ≤ (y c).order := one_le_order_iff_constCoeff_eq_zero.mpr ((hy c).trans hc)
    rw [smul_eq_mul, map_mul, map_mul,
      show x a * x c - y a * y c = (x a - y a) * y c + (x c - y c) * x a by ring]
    exact le_trans (le_min ((add_le_add (hn a) hc').trans le_order_mul)
      ((add_le_add (hn c) ha').trans le_order_mul)) min_order_le_add
  · intro a c ha hc
    rw [map_add, map_add, add_sub_add_comm]
    exact (le_min ha hc).trans min_order_le_add

/-- A centred formal point over any set of variables is determined
by the images of the chosen coordinates. -/
theorem ext_series (hx : ∀ a, constantCoeff (x a) = q a)
    (hy : ∀ a, constantCoeff (y a) = q a)
    (h : ∀ j, x (b.coord j) = y (b.coord j)) : x = y := by
  have near (n : ℕ) : ∀ a, (n : ℕ∞) ≤ (x a - y a).order := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a
      have he : x a - y a = x (b.rest a) - y (b.rest a) := by
        simp only [rest, map_sub, AlgHom.commutes, map_sum, map_smul, h]
        abel
      rw [Nat.cast_succ, he]
      exact square_step hx hy ih (b.rest_mem a)
  ext a : 1
  rw [← sub_eq_zero, ← order_eq_top_iff, ENat.eq_top_iff_forall_ge]
  exact fun n => near n a

variable {b} {f : R →ₐ[k] b.Series}

theorem IsInverse.unique {g : R →ₐ[k] b.Series} (hf : b.IsInverse f) (hg : b.IsInverse g) :
    f = g := b.ext_series hf.origin hg.origin fun j => (hf.parameter j).trans (hg.parameter j).symm

/-- Express any centred formal point as the pullback of the inverse. -/
theorem IsInverse.subst_eq (hf : b.IsInverse f) (hx : ∀ a, constantCoeff (x a) = q a) (a : R) :
    subst (fun i => x (b.coord i)) (f a) = x a := by
  have h₀ (i : b.J) : constantCoeff (x (b.coord i)) = 0 := (hx _).trans (b.coord_zero i)
  have hs := hasSubst_of_constantCoeff_zero h₀
  have he : (substAlgHom hs).comp f = x := by
    apply b.ext_series _ hx
    · intro i
      rw [AlgHom.comp_apply, substAlgHom_apply, coord, hf.parameter, subst_X hs]
      rfl
    · intro r
      rw [AlgHom.comp_apply, substAlgHom_apply, closed_point h₀, hf.origin]
  rw [← substAlgHom_apply hs, ← AlgHom.comp_apply, he]

end
end SectionConjecture.LogBound.InverseChart.Parameters
