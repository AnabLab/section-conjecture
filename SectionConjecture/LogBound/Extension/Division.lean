import SectionConjecture.LogBound.Extension.Change

/-!
# Logarithms at division points over the algebraic closure of ℚₚ

For (12.5) (`eq:relift`) the known logarithm can be at [D]Q.
Small multiples of [D]Q are also small multiples of Q. Apply the
vertical-coordinate estimates to the centered chart functions on
the abelian variety itself. Each divided coordinate stays eventually
in a finite extension, even if the ground field of the chart has
infinite degree.
-/

open Filter Topology SAV
open scoped TensorProduct
open Algebra.TensorProduct

namespace SectionConjecture.LogBound.Vertical

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {L : Type} [NormedField L] [Algebra k L] {P : G.Point L}

theorem returns_division {D : ℕ} (hd : 0 < D) (h : Returns O (D • P)) : Returns O P := by
  intro s r hr
  obtain ⟨m, x, hm, hx, ht⟩ := h s r hr
  exact ⟨m * D, x, Nat.mul_pos hm hd, hx.trans (mul_smul _ _ _).symm, ht⟩

open scoped Classical in
/-- A centered regular function on G, extended by zero off the chart. -/
def centered (O : OriginChart G) (a : O.R) (Y : G.Point L) : L :=
  if h : ∃ x : O.R →ₐ[k] L, O.toChart.point x = Y then
    h.choose a - O.atZero L a
  else 0

theorem centered_at (a : O.R) (x : O.R →ₐ[k] L) :
    centered O a (O.toChart.point x) = x a - O.atZero L a := by
  have h : ∃ y : O.R →ₐ[k] L, O.toChart.point y = O.toChart.point x := ⟨x, rfl⟩
  rw [centered, dite_eq_left h, O.toChart.point_injective h.choose_spec]

/-- The defect of a base function also has a regular presentation.
Here the projecting homomorphism is the identity. -/
theorem centered_coordinate (O : OriginChart G) (a : O.R) (L : Type) [NormedField L]
    [Algebra k L] : Nonempty (Coordinate O (AddMonoidHom.id (G.Point L)) (centered O a)) := by
  obtain ⟨A⟩ := addition_exists O L
  obtain ⟨b, j, hb⟩ := A.repr a
  let g : O.R ⊗[k] O.R := a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a -
    algebraMap k (O.R ⊗[k] O.R) (O.origin a)
  refine ⟨⟨?_, (b - A.den ^ j * g) * A.den, A.den ^ (j + 1), ?_, ?_⟩⟩
  · rw [← O.point_atZero (L := L), centered_at, sub_self]
  · rw [map_pow]
    exact pow_ne_zero _ A.nonzero
  · intro P Q x y hx hy hn
    change O.toChart.point x = P at hx
    change O.toChart.point y = Q at hy
    subst P Q
    have hd : pair x y A.den ≠ 0 := by
      intro h
      apply hn
      rw [map_pow, h, zero_pow (Nat.succ_ne_zero j)]
    have hg : pair x y g = x a + y a - O.atZero L a := by
      unfold g
      rw [map_sub, map_add, AlgHom.commutes, pair_tmul, pair_tmul, map_one, map_one, one_mul, mul_one]
      rfl
    have hs := (eq_div_iff (pow_ne_zero j hd)).mp (hb (pair x y) hd)
    rw [← A.point_sum x y hd, centered_at, centered_at, centered_at,
      map_mul, map_sub, map_mul, map_pow, hg, map_pow, pow_succ, ← hs]
    ring

variable {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]

/-- Return alone gives the vertical limit. The previous `Coordinate.limit`
used the same argument with returns obtained from an abelian logarithm. -/
theorem Coordinate.of_returns {B : Type} [AddCommGroup B] {π : B →+ G.Point (PadicAlgCl p)}
    {f : B → PadicAlgCl p} (w : Coordinate O π f) {Y : B} (hy : Returns O (π Y)) :
    ∃ v : PadicAlgCl p, HasLimit f Y v := by
  have hp : p.Prime := Fact.out
  have hv : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨E, hE, ht⟩ := w.finite_tail hp hv Y hy ℚ_[p]
  have hc : IsComplete (E : Set (PadicAlgCl p)) :=
    completeSpace_coe_iff_isComplete.mp (FiniteDimensional.complete ℚ_[p] E)
  obtain ⟨v, _, h⟩ := hc _ (w.cauchy hp hv Y hy) (le_principal_iff.mpr ht)
  exact ⟨v, h⟩

/-- Abelian logarithm at an arbitrary returning point. -/
theorem abelian {P : G.Point (PadicAlgCl p)} (hy : Returns O P) :
    ∃ z, O.HasLog P z := by
  have hp : p.Prime := Fact.out
  have hv : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := O.R)
  obtain ⟨F⟩ := scaledLaw O hp hv hs
  obtain ⟨u⟩ := F.orbit_of_returns hy
  choose z hz using fun a => (centered_coordinate O a (PadicAlgCl p)).some.of_returns (Y := P) hy
  refine ⟨z, u.u, u.point, ?_⟩
  intro a
  have ht : Tendsto (fun j : ℕ =>
      (u.u j a - O.atZero (PadicAlgCl p) a) / (j.factorial : PadicAlgCl p)) atTop (𝓝 (z a)) := by
    refine (show Tendsto _ _ _ from hz a).congr' ?_
    filter_upwards [u.point] with j hj
    rw [divided, ← hj, centered_at]
  have hf : Tendsto (fun j : ℕ => (j.factorial : PadicAlgCl p)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (factorial_limit hp hv)
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, ht⟩
  have he := (ht.mul hf).norm
  simp only [mul_zero, norm_zero] at he
  refine he.congr' ?_
  filter_upwards with j
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]

end
end SectionConjecture.LogBound.Vertical
