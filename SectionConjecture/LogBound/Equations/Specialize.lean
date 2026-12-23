import SectionConjecture.LogBound.Equations.Principal

/-!
# Specialization on the approximation graphs

Every finite type algebra of rational functions of the original
tuple containing the original entries specializes on all sufficiently
late graphs. The homomorphisms extend the actual centre coordinates,
so they preserve all polynomial identities at once.
-/

open Filter Topology MvPolynomial

namespace SectionConjecture.LogBound.Equations

noncomputable section

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type}

open Approximation

namespace Graph

variable {p : ℕ} [Fact p.Prime] [Algebra k ℂ_[p]] [Fintype ι] {a : ι → L}
  {e : L →ₐ[k] ℂ_[p]} (M : Model k (e ∘ a))

/-- Evaluate polynomials with values in the coordinate subalgebra. -/
def poly (k : Type) [Field k] [Algebra k L] (a : ι → L) :
    MvPolynomial ι k →ₐ[k] Algebra.adjoin k (Set.range a) :=
  (aeval a).codRestrict _ (fun u => by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨u, rfl⟩)

omit [Fintype ι] in
theorem poly_surjective : Function.Surjective (poly k a) := by
  rintro ⟨z, h⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨u, hu⟩ := h
  exact ⟨u, Subtype.ext hu⟩

theorem coord_eval (n : ℕ) (u : MvPolynomial ι k) :
    (M.graph n).val (aeval (M.coord n) u) = aeval (M.point n) u := by
  rw [comp_aeval_apply]
  rfl

/-- Specialize on the original coordinate algebra while avoiding one
prescribed denominator. -/
theorem principal (d : Algebra.adjoin k (Set.range a)) (hd : d ≠ 0) :
    ∀ᶠ n in atTop, ∃ f : Algebra.adjoin k (Set.range a) →ₐ[k] M.graph n,
      f d ≠ 0 ∧ ∀ u, f (poly k a u) = aeval (M.coord n) u := by
  obtain ⟨v, rfl⟩ := poly_surjective d
  have hv : aeval (e ∘ a) v ≠ 0 := by
    rw [Function.comp_def, ← comp_aeval_apply, map_ne_zero_iff e e.injective]
    exact fun h => hd (Subtype.ext h)
  filter_upwards [M.equations, M.principal_open hv] with n hn hn'
  have he : RingHom.ker (poly k a).toRingHom ≤
      RingHom.ker (aeval (R := k) (M.coord n)).toRingHom := by
    intro u hu
    apply RingHom.mem_ker.mpr
    apply (M.graph n).val.injective
    change (M.graph n).val (aeval (M.coord n) u) = (M.graph n).val 0
    rw [map_zero, coord_eval]
    apply hn u
    have h : aeval a u = 0 := congrArg Subtype.val (show poly k a u = 0 from hu)
    rw [Function.comp_def, ← comp_aeval_apply, h, map_zero]
  let f := (poly k a).liftOfSurjective poly_surjective (aeval (M.coord n)) he
  have hf (u) : f (poly k a u) = aeval (M.coord n) u :=
    AlgHom.liftOfSurjective_apply _ _ _ _ _
  refine ⟨f, ?_, hf⟩
  rw [hf]
  intro hz
  exact hn' (by rw [← coord_eval, hz, map_zero])

variable {S : Subalgebra k L}

/-- Agreement with the original tuple on the entire coordinate
subalgebra. -/
def Matches (i : Algebra.adjoin k (Set.range a) ≤ S) {n : ℕ}
    (g : S →ₐ[k] M.graph n) : Prop :=
  ∀ u, g (Subalgebra.inclusion i (poly k a u)) = aeval (M.coord n) u

theorem Matches.input {i : Algebra.adjoin k (Set.range a) ≤ S} {n : ℕ}
    {g : S →ₐ[k] M.graph n} (h : Matches M i g) (j : ι) (hj : a j ∈ S) :
    g ⟨a j, hj⟩ = M.coord n j := by
  have hx : (⟨a j, hj⟩ : S) = Subalgebra.inclusion i (poly k a (X j)) := by
    apply Subtype.ext
    change a j = aeval a (X j : MvPolynomial ι k)
    rw [aeval_X]
  rw [hx, h (X j), aeval_X]

theorem exists_extension (hS : S.FG) (i : Algebra.adjoin k (Set.range a) ≤ S)
    (hs : S ≤ (IntermediateField.adjoin k (Set.range a)).toSubalgebra) :
    ∀ᶠ n in atTop, ∃ g : S →ₐ[k] M.graph n, Matches M i g := by
  obtain ⟨d, hd, he⟩ := spread hS i hs
  filter_upwards [principal M d hd] with n hn
  obtain ⟨f, hf, h⟩ := hn
  obtain ⟨g, hg⟩ := he _ f hf
  exact ⟨g, fun u => (hg _).trans (h u)⟩

theorem Matches.eval {i : Algebra.adjoin k (Set.range a) ≤ S} {n : ℕ}
    {g : S →ₐ[k] M.graph n} (h : Matches M i g) (u : MvPolynomial ι k) :
    (M.graph n).val (g (Subalgebra.inclusion i (poly k a u))) = aeval (M.point n) u := by
  rw [h u, coord_eval]

/-- Extend the pointwise convergence of polynomial evaluations to
arbitrary elements of the larger affine algebra. -/
theorem converges (i : Algebra.adjoin k (Set.range a) ≤ S)
    (hs : S ≤ (IntermediateField.adjoin k (Set.range a)).toSubalgebra)
    {b : ℕ → S → ℂ_[p]} (hb : ∀ᶠ n in atTop, ∃ g : S →ₐ[k] M.graph n,
      Matches M i g ∧ b n = (M.graph n).val ∘ g) :
    Tendsto b atTop (𝓝 (e ∘ S.val)) := by
  apply tendsto_pi_nhds.mpr
  intro z
  obtain ⟨d, hd, hd', hm⟩ := common k (a := a) {z.val} (by
    intro r hr
    rw [Finset.mem_singleton.mp hr]
    exact hs z.property)
  obtain ⟨v, hv⟩ := poly_surjective (⟨d, hd⟩ : Algebra.adjoin k (Set.range a))
  obtain ⟨u, hu⟩ := poly_surjective
    (⟨z.val * d, hm _ (Finset.mem_singleton_self _)⟩ : Algebra.adjoin k (Set.range a))
  have he : Subalgebra.inclusion i (poly k a u) = z * Subalgebra.inclusion i (poly k a v) := by
    rw [hu, hv]
    rfl
  have hd₀ : aeval (e ∘ a) v ≠ 0 := by
    rw [Function.comp_def, ← comp_aeval_apply, map_ne_zero_iff e e.injective]
    exact (congrArg Subtype.val hv).trans_ne hd'
  have ht := (M.eval_converges u).div (M.eval_converges v) hd₀
  have hq : aeval (e ∘ a) u / aeval (e ∘ a) v = (e ∘ S.val) z := by
    rw [Function.comp_def, ← comp_aeval_apply, ← comp_aeval_apply,
      show aeval a u = z.val * d from congrArg Subtype.val hu,
      show aeval a v = d from congrArg Subtype.val hv, map_mul,
      mul_div_cancel_right₀ _ ((map_ne_zero_iff e e.injective).mpr hd')]
    rfl
  rw [hq] at ht
  refine ht.congr' ?_
  filter_upwards [hb, M.principal_open hd₀] with n hn hn'
  obtain ⟨g, hg, hgn⟩ := hn
  rw [hgn, Function.comp_apply]
  change aeval (M.point n) u / aeval (M.point n) v = (M.graph n).val (g z)
  apply (div_eq_iff hn').mpr
  rw [← Matches.eval M hg, ← Matches.eval M hg, he, map_mul, map_mul]

/-- Every prescribed neighborhood works eventually. On a given graph
the whole tuple is obtained from a single homomorphism. -/
theorem near (hS : S.FG) (i : Algebra.adjoin k (Set.range a) ≤ S)
    (hs : S ≤ (IntermediateField.adjoin k (Set.range a)).toSubalgebra)
    {U : Set (S → ℂ_[p])} (hU : U ∈ 𝓝 (e ∘ S.val)) :
    ∀ᶠ n in atTop, ∃ g : S →ₐ[k] M.graph n, Matches M i g ∧ (M.graph n).val ∘ g ∈ U := by
  classical
  let P (n : ℕ) := ∃ g : S →ₐ[k] M.graph n, Matches M i g
  let b (n : ℕ) : S → ℂ_[p] :=
    if h : P n then (M.graph n).val ∘ h.choose else e ∘ S.val
  have hb : ∀ᶠ n in atTop, ∃ g : S →ₐ[k] M.graph n,
      Matches M i g ∧ b n = (M.graph n).val ∘ g := by
    filter_upwards [exists_extension M hS i hs] with n hn
    exact ⟨hn.choose, hn.choose_spec, dite_eq_left hn⟩
  filter_upwards [hb, (converges M i hs hb).eventually hU] with n hn hn'
  obtain ⟨g, hg, hgn⟩ := hn
  exact ⟨g, hg, hgn ▸ hn'⟩

end Graph

end
end SectionConjecture.LogBound.Equations
