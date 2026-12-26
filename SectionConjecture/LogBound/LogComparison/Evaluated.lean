import SectionConjecture.LogBound.LogComparison.Cotangent
import SectionConjecture.LogBound.LogComparison.Factorial

/-!
# The actual logarithms at nearby points

Trperiod 779–855. On any family whose integer multiples all approach
the origin uniformly, the monomial sums agree with the factorial
limits defining the logarithms in the specified coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

open SAV AV Vertical Vertical.Family FormalExtension InverseChart LocalSeries
open Filter Topology

variable {k K σ ρ I : Type} [Field k] [CharZero k] [NormedField K] [CharZero K] [Algebra k K]
  [CompleteSpace K] [IsUltrametricDist K] [Fintype σ] {n r : ℕ}
  {G : AbVar k} {O : OriginChart G} {V : Family G n} {s : V.Normalized O}
  {u : σ → O.R} {b : Parameters O.origin u} {e : b.J ⊕ Fin n ≃ Fin r}
  {l : Filter I} {x : I → O.R →ₐ[k] K} {z : I → ℕ → O.R →ₐ[k] K}
  {f : O.R →ₐ[k] b.Series} (A : Law s K) (P : Primitive s e) (w : ρ → O.R)

include A in
theorem evaluated (D : ChartInput f (algebraMap k K))
    (hc : ∀ i, P.series i ∈ convergent (algebraMap k K) b.J)
    (hx : Near O.origin l x)
    (hz : ∀ a, ∀ U ∈ 𝓝 (algebraMap k K (O.origin a)), ∀ᶠ t in l, ∀ m, z t m a ∈ U)
    (hp : ∀ t m, O.toChart.point (z t m) = m • O.toChart.point (x t)) :
    ∀ᶠ t in l, ∀ a v, s.Logged (V.map (x t) s.val) a v → ∀ i,
      Evaluates (algebraMap k K) (x t ∘ b.coord) (RegularForms.entries P w i)
        (Sum.elim (a ∘ w) v i) := by
  filter_upwards [multiples A P D hc hx hz hp, eventually_all.mpr fun i =>
    (read_value P hc hx i).2] with t hm ht a v h i
  have he (j) := factorial P hc (hp t) hm h j
  cases i with
  | inl c =>
    rw [RegularForms.entries, Sum.elim_inl, Sum.elim_inl, Function.comp_apply,
      ← base_entry b h.base]
    refine weighted_sum (fun j => ?_) _ Finset.univ
    have hj := ht (e (.inl j))
    rw [he, pack_base] at hj
    exact hj
  | inr c =>
    have hj := ht (e (.inr c))
    rw [he, pack_vector] at hj
    exact hj

end SectionConjecture.LogBound.LogComparison
