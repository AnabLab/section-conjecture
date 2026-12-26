import SectionConjecture.LogBound.LogComparison.Multiples
import SectionConjecture.LogBound.LogComparison.TangentValue
import SectionConjecture.LogBound.Extension.Relift

/-!
# Comparison with the factorial logarithm

Trperiod 779–855. Divide the formula for each factorial multiple
by the factorial. The primitive at the multiple contributes the
base tangent vector, and the cocycle contributes the vertical
logarithm in the original section.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

open SAV AV Vertical Vertical.Family FormalExtension InverseChart LocalSeries
open Filter Topology

variable {k K σ : Type} [Field k] [NormedField K] [CharZero K] [Algebra k K]
  [CompleteSpace K] [IsUltrametricDist K] {n r : ℕ}
  {G : AbVar k} {O : OriginChart G} {V : Family G n} {s : V.Normalized O}
  {u : σ → O.R} {b : Parameters O.origin u} {e : b.J ⊕ Fin n ≃ Fin r}
  (P : Primitive s e)

theorem factorial (hc : ∀ i, P.series i ∈ convergent (algebraMap k K) b.J)
    {x : O.R →ₐ[k] K} {z : ℕ → O.R →ₐ[k] K}
    (hp : ∀ m, O.toChart.point (z m) = m • O.toChart.point x)
    (hm : ∀ m i, value P (z m) i + pack e 0 (fibre s x m) i = m • value P x i)
    {a : O.R → K} {v : Fin n → K} (h : s.Logged (V.map x s.val) a v) (i : Fin r) :
    value P x i = pack e (a ∘ b.coord) v i := by
  obtain ⟨g, hg, ha⟩ := h.base
  have hn : Near O.origin atTop g := fun t => (ha t).1
  have ht : Tendsto (fun m : ℕ => fun j => g m (b.coord j) / (m.factorial : K))
      atTop (𝓝 (a ∘ b.coord)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have hz : O.atZero K (b.coord j) = 0 := by
      change algebraMap k K (O.origin _) = _
      rw [b.coord_zero, map_zero]
    simpa only [hz, sub_zero, Function.comp_apply] using (ha (b.coord j)).2
  have hv : Tendsto (fun m : ℕ => pack e 0 (fibre s x m.factorial) i / (m.factorial : K))
      atTop (𝓝 (pack e 0 v i)) := by
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · simp only [pack_base, Pi.zero_apply, zero_div]
      exact tendsto_const_nhds
    · simp only [pack_vector]
      exact h.vertical j
  have he := (tangent_limit P hc hn ht i).add hv
  have heq : pack e (a ∘ b.coord) 0 i + pack e 0 v i = pack e (a ∘ b.coord) v i := by
    obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp
  rw [heq] at he
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds he ?_
  filter_upwards [hg] with m hm'
  have hz : g m = z m.factorial := O.toChart.point_injective (by
    rw [hm', s.at_point, hp])
  rw [hz, ← add_div, hm, nsmul_eq_mul, mul_div_assoc, mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

end SectionConjecture.LogBound.LogComparison
