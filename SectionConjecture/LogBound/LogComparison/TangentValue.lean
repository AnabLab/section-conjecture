import SectionConjecture.LogBound.LogComparison.LogValue

/-!
# First-order approximation on the section

Trperiod 779–855. In the selected coordinates, the differential of
the formal logarithm at zero is the identity. Its vertical block on
the section has zero linear part.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

open SAV AV Vertical FormalExtension InverseChart LocalSeries
open Filter Topology MvPowerSeries

variable {k K σ I : Type} [Field k] [NormedField K] [Algebra k K] {n r : ℕ}
  {G : AbVar k} {O : OriginChart G} {V : Family G n} {s : V.Normalized O}
  {u : σ → O.R} {b : Parameters O.origin u} {e : b.J ⊕ Fin n ≃ Fin r}
  (P : Primitive s e)

theorem linear (i : Fin r) (j : b.J) :
    coeff (Finsupp.single j 1) (P.series i) =
      coeff (Finsupp.single j 1) (pack e X 0 i : b.Series) := by
  classical
  rw [Primitive.series, RegularForms.base_restrict, coeff_killCompl, Finsupp.embDomain_single,
    P.log.2.1]
  change (if e (.inl j) = i then 1 else 0) = _
  obtain ⟨l | l, rfl⟩ := e.surjective i
  · rw [pack_base, coeff_X]
    simp only [Finsupp.single_left_inj one_ne_zero, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
  · simp

theorem linear_value (x : b.J → K) (i : Fin r) :
    Evaluates (algebraMap k K) x (pack e X 0 i : b.Series) (pack e x 0 i) := by
  obtain ⟨j | j, rfl⟩ := e.surjective i
  · rw [pack_base, pack_base]
    exact Evaluates.variable_eval _
  · rw [pack_vector, pack_vector]
    simpa only [map_zero, Pi.zero_apply] using (Evaluates.const (ψ := algebraMap k K) (x := x) 0)

variable [IsUltrametricDist K] [CompleteSpace K]

theorem tangent_limit (hc : ∀ i, P.series i ∈ convergent (algebraMap k K) b.J)
    {l : Filter I} {x : I → O.R →ₐ[k] K} (hx : Near O.origin l x)
    {t : I → K} {z : b.J → K}
    (ht : Tendsto (fun n j => x n (b.coord j) / t n) l (𝓝 z)) (i : Fin r) :
    Tendsto (fun n => value P (x n) i / t n) l (𝓝 (pack e z 0 i)) := by
  let g : b.Series := pack e X 0 i
  have hg : g ∈ convergent (algebraMap k K) b.J := by
    unfold g
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · rw [pack_base]; exact var_mem _
    · rw [pack_vector]; exact zero_mem _
  have h₀ : constantCoeff (P.series i - g) = 0 := by
    have hg₀ : constantCoeff g = 0 := pack_centered e constantCoeff_X (fun _ => map_zero _) i
    rw [map_sub, P.origin, hg₀, sub_zero]
  have h₁ (j) : coeff (Finsupp.single j 1) (P.series i - g) = 0 := by
    rw [map_sub, linear P, sub_self]
  have he : ∀ᶠ n in l, Evaluates (algebraMap k K) (x n ∘ b.coord) (P.series i - g)
      (value P (x n) i - pack e (x n ∘ b.coord) 0 i) := by
    filter_upwards [(read_value P hc hx i).2] with n hn
    unfold Evaluates at *
    simpa only [map_sub, sub_mul] using hn.sub (linear_value (e := e) (x n ∘ b.coord) i)
  have h := divided_limit (sub_mem (hc i) hg) h₀ h₁ (hx.parameters b) ht he
  have h' : Tendsto (fun n => pack e (x n ∘ b.coord) 0 i / t n) l (𝓝 (pack e z 0 i)) := by
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · simp only [pack_base, Function.comp_apply]
      exact tendsto_pi_nhds.mp ht j
    · simp only [pack_vector, Pi.zero_apply, zero_div]
      exact tendsto_const_nhds
  simpa only [sub_div, sub_add_cancel, zero_add] using h.add h'

end SectionConjecture.LogBound.LogComparison
