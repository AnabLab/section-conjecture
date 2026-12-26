import SectionConjecture.LogBound.Extension.Relift

/-!
# Extension of the factorial limits

Trperiod 779–855. The values of the factorial logarithm of the
given extension are preserved by the embedding of the local field
into its completion. It suffices to compare section coordinates
on the tail where the multiples lie in the chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

open SAV AV Vertical Vertical.Family Filter Topology

variable {k L K : Type} [Field k] [NormedField L] [NormedField K]
  [Algebra k L] [Algebra k K] {n : ℕ} {G : AbVar k} {O : OriginChart G}
  {V : Family G n} {s : V.Normalized O}

theorem extend (φ : L →ₐ[k] K) (hφ : Continuous φ) {Y : V.B L}
    {a : O.R → L} {v : Fin n → L} (h : s.Logged Y a v) :
    s.Logged (V.map φ Y) (φ ∘ a) (φ ∘ v) := by
  obtain ⟨g, hg, ha⟩ := h.base
  constructor
  · refine ⟨fun m => φ.comp (g m), ?_, fun r => ⟨?_, ?_⟩⟩
    · filter_upwards [hg] with m hm
      rw [← Chart.map_point, hm, map_nsmul, V.project]
    · have he : φ (O.atZero L r) = O.atZero K r := φ.commutes _
      rw [← he]
      exact (hφ.tendsto _).comp (ha r).1
    · have he : φ (O.atZero L r) = O.atZero K r := φ.commutes _
      refine ((hφ.tendsto _).comp (ha r).2).congr' ?_
      filter_upwards with m
      rw [Function.comp_apply, map_div₀, map_sub, he, map_natCast, AlgHom.comp_apply]
  · intro j
    refine ((hφ.tendsto _).comp (h.vertical j)).congr' ?_
    filter_upwards [hg] with m hm
    have he := congrArg (V.map φ) (s.decompose (m.factorial • Y) (g m) (by rw [map_nsmul, hm]))
    rw [map_add, V.comp, V.vector, map_nsmul] at he
    have hv := s.read (φ.comp (g m)) (φ ∘ s.values (m.factorial • Y))
    rw [he] at hv
    change φ (s.values (m.factorial • Y) j / (m.factorial : L)) =
      s.values (m.factorial • V.map φ Y) j / (m.factorial : K)
    rw [hv, Function.comp_apply, map_div₀, map_natCast]

end SectionConjecture.LogBound.LogComparison
