import SectionConjecture.LogBound.LogComparison.AdditionInputs
import SectionConjecture.LogBound.LogComparison.LogValue

/-!
# Additivity near the origin

Trperiod 779–855. Specialize the formal addition identity for the
primitive on the normalized section. The vertical correction is
the actual difference of the lifts to the extension.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

open SAV AV Vertical Vertical.Family FormalExtension InverseChart LocalSeries
open Filter Topology MvPowerSeries

variable {k K σ I : Type} [Field k] [CharZero k] [NormedField K] [Algebra k K]
  [IsUltrametricDist K] [CompleteSpace K] {n r : ℕ}
  {G : AbVar k} {O : OriginChart G} {V : Family G n} {s : V.Normalized O}
  {u : σ → O.R} {b : Parameters O.origin u} {e : b.J ⊕ Fin n ≃ Fin r}
  {l : Filter I} {x y z : I → O.R →ₐ[k] K} {v : I → Fin n → K}
  {f : O.R →ₐ[k] b.Series} (A : Law s K) (P : Primitive s e)

omit [CharZero k] [Algebra k K] [CompleteSpace K] in
theorem read_vertical {T : Type} {w : I → T → K} {ψ : k →+* K}
    (e : b.J ⊕ Fin n ≃ Fin r) {v' : Fin n → MvPowerSeries T k}
    (h : ∀ j, Reads ψ l w (v' j) (fun t => v t j)) (i : Fin r) :
    Reads ψ l w (pack e 0 v' i) (fun t => pack e 0 (v t) i) := by
  obtain ⟨j | j, rfl⟩ := e.surjective i
  · simp only [pack_base, Pi.zero_apply]
    simpa only [map_zero] using (Reads.const (ψ := ψ) (l := l) (x := w) 0)
  · simp only [pack_vector]
    exact h j

variable [Fintype σ]

include A in
theorem add_value (D : ChartInput f (algebraMap k K))
    (hc : ∀ i, P.series i ∈ convergent (algebraMap k K) b.J)
    (hx : Near O.origin l x) (hy : Near O.origin l y) (hz : Near O.origin l z)
    (he : ∀ t, V.map (x t) s.val + V.map (y t) s.val = split s (z t) (v t)) :
    ∀ᶠ t in l, ∀ i, value P (z t) i + pack e 0 (v t) i =
      value P (x t) i + value P (y t) i := by
  have hw := inputs_tendsto b hx hy
  obtain ⟨a, c, d, v', ha₀, hc₀, hd₀, hv₀, hs, ha, hc', hd, hv⟩ :=
    addition_inputs A D hx hy he
  refine eventually_all.mpr fun i => ?_
  have h₁ := (read_subst P hw hc hz hd₀ hd i).add (read_vertical e hv i)
  have h₂ := (read_subst P hw hc hx ha₀ ha i).add (read_subst P hw hc hy hc₀ hc' i)
  rw [P.addition ha₀ hc₀ hd₀ hv₀ hs] at h₁
  exact (h₁.2.and h₂.2).mono fun _ h => h.1.unique h.2

end SectionConjecture.LogBound.LogComparison
