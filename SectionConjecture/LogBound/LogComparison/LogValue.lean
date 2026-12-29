import SectionConjecture.LogBound.LogComparison.ChartInput

/-!
# Values of the logarithmic primitives at small points

Trperiod 779–855. Take the monomial sum on the selected differences.
Convergence is asserted only near zero. The same sum can be read
on a larger formal parameter space representing the point.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

noncomputable section

open SAV AV Vertical Vertical.Family FormalExtension InverseChart LocalSeries
open Filter Topology MvPowerSeries OAI.NumberTheory.Transcendence.PolyAction

variable {k K σ I : Type} [Field k] [NormedField K] [Algebra k K] {n r : ℕ}
  {G : AbVar k} {O : OriginChart G} {V : Family G n} {s : V.Normalized O}
  {u : σ → O.R} {b : Parameters O.origin u} {e : b.J ⊕ Fin n ≃ Fin r}
  (P : Primitive s e)

/-- The logarithm along the section, where the sum converges. -/
def value (x : O.R →ₐ[k] K) (i : Fin r) : K :=
  ∑' d, algebraMap k K (coeff d (P.series i)) * monoEval d (x ∘ b.coord)

variable [IsUltrametricDist K] [CompleteSpace K] {l : Filter I} {x : I → O.R →ₐ[k] K}

theorem read_value (hc : ∀ i, P.series i ∈ convergent (algebraMap k K) b.J)
    (hx : Near O.origin l x) (i : Fin r) :
    Reads (algebraMap k K) l (fun t => x t ∘ b.coord) (P.series i) (fun t => value P (x t) i) := by
  refine ⟨hc i, ?_⟩
  filter_upwards [eventually_converges (hc i) (hx.parameters b)] with t ht
  obtain ⟨y, hy⟩ := ht
  exact hy.summable.hasSum

theorem read_subst {T : Type} [Fintype T] {w : I → T → K} (hw : Tendsto w l (𝓝 0))
    (hc : ∀ i, P.series i ∈ convergent (algebraMap k K) b.J) (hx : Near O.origin l x)
    {a : O.R →ₐ[k] MvPowerSeries T k} (ha : ∀ r, constantCoeff (a r) = O.origin r)
    (ha' : ∀ r, Reads (algebraMap k K) l w (a r) (fun t => x t r)) (i : Fin r) :
    Reads (algebraMap k K) l w (subst (a ∘ b.coord) (P.series i))
      (fun t => value P (x t) i) :=
  Reads.subst hw (fun j => ha' (b.coord j))
    (fun j => (ha _).trans (b.coord_zero j)) (read_value P hc hx i)

end
end SectionConjecture.LogBound.LogComparison
