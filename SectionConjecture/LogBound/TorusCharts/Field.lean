import SectionConjecture.LogBound.TorusCharts.Values
import SectionConjecture.LogBound.Extension.Coefficients

/-!
# Local coefficients of the graph

Section 12 and Lemma 12.2 (`lem:equations`). A fixed finite list
of coefficients suffices uniformly on every point of the chart.
The whole algebraic closure of the number field need not lie in
the chosen finite local field.
-/

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AV Division SmallDivision MvPolynomial RationalJets

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {σ τ ρ : Type} {n : ℕ} {u : σ → O.R}

open Filter Vertical.Coefficients
open scoped Classical

variable (F : Type) [Field F] {L : Type} [NormedField L] [Algebra k L] [Algebra F L]

/-- Adjoin only the constants appearing in a fixed polynomial. -/
theorem polynomial (p : MvPolynomial σ k) :
    ∀ᶠ J : Finset L in atTop, ∀ x : σ → L, (∀ i, x i ∈ field F J) →
      aeval x p ∈ field F J := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    filter_upwards [Vertical.Coefficients.eventually_mem F (algebraMap k L c)] with J hc x _
    rwa [aeval_C]
  | add p q hp hq =>
    filter_upwards [hp, hq] with J hp hq x hx
    rw [map_add]
    exact (field F J).add_mem (hp x hx) (hq x hx)
  | mul_X p i hp =>
    filter_upwards [hp] with J hp x hx
    rw [map_mul, aeval_X]
    exact (field F J).mul_mem (hp x hx) (hx i)

/-- Uniformly over the chart, adding a fixed rational tuple
to the division data requires only an initial enlargement of
the same finite set. -/
theorem closed [Finite τ] (P : Data k σ τ) :
    ∀ᶠ J : Finset L in atTop, ∀ (x : σ → L) (y : τ → L), (∀ i, x i ∈ field F J) →
      P.Defined x → P.Solves x y → ∀ j, y j ∈ field F J := by
  filter_upwards [eventually_all.mpr (fun j => polynomial (L := L) F (P.num j)),
    eventually_all.mpr (fun j => polynomial (L := L) F (P.den j))] with J hn hd x y h hx hy j
  have he : y j = aeval x (P.num j) / aeval x (P.den j) :=
    (eq_div_iff (hx j).ne_zero).mpr ((mul_comm _ _).trans (hy j))
  rw [he]
  exact (field F J).div_mem (hn j x h) (hd j x h)

end
end SectionConjecture.LogBound.TorusCharts
