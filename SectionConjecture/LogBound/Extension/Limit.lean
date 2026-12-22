import SectionConjecture.LogBound.Extension.Coefficients
import Mathlib.NumberTheory.Padics.Complex

/-!
# Convergence in the algebraic closure of the local field

§10 after (10.2) and §12 (12.1). A single finite extension contains
the whole tail of the divided factorial sequence in each vertical
coordinate. Completeness is applied only on this finite extension.
-/

open Filter Topology SAV IsUltrametricDist
open scoped Classical

namespace SectionConjecture.LogBound.Vertical

open AV AV.Local Coefficients

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {B : Type} [AddCommGroup B] {p : ℕ}

namespace Coordinate

section

variable {L : Type} [NormedField L] [Algebra k L] [IsUltrametricDist L] [CharZero L]
  {π : B →+ G.Point L} {f : B → L}

/-- Choose a multiple inside both principal opens. Every further
integer multiple can be computed by repeated addition without
leaving those opens. The coefficients for the whole calculation
generate a single finitely generated extension of F. -/
theorem progression (w : Coordinate O π f) (hp : p.Prime) (hv : ‖(p : L)‖ < 1)
    (Y : B) (hY : Returns O (π Y)) (F : Type) [Field F] [Algebra F L] :
    ∃ (m : ℕ) (S : Finset L), 0 < m ∧
      ∀ q : ℕ, f (q • m • Y) ∈ field F S := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := O.R)
  obtain ⟨T⟩ := scaledLaw O hp hv hs
  obtain ⟨A⟩ := addition_exists O L
  obtain ⟨r, hr, hr', hd⟩ := T.small_radius
  obtain ⟨a, c, ha, _, hc, hc'⟩ := lower_den hs A.nonzero
  obtain ⟨b, d, hb, _, hD, hD'⟩ := lower_den hs w.nonzero
  let t := min r (min a b)
  have ht : 0 < t := by unfold t; positivity
  have tr : t ≤ r := min_le_left _ _
  have ta : t ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have tb : t ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m, x, hm, hx, hx'⟩ := hY s t ht
  have ho : O.toChart.point x = π (m • Y) := by rw [hx, map_nsmul]
  have hn : Near s (O.atZero L) x t := fun a ha => (hx' a ha).le
  have hd' := (mul_le_mul_of_nonneg_left tr T.positive.le).trans hd
  choose y hy using T.toLaw.scaled T.hp T.hv T.positive.le T.bound ht.le (tr.trans hr') hd' hn
  have hpoint (q : ℕ) : O.toChart.point (y q) = π (q • m • Y) := by
    rw [(hy q).1, map_nsmul, ho]
  have hnear (q : ℕ) : Near s (O.atZero L) (y q) t :=
    (hy q).2.1.mono (mul_le_of_le_one_left ht.le (norm_natCast_le_one L q))
  have defn (u : O.R →ₐ[k] L) : ∀ᶠ S : Finset L in atTop, Defined F s S u :=
    (eventually_all_finset s).mpr fun i _ => eventually_mem F (u i)
  obtain ⟨S, had, hxS, hzero, hvS⟩ := ((w.closed_add F A hs).and
    ((defn x).and ((defn (y 0)).and (eventually_mem F (f (m • Y)))))).exists
  have hi (q : ℕ) : Defined F s S (y q) ∧ f (q • m • Y) ∈ field F S := by
    induction q with
    | zero => exact ⟨hzero, by rw [zero_smul, w.zero]; exact zero_mem _⟩
    | succ q ih =>
      have hA := norm_pos_iff.mp (hc.trans_le (hc' _ _ ((hnear q).mono ta) (hn.mono ta)))
      have hw := norm_pos_iff.mp (hD.trans_le (hD' _ _ ((hnear q).mono tb) (hn.mono tb)))
      have he := had _ _ _ _ (hpoint q) ho hA hw ih.1 hxS ih.2 hvS
      have heq : A.get (pair (y q) x) = y (q + 1) := O.toChart.point_injective (by
        rw [A.point_sum _ _ hA, (hy q).1, (hy (q+1)).1, succ_nsmul])
      rw [heq] at he
      rw [succ_nsmul]
      exact he
  exact ⟨m, S, hm, fun q => (hi q).2⟩

/-- Every sufficiently late factorial index belongs to this
progression. The ambient field L can have infinite degree. -/
theorem finite_tail (w : Coordinate O π f) (hp : p.Prime) (hv : ‖(p : L)‖ < 1)
    (Y : B) (hY : Returns O (π Y)) (F : Type) [Field F] [Algebra F L]
    [Algebra.IsAlgebraic F L] :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧
      ∀ᶠ n in atTop, divided f Y n ∈ E := by
  obtain ⟨m, S, hm, h⟩ := w.progression hp hv Y hY F
  refine ⟨field F S, IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x), ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  apply (field F S).div_mem _ ((field F S).natCast_mem _)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hm hn
  rw [hq, mul_comm m, mul_smul]
  exact h q

end

variable [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {π : B →+ G.Point (PadicAlgCl p)} {f : B → PadicAlgCl p}

/-- The vertical component of the logarithm exists in the algebraic
closure itself. The assumed logarithm is only for the abelian projection.
No properness hypothesis is made on the total group. -/
theorem limit (w : Coordinate O π f) {Y : B} {z : O.R → PadicAlgCl p}
    (hz : O.HasLog (π Y) z) :
    ∃ v : PadicAlgCl p, Tendsto (divided f Y) atTop (𝓝 v) := by
  have hp : p.Prime := Fact.out
  have hv : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hy := returns_of_log hz
  obtain ⟨E, hE, ht⟩ := w.finite_tail hp hv Y hy ℚ_[p]
  have hc : IsComplete (E : Set (PadicAlgCl p)) :=
    completeSpace_coe_iff_isComplete.mp (FiniteDimensional.complete ℚ_[p] E)
  obtain ⟨v, _, h⟩ := hc _ (w.cauchy hp hv Y hy) (le_principal_iff.mpr ht)
  exact ⟨v, h⟩

end Coordinate
end
end SectionConjecture.LogBound.Vertical
