import SectionConjecture.AbelianVarieties.Subvariety.Affine
import SectionConjecture.AbelianVarieties.Subvariety.Lift
import SectionConjecture.AbelianVarieties.Tangent

/-!
# A common tangent frame for the two primes in Proposition 7.4

The parameters and the coefficients expressing every differential
in those parameters are chosen over the ground field. The point,
the field of values and its topology are all quantified afterwards.
-/

open SAV

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}

theorem OriginChart.HasLog.expansion {L : Type} [Field L] [Algebra k L]
    [TopologicalSpace L] [T2Space L] [IsTopologicalRing L] {O : OriginChart G}
    {P : G.Point L} {z : O.R → L} (hz : O.HasLog P z)
    {d : ℕ} {b : Fin d → O.R} (hb : ∀ j, O.origin (b j) = 0)
    {x t : O.R} (ht : O.origin t ≠ 0) {w : Fin d → O.R}
    (he : z ((∑ j, w j * b j) - t * (x - algebraMap k O.R (O.origin x))) = 0) :
    z x = ∑ j, z (b j) * algebraMap k L (O.origin (w j) / O.origin t) := by
  have ht' := (map_ne_zero_iff (algebraMap k L) (algebraMap k L).injective).mpr ht
  have hsub : z (x - algebraMap k O.R (O.origin x)) = z x := by
    change hz.linear _ = _
    rw [map_sub, hz.linear_apply, hz.linear_apply, hz.on_scalars, sub_zero]
  have hxy : (∑ j, algebraMap k L (O.origin (w j)) * z (b j)) =
      algebraMap k L (O.origin t) * z x := by
    change hz.linear _ = 0 at he
    rw [map_sub, map_sum, sub_eq_zero] at he
    simp only [hz.linear_apply, hz.mul, hsub, map_sub,
      OriginChart.atZero, AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes, hb,
      map_zero, sub_self, mul_zero, zero_add] at he
    exact he
  apply mul_left_cancel₀ ht'
  rw [← hxy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_div₀]
  field_simp

namespace Subvariety

variable [IsAlgClosed k] (A : Subvariety G)

/-- A single list of parameters and a matrix for all the logarithms
along the subgroup, independently of the field of values. -/
theorem full_log_frame (O : OriginChart G) :
    ∃ d : ℕ, (d : WithBot ℕ∞) ≤ A.dim ∧
      ∃ (b : Fin d → O.R) (M : Fin d → O.R → k),
        ∀ {L : Type} [Field L] [Algebra k L] [TopologicalSpace L] [T2Space L]
          [IsTopologicalRing L] {P : G.Point L} {z : O.R → L}, O.HasLog P z →
          (∀ r ∈ O.toChart.vanishing A.carrier, z r = 0) →
          ∀ x, z x = ∑ j, z (b j) * algebraMap k L (M j x) := by
  have hI (r) (hr : r ∈ O.toChart.vanishing A.carrier) : O.origin r = 0 :=
    Chart.apply_eq_zero_of_mem_vanishing O.origin (by rw [O.point_origin]; exact A.zero) hr
  have := A.quotient_regular O.toChart
  obtain ⟨d, hd, b, hb, he⟩ := lift_parameters _ O.origin hI
  choose t ht w hw using he
  refine ⟨d, hd.trans (A.quotient_dim O.toChart), b,
    fun j x => O.origin (w x j) / O.origin (t x), ?_⟩
  intro L _ _ _ _ _ P z hz hv x
  exact hz.expansion hb (ht x) (hv _ (hw x))

/-- Finite-coordinate form for the common matrix in Proposition 7.4
(`prop:omit`). No linear independence of the chosen functions is needed. -/
theorem log_frame (O : OriginChart G) {ι : Type} (a : ι → O.R) :
    ∃ d : ℕ, (d : WithBot ℕ∞) ≤ A.dim ∧ ∃ M : Fin d → ι → k,
      ∀ {L : Type} [Field L] [Algebra k L] [TopologicalSpace L] [T2Space L]
        [IsTopologicalRing L] {P : G.Point L} {z : O.R → L}, O.HasLog P z →
        (∀ b ∈ O.toChart.vanishing A.carrier, z b = 0) →
        ∃ c : Fin d → L, ∀ i, z (a i) = ∑ j, c j * algebraMap k L (M j i) := by
  obtain ⟨d, hd, b, M, h⟩ := A.full_log_frame O
  refine ⟨d, hd, fun j i => M j (a i), ?_⟩
  intro L _ _ _ _ _ P z hz hv
  exact ⟨fun j => z (b j), fun i => h hz hv (a i)⟩

end Subvariety
end
end SectionConjecture.AV
