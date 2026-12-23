import SectionConjecture.LogBound.SmallDivision.Field
import SectionConjecture.LogBound.Extension.Relift

/-!
# Field of the vertical logarithm at small points

For (12.5) we also need the logarithms on the universal extension.
The section has zero vertical coordinate in its own trivialization.
Fix the coefficients and radius of the cocycle once, uniformly in
the small point and in the depth.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.LogBound.SmallDivision

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G}

open IsUltrametricDist

namespace Disk

variable [IsUltrametricDist L] (B : Disk O L)

open Vertical Vertical.Coefficients
open scoped Classical

variable (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAlgebra F L] [Algebra.IsAlgebraic F L]

omit [CompleteSpace F] [Algebra.IsAlgebraic F L] in
private theorem on_progression {R : Type} [AddCommGroup R] {π : R →+ G.Point L}
    {f : R → L} (w : Coordinate O π f) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ S : Finset L in atTop,
      ∀ x : B.Point, Near B.s (O.atZero L) x.val t → Defined F B.s S x.val →
        ∀ Y : R, O.toChart.point x.val = π Y → f Y ∈ field F S →
          ∀ n : ℕ, f (n • Y) ∈ field F S := by
  obtain ⟨r, c, hr, _, hc, hl⟩ := lower_den B.spans w.nonzero
  filter_upwards [Ioc_mem_nhdsGT (lt_min hr B.pos)] with t ht
  have ht' := ht.2.trans (min_le_left _ _)
  have ht'' := ht.2.trans (min_le_right _ _)
  filter_upwards [B.stable F, w.closed_add F B.A B.spans] with S hm h x hx hx' Y hY hf n
  induction n with
  | zero => rw [zero_smul, w.zero]; exact zero_mem _
  | succ n ih =>
    have he : O.toChart.point (B.mult n x).val = π (n • Y) := by
      rw [B.point_mult, hY, map_nsmul]
    have hn := (B.near_mult n x ht.1.le ht'' hx).mono
      (mul_le_of_le_one_left ht.1.le (norm_natCast_le_one L _))
    have hd := norm_pos_iff.mp (hc.trans_le (hl _ _ (hn.mono ht') (hx.mono ht')))
    rw [succ_nsmul]
    exact (h _ _ _ _ he hY (B.den _ _) hd (hm _ hx' n) hx' ih hf).2

/-- Uniform field of the vertical entries. It does not require the
ground field k to be contained in a finite extension of F. -/
theorem vertical {n : ℕ} {V : Family G n} (s : V.Normalized O) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ S : Finset L in atTop,
      ∀ x : B.Point, Near B.s (O.atZero L) x.val t → Defined F B.s S x.val →
        ∀ z v, s.Logged (V.map x.val s.val) z v → ∀ i, v i ∈ field F S := by
  obtain ⟨A⟩ := Family.law s L
  have he := eventually_all.mpr fun i => B.on_progression F (A.regular i).some
  filter_upwards [he] with t ht
  filter_upwards [eventually_all.mpr ht] with S h x hx hx' z v hv i
  have : FiniteDimensional F (field F S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hS : IsClosed (field F S : Set L) :=
    (completeSpace_coe_iff_isComplete.mp (FiniteDimensional.complete F (field F S))).isClosed
  have hz : s.values (V.map x.val s.val) = 0 := by simpa using s.read x.val 0
  have hg := h i x hx hx' (V.map x.val s.val) (s.at_point _).symm
    (by simp only [hz, Pi.zero_apply]; exact zero_mem _)
  refine hS.mem_of_tendsto (hv.vertical i) (Eventually.of_forall fun j => ?_)
  exact (field F S).div_mem (hg j.factorial) ((field F S).natCast_mem _)

end Disk

end
end SectionConjecture.LogBound.SmallDivision
