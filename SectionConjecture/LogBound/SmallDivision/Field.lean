import SectionConjecture.LogBound.SmallDivision.Variation

/-!
# One completion before varying the division level

In the arc of §12 (`lem:arc`) the finite local field must be fixed
before the unbounded dyadic levels. The coefficient field can be
enlarged by any further finite set. The same field works for all
centers whose chosen generators already belong to it.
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

open scoped Classical
open Vertical.Coefficients

variable [CharZero L] (hc : B.CompleteMultiples) {p : ℕ} (ho : Odd p) (hv : ‖(p : L)‖ < 1)

theorem uniform_field (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAlgebra F L] [Algebra.IsAlgebraic F L] (t : Finset O.R) :
    ∀ᶠ S : Finset L in atTop, FiniteDimensional F (field F S) ∧
      ∀ x : B.Point, Defined F B.s S x.val → ∀ r : ℕ,
        let y := B.root hc ho hv r x
        Defined F B.s S y.val ∧ Defined F t S y.val ∧
          ∀ z, O.HasLog (O.toChart.point y.val) z → ∀ a ∈ t, z a ∈ field F S := by
  have h : ∀ᶠ S : Finset L in atTop, ∀ a ∈ t, ∀ x : O.R →ₐ[k] L,
      Defined F B.s S x → x a ∈ field F S :=
    (eventually_all_finset t).mpr fun a _ => regular F B.spans a
  filter_upwards [B.stable F, h] with S hs ht
  have hf : FiniteDimensional F (field F S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hS : IsClosed (field F S : Set L) :=
    (completeSpace_coe_iff_isComplete.mp (FiniteDimensional.complete F (field F S))).isClosed
  refine ⟨hf, ?_⟩
  intro x hx r y
  have hy : Defined F B.s S y.val := by
    obtain ⟨v, hv'⟩ := B.root_tendsto hc ho hv r
    intro a ha
    exact hS.mem_of_tendsto (hv' x a)
      (Eventually.of_forall fun i => hs x hx (v i) a ha)
  refine ⟨hy, fun a ha => ht a ha _ hy, ?_⟩
  rintro z ⟨u, hu, hz⟩ a ha
  have h₀ := ht a ha _ (hs x hx 0)
  rw [B.mult_zero] at h₀
  apply hS.mem_of_tendsto (hz a).2
  filter_upwards [hu] with n hn
  have he : u n = (B.mult n.factorial y).val :=
    O.toChart.point_injective (hn.trans (B.point_mult _ _).symm)
  rw [he]
  exact (field F S).div_mem ((field F S).sub_mem (ht a ha _ (hs y hy _)) h₀)
    ((field F S).natCast_mem _)

end Disk

end
end SectionConjecture.LogBound.SmallDivision
