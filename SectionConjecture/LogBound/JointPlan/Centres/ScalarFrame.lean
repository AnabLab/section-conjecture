import SectionConjecture.LogBound.JointPlan.Centres.AdaptedDisplays
import SectionConjecture.LogBound.JointPlan.Centres.RowLevels

/-!
# The long scalar flag in parameter coordinates

Drop the moving polynomial by inserting zero in its parameter block.
This gives exactly the dormant test. A single change of output variables
can be applied before testing the same boxes, without having to construct
adapted bases one level at a time.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.NumberTheory.PadicHodge
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags
open scoped Alphabet

variable {S : Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {A : HodgeData S H}
    {arc : Bool} {p : Location A arc} (E : Extension p)

/-- The dormant boxes form a bounded decreasing filtration on all parameters. -/
theorem finite_dormantBox : FiniteFiltration (dormantBox E) where
  anti := by
    intro i j hij q hq
    rw [mem_dormantBox] at hq ⊢
    exact ⟨(A.coefficient arc).opposed.antiF (sub_le_sub_right hij _) hq.1,
      fun μ ν hν => hq.2.1 μ ν (hν.trans_le hij),
      fun hi => hq.2.2.1 (hi.trans_le hij),
      fun l hl => hq.2.2.2 l (hl.trans_le hij)⟩
  high := by
    classical
    let m := Finset.univ.sup (dormantLevel A)
    refine ⟨(m : ℤ) + 1, Submodule.finrank_eq_zero.mp ?_⟩
    rw [finrank_dormantBox E A.order_pos, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    have hi : dormantLevel A k ≤ m := Finset.le_sup (f := dormantLevel A) (Finset.mem_univ k)
    have := (Finset.mem_filter.mp hk).2
    omega
  low := by
    refine ⟨0, top_unique fun q _ => ?_⟩
    rw [mem_dormantBox]
    refine ⟨?_, fun μ ν hν => by omega, fun hR => by omega, fun l hl => by omega⟩
    rw [coefficient_F_eq_top A arc (by omega)]
    trivial

namespace WireSide

variable {W I X O : FI}

local notation "Z" => systems W h d R I X O

/-- The independent coefficient copy and scalar inputs in the long display. -/
def scalarIn : (LongScalar Z → ℂ) →ₗ[ℂ] (Param (systems W h d R I X O).shape h d R → ℂ) where
  toFun q := Param.mk 0 (fun i => q (.inl (.inl i))) (fun i => q (.inl (.inr i)))
    (q (.inr (.inl ()))) (fun i => q (.inr (.inr (.inl i))))
    (fun i => q (.inr (.inr (.inr (.inl i))))) (fun i => q (.inr (.inr (.inr (.inr i)))))
  map_add' q q' := by rw [Param.mk_add, zero_add]; rfl
  map_smul' a q := by rw [RingHom.id_apply, Param.mk_smul, smul_zero]; rfl

variable (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ)
    (x n : X.α → ℂ) (o : O.α → ℂ)

theorem scalarIn_vector :
    scalarIn (scalarVector (W := W) D i t x n o) =
      Param.mk (S := (systems W h d R I X O).shape) 0 D i t x n o := rfl

theorem scalarIn_injective :
    Function.Injective (scalarIn (W := W) (h := h) (d := d) (R := R)
      (I := I) (X := X) (O := O)) := by
  intro q q' eq
  funext j
  rcases j with ((j | j) | ⟨⟩ | j | j | j)
  · exact congrFun (congrArg Param.D eq) j
  · exact congrFun (congrArg Param.I eq) j
  · exact congrArg Param.c eq
  · exact congrFun (congrArg Param.x eq) j
  · exact congrFun (congrArg Param.n eq) j
  · exact congrFun (congrArg Param.output eq) j

variable {B : HodgeData (systems W h d R I X O).shape H} {b : Location B arc} (F : Extension b)

/-- One basis for the pullback, including an optional linear change on parameters. -/
theorem scalar_frame_of_equiv (T : (Param (systems W h d R I X O).shape h d R → ℂ) ≃ₗ[ℂ] (Param (systems W h d R I X O).shape h d R → ℂ)) :
    ∃ L : BlockFrame (LongScalar Z), ∀ k D i t x n o,
      scalarVector (W := W) D i t x n o ∈ L.tape k ↔
        T (Param.mk 0 D i t x n o) ∈ dormantBox F k := by
  let f : (LongScalar Z → ℂ) →ₗ[ℂ] (Param (systems W h d R I X O).shape h d R → ℂ) := T.toLinearMap ∘ₗ scalarIn
  let G : Tape ℂ (LongScalar Z) := fun k => (dormantBox F k).comap f
  have hG : FiniteFiltration G := by
    have h := finite_dormantBox F
    refine ⟨fun _ _ e => Submodule.comap_mono (h.anti e), ?_, ?_⟩
    · obtain ⟨k, hk⟩ := h.high
      refine ⟨k, ?_⟩
      change (dormantBox F k).comap f = ⊥
      rw [hk]
      exact LinearMap.ker_eq_bot.mpr (T.injective.comp scalarIn_injective)
    · obtain ⟨k, hk⟩ := h.low
      exact ⟨k, show (dormantBox F k).comap f = ⊤ by rw [hk, Submodule.comap_top]⟩
  obtain ⟨L, hL⟩ := BlockFrame.exists_of_finite hG
  refine ⟨L, fun k D i t x n o => ?_⟩
  rw [hL]
  rfl

/-- The independent D block is tested once, with the original centred output. -/
theorem dormant_scalar_frame :
    ∃ L : BlockFrame (LongScalar Z), ∀ k D i t x n o,
      scalarVector (W := W) D i t x n o ∈ L.tape k ↔ F.scalarDormant k D i t x n o := by
  obtain ⟨L, hL⟩ := scalar_frame_of_equiv F (LinearEquiv.refl ℂ _)
  refine ⟨L, fun k D i t x n o => ?_⟩
  rw [hL, LinearEquiv.refl_apply, mem_dormantBox]
  exact ⟨fun h => h.2, fun h => ⟨Submodule.zero_mem _, h⟩⟩

end WireSide

end SectionConjecture.LogBound.JointPlan.Centres
