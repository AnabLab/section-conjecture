import SectionConjecture.LogBound.JointPlan.Centres.SplitScalarFrame

/-!
# A common bound for the split scalar basis and its inverse

The maximum of the two monomial counts suffices. The centre estimate
is separate from the potentially much larger active conversion bound.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Restriction
open scoped Alphabet

private theorem slice_entry_le {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (e : ι → κ) (he : Function.Injective e) (f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ l a, ‖f (Pi.single a 1) l‖ ≤ C) (l : ι) (a : κ) :
    ‖f (Pi.single a 1 ∘ e) l‖ ≤ C := by
  by_cases ha : ∃ u, e u = a
  · obtain ⟨u, rfl⟩ := ha
    have eq : (Pi.single (e u) 1 : κ → ℂ) ∘ e = Pi.single u 1 := by
      funext i
      simp [Pi.single_apply, he.eq_iff]
    rw [eq]
    exact hf l u
  · have eq : (Pi.single a 1 : κ → ℂ) ∘ e = 0 := by
      funext i
      exact Pi.single_eq_of_ne (M := fun _ => ℂ) (show e i ≠ a from fun h => ha ⟨i, h⟩) 1
    rw [eq, map_zero, Pi.zero_apply, norm_zero]
    exact hC

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}

local notation "L" => LongScalar (systems W h d R I X O)

def splitScalarPrice (h R N : ℕ) (B : ℝ) : ℝ :=
  centredPrice (max (Fintype.card (Low (Fin h) R)) N) (2 * R - 1) B

variable (A : HodgeData (systems W h d R I X O).shape H) {B : ℝ}

include A in
/-- Each endpoint monomial is also an output monomial, with all other
exponents zero. The price therefore only needs the output size. -/
theorem card_low_endpoint_le_output :
    Fintype.card (Low (Fin h) R) ≤ Fintype.card O.α := by
  have hs : Function.Injective A.endpointSlot := by
    intro i j e
    exact Sum.inl.inj (A.jets.torusAndLie.injective (Sum.inl.inj (A.outputCoordinates.injective e)))
  let f : Low (Fin h) R → Low A.outputVariables.α (2 * R - 1) :=
    fun u => ⟨u.val.mapDomain A.endpointSlot, by
      rw [Finsupp.degree_mapDomain]
      have := u.prop
      omega⟩
  have hf : Function.Injective f := by
    intro u v e
    apply Subtype.ext
    apply Finsupp.mapDomain_injective hs
    exact (show (f u).val = (f v).val from congrArg Subtype.val e)
  exact Fintype.card_le_of_injective _ (A.outputColumns.symm.injective.comp hf)

set_option maxHeartbeats 400000 in
theorem scalarRecentre_entry_le {z : Fin h → ℂ} {y : A.outputVariables.α → ℂ}
    (hB : 0 ≤ B) (hz : ∀ j, ‖z j‖ ≤ B) (hy : ∀ j, ‖y j‖ ≤ B) (l a : L) :
    ‖scalarRecentre A z y (Pi.single a 1) l‖ ≤ splitScalarPrice h R (Fintype.card O.α) B := by
  have hC : 1 ≤ splitScalarPrice h R (Fintype.card O.α) B := one_le_centredPrice _ _ hB
  have hδ (u : L) : ‖(Pi.single a 1 : L → ℂ) u‖ ≤ splitScalarPrice h R (Fintype.card O.α) B := by
    refine le_trans ?_ hC
    simpa only [Pi.norm_single, norm_one] using norm_le_pi_norm (Pi.single a 1 : L → ℂ) u
  have hR := A.order_pos
  rcases l with ((l | l) | ⟨⟩ | l | l | l)
  · exact slice_entry_le (fun j => (copySlot j : L)) (by
      intro i j hij; simpa [copySlot] using hij) (centredCoeff z) (zero_le_one.trans hC)
      (centredCoeff_entry_le (n := 2 * R - 1) (le_max_left _ _) hR (by omega) hB hz) l a
  · exact hδ (.inl (.inr l))
  · exact hδ (.inr (.inl ()))
  · exact hδ (.inr (.inr (.inl l)))
  · exact hδ (.inr (.inr (.inr (.inl l))))
  · exact slice_entry_le (fun j => (outputSlot j : L)) (by
      intro i j hij; exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hij)))) (centredOut A y) (zero_le_one.trans hC)
      (centredOut_entry_le A (le_max_right _ _) le_rfl hB hy) l a

variable {A} {arc : Bool} {p : Location A arc} (E : Extension p)

/-- The two centres need just one bound, since the endpoint slots are
among the output slots. Works on the common side and on the arc. -/
theorem splitScalarFrame_bounded (hB : 0 ≤ B) (hy : ∀ j, ‖E.output j‖ ≤ B) :
    (splitScalarFrame E).Bounded (splitScalarPrice h R (Fintype.card O.α) B) := by
  have hz (j : Fin h) : ‖E.endpoint j‖ ≤ B := by rw [E.same]; exact hy _
  intro l a
  rw [splitScalarFrame_inv]
  exact ⟨scalarRecentre_entry_le A (z := -E.endpoint) (y := -E.output) hB
    (fun j => by simpa using hz j) (fun j => by simpa using hy j) l a,
    scalarRecentre_entry_le A hB hz hy l a⟩

/-- Polynomial cost on either factor. The same exponent works for all
labellings and all lifts with these two size bounds. -/
theorem splitScalarFrame_bounded_pow {k n m : ℕ} (hk : 2 ≤ k)
    (hN : (Fintype.card O.α : ℝ) ≤ (k : ℝ) ^ n)
    (hy : ∀ j, ‖E.output j‖ ≤ (k : ℝ) ^ m) :
    (splitScalarFrame E).Bounded ((k : ℝ) ^ ((n + 1 + (m + 1)) * (2 * R - 1))) := by
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hp (p : ℕ) : (k : ℝ) ^ p + 1 ≤ (k : ℝ) ^ (p + 1) := by
    rw [pow_succ]
    calc
      _ ≤ (k : ℝ) ^ p + (k : ℝ) ^ p :=
        add_le_add le_rfl (one_le_pow₀ (by linarith : 1 ≤ (k : ℝ)))
      _ = (k : ℝ) ^ p * 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk' (by positivity)
  have hc : splitScalarPrice h R (Fintype.card O.α) ((k : ℝ) ^ m) ≤
      (k : ℝ) ^ ((n + 1 + (m + 1)) * (2 * R - 1)) := by
    rw [splitScalarPrice, max_eq_right (card_low_endpoint_le_output A), centredPrice,
      pow_mul, pow_add, add_comm (1 : ℝ) ((k : ℝ) ^ m)]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul ((add_le_add hN le_rfl).trans (hp n)) (hp m) (by positivity) (by positivity)) _
  intro l a
  exact (splitScalarFrame_bounded E (by positivity) hy l a).imp
    (fun e => e.trans hc) (fun e => e.trans hc)

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
