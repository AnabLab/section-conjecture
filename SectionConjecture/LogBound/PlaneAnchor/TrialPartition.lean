import SectionConjecture.LogBound.PlaneAnchor.PlaneModerate
import OAI.NumberTheory.Transcendence.Geo.SA.Tactic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix OAI.NumberTheory.Transcendence Geo
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

/-- Choose the projection chart on which a Bezout summand is large.
Each inverse denominator is then paid on the same growth scale. -/
theorem trial_partition {X n ι : Type} [SACoord X] [TopologicalSpace X]
    [SASpace Set.univ X] [DecidableEq n] [Fintype n] [Fintype ι]
    (g : Growth X) (P : X → GL n ℂ) (a b : ι → X → ℂ)
    (ha : ∀ i, SA Set.univ (a i)) (hb : ∀ i, SA Set.univ (b i))
    (cost : ∀ i, g.Bound (b i)) (one : ∀ x, ∑ i, a i x * b i x = 1)
    (chart : ∀ i (U : X → Prop), SA Set.univ U → (∀ x, U x → a i x ≠ 0) →
      (alongMap g (Subtype.val : Subtype U → X)).Bound (fun x => (a i x.val)⁻¹) →
      Nonempty (Trials (alongMap g (Subtype.val : Subtype U → X))
        (fun x => P x.val))) :
    Nonempty (Trials g P) := by
  classical
  let U (i : ι) (x : X) := 1 ≤ (Fintype.card ι : ℝ) * ‖a i x * b i x‖
  have su (i : ι) : SA Set.univ (U i) := by
    unfold U
    exact SA.le (by sadef) (SA.mul (by sadef) ((ha i).mul (hb i)).norm)
  -- At each point the largest summand has norm at least the reciprocal cardinality.
  have cover (x : X) : ∃ i, U i x := by
    have h : 1 ≤ ∑ i, ‖a i x * b i x‖ := by
      simpa only [one x, norm_one] using
        (norm_sum_le (Finset.univ : Finset ι) fun i => a i x * b i x)
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra! h0
      norm_num [h0] at h
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image _ (fun j => ‖a j x * b j x‖) hne
    refine ⟨i, h.trans ?_⟩
    simpa using Finset.sum_le_card_nsmul _ _ _ hi
  have nz (i : ι) (x : X) (hx : U i x) : a i x ≠ 0 := by
    intro e
    norm_num [U, e] at hx
  have localBound (i : ι) :
      (alongMap g (Subtype.val : Subtype (U i) → X)).Mat (fun x => (P x.val).val) := by
    have inv : (alongMap g (Subtype.val : Subtype (U i) → X)).Bound
        (fun x => (a i x.val)⁻¹) := by
      have hc : g.Bound (fun _ => (Fintype.card ι : ℂ)) := Growth.const _
      obtain ⟨k, hk⟩ := hc.mul (cost i)
      refine ⟨k, fun x => le_trans ?_ (hk x.val)⟩
      rw [norm_inv, norm_mul, Complex.norm_natCast, inv_le_iff_one_le_mul₀
        (norm_pos_iff.mpr (nz i _ x.property))]
      have h := x.property
      unfold U at h
      rwa [norm_mul, mul_comm ‖a i x.val‖, ← mul_assoc] at h
    obtain ⟨D⟩ := chart i (U i) (su i) (nz i) inv
    exact recover D.p D.onto _ _ D.M D.same D.span D.readout
  -- With the matrix itself bounded on each piece, use identity tests over the whole space.
  refine ⟨{
    space := X
    p := id
    onto := Function.surjective_id
    I := n
    M := fun _ => 1
    same := fun _ _ _ => rfl
    span := fun _ => ⟨1, Matrix.one_mul _⟩
    readout := ?_ }⟩
  intro j k
  choose e he using fun i => localBound i j k
  refine ⟨Finset.univ.sup e, fun x => ?_⟩
  obtain ⟨i, hi⟩ := cover x
  simp only [Matrix.one_mul, id_eq]
  exact (he i ⟨x, hi⟩).trans
    (pow_le_pow_right₀ (g.one x) (Finset.le_sup (f := e) (Finset.mem_univ i)))

end SectionConjecture.LogBound.PlaneAnchor
