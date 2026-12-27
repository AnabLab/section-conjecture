import SectionConjecture.Phase2.Patching.Away
import SectionConjecture.Phase2.SpectralCollar

/-!
# Rings of regular functions: comparison and completion

Comparison of the rings `Standard.regularRing` for different fields and different sets of functions,
and existence of their completions for the points of an affinoid domain. For the gluing step of §3
(`prop:patching`) of *The p-adic section conjecture* (6 October 2026).

For a single function `h`, the ring `Standard.regularRing K {h}` is by definition the ring
`WeilCurves.FunctionField.chartRing K h`, with scalars restricted from `K[h]` to `K`. The version
for a set of functions is needed for `{h, h⁻¹}`: the functions regular where `h` has neither a zero
nor a pole.
-/

namespace SectionConjecture.Phase2

open Standard
open scoped TensorProduct Polynomial

section Compare

variable {K C L M : Type} [Field K] [Field C] [Field L] [Field M] [Algebra K C] [Algebra K L]
  [Algebra C M] [Algebra K M] [Algebra L M] [IsScalarTower K C M] [IsScalarTower K L M]

/-- Regular functions stay regular after extension of the constants and pullback. -/
theorem algebraMap_mem_regularRing {s : Set L} {s' : Set M} (hs : algebraMap L M '' s ⊆ s')
    {x : L} (hx : x ∈ regularRing K s) : algebraMap L M x ∈ regularRing C s' := by
  have h (y : L) (hy : y ∈ Algebra.adjoin K s) : algebraMap L M y ∈ Algebra.adjoin C s' := by
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (hs ⟨y, hy, rfl⟩)
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K C M]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hx' : IsIntegral (Algebra.adjoin K s) x := hx
  let j : Algebra.adjoin K s →+* Algebra.adjoin C s' :=
    ((algebraMap L M).comp (algebraMap (Algebra.adjoin K s) L)).codRestrict
      (Algebra.adjoin C s').toSubring fun y ↦ h y y.2
  exact hx'.map_of_comp_eq j (algebraMap L M) (RingHom.ext fun _ ↦ rfl)

/-- Enlarging the set of generators enlarges its integral closure in the function field. -/
theorem regularRing_mono {s s' : Set M} (hs : s ⊆ s') : regularRing C s ≤ regularRing C s' :=
  fun x hx ↦ algebraMap_mem_regularRing (K := C) (L := M) (by simpa using hs) hx

end Compare

/-- Functions integral over the functions regular at `s` are regular at `s`. -/
theorem mem_regularRing_of_isIntegral {K X L : Type} [Field K] [Field X] [Field L] [Algebra K X]
    [Algebra K L] [Algebra X L] [IsScalarTower K X L] {s : Set X} {y : L} :
    y ∈ integralClosure (regularRing K s) L ↔ y ∈ regularRing K (algebraMap X L '' s) := by
  constructor
  · intro hy
    rw [mem_regularRing_iff]
    intro P hP
    have hle (x : regularRing K s) : algebraMap X L x ∈ P.1 :=
      (mem_regularRing_iff _ _).mp (algebraMap_mem_regularRing (C := K) subset_rfl x.2) P hP
    have hy' : IsIntegral (regularRing K s) y := hy
    let j : regularRing K s →+* P.1 :=
      ((algebraMap X L).comp (algebraMap (regularRing K s) X)).codRestrict P.1.toSubring hle
    have : IsIntegral P.1 y := hy'.map_of_comp_eq j (RingHom.id L) (RingHom.ext fun _ ↦ rfl)
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact hz ▸ z.2
  · intro hy
    have h (z : L) (hz : z ∈ Algebra.adjoin K (algebraMap X L '' s)) :
        ∃ w : regularRing K s, algebraMap X L w = z := by
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨w, hw, rfl⟩ := hz
        exact ⟨regularRing.of hw, rfl⟩
      | algebraMap c => exact ⟨algebraMap K _ c, (IsScalarTower.algebraMap_apply K X L c).symm⟩
      | add x y _ _ hx hy =>
        obtain ⟨v, rfl⟩ := hx
        obtain ⟨w, rfl⟩ := hy
        exact ⟨v + w, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨v, rfl⟩ := hx
        obtain ⟨w, rfl⟩ := hy
        exact ⟨v * w, by simp⟩
    have hy' : IsIntegral (Algebra.adjoin K (algebraMap X L '' s)) y := hy
    obtain ⟨q, hq, hqy⟩ := hy'
    let T : Subring L := (algebraMap (regularRing K s) L).range
    have h1 : IsIntegral T y := by
      let j : Algebra.adjoin K (algebraMap X L '' s) →+* T :=
        (algebraMap _ L).codRestrict T fun z ↦ by
          obtain ⟨w, hw⟩ := h z z.2
          exact ⟨w, hw⟩
      exact IsIntegral.map_of_comp_eq j (RingHom.id L) (RingHom.ext fun _ ↦ rfl) ⟨q, hq, hqy⟩
    let e : regularRing K s ≃+* T := RingEquiv.ofBijective
      (algebraMap (regularRing K s) L).rangeRestrict
      ⟨fun a b hab ↦ Subtype.ext ((algebraMap X L).injective (Subtype.ext_iff.mp hab)),
        RingHom.rangeRestrict_surjective _⟩
    exact IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id L) (RingHom.ext fun t ↦ by
      change algebraMap (regularRing K s) L (e.symm t) = t
      conv_rhs => rw [← e.apply_symm_apply t]
      rfl) h1

section Bounded

variable {C M : Type} [NormedField C] [Field M] [Algebra C M]

/-- A function regular on an affine curve is bounded on each set of points where the coordinates
are bounded by one. -/
theorem bddAbove_regularRing {s : Set M} (x : regularRing C s) :
    ∃ B : ℝ, ∀ φ : MulRingSeminorm (regularRing C s), IsBerkovichPoint C φ →
      (∀ (y : M) (hy : y ∈ s), φ (regularRing.of hy) ≤ 1) → φ x ≤ B := by
  have h (z : Algebra.adjoin C s) : ∃ B : ℝ, 1 ≤ B ∧
      ∀ φ : MulRingSeminorm (regularRing C s), IsBerkovichPoint C φ →
        (∀ (y : M) (hy : y ∈ s), φ (regularRing.of hy) ≤ 1) →
          φ (algebraMap (Algebra.adjoin C s) (integralClosure (Algebra.adjoin C s) M) z) ≤ B := by
    obtain ⟨z, hz⟩ := z
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact ⟨1, le_rfl, fun φ _ h ↦ h y hy⟩
    | algebraMap c =>
      exact ⟨max ‖c‖ 1, le_max_right _ _, fun φ hφ _ ↦ (hφ.2 c).le.trans (le_max_left _ _)⟩
    | add x y hx hy h1 h2 =>
      obtain ⟨B, hB, h1⟩ := h1
      obtain ⟨B', hB', h2⟩ := h2
      refine ⟨B + B', by linarith, fun φ hφ h ↦ ?_⟩
      exact (map_add_le_add φ (algebraMap (Algebra.adjoin C s)
        (integralClosure (Algebra.adjoin C s) M) ⟨x, hx⟩) (algebraMap (Algebra.adjoin C s)
        (integralClosure (Algebra.adjoin C s) M) ⟨y, hy⟩)).trans
          (add_le_add (h1 φ hφ h) (h2 φ hφ h))
    | mul x y hx hy h1 h2 =>
      obtain ⟨B, hB, h1⟩ := h1
      obtain ⟨B', hB', h2⟩ := h2
      refine ⟨B * B', one_le_mul_of_one_le_of_one_le hB hB', fun φ hφ h ↦ ?_⟩
      exact (map_mul φ (algebraMap (Algebra.adjoin C s)
        (integralClosure (Algebra.adjoin C s) M) ⟨x, hx⟩) (algebraMap (Algebra.adjoin C s)
        (integralClosure (Algebra.adjoin C s) M) ⟨y, hy⟩)).le.trans
          (mul_le_mul (h1 φ hφ h) (h2 φ hφ h) (apply_nonneg φ _) (by linarith))
  obtain ⟨q, hq, hqx⟩ : IsIntegral (Algebra.adjoin C s)
      (show integralClosure (Algebra.adjoin C s) M from x) := Algebra.IsIntegral.isIntegral _
  choose B hB1 hB using h
  let q' := q.map (algebraMap (Algebra.adjoin C s) (integralClosure (Algebra.adjoin C s) M))
  have hq' : q'.Monic := hq.map _
  have hqx' : q'.eval (show integralClosure (Algebra.adjoin C s) M from x) = 0 := by
    rwa [Polynomial.eval_map]
  refine ⟨1 + ∑ i ∈ Finset.range q'.natDegree, B (q.coeff i), fun φ hφ h ↦ ?_⟩
  have hnn : 0 ≤ ∑ i ∈ Finset.range q'.natDegree, B (q.coeff i) :=
    Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (hB1 _)
  have hd : 0 < q'.natDegree := by
    by_contra hd
    rw [Polynomial.eq_one_of_monic_natDegree_zero hq' (by omega), Polynomial.eval_one] at hqx'
    exact one_ne_zero hqx'
  refine le_of_monic_eval_eq_zero (R := regularRing C s) hφ.1 (Q := q') hq' hd hqx' (by linarith)
    fun j hj ↦ ?_
  have h1 : φ (q'.coeff j) ≤ 1 + ∑ i ∈ Finset.range q'.natDegree, B (q.coeff i) := by
    have h2 : φ (q'.coeff j) ≤ B (q.coeff j) := by
      rw [Polynomial.coeff_map]
      exact hB _ φ hφ h
    refine h2.trans ((Finset.single_le_sum (f := fun i ↦ B (q.coeff i))
      (fun i _ ↦ zero_le_one.trans (hB1 _)) (Finset.mem_range.mpr hj)).trans ?_)
    exact le_add_of_nonneg_left zero_le_one
  exact h1.trans (le_self_pow₀ (by linarith) (by omega))

/-- A completion of the ring of regular functions for the supremum over a set of Berkovich points at
which the coordinates are bounded by one exists. For the set of all such points it is the
affinoid algebra of the domain where the coordinates are bounded by one (see *The p-adic section
conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem exists_isSupCompletion_regularRing {s : Set M} (Φ : Set (MulRingSeminorm (regularRing C s)))
    (hΦ : ∀ φ ∈ Φ, IsBerkovichPoint C φ ∧ ∀ (y : M) (hy : y ∈ s), φ (regularRing.of hy) ≤ 1) :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : CompleteSpace A) (f : regularRing C s →+* A),
      IsSupCompletion Φ f :=
  exists_isSupCompletion fun x ↦ by
    obtain ⟨B, hB⟩ := bddAbove_regularRing x
    exact ⟨B, by rintro _ ⟨φ, hφ, rfl⟩; exact hB φ (hΦ φ hφ).1 (hΦ φ hφ).2⟩

/-- Restriction of functions to a smaller affinoid domain. -/
theorem exists_restriction {R R' A A' : Type} [CommRing R] [CommRing R'] [NormedCommRing A]
    [NormedCommRing A'] [CompleteSpace A'] {Φ : Set (MulRingSeminorm R)}
    {Φ' : Set (MulRingSeminorm R')} {f : R →+* A} {f' : R' →+* A'} (hf : IsSupCompletion Φ f)
    (hf' : IsSupCompletion Φ' f') (i : R →+* R')
    (hi : ∀ φ ∈ Φ', ∃ ψ ∈ Φ, ∀ x, ψ x = φ (i x)) :
    ∃ G : A →+* A', Continuous G ∧ ∀ x, G (f x) = f' (i x) := by
  refine exists_extend_of_denseRange hf.denseRange (f'.comp i) fun s hs ↦ ?_
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨ε, hε, fun x hx ↦ h (mem_ball_zero_iff.mpr (lt_of_le_of_lt ?_ hx))⟩
  refine hf'.norm_le (norm_nonneg _) fun φ hφ ↦ ?_
  obtain ⟨ψ, hψ, h⟩ := hi φ hφ
  rw [← h]
  exact hf.le_norm hψ x

end Bounded

end SectionConjecture.Phase2
