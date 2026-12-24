import SectionConjecture.PartI.InertiaLift

/-!
# Comparing residue maps by Galois conjugacy

For the graph comparison in draft Lemma 8.2, compare the two maps on the subring of
elements whose conjugates lie in both valuation rings. On this subring the invariant
elements come from the base field. The orbit polynomial gives conjugacy for each element,
and compactness gives one automorphism for the whole subring.
-/

namespace SectionConjecture.PartI

open Polynomial

section Orbit

variable {G B D : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [CommRing B]
  [MulSemiringAction G B] [Field D] (f g : B →+* D)
  (hlc : ∀ b : B, IsLocallyConstant fun σ : G ↦ σ • b)

include hlc in
private theorem exists_smul_value (h : ∀ b : B, (∀ σ : G, σ • b = b) → f b = g b)
    (b : B) : ∃ σ : G, f b = g (σ • b) := by
  classical
  have hf : (MulAction.orbit G b).Finite := (hlc b).range_finite
  let := hf.fintype
  let P : B[X] := ∏ x : MulAction.orbit G b, (X - C x.val)
  have he : P.map f = P.map g := by
    ext n
    rw [coeff_map, coeff_map]
    apply h
    intro σ
    have hm : P.map (MulSemiringAction.toRingHom G B σ) = P := by
      simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      exact Equiv.prod_comp (MulAction.toPerm σ : Equiv.Perm (MulAction.orbit G b))
        (fun x ↦ X - C x.val)
    exact (coeff_map _ n).symm.trans (congrArg (fun q ↦ coeff q n) hm)
  have hz : (P.map g).eval (f b) = 0 := by
    rw [← he]
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod,
      eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨b, MulAction.mem_orbit_self b⟩) (sub_self _)
  simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod,
    eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero] at hz
  obtain ⟨⟨_, σ, rfl⟩, _, heq⟩ := hz
  exact ⟨σ, heq⟩

variable [CharZero D]

include hlc in
/-- For a compact group acting with open stabilizers, maps into a characteristic-zero field
that agree on the invariants are conjugate. -/
theorem exists_smul_of_agree_on_fixed (h : ∀ b : B, (∀ σ : G, σ • b = b) → f b = g b) :
    ∃ σ : G, ∀ b : B, f b = g (σ • b) := by
  classical
  -- Choose a natural number outside the finite set of slopes at which two values cancel.
  have combine (x y : B) : ∃ z : B, ∀ σ : G, f z = g (σ • z) →
      f x = g (σ • x) ∧ f y = g (σ • y) := by
    let m (σ : G) := (f x - g (σ • x)) / (g (σ • y) - f y)
    have hm : IsLocallyConstant m :=
      ((hlc x).prodMk (hlc y)).comp fun p ↦ (f x - g p.1) / (g p.2 - f y)
    obtain ⟨n, hn⟩ :=
      (hm.range_finite.preimage (Nat.cast_injective (R := D)).injOn).exists_notMem
    refine ⟨x + n • y, fun σ he ↦ ?_⟩
    rw [map_add, map_nsmul, smul_add, smul_comm σ n, map_add, map_nsmul,
      nsmul_eq_mul, nsmul_eq_mul] at he
    have hy : f y = g (σ • y) := by
      by_contra hne
      apply hn
      refine ⟨σ, (div_eq_iff (sub_ne_zero.mpr (Ne.symm hne))).mpr ?_⟩
      rw [mul_sub, sub_eq_sub_iff_add_eq_add, he, add_comm (g (σ • x))]
    rw [hy] at he
    exact ⟨add_right_cancel he, hy⟩
  have collapse (s : Finset B) : ∃ z : B, ∀ σ : G, f z = g (σ • z) →
      ∀ b ∈ s, f b = g (σ • b) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert b s _ ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨z, hz⟩ := combine b x
      refine ⟨z, fun σ he a ha ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (hz σ he).1
      · exact hx σ (hz σ he).2 a ha
  let t (b : B) := {σ : G | g (σ • b) = f b}
  have hc (b : B) : IsClosed (t b) := ((hlc b).comp g).isClosed_fiber _
  have hs (s : Finset B) : (⋂ b ∈ s, t b).Nonempty := by
    obtain ⟨z, hz⟩ := collapse s
    obtain ⟨σ, he⟩ := exists_smul_value f g hlc h z
    exact ⟨σ, Set.mem_iInter₂.mpr fun b hb ↦ (hz σ he b hb).symm⟩
  obtain ⟨σ, hσ⟩ := CompactSpace.iInter_nonempty hc hs
  exact ⟨σ, fun b ↦ (Set.mem_iInter.mp hσ b : g (σ • b) = f b).symm⟩

end Orbit

section Residue

variable {E M D : Type*} [Field E] [CharZero E] [Field M] [Algebra E M] [IsAlgClosure E M]
  [Field D] [CharZero D]

/-- Two places of an algebraic closure with values in a characteristic-zero field are
Galois conjugate if their domains and values agree on the base field. -/
theorem exists_conjugate_residue_maps (W V : ValuationSubring M) (f : W →+* D) (g : V →+* D)
    (hf : ∀ a : W, f a ≠ 0 → (a.val)⁻¹ ∈ W)
    (hg : ∀ a : V, g a ≠ 0 → (a.val)⁻¹ ∈ V)
    (h : ∀ (a : E) (z : D),
      (∃ ha : algebraMap E M a ∈ W, f ⟨_, ha⟩ = z) ↔
      (∃ ha : algebraMap E M a ∈ V, g ⟨_, ha⟩ = z)) :
    ∃ σ : Gal(M / E), ∀ (x : M) (z : D),
      (∃ hx : x ∈ W, f ⟨x, hx⟩ = z) ↔ (∃ hx : σ x ∈ V, g ⟨_, hx⟩ = z) := by
  have hV : V.comap (algebraMap E M) = W.comap (algebraMap E M) := by
    ext a
    exact ⟨fun ha ↦ ((h a _).mpr ⟨ha, rfl⟩).choose,
      fun ha ↦ ((h a _).mp ⟨ha, rfl⟩).choose⟩
  let B : Subring M :=
    { carrier := {x | ∀ σ : Gal(M / E), σ x ∈ W ∧ σ x ∈ V}
      zero_mem' := fun σ ↦ by simp
      one_mem' := fun σ ↦ by simp
      add_mem' := fun ha hb σ ↦ by
        rw [map_add]
        exact ⟨add_mem (ha σ).1 (hb σ).1, add_mem (ha σ).2 (hb σ).2⟩
      mul_mem' := fun ha hb σ ↦ by
        rw [map_mul]
        exact ⟨mul_mem (ha σ).1 (hb σ).1, mul_mem (ha σ).2 (hb σ).2⟩
      neg_mem' := fun ha σ ↦ by
        rw [map_neg]
        exact ⟨neg_mem (ha σ).1, neg_mem (ha σ).2⟩ }
  let : MulSemiringAction Gal(M / E) B :=
    { smul := fun σ b ↦ ⟨σ b.val, fun τ ↦ b.property (τ * σ)⟩
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun σ ↦ Subtype.ext (map_zero σ)
      smul_add := fun σ a b ↦ Subtype.ext (map_add σ a.val b.val)
      smul_one := fun σ ↦ Subtype.ext (map_one σ)
      smul_mul := fun σ a b ↦ Subtype.ext (map_mul σ a.val b.val) }
  have hlc (b : B) : IsLocallyConstant fun σ : Gal(M / E) ↦ σ • b :=
    IsLocallyConstant.desc _ Subtype.val
      ((IsLocallyConstant.iff_eventually_eq _).mpr
        (OAI.NumberTheory.Transcendence.eventually_krull_apply_eq
          (Algebra.IsAlgebraic.isAlgebraic (R := E) b.val))) Subtype.val_injective
  let i := Subring.inclusion (show B ≤ W.toSubring from fun _ hb ↦ (hb 1).1)
  let j := Subring.inclusion (show B ≤ V.toSubring from fun _ hb ↦ (hb 1).2)
  have he (b : B) (hb : ∀ σ : Gal(M / E), σ • b = b) : f (i b) = g (j b) := by
    have hfix : b.val ∈ (⊥ : IntermediateField E M) :=
      (InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ ↦ congrArg Subtype.val (hb σ)
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hfix
    have haW : algebraMap E M a ∈ W := ha.symm ▸ (i b).property
    obtain ⟨haV, ha'⟩ := (h a _).mp ⟨haW, rfl⟩
    rw [show i b = ⟨_, haW⟩ from Subtype.ext ha.symm,
      show j b = ⟨_, haV⟩ from Subtype.ext ha.symm]
    exact ha'.symm
  obtain ⟨σ, hσ⟩ := exists_smul_of_agree_on_fixed (f.comp i) (g.comp j) hlc he
  -- Clear the denominator in the first valuation ring. Its image is a unit in the second.
  have forward (x : M) (hx : x ∈ W) : ∃ hy : σ x ∈ V, g ⟨_, hy⟩ = f ⟨x, hx⟩ := by
    obtain ⟨s, hs, hd⟩ := exists_denominator_for_conjugates (E := E) W hx
    let a : B := ⟨s, fun τ ↦ ⟨(hd W rfl τ).1, (hd V hV τ).1⟩⟩
    let b : B := ⟨s * x, fun τ ↦ ⟨(hd W rfl τ).2, (hd V hV τ).2⟩⟩
    have hu : IsUnit (i a) := (W.valuation_eq_one_iff _).mpr hs
    have ha : f (i a) = g (j (σ • a)) := hσ a
    have hn : g (j (σ • a)) ≠ 0 := ha ▸ (hu.map f).ne_zero
    have hi : (σ s)⁻¹ ∈ V := hg _ hn
    have hs0 : σ s ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr
      (fun heq ↦ hu.ne_zero (Subtype.ext heq))
    have hy : σ x ∈ V := by
      have hm := mul_mem hi (hd V hV σ).2
      rwa [map_mul, inv_mul_cancel_left₀ hs0] at hm
    refine ⟨hy, mul_left_cancel₀ hn ?_⟩
    have hb : f (i b) = g (j (σ • b)) := hσ b
    have hj : j (σ • b) = j (σ • a) * ⟨σ x, hy⟩ := Subtype.ext (map_mul σ s x)
    rw [← map_mul, ← hj, ← hb, ← ha, ← map_mul]
    rfl
  refine ⟨σ, fun x z ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hx, rfl⟩
    exact forward x hx
  · rintro ⟨hy, rfl⟩
    have hx : x ∈ W := by
      by_contra hn
      have hx0 : x ≠ 0 := fun h0 ↦ hn (h0 ▸ W.zero_mem)
      have hi := (W.mem_or_inv_mem x).resolve_left hn
      obtain ⟨hi', heq⟩ := forward x⁻¹ hi
      have hm : (⟨σ x⁻¹, hi'⟩ : V) * ⟨σ x, hy⟩ = 1 :=
        Subtype.ext ((map_mul σ x⁻¹ x).symm.trans (by rw [inv_mul_cancel₀ hx0, map_one]; rfl))
      have hnz : g ⟨σ x⁻¹, hi'⟩ ≠ 0 := by
        intro h0
        have := congrArg g hm
        rw [map_mul, h0, zero_mul, map_one] at this
        exact zero_ne_one this
      rw [heq] at hnz
      have := hf _ hnz
      exact hn (by simpa using this)
    exact ⟨hx, (forward x hx).choose_spec.symm⟩

end Residue

end SectionConjecture.PartI
