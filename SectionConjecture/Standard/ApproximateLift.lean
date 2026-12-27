import SectionConjecture.Standard.ResidueLift
import SectionConjecture.Standard.RingCompactness
import SectionConjecture.Standard.ValuationRingFormula

/-!
# Lifting embeddings of residue fields to elementary extensions

Let `V` be a valuation ring of `K` defined by a formula `D`, and `f` an elementary embedding of its
residue field in a field `l`. Then `l` embeds over the residue field of `V` in the residue field of
an elementary extension of `K` (`exists_residue_extension`). This is a form of Frayne's theorem.

Let moreover `W` be a valuation ring of an extension `L` of `K` with residue field `l`, both with
residue characteristic `p`, perfect residue fields, and a common uniformizer. Then the embedding of
residue fields lifts to a map from `W` to the valuation ring of an elementary extension that is a
homomorphism modulo all powers of `p` (`exists_approximate_hom`).
-/

namespace SectionConjecture.Standard

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {D : ∀ (F : Type) [Field F], F → Prop} (hD : IsRingPredicate D) {l : Type}

/-- The property of a tuple of elements of the valuation ring defined by `D` that its residues
satisfy `φ`. -/
noncomputable def ResidueRealize (φ : Language.ring.Formula l) (F : Type) [Field F] (v : l → F) :
    Prop :=
  (exists_isRingFormula_residue hD φ).choose F (Sum.elim v (finZeroElim : Fin 0 → F))

theorem isRingFormula_residueRealize (φ : Language.ring.Formula l) :
    IsRingFormula (ResidueRealize hD φ) := by
  let P := (exists_isRingFormula_residue hD φ).choose
  have hP : IsRingFormula P := (exists_isRingFormula_residue hD φ).choose_spec.1
  obtain ⟨χ, hχ⟩ := hP
  let g : l ⊕ Fin 0 → l := Sum.elim id finZeroElim
  refine ⟨Formula.relabel g χ, fun F _ v ↦ ?_⟩
  rw [Formula.realize_relabel, hχ]
  refine iff_of_eq (congrArg (P F) (funext fun b ↦ ?_))
  rcases b with b | b
  · rfl
  · exact b.elim0

theorem residueRealize_iff (φ : Language.ring.Formula l) {F : Type} [Field F]
    (R : ValuationSubring F) (hR : ∀ x, x ∈ R ↔ D F x) (v : l → R) :
    ResidueRealize hD φ F (fun a ↦ v a) ↔ φ.Realize fun a ↦ IsLocalRing.residue R (v a) := by
  have h := (exists_isRingFormula_residue hD φ).choose_spec.2 F R hR (Sum.elim v finZeroElim)
  refine Iff.trans (iff_of_eq (congrArg ((exists_isRingFormula_residue hD φ).choose F)
    (funext fun b ↦ ?_))) (h.trans (iff_of_eq ?_))
  · rcases b with b | b
    · rfl
    · exact b.elim0
  · rw [Formula.Realize]
    exact congrArg _ (Subsingleton.elim _ _)

variable [Field l]

/-- A map from `l` to a valuation ring that respects the truth of formulas induces an elementary
embedding in the residue field. -/
theorem exists_elementary_residue {M : Type} [Field M] (R : ValuationSubring M)
    (hR : ∀ x, x ∈ R ↔ D M x) (a : l → M) (ha : ∀ r, a r ∈ R)
    (h : ∀ φ : Language.ring.Formula l, φ.Realize id → ResidueRealize hD φ M a) :
    ∃ j : l ↪ₑ[Language.ring] IsLocalRing.ResidueField R,
      ∀ r, j r = IsLocalRing.residue R ⟨a r, ha r⟩ := by
  let j : l → IsLocalRing.ResidueField R := fun r ↦ IsLocalRing.residue R ⟨a r, ha r⟩
  have key : ∀ φ : Language.ring.Formula l, φ.Realize id → φ.Realize j := fun φ hφ ↦
    (residueRealize_iff hD φ R hR fun r ↦ ⟨a r, ha r⟩).mp (h φ hφ)
  refine ⟨⟨j, fun n φ x ↦ ?_⟩, fun _ ↦ rfl⟩
  have h1 : ∀ v : l → l, (Formula.relabel x φ).Realize v ↔ φ.Realize (v ∘ x) := fun v ↦
    Formula.realize_relabel
  have h2 : (Formula.relabel x φ).Realize j ↔ φ.Realize (j ∘ x) := Formula.realize_relabel
  constructor
  · intro h3
    by_contra h4
    have h5 := key (∼(Formula.relabel x φ)) (by rw [Formula.realize_not, h1]; exact h4)
    rw [Formula.realize_not, h2] at h5
    exact h5 h3
  · intro h3
    exact h2.mp (key _ ((h1 id).mpr h3))

/-- **Frayne's theorem for residue fields.** -/
theorem exists_residue_extension {K : Type} [Field K] (V : ValuationSubring K)
    (hV : ∀ x, x ∈ V ↔ D K x) (f : IsLocalRing.ResidueField V ↪ₑ[Language.ring] l) :
    ∃ (M : ElemExt K) (a : l → M), (∀ r, D M (a r)) ∧
      (∀ φ : Language.ring.Formula l, φ.Realize id → ResidueRealize hD φ M a) ∧
      ∀ κ : V, ValueLTOne D M (a (f (IsLocalRing.residue V κ)) - M.hom κ) := by
  classical
  let P : {φ : Language.ring.Formula l // φ.Realize id} × l × V →
      ∀ (F : Type) [Field F], (K ⊕ l → F) → Prop := fun q F _ v ↦
    D F (v (.inr q.2.1)) ∧ ResidueRealize hD q.1.1 F (fun r ↦ v (.inr r)) ∧
      ValueLTOne D F (v (.inr (f (IsLocalRing.residue V q.2.2))) - v (.inl q.2.2))
  obtain ⟨M, a, ha⟩ := ElemExt.exists_of_finite P
    (fun q ↦ (hD.comp (.var _)).and (((isRingFormula_residueRealize hD q.1.1).relabel _).and
      (hD.valueLTOne (.sub (.var _) (.var _)))))
    (fun s ↦ by
      let φ : Language.ring.Formula l := BoundedFormula.iInf fun q : s ↦ q.1.1.1
      obtain ⟨v, hv, hφ⟩ := exists_elementary_retraction f φ (by
        rw [Formula.Realize, BoundedFormula.realize_iInf]
        exact fun q ↦ q.1.1.2)
      rw [Formula.Realize, BoundedFormula.realize_iInf] at hφ
      choose u hu using fun r ↦ IsLocalRing.residue_surjective (v r)
      refine ⟨ElemExt.refl K, fun r ↦ (u r : K), fun q hq ↦ ⟨(hV _).mp (u _).2, ?_, ?_⟩⟩
      · refine (residueRealize_iff hD q.1.1 V hV u).mpr ?_
        simp only [hu]
        exact hφ ⟨q, hq⟩
      · refine (valueLTOne_iff hV _).mpr ?_
        have h1 : IsLocalRing.residue V (u (f (IsLocalRing.residue V q.2.2)) - q.2.2) = 0 := by
          rw [map_sub, hu, hv, sub_self]
        rwa [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h1)
  have h0 : (⊤ : Language.ring.Formula l).Realize id := by simp [Formula.Realize]
  exact ⟨M, a, fun r ↦ (ha ⟨⟨⊤, h0⟩, r, 0⟩).1, fun φ hφ ↦ (ha ⟨⟨φ, hφ⟩, 0, 0⟩).2.1,
    fun κ ↦ (ha ⟨⟨⊤, h0⟩, 0, κ⟩).2.2⟩

/-- Divisibility by a uniformizer. -/
theorem residue_eq_zero_iff_exists {F : Type} [Field F] {R : ValuationSubring F} {π : F}
    (hπ : π ∈ R) (h0 : π ≠ 0) (h : ∀ x, R.valuation x < 1 ↔ R.valuation x ≤ R.valuation π) (b : R) :
    IsLocalRing.residue R b = 0 ↔ ∃ b' : R, b = ⟨π, hπ⟩ * b' := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, h]
  have hv : 0 < R.valuation π := (Valuation.pos_iff _).mpr h0
  constructor
  · intro h1
    refine ⟨⟨b / π, ?_⟩, Subtype.ext (mul_div_cancel₀ (b : F) h0).symm⟩
    rwa [← R.valuation_le_one_iff, map_div₀, div_le_one₀ hv]
  · rintro ⟨b', rfl⟩
    refine (map_mul R.valuation π b').trans_le (mul_le_of_le_one_right zero_le ?_)
    exact (R.valuation_le_one_iff _).mpr b'.2

include hD in
/-- Let `V ⊆ W` be valuation rings with perfect residue fields of characteristic `p` and a common
uniformizer `π`. A homomorphism `j` from the residue field of `W` to that of an elementary extension
`M` of `K`, given by lifts `a₀`, lifts to a map from `W` to an elementary extension of `M` that is a
homomorphism modulo all powers of `p`. -/
theorem exists_approximate_hom {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [Field L]
    {V : ValuationSubring K} {W : ValuationSubring L} (hV : ∀ x, x ∈ V ↔ D K x) (i : K →+* L)
    (hi : ∀ x : K, x ∈ V ↔ i x ∈ W) {π : K} (hπ0 : π ≠ 0)
    (hπV : ∀ x, V.valuation x < 1 ↔ V.valuation x ≤ V.valuation π)
    (hπW : ∀ x, W.valuation x < 1 ↔ W.valuation x ≤ W.valuation (i π))
    (hp : V.valuation (p : K) < 1) {m : ℕ} (hm : V.valuation (π ^ m) ≤ V.valuation (p : K))
    (hk : ∀ x : IsLocalRing.ResidueField V, ∃ y, y ^ p = x)
    (hl : ∀ x : IsLocalRing.ResidueField W, ∃ y, y ^ p = x)
    {M : ElemExt K} {R : ValuationSubring M} (hR : ∀ x, x ∈ R ↔ D M x)
    (j : IsLocalRing.ResidueField W →+* IsLocalRing.ResidueField R)
    (a₀ : IsLocalRing.ResidueField W → M) (ha₀ : ∀ r, a₀ r ∈ R)
    (hj : ∀ r, j r = IsLocalRing.residue R ⟨a₀ r, ha₀ r⟩)
    (hjκ : ∀ κ (h : i κ ∈ W),
      ValueLTOne D M (a₀ (IsLocalRing.residue W ⟨i κ, h⟩) - M.hom κ)) :
    ∃ (N : ElemExt M) (a : L → N), (∀ b ∈ W, D N (a b)) ∧
      (∀ κ ∈ V, ∀ n : ℕ, ValueLE D N (a (i κ) - N.hom (M.hom κ)) (p ^ n)) ∧
      (∀ b ∈ W, ∀ c ∈ W, ∀ n : ℕ, ValueLE D N (a (b + c) - (a b + a c)) (p ^ n)) ∧
      (∀ b ∈ W, ∀ c ∈ W, ∀ n : ℕ, ValueLE D N (a (b * c) - a b * a c) (p ^ n)) ∧
      ∀ b : W, ValueLTOne D N (a b - N.hom (a₀ (IsLocalRing.residue W b))) := by
  classical
  have hπmem : π ∈ V := V.mem_of_valuation_le_one _ ((hπV π).mpr le_rfl).le
  have hiπ0 : i π ≠ 0 := (map_ne_zero i).mpr hπ0
  have hMπ0 : M.hom π ≠ 0 := (map_ne_zero _).mpr hπ0
  have hiπ : i π ∈ W := (hi π).mp hπmem
  have hVR : ∀ x ∈ V, M.hom x ∈ R := fun x hx ↦ (hR _).mpr
    ((ElemExt.iff_of_isRingFormula (α := Unit) hD M fun _ ↦ x).mpr ((hV x).mp hx))
  -- `π` is a uniformizer of `R`
  have hπR : ∀ x, R.valuation x < 1 ↔ R.valuation x ≤ R.valuation (M.hom π) := by
    have hF : IsRingFormula (α := Unit) fun F _ v ↦ ∀ x : F,
        (ValueLTOne D F x → ValueLE D F x (v ())) ∧ (ValueLE D F x (v ()) → ValueLTOne D F x) :=
      .all (((hD.valueLTOne (.var _)).imp (hD.valueLE (.var _) (.var _))).and
        ((hD.valueLE (.var _) (.var _)).imp (hD.valueLTOne (.var _))))
    have h1 := (ElemExt.iff_of_isRingFormula hF M fun _ ↦ π).mpr fun x ↦ by
      rw [valueLTOne_iff hV, valueLE_iff hV]
      exact ⟨(hπV x).mp, (hπV x).mpr⟩
    intro x
    have h2 := h1 x
    rw [valueLTOne_iff hR, valueLE_iff hR] at h2
    exact ⟨h2.1, h2.2⟩
  have hpR : ∀ n : ℕ, R.valuation (M.hom π ^ (m * n + 1)) ≤ R.valuation ((p : M) ^ n) := by
    intro n
    have h1 : R.valuation (M.hom π ^ m) ≤ R.valuation (p : M) := by
      rw [← map_pow, ← map_natCast M.hom, ← valueLE_iff hR]
      exact (ElemExt.iff_of_isRingFormula (α := Bool) (P := fun F _ v ↦
        ValueLE D F (v true) (v false)) (hD.valueLE (.var _) (.var _)) M
          fun b ↦ bif b then π ^ m else (p : K)).mpr ((valueLE_iff hV _ _).mpr hm)
    rw [pow_succ, pow_mul, map_mul, map_pow _ (_ ^ m), map_pow _ (p : M)]
    exact (mul_le_of_le_one_right zero_le ((hπR _).mpr le_rfl).le).trans
      (pow_le_pow_left₀ zero_le h1 n)
  -- the lifts modulo powers of `π`
  let f : V →+* W := i.restrict V W fun x hx ↦ (hi x).mp hx
  let g : V →+* R := M.hom.restrict V R hVR
  have hlift := fun n ↦ ResidueLift.exists_lift_mod_pow (f := f) (g := g)
    (rA := IsLocalRing.residue V) (rB := IsLocalRing.residue W) (rC := IsLocalRing.residue R)
    (j := j) (π := ⟨π, hπmem⟩) (p := p) (v := ⟨p / π, by
      rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).mpr hπ0)]
      exact (hπV _).mp hp⟩)
    (Subtype.ext (by simp [mul_div_cancel₀ (p : K) hπ0]))
    (fun a h ↦ (residue_eq_zero_iff_exists hπmem hπ0 hπV a).mp h)
    (residue_eq_zero_iff_exists hiπ hiπ0 hπW)
    (residue_eq_zero_iff_exists (hVR π hπmem) hMπ0 hπR)
    IsLocalRing.residue_surjective IsLocalRing.residue_surjective IsLocalRing.residue_surjective
    hk hl (fun κ ↦ by
      rw [hj, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff]
      exact (valueLTOne_iff hR _).mp (hjκ κ _))
    (fun x n h ↦ eq_zero_of_pow_eq_zero h)
    (fun b h ↦ (mul_eq_zero.mp h).resolve_left fun h' ↦ hiπ0 (congrArg Subtype.val h')) n
  let P : W × W × ℕ × V → ∀ (F : Type) [Field F], (M ⊕ W → F) → Prop := fun q F _ v ↦
    (D F (v (.inr q.1)) ∧
      ValueLE D F (v (.inr (f q.2.2.2)) - v (.inl (M.hom q.2.2.2))) (p ^ q.2.2.1)) ∧
    (ValueLE D F (v (.inr (q.1 + q.2.1)) - (v (.inr q.1) + v (.inr q.2.1))) (p ^ q.2.2.1) ∧
      ValueLE D F (v (.inr (q.1 * q.2.1)) - v (.inr q.1) * v (.inr q.2.1)) (p ^ q.2.2.1)) ∧
    ValueLTOne D F (v (.inr q.1) - v (.inl (a₀ (IsLocalRing.residue W q.1))))
  obtain ⟨N, a, ha⟩ := ElemExt.exists_of_finite P
    (fun q ↦ ((hD.comp (.var _)).and (hD.valueLE (.sub (.var _) (.var _))
        (.pow (.natCast p) _))).and
      (((hD.valueLE (.sub (.var _) (.add (.var _) (.var _))) (.pow (.natCast p) _)).and
        (hD.valueLE (.sub (.var _) (.mul (.var _) (.var _))) (.pow (.natCast p) _))).and
      (hD.valueLTOne (.sub (.var _) (.var _)))))
    (fun s ↦ by
      let n := s.sup fun q ↦ q.2.2.1
      obtain ⟨a, h1, h2, h3, h4⟩ := hlift (m * n + 1)
      have key : ∀ q ∈ s, ∀ x c : R, x = g ⟨π, hπmem⟩ ^ (m * n + 1) * c →
          ValueLE D M (x : M) (p ^ q.2.2.1) := by
        rintro q hq _ c rfl
        rw [valueLE_iff hR]
        have h5 : q.2.2.1 ≤ n := Finset.le_sup (f := fun q ↦ q.2.2.1) hq
        have h6 : R.valuation (p : M) ≤ 1 := (R.valuation_le_one_iff _).mpr (natCast_mem _ p)
        refine (map_mul R.valuation (M.hom π ^ (m * n + 1)) c).trans_le ?_
        refine (mul_le_of_le_one_right zero_le ((R.valuation_le_one_iff _).mpr c.2)).trans
          ((hpR n).trans ?_)
        rw [map_pow, map_pow]
        exact pow_le_pow_of_le_one zero_le h6 h5
      refine ⟨ElemExt.refl M, fun b ↦ (a b : M), fun q hq ↦ ⟨⟨(hR _).mp (a _).2, ?_⟩, ⟨?_, ?_⟩, ?_⟩⟩
      · obtain ⟨c, hc⟩ := h3 q.2.2.2
        exact key q hq _ c hc
      · obtain ⟨c, hc⟩ := h1 q.1 q.2.1
        exact key q hq _ c hc
      · obtain ⟨c, hc⟩ := h2 q.1 q.2.1
        exact key q hq _ c hc
      · have h5 := h4 (Nat.succ_pos _) q.1
        rw [hj, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
          ValuationSubring.valuation_lt_one_iff] at h5
        exact (valueLTOne_iff hR _).mpr h5)
  obtain ⟨a', hx⟩ : ∃ a' : L → N, ∀ b (h : b ∈ W), a' b = a ⟨b, h⟩ :=
    ⟨fun b ↦ if h : b ∈ W then a ⟨b, h⟩ else 0, fun b h ↦ dite_eq_left h⟩
  refine ⟨N, a', fun b hb ↦ ?_, fun κ hκ n ↦ ?_,
    fun b hb c hc n ↦ ?_, fun b hb c hc n ↦ ?_, fun b ↦ ?_⟩
  · rw [hx b hb]
    exact (ha ⟨⟨b, hb⟩, 0, 0, 0⟩).1.1
  · rw [hx _ ((hi κ).mp hκ)]
    exact (ha ⟨0, 0, n, ⟨κ, hκ⟩⟩).1.2
  · rw [hx _ hb, hx _ hc, hx _ (add_mem hb hc)]
    exact (ha ⟨⟨b, hb⟩, ⟨c, hc⟩, n, 0⟩).2.1.1
  · rw [hx _ hb, hx _ hc, hx _ (mul_mem hb hc)]
    exact (ha ⟨⟨b, hb⟩, ⟨c, hc⟩, n, 0⟩).2.1.2
  · rw [hx _ b.2]
    exact (ha ⟨b, 0, 0, 0⟩).2.2

end SectionConjecture.Standard
