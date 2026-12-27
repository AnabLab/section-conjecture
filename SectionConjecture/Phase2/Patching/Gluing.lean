import SectionConjecture.Phase2.Patching.Circle
import SectionConjecture.Phase2.Patching.Overlap
import SectionConjecture.Phase2.Patching.SplitProduct
import SectionConjecture.Phase2.Patching.Near

/-!
# Gluing the exterior cover to trivial covers of the disks

The gluing step of §3 (`prop:patching`) of *The p-adic section conjecture* (6 October 2026). Let `x
Q` be functions as in `Phase2/Patching/Disks.lean`: they cut out disjoint small disks `|x Q| ≥ 1`
about the branch points, with boundary circles `|x Q| = 1`. For `h = ∑ x Q` the domain `|h| ≤ 1` is
the exterior of the disks and `|h| = 1` is the union of the circles. A cover that splits over each
circle is glued to trivial covers of the disks. The standard theorem on gluing and GAGA
(`Standard.exists_etaleCurveCover_of_gluing`) gives an algebraic cover.
-/

namespace SectionConjecture.Phase2

open Standard
open scoped TensorProduct

variable {K C X D E M : Type} [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] [CharZero K] in
/-- The valuation ring attached to a point extends the absolute value of the constants (see *The
p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem extendsNorm_comap [NormedField C] [Algebra K C] [Field X] [Algebra K X] [Field M]
    [Algebra C M] [Algebra K M] [Algebra X M] [IsScalarTower K C M] [IsScalarTower K X M]
    {s : Set M} {φ : MulRingSeminorm (regularRing C s)} (hφ : IsBerkovichPoint C φ)
    {V : ValuationSubring M}
    (h1 : ∀ x y : regularRing C s, V.valuation (x : M) ≤ V.valuation (y : M) → φ x ≤ φ y)
    (h2 : ∀ x y : regularRing C s, φ y ≠ 0 → φ x ≤ φ y →
      V.valuation (x : M) ≤ V.valuation (y : M)) :
    ExtendsNorm K C (V.comap (algebraMap X M)) := by
  intro c
  have hc : ((algebraMap C (regularRing C s) (algebraMap K C c) : regularRing C s) : M) =
      algebraMap X M (algebraMap K X c) :=
    (IsScalarTower.algebraMap_apply K C M c).symm.trans (IsScalarTower.algebraMap_apply K X M c)
  have h3 := h1 (algebraMap C _ (algebraMap K C c)) 1
  have h4 := h2 (algebraMap C _ (algebraMap K C c)) 1
  rw [hφ.2, map_one, hc, OneMemClass.coe_one, map_one, V.valuation_le_one_iff] at h3 h4
  exact ⟨h3, h4 one_ne_zero⟩

variable [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [CharZero C] [Algebra K C]
  [Field X] [Algebra K X] [WeilCurves.FunctionField.IsFunctionField K X]
  [Field D] [Algebra K D] [Algebra X D] [IsScalarTower K X D]
  [WeilCurves.FunctionField.IsFunctionField K D]
  [Field E] [Algebra K E] [Algebra X E] [IsScalarTower K X E]
  [WeilCurves.FunctionField.IsFunctionField K E]
  [Field M] [Algebra C M] [Algebra K M] [Algebra D M] [Algebra X M] [IsScalarTower K C M]
  [IsScalarTower K D M] [IsScalarTower K X M] [IsScalarTower X D M]

variable (K C) in
/-- Functions `x Q` that cut out disjoint small disks about the places `P Q`, with boundary circles
`|τ Q| = |π Q|` (see *The p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
structure IsDiskSystem {β : Type} (P : β → WeilCurves.FunctionField.Place K X) (τ υ : β → X)
    (ϖ : K) (π : β → K) (x : β → X) : Prop where
  pole : ∀ Q, x Q ∉ (P Q).1
  regular : ∀ Q, ∀ R : WeilCurves.FunctionField.Place K X, R ≠ P Q → x Q ∈ R.1
  center : ∀ Q, ∀ R : WeilCurves.FunctionField.Place K X, R ≠ P Q →
    (R ∈ Set.range P ∨ ¬ (τ Q ∈ R.1 ∧ (τ Q)⁻¹ ∈ R.1)) →
      ∃ c : K, ‖algebraMap K C c‖ < 1 ∧ x Q - algebraMap K X c ∈ R.1.nonunits
  bound : ∀ V : ValuationSubring X, ExtendsNorm K C V → ∀ Q, 1 ≤ V.valuation (x Q) →
    V.valuation (υ Q) ≤ V.valuation (algebraMap K X ϖ) ∧
    ∀ Q', Q' ≠ Q → V.valuation (x Q') ≤ V.valuation (algebraMap K X ϖ)
  circle : ∀ V : ValuationSubring X, ExtendsNorm K C V → ∀ Q, V.valuation (x Q) = 1 →
    V.valuation (τ Q) = V.valuation (algebraMap K X (π Q))
  exterior : ∀ V : ValuationSubring X, ExtendsNorm K C V → ∀ Q, 1 ≤ V.valuation (x Q) →
    V.valuation (τ Q) ≤ V.valuation (algebraMap K X (π Q))

section

variable {β : Type} [Fintype β] {P : β → WeilCurves.FunctionField.Place K X} {τ υ : β → X} {ϖ : K}
  {π : β → K} {x : β → X}

omit [IsAlgClosed K] [CharZero K] [WeilCurves.FunctionField.IsFunctionField K X]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] in
/-- The poles of `h = ∑ x Q` are the places `P Q` (see *The p-adic section conjecture*, 6 October
2026, §3, `prop:patching`). -/
theorem IsDiskSystem.sum_mem_iff (hx : IsDiskSystem K C P τ υ ϖ π x) (hP : Function.Injective P)
    (R : WeilCurves.FunctionField.Place K X) : ∑ Q, x Q ∈ R.1 ↔ R ∉ Set.range P := by
  classical
  constructor
  · rintro h ⟨Q, rfl⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Q)] at h
    refine hx.pole Q ?_
    have h2 : ∑ Q' ∈ Finset.univ.erase Q, x Q' ∈ (P Q).1 :=
      sum_mem fun Q' hQ' ↦ hx.regular Q' _ fun h ↦ Finset.ne_of_mem_erase hQ' (hP h).symm
    simpa using sub_mem h h2
  · exact fun h ↦ sum_mem fun Q _ ↦ hx.regular Q R fun h' ↦ h ⟨Q, h'.symm⟩

omit [CharZero K] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [IsAlgClosed K] [WeilCurves.FunctionField.IsFunctionField K X] in
/-- Estimates at a point of the disk about `P Q` (see *The p-adic section conjecture*, 6 October
2026, §3, `prop:patching`). -/
theorem IsDiskSystem.estimates (hx : IsDiskSystem K C P τ υ ϖ π x) {s : Set M}
    (X' : β → regularRing C s) (hX' : ∀ Q, (X' Q : M) = algebraMap X M (x Q))
    {φ : MulRingSeminorm (regularRing C s)} (hφ : IsBerkovichPoint C φ) {Q : β}
    (hQ : 1 ≤ φ (X' Q)) :
    (∀ Q', Q' ≠ Q → φ (X' Q') ≤ ‖algebraMap K C ϖ‖) ∧
    φ (∑ Q, X' Q - X' Q) ≤ ‖algebraMap K C ϖ‖ ∧
    ∀ V : ValuationSubring M,
      (∀ x y : regularRing C s, V.valuation (x : M) ≤ V.valuation (y : M) → φ x ≤ φ y) →
      (∀ x y : regularRing C s, φ y ≠ 0 → φ x ≤ φ y → V.valuation (x : M) ≤ V.valuation (y : M)) →
        (φ (X' Q) = 1 → V.valuation (algebraMap X M (τ Q)) = V.valuation (algebraMap K M (π Q))) ∧
        V.valuation (algebraMap X M (υ Q)) ≤ V.valuation (algebraMap K M ϖ) := by
  classical
  have key (V : ValuationSubring M)
      (h1 : ∀ x y : regularRing C s, V.valuation (x : M) ≤ V.valuation (y : M) → φ x ≤ φ y)
      (h2 : ∀ x y : regularRing C s, φ y ≠ 0 → φ x ≤ φ y →
        V.valuation (x : M) ≤ V.valuation (y : M)) :
      (∀ Q', Q' ≠ Q → V.valuation (algebraMap X M (x Q')) ≤ V.valuation (algebraMap K M ϖ)) ∧
      (φ (X' Q) = 1 → V.valuation (algebraMap X M (τ Q)) = V.valuation (algebraMap K M (π Q))) ∧
        V.valuation (algebraMap X M (υ Q)) ≤ V.valuation (algebraMap K M ϖ) := by
    have hV : ExtendsNorm K C (V.comap (algebraMap X M)) := extendsNorm_comap hφ h1 h2
    have hcmp (y z : X) : (V.comap (algebraMap X M)).valuation y ≤
        (V.comap (algebraMap X M)).valuation z ↔
          V.valuation (algebraMap X M y) ≤ V.valuation (algebraMap X M z) := by
      exact Valuation.isEquiv_of_val_le_one (v := (V.comap (algebraMap X M)).valuation)
        (v' := Valuation.comap (algebraMap X M) V.valuation) (fun z ↦ by
          simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
            ValuationSubring.mem_comap]) y z
    have h5 : 1 ≤ (V.comap (algebraMap X M)).valuation (x Q) := by
      have := h2 1 (X' Q) (by linarith) (by rwa [map_one])
      rw [hX', OneMemClass.coe_one, ← map_one (algebraMap X M), ← hcmp, map_one] at this
      exact this
    obtain ⟨h6, h7⟩ := hx.bound _ hV Q h5
    refine ⟨fun Q' hQ' ↦ ?_, fun h8 ↦ ?_, ?_⟩
    · have := h7 Q' hQ'
      rwa [hcmp, ← IsScalarTower.algebraMap_apply] at this
    · have h9 : (V.comap (algebraMap X M)).valuation (x Q) = 1 := by
        refine le_antisymm ?_ h5
        have := h2 (X' Q) 1 (by simp) (by rw [h8, map_one])
        rw [hX', OneMemClass.coe_one, ← map_one (algebraMap X M), ← hcmp, map_one] at this
        exact this
      have h10 := hx.circle _ hV Q h9
      have h11 := h10.le
      have h12 := h10.ge
      rw [hcmp, ← IsScalarTower.algebraMap_apply] at h11 h12
      exact le_antisymm h11 h12
    · rwa [hcmp, ← IsScalarTower.algebraMap_apply] at h6
  have h1 : ∀ Q', Q' ≠ Q → φ (X' Q') ≤ ‖algebraMap K C ϖ‖ := fun Q' hQ' ↦ by
    obtain ⟨V, h1, h2⟩ := exists_valuationSubring_of_seminorm (R := regularRing C s) (M := M)
      Subtype.val_injective φ hφ.1
    rw [← hφ.2]
    refine h1 _ _ ?_
    change V.valuation (X' Q' : M) ≤ V.valuation (algebraMap C M (algebraMap K C ϖ))
    rw [hX', ← IsScalarTower.algebraMap_apply]
    exact (key V h1 h2).1 Q' hQ'
  refine ⟨h1, ?_, fun V h1 h2 ↦ (key V h1 h2).2⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Q), add_sub_cancel_left]
  rcases (Finset.univ.erase Q).eq_empty_or_nonempty with h2 | h2
  · rw [h2, Finset.sum_empty, map_zero]
    exact norm_nonneg _
  · obtain ⟨Q', hQ', h3⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := hφ.1)
      (g := X') (hs := h2)
    exact h3.trans (h1 Q' (Finset.ne_of_mem_erase hQ'))

omit [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] in
/-- The cover splits over the affinoid algebra of the union of the circles (see *The p-adic section
conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem exists_split_overlap [Nonempty β] (hP : Function.Injective P)
    (hx : IsDiskSystem K C P τ υ ϖ π x)
    (hϖ : ‖algebraMap K C ϖ‖ < 1) (hτ : ∀ Q, (τ Q)⁻¹ ∉ (P Q).1)
    (hυ : ∀ Q, υ Q ∈ regularRing K {τ Q, (τ Q)⁻¹})
    (hsplit : ∀ Q, SplitsOnCircle K C D E (regularRing.of (Set.mem_insert (τ Q) {(τ Q)⁻¹}))
      ⟨υ Q, hυ Q⟩ (π Q) ϖ)
    {h : X} (hh : h = ∑ Q, x Q)
    (htr : Transcendental C (algebraMap X M h))
    [Module.Finite (regularRing K {h}) (integralClosure (regularRing K {h}) E)]
    [Algebra.Etale (regularRing K {h}) (integralClosure (regularRing K {h}) E)] :
    ∃ (A₀₁ : Type) (_ : NormedCommRing A₀₁) (_ : CompleteSpace A₀₁)
      (a : regularRing C {algebraMap X M h, (algebraMap X M h)⁻¹} →+* A₀₁)
      (_ : Algebra (regularRing K {h}) A₀₁),
      IsSupCompletion {φ | IsBerkovichPoint C φ ∧
        φ (regularRing.of (Set.mem_insert (algebraMap X M h) {(algebraMap X M h)⁻¹})) ≤ 1 ∧
        φ (regularRing.of (Set.mem_insert_of_mem (algebraMap X M h)
          (Set.mem_singleton (algebraMap X M h)⁻¹))) ≤ 1} a ∧
      (∀ (y : regularRing K {h}) (z : regularRing C {algebraMap X M h, (algebraMap X M h)⁻¹}),
        algebraMap X M y = z → algebraMap _ A₀₁ y = a z) ∧
      ∃ d : ℕ, Nonempty (A₀₁ ⊗[regularRing K {h}] integralClosure (regularRing K {h}) E ≃ₐ[A₀₁]
        (Fin d → A₀₁)) := by
  classical
  set h' : M := algebraMap X M h with hh'
  have h'0 : h' ≠ 0 := by
    intro h0
    rw [h0] at htr
    exact htr isAlgebraic_zero
  have hpole (Q) : h ∉ (P Q).1 := fun h1 ↦ (hx.sum_mem_iff hP (P Q)).mp (hh ▸ h1) ⟨Q, rfl⟩
  have hreg {R : WeilCurves.FunctionField.Place K X} (h1 : h ∉ R.1) : R ∈ Set.range P := by
    by_contra h2
    exact h1 (hh ▸ (hx.sum_mem_iff hP R).mpr h2)
  -- The functions `x Q` are regular where `h` is finite.
  have hxh (Q) : x Q ∈ regularRing K {h} := by
    refine (mem_regularRing_iff _ _).mpr fun R hR ↦ hx.regular Q R ?_
    rintro rfl
    exact hpole Q (hR h rfl)
  have hxt (Q) : x Q ∈ regularRing K {τ Q, (τ Q)⁻¹} := by
    refine (mem_regularRing_iff _ _).mpr fun R hR ↦ hx.regular Q R ?_
    rintro rfl
    exact hτ Q (hR _ (by simp))
  -- The denominators.
  have hZ (Q) : {R : WeilCurves.FunctionField.Place K X | R ≠ P Q ∧
      (R ∈ Set.range P ∨ ¬ (τ Q ∈ R.1 ∧ (τ Q)⁻¹ ∈ R.1))}.Finite := by
    refine ((Set.finite_range P).union
      (WeilCurves.FunctionField.Place.finite_setOf_ord_ne_zero (k := K) (τ Q))).subset ?_
    rintro R ⟨-, hR | hR⟩
    · exact Or.inl hR
    · refine Or.inr fun h0 ↦ hR ⟨R.mem_of_ord_nonneg h0.ge, R.mem_of_ord_nonneg ?_⟩
      rw [R.ord_inv, h0, neg_zero]
  have hg (Q) : ∃ T : Finset K, (∀ c ∈ T, ‖algebraMap K C c‖ < 1) ∧
      ∀ R : WeilCurves.FunctionField.Place K X, R ≠ P Q →
        (R ∈ Set.range P ∨ ¬ (τ Q ∈ R.1 ∧ (τ Q)⁻¹ ∈ R.1)) →
          ∃ c ∈ T, x Q - algebraMap K X c ∈ R.1.nonunits := by
    choose c hc1 hc2 using hx.center Q
    have := (hZ Q).fintype
    refine ⟨Finset.univ.image fun R : {R : WeilCurves.FunctionField.Place K X | R ≠ P Q ∧
      (R ∈ Set.range P ∨ ¬ (τ Q ∈ R.1 ∧ (τ Q)⁻¹ ∈ R.1))} ↦ c R.1 R.2.1 R.2.2, ?_, ?_⟩
    · intro b hb
      obtain ⟨R, -, rfl⟩ := Finset.mem_image.mp hb
      exact hc1 _ _ _
    · intro R h1 h2
      exact ⟨c R h1 h2, Finset.mem_image.mpr ⟨⟨R, h1, h2⟩, Finset.mem_univ _, rfl⟩, hc2 _ _ _⟩
  choose T hT1 hT2 using hg
  let g (Q) : X := ∏ c ∈ T Q, (x Q - algebraMap K X c)
  have hg0 (Q) : g Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun c _ h0 ↦ hx.pole Q ?_
    rw [sub_eq_zero.mp h0]
    exact (P Q).algebraMap_mem c
  have hgmem {s : Set X} {Q} (h1 : x Q ∈ regularRing K s) : g Q ∈ regularRing K s :=
    prod_mem fun c _ ↦ sub_mem h1 (Subalgebra.algebraMap_mem _ c)
  have hgnon {Q} {R : WeilCurves.FunctionField.Place K X} (h1 : R ≠ P Q)
      (h2 : R ∈ Set.range P ∨ ¬ (τ Q ∈ R.1 ∧ (τ Q)⁻¹ ∈ R.1)) : g Q ∈ R.1.nonunits := by
    obtain ⟨c, hc, h3⟩ := hT2 Q R h1 h2
    change ∏ c ∈ T Q, (x Q - algebraMap K X c) ∈ _
    rw [← Finset.prod_erase_mul _ _ hc]
    exact FreeCoverRigidity.mul_mem_nonunits _ (prod_mem fun b _ ↦ sub_mem (hx.regular Q R h1)
      (R.algebraMap_mem b)) h3
  -- The affinoid algebras.
  let s₀₁ : Set M := {h', h'⁻¹}
  let H₀ : regularRing C s₀₁ := regularRing.of (Set.mem_insert h' {h'⁻¹})
  let H₁ : regularRing C s₀₁ :=
    regularRing.of (Set.mem_insert_of_mem h' (Set.mem_singleton h'⁻¹))
  have hH : H₀ * H₁ = 1 := Subtype.ext (mul_inv_cancel₀ h'0)
  have him {s : Set M} (hs : h' ∈ s) : algebraMap X M '' {h} ⊆ s := by
    rintro _ ⟨_, rfl, rfl⟩
    exact hs
  let X' (Q) : regularRing C s₀₁ :=
    ⟨algebraMap X M (x Q), algebraMap_mem_regularRing (him (Set.mem_insert _ _)) (hxh Q)⟩
  have hsum : ∑ Q, X' Q = H₀ := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (map_sum (algebraMap X M) x Finset.univ).symm.trans (congrArg _ hh.symm)
  let Φ₀₁ : Set (MulRingSeminorm (regularRing C s₀₁)) :=
    {φ | IsBerkovichPoint C φ ∧ φ H₀ ≤ 1 ∧ φ H₁ ≤ 1}
  have hval {φ} (hφ : φ ∈ Φ₀₁) : φ H₀ = 1 ∧ φ H₁ = 1 := by
    have h1 : φ H₀ * φ H₁ = 1 := by rw [← map_mul, hH, map_one]
    have h2 := apply_nonneg φ H₀
    have h3 := apply_nonneg φ H₁
    constructor <;> nlinarith [hφ.2.1, hφ.2.2]
  let Ψ (Q) : Set (MulRingSeminorm (regularRing C s₀₁)) := {φ | φ ∈ Φ₀₁ ∧ 1 ≤ φ (X' Q)}
  have hest {Q φ} (hφ : φ ∈ Ψ Q) := hx.estimates X' (fun _ ↦ rfl) hφ.1.1 hφ.2
  have hUnion : Φ₀₁ = ⋃ Q, Ψ Q := by
    refine subset_antisymm (fun φ hφ ↦ ?_) (Set.iUnion_subset fun Q φ hφ ↦ hφ.1)
    by_contra h1
    simp only [Set.mem_iUnion, not_exists] at h1
    have h2 (Q) : φ (X' Q) < 1 := by
      by_contra h3
      exact h1 Q ⟨hφ, not_lt.mp h3⟩
    obtain ⟨Q, -, h3⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := hφ.1.1)
      (g := X') (hs := Finset.univ_nonempty)
    rw [hsum, (hval hφ).1] at h3
    exact (h2 Q).not_ge h3
  have hbdd {φ} (hφ : φ ∈ Φ₀₁) : IsBerkovichPoint C φ ∧
      ∀ (y : M) (hy : y ∈ s₀₁), φ (regularRing.of hy) ≤ 1 := by
    refine ⟨hφ.1, fun y hy ↦ ?_⟩
    rcases hy with hy | hy
    · subst hy; exact hφ.2.1
    · cases Set.mem_singleton_iff.mp hy; exact hφ.2.2
  have hAQ (Q) := exists_isSupCompletion_regularRing (Ψ Q) fun φ hφ ↦ hbdd hφ.1
  choose A iA cA a ha using hAQ
  have hA₀₁ : IsSupCompletion Φ₀₁ (RingHom.pi a) := by
    have hdiff {Q φ} (hφ : φ ∈ Ψ Q) : φ (X' Q - H₀) ≤ ‖algebraMap K C ϖ‖ := by
      rw [map_sub_rev, ← hsum]
      exact (hest hφ).2.1
    refine isSupCompletion_pi hUnion (fun φ hφ ↦ hφ.1.1) ha (fun Q ↦ X' Q * H₁) hϖ
      (fun Q φ hφ ↦ ?_) fun Q Q' hQ φ hφ ↦ ?_
    · rw [← hH, ← sub_mul, map_mul, (hval hφ.1).2, mul_one]
      exact hdiff hφ
    · rw [map_mul, (hval hφ.1).2, mul_one]
      exact (hest hφ).1 Q' hQ
  -- The cover splits over each circle.
  let iK : regularRing K {h} →+* regularRing C s₀₁ :=
    ((algebraMap X M).comp (algebraMap (regularRing K {h}) X)).codRestrict
      (regularRing C s₀₁).toSubring
        fun y ↦ algebraMap_mem_regularRing (him (Set.mem_insert _ _)) y.2
  let iR : ∀ Q, Algebra (regularRing K {h}) (A Q) := fun Q ↦ ((a Q).comp iK).toAlgebra
  have hsQ (Q) := exists_split_circle (C := C) (hsplit Q) (hg0 Q) (hgmem (hxh Q)) (hgmem (hxt Q))
    (fun R h1 h2 ↦ hgnon (fun h3 ↦ hpole Q (h3 ▸ h1)) (Or.inr h2))
    (fun R h1 _ h2 ↦ hgnon (fun h3 ↦ hτ Q (h3 ▸ h2)) (Or.inl (hreg h1)))
    (s := s₀₁) (Set.mem_insert h' _) (ha Q)
    (fun g' hg' ↦ by
      have h1 : g' = ∏ c ∈ T Q, (X' Q - algebraMap C _ (algebraMap K C c)) := by
        refine Subtype.ext (hg'.trans ?_)
        rw [SubmonoidClass.coe_finsetProd]
        refine (map_prod (algebraMap X M) _ _).trans (Finset.prod_congr rfl fun c _ ↦ ?_)
        rw [map_sub, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K C M]
        rfl
      rw [h1, map_prod, IsUnit.prod_iff]
      intro c hc
      let y := H₁ * (∑ Q, X' Q - X' Q + algebraMap C _ (algebraMap K C c))
      have h2 : ‖a Q y‖ < 1 := by
        refine lt_of_le_of_lt ((ha Q).norm_le (c := max ‖algebraMap K C ϖ‖ ‖algebraMap K C c‖)
          ((norm_nonneg _).trans (le_max_left _ _)) fun φ hφ ↦ ?_) (max_lt hϖ (hT1 Q c hc))
        rw [map_mul, (hval hφ.1).2, one_mul]
        refine (hφ.1.1.1 _ _).trans (max_le_max (hest hφ).2.1 (hφ.1.1.2 _).le)
      have h3 : X' Q - algebraMap C _ (algebraMap K C c) = H₀ * (1 - y) := by
        simp only [y, hsum]
        linear_combination (X' Q - algebraMap C _ (algebraMap K C c) - H₀) * (-hH)
      rw [h3, map_mul, map_sub, map_one]
      refine (IsUnit.map (a Q) (IsUnit.of_mul_eq_one _ hH)).mul ?_
      exact isUnit_one_sub_of_norm_lt_one h2)
    (fun φ hφ ↦ ⟨hφ.1.1, fun V h1 h2 ↦ by
      obtain ⟨h3, h4⟩ := (hest hφ).2.2 V h1 h2
      refine ⟨h3 (le_antisymm ?_ hφ.2), h4⟩
      have h5 : X' Q = H₀ + -(∑ Q, X' Q - X' Q) := by rw [hsum]; ring
      rw [h5]
      refine (hφ.1.1.1 _ _).trans (max_le hφ.1.2.1 ?_)
      rw [map_neg_eq_map]
      exact (hest hφ).2.1.trans hϖ.le⟩)
    (fun y z hyz ↦ congrArg (a Q) (Subtype.ext hyz))
  obtain ⟨e₂⟩ := exists_split_pi A hsQ
  exact ⟨∀ Q, A Q, inferInstance, inferInstance, RingHom.pi a, inferInstance, hA₀₁,
    fun y z hyz ↦ funext fun Q ↦ congrArg (a Q) (Subtype.ext hyz), _, ⟨e₂⟩⟩

omit [IsAlgClosed K] [CharZero K] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [CharZero C] in
/-- Restriction between affinoid domains given by inequalities `|y| ≤ 1` on the same curve (see *The
p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem exists_restriction_regularRing {s s' : Set M} (hs : s ⊆ s') {A A' : Type}
    [NormedCommRing A] [NormedCommRing A'] [CompleteSpace A']
    {Φ : Set (MulRingSeminorm (regularRing C s))} {Φ' : Set (MulRingSeminorm (regularRing C s'))}
    {f : regularRing C s →+* A} {f' : regularRing C s' →+* A'} (hf : IsSupCompletion Φ f)
    (hf' : IsSupCompletion Φ' f')
    (hΦ : ∀ φ ∈ Φ', IsBerkovichPoint C φ ∧ ∀ ψ : MulRingSeminorm (regularRing C s),
      IsBerkovichPoint C ψ → (∀ (x : regularRing C s) (y : regularRing C s'), (x : M) = y →
        ψ x = φ y) → ψ ∈ Φ) :
    ∃ G : A →+* A', Continuous G ∧ ∀ (x : regularRing C s) (y : regularRing C s'), (x : M) = y →
      G (f x) = f' y := by
  let i : regularRing C s →+* regularRing C s' :=
    (Subalgebra.inclusion (regularRing_mono hs)).toRingHom
  have hi {x : regularRing C s} {y : regularRing C s'} (hxy : (x : M) = y) : i x = y :=
    Subtype.ext hxy
  obtain ⟨G, hG, hG'⟩ := exists_restriction hf hf' i fun φ hφ ↦
    ⟨comapSeminorm φ i, (hΦ φ hφ).2 _ ⟨fun x y ↦ by
      rw [comapSeminorm_apply, map_add]; exact (hΦ φ hφ).1.1 _ _, fun c ↦ by
      rw [comapSeminorm_apply, hi (y := algebraMap C _ c) rfl]; exact (hΦ φ hφ).1.2 c⟩
      fun x y hxy ↦ by rw [comapSeminorm_apply, hi hxy], fun _ ↦ rfl⟩
  exact ⟨G, hG, fun x y hxy ↦ by rw [hG', hi hxy]⟩

omit [IsAlgClosed K] [CharZero K] in
/-- The gluing step for a cover given over a ring `R` of functions regular for `|h| ≤ 1` (see *The
p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem exists_etaleCurveCover_of_split (hM : IsCurveFunctionField C M) {h : M}
    (htr : Transcendental C h) {R S A₀₁ : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Algebra.Etale R S] (i : R →+* regularRing C {h}) [NormedCommRing A₀₁]
    [CompleteSpace A₀₁] [Algebra (regularRing C {h, h⁻¹}) A₀₁]
    (ha₀₁ : IsSupCompletion {φ | IsBerkovichPoint C φ ∧
      φ (regularRing.of (Set.mem_insert h {h⁻¹})) ≤ 1 ∧
      φ (regularRing.of (Set.mem_insert_of_mem h (Set.mem_singleton h⁻¹))) ≤ 1}
        (algebraMap (regularRing C {h, h⁻¹}) A₀₁)) [Algebra R A₀₁]
    (hi : ∀ (y : R) (z : regularRing C {h, h⁻¹}), (i y : M) = z →
      algebraMap R A₀₁ y = algebraMap _ A₀₁ z)
    {d : ℕ} (e₂ : A₀₁ ⊗[R] S ≃ₐ[A₀₁] (Fin d → A₀₁)) :
    ∃ (A₀ : Type) (_ : NormedCommRing A₀) (_ : CompleteSpace A₀)
      (_ : Algebra (regularRing C {h}) A₀) (_ : Algebra R A₀),
      IsSupCompletion {φ | IsBerkovichPoint C φ ∧
        φ (regularRing.of (Set.mem_singleton h)) ≤ 1} (algebraMap (regularRing C {h}) A₀) ∧
      (∀ y : R, algebraMap R A₀ y = algebraMap _ A₀ (i y)) ∧
      ∃ (N : Type) (_ : CommRing N) (_ : Algebra M N), IsEtaleCurveCover C M N ∧
        Nonempty (A₀ ⊗[regularRing C {h}] integralClosure (regularRing C {h}) N ≃ₐ[A₀]
          A₀ ⊗[R] S) := by
  obtain ⟨A₀, _, _, a₀, ha₀⟩ := exists_isSupCompletion_regularRing (C := C) (s := {h})
    {φ | IsBerkovichPoint C φ ∧ φ (regularRing.of (Set.mem_singleton h)) ≤ 1}
    fun φ hφ ↦ ⟨hφ.1, by rintro y hy; cases Set.mem_singleton_iff.mp hy; exact hφ.2⟩
  obtain ⟨A₁, _, _, a₁, ha₁⟩ := exists_isSupCompletion_regularRing (C := C) (s := {h⁻¹})
    {φ | IsBerkovichPoint C φ ∧ φ (regularRing.of (Set.mem_singleton h⁻¹)) ≤ 1}
    fun φ hφ ↦ ⟨hφ.1, by rintro y hy; cases Set.mem_singleton_iff.mp hy; exact hφ.2⟩
  obtain ⟨G₀, hG₀, hG₀'⟩ := exists_restriction_regularRing (s' := {h, h⁻¹}) (by simp) ha₀ ha₀₁
    fun φ hφ ↦ ⟨hφ.1, fun ψ h1 h2 ↦ ⟨h1, (h2 _ _ rfl).trans_le hφ.2.1⟩⟩
  obtain ⟨G₁, hG₁, hG₁'⟩ := exists_restriction_regularRing (s' := {h, h⁻¹}) (by simp) ha₁ ha₀₁
    fun φ hφ ↦ ⟨hφ.1, fun ψ h1 h2 ↦ ⟨h1, (h2 _ _ rfl).trans_le hφ.2.2⟩⟩
  let : Algebra (regularRing C {h}) A₀ := a₀.toAlgebra
  let : Algebra (regularRing C {h⁻¹}) A₁ := a₁.toAlgebra
  let : Algebra R A₀ := (a₀.comp i).toAlgebra
  let : Algebra A₀ A₀₁ := G₀.toAlgebra
  let : Algebra A₁ A₀₁ := G₁.toAlgebra
  have : IsScalarTower R A₀ A₀₁ := .of_algebraMap_eq fun y ↦ by
    have h1 := regularRing_mono (C := C) (s := {h}) (s' := {h, h⁻¹}) (by simp) (i y).2
    exact (hi y ⟨_, h1⟩ rfl).trans (hG₀' (i y) ⟨_, h1⟩ rfl).symm
  let e : A₀₁ ⊗[A₀] (A₀ ⊗[R] S) ≃ₐ[A₀₁] A₀₁ ⊗[A₁] (Fin d → A₁) :=
    ((Algebra.TensorProduct.cancelBaseChange R A₀ A₀₁ A₀₁ S).trans e₂).trans
      (Algebra.TensorProduct.piScalarRight A₁ A₀₁ A₀₁ (Fin d)).symm
  obtain ⟨N, _, _, hN, e₀, -⟩ := exists_etaleCurveCover_of_gluing C M hM h htr A₀ A₁ A₀₁
    ha₀ ha₁ ha₀₁ hG₀ hG₁ hG₀' hG₁' _ _ e
  exact ⟨A₀, inferInstance, inferInstance, inferInstance, inferInstance, ha₀, fun _ ↦ rfl,
    N, inferInstance, inferInstance, hN, ⟨e₀⟩⟩

/-- **Gluing.** A cover of the exterior that splits over the circles is glued to trivial covers of
the disks (see *The p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem exists_etaleCurveCover_of_disks [Nonempty β] (hP : Function.Injective P)
    (hx : IsDiskSystem K C P τ υ ϖ π x)
    (hϖ : ‖algebraMap K C ϖ‖ < 1) (hτ : ∀ Q, (τ Q)⁻¹ ∉ (P Q).1)
    (hυ : ∀ Q, υ Q ∈ regularRing K {τ Q, (τ Q)⁻¹})
    (hsplit : ∀ Q, SplitsOnCircle K C D E (regularRing.of (Set.mem_insert (τ Q) {(τ Q)⁻¹}))
      ⟨υ Q, hυ Q⟩ (π Q) ϖ)
    (hM : IsCurveFunctionField C M) {h : X} (hh : h = ∑ Q, x Q)
    (htr : Transcendental C (algebraMap X M h))
    [Module.Finite (regularRing K {h}) (integralClosure (regularRing K {h}) E)]
    [Algebra.Etale (regularRing K {h}) (integralClosure (regularRing K {h}) E)] :
    ∃ (A₀ : Type) (_ : NormedCommRing A₀) (_ : CompleteSpace A₀)
      (_ : Algebra (regularRing C {algebraMap X M h}) A₀) (_ : Algebra (regularRing K {h}) A₀),
      IsSupCompletion {φ | IsBerkovichPoint C φ ∧
        φ (regularRing.of (Set.mem_singleton (algebraMap X M h))) ≤ 1}
          (algebraMap (regularRing C {algebraMap X M h}) A₀) ∧
      (∀ (y : regularRing K {h}) (z : regularRing C {algebraMap X M h}), algebraMap X M y = z →
        algebraMap _ A₀ y = algebraMap _ A₀ z) ∧
      ∃ (N : Type) (_ : CommRing N) (_ : Algebra M N), IsEtaleCurveCover C M N ∧
        Nonempty (A₀ ⊗[regularRing C {algebraMap X M h}]
          integralClosure (regularRing C {algebraMap X M h}) N ≃ₐ[A₀]
            A₀ ⊗[regularRing K {h}] integralClosure (regularRing K {h}) E) := by
  obtain ⟨A₀₁, _, _, a₀₁, _, ha₀₁, hKA, d, ⟨e₂⟩⟩ :=
    exists_split_overlap (E := E) (D := D) (M := M) hP hx hϖ hτ hυ hsplit hh htr
  let i : regularRing K {h} →+* regularRing C {algebraMap X M h} :=
    ((algebraMap X M).comp (algebraMap (regularRing K {h}) X)).codRestrict
      (regularRing C {algebraMap X M h}).toSubring
        fun y ↦ algebraMap_mem_regularRing (by simp) y.2
  let : Algebra (regularRing C {algebraMap X M h, (algebraMap X M h)⁻¹}) A₀₁ := a₀₁.toAlgebra
  obtain ⟨A₀, i1, i2, i3, i4, h1, h2, N, i5, i6, hN⟩ :=
    exists_etaleCurveCover_of_split hM htr i ha₀₁ hKA e₂
  exact ⟨A₀, i1, i2, i3, i4, h1, fun y z hyz ↦ (h2 y).trans (congrArg _ (Subtype.ext hyz)),
    N, i5, i6, hN⟩

end

end SectionConjecture.Phase2
