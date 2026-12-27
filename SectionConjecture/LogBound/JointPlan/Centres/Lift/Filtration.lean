import SectionConjecture.LogBound.JointPlan.Centres.Lift.Indices
import OAI.NumberTheory.Transcendence.Groups.Hodge.Split
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Multiplicities from a basis adapted to the weight and Hodge filtrations
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence.Groups Module

noncomputable section

/-- The intersection of two spans of subsets of a common basis is spanned by the
common basis vectors. This computes the simultaneous flag step in trperiod.tex,
Lemma 14.3. -/
theorem basis_span_inter {I J : Type} (b : Module.Basis J ℂ (I → ℂ)) (s t : Set J) :
    Submodule.span ℂ (b '' s) ⊓ Submodule.span ℂ (b '' t) =
      Submodule.span ℂ (b '' (s ∩ t)) := by
  ext x
  simp only [Submodule.mem_inf, b.mem_span_image, Set.subset_inter_iff]

/-- The basis adapted to `W` and `F` counts the dimensions of the Deligne pieces
(trperiod.tex, Lemma 14.3). The Deligne piece and the span of the basis vectors of
the indicated type both complement the lower terms in the same weight–Hodge step. -/
theorem finrank_piece_of_basis {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]
    (M : MHS I) (b : Module.Basis J ℂ (I → ℂ)) (P Q : J → ℤ)
    (hW : ∀ w : ℤ, M.W w = Submodule.span ℂ (b '' {j | P j + Q j ≤ w}))
    (hF : ∀ p : ℤ, M.F p = Submodule.span ℂ (b '' {j | p ≤ P j}))
    (p q : ℤ) :
    Module.finrank ℂ (M.piece (p, q)) = Nat.card {j : J // P j = p ∧ Q j = q} := by
  classical
  let n := p + q
  let step (w r : ℤ) : Set J := {j | P j + Q j ≤ w} ∩ {j | r ≤ P j}
  let lower : Set J := step (n - 1) p ∪ step n (p + 1)
  let exactType : Set J := {j | P j = p ∧ Q j = q}
  let B := Submodule.span ℂ (b '' lower)
  let E := Submodule.span ℂ (b '' exactType)
  have hstep (w r : ℤ) : M.W w ⊓ M.F r = Submodule.span ℂ (b '' step w r) := by
    rw [hW w, hF r, basis_span_inter]
  have hlower : ((M.W (n - 1) ⊓ M.F p) ⊔ (M.W n ⊓ M.F (p + 1))) = B := by
    rw [hstep, hstep, ← Submodule.span_union, ← Set.image_union]
  have hsplit : M.W n ⊓ M.F p = M.piece (p, q) ⊔ B := by
    refine le_antisymm ?_ ?_
    · simpa only [MHS.piece, hlower] using
        (M.opposed.span_piece (n := n) (p := p) (q := q) rfl)
    · apply sup_le
      · exact le_inf (delignePiece_le_W ..) (delignePiece_le_F ..)
      · rw [← hlower]
        exact sup_le (inf_le_inf_right _ (M.opposed.monoW (by omega)))
          (inf_le_inf_left _ (M.opposed.antiF (by omega)))
  have hdis : Disjoint (M.piece (p, q)) B := by
    apply (M.opposed.disjoint_piece (n := n) (p := p) (q := q) rfl).mono_right
    rw [← hlower]
    exact sup_le_sup_right inf_le_left _
  have hind : step n p = exactType ∪ lower := by
    ext j
    simp only [step, exactType, lower, n, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
    omega
  have hbasis : M.W n ⊓ M.F p = E ⊔ B := by
    rw [hstep, hind, Set.image_union, Submodule.span_union]
  have hdb : Disjoint E B := by
    apply b.linearIndependent.disjoint_span_image
    refine Set.disjoint_left.mpr fun j hj hj' => ?_
    simp only [exactType, lower, step, n, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_union] at hj hj'
    omega
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (M.piece (p, q)) B
  rw [hdis.eq_bot, finrank_bot, add_zero, ← hsplit] at hd
  have he := Submodule.finrank_sup_add_finrank_inf_eq E B
  rw [hdb.eq_bot, finrank_bot, add_zero, ← hbasis] at he
  rw [Nat.add_right_cancel (hd.symm.trans he)]
  change finrank ℂ (Submodule.span ℂ (b '' exactType)) = _
  rw [Set.image_eq_range]
  have hli : LinearIndependent ℂ (fun j : exactType => b j) :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_eq_nat_card]
  rfl

namespace MarkedBasis

variable {I J : Type}
  (b : Basis J ℂ (I → ℂ)) (P Q : J → ℤ)

/-- Weight step read off in a basis adapted to the two filtrations. -/
def weight (n : ℤ) := Submodule.span ℂ (b '' {j | P j + Q j ≤ n})

/-- The decreasing filtration by the first Hodge index. -/
def flag (p : ℤ) := Submodule.span ℂ (b '' {j | p ≤ P j})

private theorem mono_weight : Monotone (weight b P Q) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono fun _ hj => le_trans hj h)

private theorem anti_flag : Antitone (flag b P) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono fun _ hj => le_trans h hj)

variable (σ : Equiv.Perm J)
  (hP : ∀ j, P (σ j) = Q j) (hQ : ∀ j, Q (σ j) = P j)
  (hc : ∀ j, star (b j) - b (σ j) ∈ weight b P Q (P j + Q j - 1))

include hP hQ hc in
private theorem real_weight (n : ℤ) :
    conjSub (weight b P Q n) = weight b P Q n := by
  have he : weight b P Q n ≤ conjSub (weight b P Q n) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    change P j + Q j ≤ n at hj
    rw [SetLike.mem_coe, mem_conjSub]
    have h₁ := mono_weight b P Q (show P j + Q j - 1 ≤ n by omega) (hc j)
    have h₂ : b (σ j) ∈ weight b P Q n :=
      Submodule.subset_span ⟨σ j, show P (σ j) + Q (σ j) ≤ n by
        rw [hP, hQ, add_comm]; exact hj, rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem _ h₁ h₂
  exact le_antisymm (by simpa only [conjSub_conjSub] using conjSub.monotone he) he

include hP hQ hc in
private theorem conjugate_step (n q : ℤ) :
    weight b P Q (n - 1) ⊔ (weight b P Q n ⊓ conjSub (flag b P q)) =
    weight b P Q (n - 1) ⊔ (weight b P Q n ⊓ flag b Q q) := by
  rw [show weight b P Q n ⊓ conjSub (flag b P q) =
      conjSub (weight b P Q n ⊓ flag b P q) by rw [map_inf, real_weight b P Q σ hP hQ hc n]]
  unfold weight flag
  rw [basis_span_inter, basis_span_inter, ← map_star_eq, Submodule.map_span, Set.image_image]
  have low (j : J) (hj : P j + Q j ≤ n) :
      star (b j) - b (σ j) ∈ weight b P Q (n - 1) :=
    mono_weight b P Q (show P j + Q j - 1 ≤ n - 1 by omega) (hc j)
  apply le_antisymm
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, ⟨hj, hj'⟩, rfl⟩
    change P j + Q j ≤ n at hj
    change q ≤ P j at hj'
    have h₁ : b (σ j) ∈ weight b P Q n ⊓ flag b Q q :=
      ⟨Submodule.subset_span ⟨σ j, show P (σ j) + Q (σ j) ≤ n by
        rw [hP, hQ, add_comm]; exact hj, rfl⟩,
       Submodule.subset_span ⟨σ j, show q ≤ Q (σ j) by rwa [hQ], rfl⟩⟩
    unfold weight flag at h₁
    rw [basis_span_inter] at h₁
    have ht := Submodule.add_mem_sup (low j hj) h₁
    rw [sub_add_cancel] at ht
    exact ht
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, ⟨hk, hk'⟩, rfl⟩
    obtain ⟨j, rfl⟩ := σ.surjective k
    change P (σ j) + Q (σ j) ≤ n at hk
    change q ≤ Q (σ j) at hk'
    rw [hP, hQ, add_comm] at hk
    rw [hQ] at hk'
    rw [SetLike.mem_coe, ← sub_sub_cancel (star (b j)) (b (σ j))]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right
      (Submodule.subset_span ⟨j, ⟨hk, hk'⟩, rfl⟩)) (Submodule.mem_sup_left (low j hk))

private theorem sum_step (L : J → ℤ) (n p : ℤ) :
    weight b P Q (n - 1) ⊔ (weight b P Q n ⊓ flag b L p) =
      Submodule.span ℂ (b '' {j | P j + Q j ≤ n - 1 ∨ P j + Q j ≤ n ∧ p ≤ L j}) := by
  unfold weight flag
  rw [basis_span_inter, ← Submodule.span_union, ← Set.image_union]
  rfl

variable [Fintype J]

private theorem flag_bottom : ∃ p, flag b P p = ⊥ := by
  obtain ⟨m, hm⟩ := (Set.finite_range P).bddAbove
  have he : {j | m + 1 ≤ P j} = ∅ := by
    ext j
    have := hm (Set.mem_range_self j)
    simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
    omega
  exact ⟨m + 1, by rw [flag, he, Set.image_empty, Submodule.span_empty]⟩

private theorem flag_top : ∃ p, flag b P p = ⊤ := by
  obtain ⟨m, hm⟩ := (Set.finite_range P).bddBelow
  have he : {j | m ≤ P j} = Set.univ :=
    Set.eq_univ_of_forall fun j => hm (Set.mem_range_self j)
  exact ⟨m, by rw [flag, he, Set.image_univ, b.span_eq]⟩

include hP hQ hc in
/-- Conjugate Hodge indices on the weight graded suffice for opposition.
The marked basis itself may have lower terms, as in Lemma 14.3. -/
theorem opposed :
    IsOpposed (weight b P Q) (flag b P) (fun q => conjSub (flag b P q)) where
  monoW := mono_weight b P Q
  antiF := anti_flag b P
  antiG _ _ h := conjSub.monotone (anti_flag b P h)
  botW := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun j => P j + Q j).bddBelow
    have he : {j | P j + Q j ≤ m - 1} = ∅ := by
      ext j
      have hh : m ≤ P j + Q j := hm (Set.mem_range_self j)
      simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
      omega
    exact ⟨m - 1, by rw [weight, he, Set.image_empty, Submodule.span_empty]⟩
  topW := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun j => P j + Q j).bddAbove
    have he : {j | P j + Q j ≤ m} = Set.univ :=
      Set.eq_univ_of_forall fun j => hm (Set.mem_range_self j)
    exact ⟨m, by rw [weight, he, Set.image_univ, b.span_eq]⟩
  botF := flag_bottom b P
  topF := flag_top b P
  botG := by
    obtain ⟨p, hp⟩ := flag_bottom b P
    exact ⟨p, by rw [hp, map_bot]⟩
  topG := by
    obtain ⟨p, hp⟩ := flag_top b P
    exact ⟨p, by rw [hp, map_top]⟩
  disjoint n p q hpq := by
    rw [conjugate_step b P Q σ hP hQ hc, sum_step, sum_step, basis_span_inter]
    apply Submodule.span_mono
    apply Set.image_mono
    intro j hj
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hj ⊢
    omega
  spanning n p q hpq := by
    rw [show ∀ (A B C : Submodule ℂ (I → ℂ)), A ⊔ B ⊔ C = (A ⊔ B) ⊔ (A ⊔ C)
      from fun A B C => by rw [sup_sup_sup_comm, sup_idem, sup_assoc]]
    rw [conjugate_step b P Q σ hP hQ hc, sum_step, sum_step,
      ← Submodule.span_union, ← Set.image_union]
    apply Submodule.span_mono
    apply Set.image_mono
    intro j hj
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hj ⊢
    omega

end MarkedBasis

/-- Coordinate weight steps are defined over the rationals, independently of
the basis adapted to the Hodge filtration. -/
theorem definedOver_coordinate_span {I : Type} [DecidableEq I] [Fintype I] (s : Set I) :
    DefinedOver ℚ (SetLike.coe
      (Submodule.span ℂ {f | ∃ i ∈ s, f = Pi.single i (1 : ℂ)} : Submodule ℂ (I → ℂ))) := by
  apply DefinedOver.sub_span
  rintro σ _ _ ⟨i, hi, rfl⟩
  refine ⟨i, hi, ?_⟩
  funext j
  simp only [twist_pi_apply]
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

variable {h d : ℕ}

/-- A marked monomial basis for Lemma 14.3. Conjugation exchanges Hodge
indices on the graded pieces. The difference in the original marking can
involve lower-degree terms. -/
structure CoefficientBasis (e : Even h) (d : ℕ) where
  basis : Basis (Request h d) ℂ (Request h d → ℂ)
  unit : basis (DigitBlocks.origin h d) = Pi.single (DigitBlocks.origin h d) 1
  filtered (w : ℤ) : Submodule.span ℂ (basis '' {ν | (ν.degree : ℤ) ≤ w}) =
    Submodule.span ℂ {f | ∃ ν : Request h d, (ν.degree : ℤ) ≤ w ∧ f = Pi.single ν 1}
  conjugate (ν : Request h d) : star (basis ν) - basis (swapRequest e d ν) ∈
    Submodule.span ℂ (basis '' {μ | (μ.degree : ℤ) ≤ (ν.degree : ℤ) - 1})

namespace CoefficientBasis

variable {e : Even h} (a : CoefficientBasis e d)

private def left (ν : Request h d) : ℤ := (symmetricBidegree ν).1
private def right (ν : Request h d) : ℤ := (symmetricBidegree ν).2

private theorem indices (ν : Request h d) : left ν + right ν = ν.degree := by
  rw [left, right, ← Nat.cast_add, symmetricBidegree_weight]

private theorem coordinate_step (w : ℤ) :
    MarkedBasis.weight a.basis left right w =
      Submodule.span ℂ {f | ∃ ν : Request h d, (ν.degree : ℤ) ≤ w ∧ f = Pi.single ν 1} := by
  rw [← a.filtered, MarkedBasis.weight]
  simp only [indices]

/-- The coefficient mixed Hodge structure before twisting. -/
def mhs : MHS (Request h d) where
  W := MarkedBasis.weight a.basis left right
  F := MarkedBasis.flag a.basis left
  defined_W w := by
    rw [coordinate_step]
    exact definedOver_coordinate_span {ν : Request h d | (ν.degree : ℤ) ≤ w}
  opposed := by
    apply MarkedBasis.opposed _ _ _ (swapRequest e d)
    · intro ν
      rw [left, right, symmetricBidegree_swap]
      rfl
    · intro ν
      rw [right, left, symmetricBidegree_swap]
      rfl
    · intro ν
      simp only [MarkedBasis.weight, indices]
      exact a.conjugate ν

/-- The weight filtration is the original degree filtration in the marking. -/
theorem weight (w : ℤ) : a.mhs.W w =
    Submodule.span ℂ {f | ∃ ν : Request h d, (ν.degree : ℤ) ≤ w ∧ f = Pi.single ν 1} :=
  a.coordinate_step w

/-- The Hodge multiplicities count requests on the pure graded pieces. -/
theorem types (p q : ℤ) :
    finrank ℂ (a.mhs.piece (p, q)) =
      Nat.card {ν : Request h d // ((symmetricBidegree ν).1 : ℤ) = p ∧
        ((symmetricBidegree ν).2 : ℤ) = q} :=
  finrank_piece_of_basis a.mhs a.basis left right (fun _ => rfl) (fun _ => rfl) p q

end CoefficientBasis

end

end SectionConjecture.LogBound.JointPlan.Centres
