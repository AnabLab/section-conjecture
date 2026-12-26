import Mathlib.ModelTheory.Algebra.Field.Basic
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import SectionConjecture.Standard.RingFormula

/-!
# Elementary extensions of fields with prescribed elements

`ElemExt N` is the type of elementary extensions of a field `N` in the language of rings. The
compactness theorem takes the following form (`ElemExt.exists_of_finite`): given a family of
properties, each expressed by a formula with constants in `N` and in a set `A`, there is an
elementary extension `M` of `N` with an interpretation of `A` in `M` that satisfies all of them, if
this is so for every finite subfamily. The proof takes an ultraproduct.

We also give a criterion for a ring homomorphism between fields to be elementary
(`exists_elementaryEmbedding_of_forall`). It is the usual argument with alternating chains
`K ⊆ L ⊆ K' ⊆ L' ⊆ …`, `K ≺ K' ≺ …`, `L ≺ L' ≺ …`, but written as an induction on formulas.
-/

namespace SectionConjecture.Standard

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {α A : Type}

/-- An elementary embedding of fields as a ring homomorphism. -/
def ringHomOfElementary {N M : Type} [Field N] [Field M] (e : N ↪ₑ[Language.ring] M) : N →+* M where
  toFun := e
  map_one' := by
    have h : IsRingFormula (α := Unit) fun F _ v ↦ v () = 1 := .eq (.var _) .one
    obtain ⟨φ, hφ⟩ := h
    exact (hφ M _).mp ((e.map_formula φ fun _ ↦ 1).mpr ((hφ N _).mpr rfl))
  map_zero' := by
    have h : IsRingFormula (α := Unit) fun F _ v ↦ v () = 0 := .eq (.var _) .zero
    obtain ⟨φ, hφ⟩ := h
    exact (hφ M _).mp ((e.map_formula φ fun _ ↦ 0).mpr ((hφ N _).mpr rfl))
  map_mul' x y := by
    have h : IsRingFormula (α := Fin 3) fun F _ v ↦ v 0 = v 1 * v 2 :=
      .eq (.var _) (.mul (.var _) (.var _))
    obtain ⟨φ, hφ⟩ := h
    exact (hφ M _).mp ((e.map_formula φ ![x * y, x, y]).mpr ((hφ N _).mpr rfl))
  map_add' x y := by
    have h : IsRingFormula (α := Fin 3) fun F _ v ↦ v 0 = v 1 + v 2 :=
      .eq (.var _) (.add (.var _) (.var _))
    obtain ⟨φ, hφ⟩ := h
    exact (hφ M _).mp ((e.map_formula φ ![x + y, x, y]).mpr ((hφ N _).mpr rfl))

/-- An elementary embedding preserves the properties expressed by formulas. -/
theorem IsRingFormula.iff_of_elementary {P : ∀ (F : Type) [Field F], (α → F) → Prop}
    (hP : IsRingFormula P) {N M : Type} [Field N] [Field M] (e : N ↪ₑ[Language.ring] M)
    (v : α → N) : P M (fun a ↦ e (v a)) ↔ P N v := by
  obtain ⟨φ, hφ⟩ := hP
  exact (hφ M _).symm.trans ((e.map_formula φ v).trans (hφ N v))

/-- An elementary extension of the field `N`. -/
structure ElemExt (N : Type) [Field N] where
  /-- The extension. -/
  carrier : Type
  /-- It is a field. -/
  [field : Field carrier]
  /-- The embedding is elementary. -/
  emb : N ↪ₑ[Language.ring] carrier

namespace ElemExt

variable {N : Type} [Field N]

instance : CoeSort (ElemExt N) Type := ⟨carrier⟩

instance (M : ElemExt N) : Field M := M.field

/-- The embedding as a ring homomorphism. -/
def hom (M : ElemExt N) : N →+* M := ringHomOfElementary M.emb

theorem hom_apply (M : ElemExt N) (x : N) : M.hom x = M.emb x := rfl

/-- `N` as an extension of itself. -/
def refl (N : Type) [Field N] : ElemExt N := ⟨N, .refl _ N⟩

/-- An extension of an extension. -/
def trans (M : ElemExt N) (M' : ElemExt M) : ElemExt N := ⟨M', M'.emb.comp M.emb⟩

/-- The embedding of an extension in an extension of it. -/
def transHom (M : ElemExt N) (M' : ElemExt M) : M →+* M.trans M' := M'.hom

theorem trans_hom (M : ElemExt N) (M' : ElemExt M) (x : N) :
    (M.trans M').hom x = M.transHom M' (M.hom x) := rfl

theorem iff_of_isRingFormula {P : ∀ (F : Type) [Field F], (α → F) → Prop}
    (hP : IsRingFormula P) (M : ElemExt N) (v : α → N) :
    P M (fun a ↦ M.hom (v a)) ↔ P N v :=
  hP.iff_of_elementary M.emb v

theorem elementarilyEquivalent (M : ElemExt N) : M ≅[Language.ring] N :=
  (M.emb.elementarilyEquivalent).symm

/-- The compactness theorem. -/
theorem exists_of_finite {I : Type} (P : I → ∀ (F : Type) [Field F], (N ⊕ A → F) → Prop)
    (hP : ∀ i, IsRingFormula (P i))
    (h : ∀ s : Finset I, ∃ (M : ElemExt N) (a : A → M), ∀ i ∈ s, P i M (Sum.elim M.hom a)) :
    ∃ (M : ElemExt N) (a : A → M), ∀ i, P i M (Sum.elim M.hom a) := by
  classical
  choose M a ha using h
  let u : Ultrafilter (Finset I) := Ultrafilter.of Filter.atTop
  have hu : ∀ i, ∀ᶠ s : Finset I in u, i ∈ s := fun i ↦
    Ultrafilter.of_le _ ((Filter.eventually_ge_atTop {i}).mono fun s hs ↦
      hs (Finset.mem_singleton_self i))
  let U : Type := (u : Filter (Finset I)).Product fun s ↦ (M s : Type)
  obtain ⟨_, key⟩ : ∃ _ : Field U, ∀ {β : Type} (φ : Language.ring.Formula β) (x : β → ∀ s, M s),
      φ.Realize (M := U) (fun b ↦
         (x b : (u : Filter (Finset I)).Product fun s ↦ (M s : Type))) ↔
        ∀ᶠ s in u, φ.Realize fun b ↦ x b s := by
    let S₀ : Language.ring.Structure U := Ultraproduct.structure
    have hN : ∀ φ : Language.ring.Sentence, U ⊨ φ ↔ N ⊨ φ := fun φ ↦ by
      rw [Ultraproduct.sentence_realize]
      simp only [fun s ↦ elementarilyEquivalent_iff.mp (M s).elementarilyEquivalent φ,
        Filter.eventually_const]
    have hmod : Theory.field.Model U :=
      ⟨fun φ hφ ↦ (hN φ).mpr (Theory.realize_sentence_of_mem _ hφ)⟩
    let _ : Field U := FirstOrder.Field.fieldOfModelField U
    have hS : S₀ = (Ring.compatibleRingOfRing U).toStructure := by
      refine Structure.ext ?_ ?_
      · funext n f x
        cases f
        · exact congrArg (Structure.funMap (self := S₀) ringFunc.add)
            (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩) : x = ![x 0, x 1])
        · exact congrArg (Structure.funMap (self := S₀) ringFunc.mul)
            (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩) : x = ![x 0, x 1])
        · exact congrArg (Structure.funMap (self := S₀) ringFunc.neg)
            (funext (Fin.forall_fin_one.mpr rfl) : x = ![x 0])
        · exact congrArg (Structure.funMap (self := S₀) ringFunc.zero) (Subsingleton.elim _ _)
        · exact congrArg (Structure.funMap (self := S₀) ringFunc.one) (Subsingleton.elim _ _)
      · funext n r
        exact isEmptyElim r
    refine ⟨inferInstance, fun {β} φ x ↦ ?_⟩
    change @Formula.Realize _ U (Ring.compatibleRingOfRing U).toStructure β φ _ ↔ _
    rw [← hS]
    exact Ultraproduct.realize_formula_cast φ x
  let e : N ↪ₑ[Language.ring] U :=
    { toFun := fun x ↦ ((fun s ↦ (M s).hom x : ∀ s, M s) :
        (u : Filter (Finset I)).Product fun s ↦ (M s : Type))
      map_formula' := fun n φ x ↦ (key φ fun i s ↦ (M s).hom (x i)).trans (by
        have : ∀ s, (φ.Realize fun i ↦ (M s).hom (x i)) ↔ φ.Realize x := fun s ↦
          (M s).emb.map_formula φ x
        simp only [this, Filter.eventually_const]) }
  refine ⟨⟨U, e⟩, fun b ↦ ((fun s ↦ a s b : ∀ s, M s) :
    (u : Filter (Finset I)).Product fun s ↦ (M s : Type)), fun i ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hP i
  have h1 := (key φ (fun b s ↦ Sum.elim (M s).hom (a s) b)).mpr
    ((hu i).mono fun s hs ↦ (hφ _ _).mpr (ha s i hs))
  have h2 := (hφ U _).mp h1
  refine (iff_of_eq (congrArg (P i U) (funext fun b ↦ ?_))).mpr h2
  rcases b with b | b <;> rfl

end ElemExt

/-- Let `C` be a class of homomorphisms of fields such that for each `i : K → L` in `C` there is
`φ : L → M` in `C` for which `φ ∘ i` is an elementary extension of `K`. Then all homomorphisms in
`C` are elementary. -/
theorem exists_elementaryEmbedding_of_forall
    (C : ∀ (K L : Type) [Field K] [Field L], (K →+* L) → Prop)
    (h : ∀ (K L : Type) [Field K] [Field L] (i : K →+* L), C K L i →
      ∃ (M : ElemExt K) (φ : L →+* M), (∀ x, φ (i x) = M.hom x) ∧ C L M φ)
    {K L : Type} [Field K] [Field L] (i : K →+* L) (hi : C K L i) :
    ∃ f : K ↪ₑ[Language.ring] L, ∀ a, f a = i a := by
  have key : ∀ {β : Type} {n : ℕ} (φ : Language.ring.BoundedFormula β n) (K L : Type) [Field K]
      [Field L] (i : K →+* L), C K L i → ∀ (v : β → K) (xs : Fin n → K),
      φ.Realize (fun b ↦ i (v b)) (fun j ↦ i (xs j)) ↔ φ.Realize v xs := by
    intro β n φ
    induction φ with
    | falsum => exact fun _ _ _ _ _ _ _ _ ↦ Iff.rfl
    | rel R => exact isEmptyElim R
    | equal t₁ t₂ =>
      intro K L _ _ i _ v xs
      have hv : (Sum.elim (fun b ↦ i (v b)) fun j ↦ i (xs j)) = fun a ↦ i (Sum.elim v xs a) := by
        funext a; rcases a with a | a <;> rfl
      change t₁.realize (Sum.elim _ _) = t₂.realize (Sum.elim _ _) ↔
        t₁.realize (Sum.elim _ _) = t₂.realize (Sum.elim _ _)
      rw [hv, realize_term_ringHom, realize_term_ringHom]
      exact i.injective.eq_iff
    | imp φ ψ hφ hψ =>
      exact fun K L _ _ i hi v xs ↦ imp_congr (hφ K L i hi v xs) (hψ K L i hi v xs)
    | @all n φ hφ =>
      intro K L _ _ i hi v xs
      have hs : ∀ {K L : Type} [Field K] [Field L] (i : K →+* L) (xs : Fin n → K) (x : K),
          (Fin.snoc (fun j ↦ i (xs j)) (i x) : Fin (n + 1) → L) =
            fun j ↦ i ((Fin.snoc xs x : Fin (n + 1) → K) j) := by
        intro K L _ _ i xs x
        funext j
        refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> simp
      constructor
      · intro H x
        have h1 := H (i x)
        rw [hs i] at h1
        exact (hφ K L i hi v _).mp h1
      · intro H b
        obtain ⟨M, θ, hθ, hC⟩ := h K L i hi
        have h1 : (φ.all).Realize (fun b ↦ M.hom (v b)) (fun j ↦ M.hom (xs j)) :=
          (M.emb.map_boundedFormula φ.all v xs).mpr H
        have h2 := h1 (θ b)
        refine (hφ L M θ hC _ _).mp ?_
        rw [← hs θ]
        simpa only [hθ] using h2
  exact ⟨⟨i, fun n φ x ↦ (iff_of_eq (by
    rw [Formula.Realize]; congr 1; exact Subsingleton.elim _ _)).trans
      (key φ K L i hi x default)⟩, fun _ ↦ rfl⟩

/-- Let `f : k → l` be elementary. For finitely many true statements about elements of `l` there is
a map `l → k` that respects them and that is a retraction of `f`. -/
theorem exists_elementary_retraction {k l : Type} [Field k] [Field l] (f : k ↪ₑ[Language.ring] l)
    (φ : Language.ring.Formula l) (hφ : φ.Realize id) :
    ∃ v : l → k, (∀ x, v (f x) = x) ∧ φ.Realize v := by
  classical
  let S := φ.freeVarFinset
  let g : S → k ⊕ S := fun r ↦ if h : ∃ x, f x = r then .inl h.choose else .inr r
  let ψ : Language.ring.Formula (k ⊕ S) := Formula.relabel g (φ.restrictFreeVar id)
  have hψ : ∀ {F : Type} [Field F] (w : k ⊕ S → F) (v : l → F), (∀ r : S, w (g r) = v r) →
      (ψ.Realize w ↔ φ.Realize v) := by
    intro F _ w v hwv
    rw [Formula.realize_relabel]
    have h1 : w ∘ g = v ∘ (↑) := funext hwv
    rw [h1]
    exact BoundedFormula.realize_restrictFreeVar v fun _ ↦ rfl
  have h1 : (ψ.iExs S).Realize f := by
    rw [Formula.realize_iExs]
    refine ⟨(↑), (hψ _ id fun r ↦ ?_).mpr hφ⟩
    simp only [g]
    split_ifs with h
    · exact h.choose_spec
    · rfl
  have h2 := (f.map_formula (ψ.iExs S) id).mp h1
  rw [Formula.realize_iExs] at h2
  obtain ⟨w, hw⟩ := h2
  let v : l → k := fun r ↦
    if h : ∃ x, f x = r then h.choose else if h' : r ∈ S then w ⟨r, h'⟩ else 0
  refine ⟨v, fun x ↦ ?_, (hψ _ v fun r ↦ ?_).mp hw⟩
  · have h : ∃ y, f y = f x := ⟨x, rfl⟩
    simp only [v, dite_eq_left h]
    exact f.injective h.choose_spec
  · simp only [g, v]
    split_ifs with h
    · rfl
    · exact congrArg w (Subtype.ext rfl)
    · exact absurd r.2 ‹_›

end SectionConjecture.Standard
