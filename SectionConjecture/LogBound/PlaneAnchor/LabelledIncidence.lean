import SectionConjecture.LogBound.PlaneAnchor.ContractAttachment
import SectionConjecture.LogBound.PlaneAnchor.NormalizationAugmentation

/-! # The two Betti comparisons for a labelled central fibre

Use the same ordered incidence cone for the normalization and for contraction.
The attachments P and Q are kept separate from all other labels.

This is step C2.16a of the curve construction in the plan on issue #2721. The four summands of the
node scheme and the two components of the normalization give a strict square from the incidence map
to the ordered branch difference, whose vertical maps are bijective on Betti cohomology because
cohomology is additive on disjoint unions. The induced map of cones is then compared with the
singular fibre by `normalization_augmentation`, and the joining component is contracted by
`contract_attachment`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace LabelledIncidence

open ContractAttachment

variable {S : Scheme.{0}} (x : S.pt ℂ) (R : Type) [CommRing R]

/-- Expand a lift into the formal binary sum as a sum along the two inclusions. -/
lemma lift_eq {A B D : Cell (SFT S)} (f : D ⟶ A) (g : D ⟶ B) :
    Cell.plus.lift f g = f ≫ Cell.plus.inl A B + g ≫ Cell.plus.inr A B := by
  apply Cell.plus.hom_ext <;> simp [Preadditive.add_comp]

/-- A lift followed by a descent is the sum of the two composites. -/
lemma lift_desc {A B D X : Cell (SFT S)} (f : D ⟶ A) (g : D ⟶ B) (u : A ⟶ X) (v : B ⟶ X) :
    Cell.plus.lift f g ≫ Cell.plus.desc u v = f ≫ u + g ≫ v := by
  rw [lift_eq]
  simp [Preadditive.add_comp]

/-- Restriction to the first summand of a class pulled back along a descent. -/
lemma pull_inl_desc {A B X : Cell (SFT S)} (u : A ⟶ X) (v : B ⟶ X) (n : ℤ) (y : X.HB x R n) :
    Cell.pullB x R n (Cell.plus.inl A B) (Cell.pullB x R n (Cell.plus.desc u v) y) =
      Cell.pullB x R n u y :=
  pullB_comp x R (Cell.plus.inl_desc u v) n y

/-- Restriction to the second summand of a class pulled back along a descent. -/
lemma pull_inr_desc {A B X : Cell (SFT S)} (u : A ⟶ X) (v : B ⟶ X) (n : ℤ) (y : X.HB x R n) :
    Cell.pullB x R n (Cell.plus.inr A B) (Cell.pullB x R n (Cell.plus.desc u v) y) =
      Cell.pullB x R n v y :=
  pullB_comp x R (Cell.plus.inr_desc u v) n y

/-- Pullback to a formal sum of two single cells is bijective when, on complex points, the
target is the disjoint union of the two summands. -/
theorem bijective_two {C J N : SFT S} (c : C ⟶ N) (l : J ⟶ N)
    (hN : IsHomeomorph
      (Sum.elim (fun z : C.pt x => c.an x z) (fun z : J.pt x => l.an x z))) (n : ℤ) :
    Function.Bijective
      (Cell.pullB x R n (Cell.plus.desc (Cell.singleMap c) (Cell.singleMap l))) := by
  let A : Unit ⊕ Unit → SFT S := Sum.elim (fun _ => C) (fun _ => J)
  let f : ∀ i, A i ⟶ N := fun i => match i with
    | .inl _ => c
    | .inr _ => l
  let e : (Σ i, (SFT.anFunctor x).obj (A i)) ≃ₜ C.pt x ⊕ J.pt x :=
    { toFun := fun y => match y with
        | ⟨.inl _, z⟩ => .inl z
        | ⟨.inr _, z⟩ => .inr z
      invFun := Sum.elim (fun z => ⟨.inl (), z⟩) (fun z => ⟨.inr (), z⟩)
      left_inv := by rintro ⟨_ | _, z⟩ <;> rfl
      right_inv := by rintro (z | z) <;> rfl
      continuous_toFun := by
        refine continuous_sigma ?_
        rintro (_ | _)
        · exact continuous_inl
        · exact continuous_inr
      continuous_invFun := by
        refine continuous_sum_dom.mpr ⟨?_, ?_⟩
        · exact continuous_sigmaMk (σ := fun i => (SFT.anFunctor x).obj (A i)) (i := .inl ())
        · exact continuous_sigmaMk (σ := fun i => (SFT.anFunctor x).obj (A i)) (i := .inr ()) }
  have hf : IsHomeomorph
      (fun y : Σ i, (SFT.anFunctor x).obj (A i) => (SFT.anFunctor x).map (f y.1) y.2) := by
    have he : (fun y : Σ i, (SFT.anFunctor x).obj (A i) => (SFT.anFunctor x).map (f y.1) y.2) =
        (Sum.elim (fun z : C.pt x => c.an x z) (fun z : J.pt x => l.an x z)) ∘ e := by
      funext y
      rcases y with ⟨_ | _, z⟩ <;> rfl
    rw [he]
    exact hN.comp e.isHomeomorph
  have H := Cell.bijective_pullS_single_of_sigma R (SFT.anFunctor x) f hf n
  constructor
  · intro y z h
    apply H.injective
    funext i
    rcases i with _ | _
    · have h' := congrArg (Cell.pullB x R n (Cell.plus.inl _ _)) h
      rwa [pull_inl_desc, pull_inl_desc] at h'
    · have h' := congrArg (Cell.pullB x R n (Cell.plus.inr _ _)) h
      rwa [pull_inr_desc, pull_inr_desc] at h'
  · intro w
    obtain ⟨y, hy⟩ := H.surjective (fun i => match i with
      | .inl _ => Cell.pullB x R n (Cell.plus.inl _ _) w
      | .inr _ => Cell.pullB x R n (Cell.plus.inr _ _) w)
    refine ⟨y, plus_ext x R ?_ ?_⟩
    · rw [pull_inl_desc]
      exact congrFun hy (.inl ())
    · rw [pull_inr_desc]
      exact congrFun hy (.inr ())

/-- Pullback to a nested formal sum of four single cells is bijective when, on complex points,
the target is the disjoint union of the four summands. -/
theorem bijective_four {O A T U E : SFT S} (o : O ⟶ E) (a : A ⟶ E) (s : T ⟶ E) (t : U ⟶ E)
    (hE : IsHomeomorph
      (Sum.elim (Sum.elim (Sum.elim (fun z : O.pt x => o.an x z) (fun z : A.pt x => a.an x z))
        (fun z : T.pt x => s.an x z)) (fun z : U.pt x => t.an x z))) (n : ℤ) :
    Function.Bijective (Cell.pullB x R n (Cell.plus.desc (Cell.plus.desc
      (Cell.plus.desc (Cell.singleMap o) (Cell.singleMap a))
      (Cell.singleMap s)) (Cell.singleMap t))) := by
  let X : ((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit → SFT S :=
    Sum.elim (Sum.elim (Sum.elim (fun _ => O) (fun _ => A)) (fun _ => T)) (fun _ => U)
  let f : ∀ i, X i ⟶ E := fun i => match i with
    | .inl (.inl (.inl _)) => o
    | .inl (.inl (.inr _)) => a
    | .inl (.inr _) => s
    | .inr _ => t
  let e : (Σ i, (SFT.anFunctor x).obj (X i)) ≃ₜ ((O.pt x ⊕ A.pt x) ⊕ T.pt x) ⊕ U.pt x :=
    { toFun := fun y => match y with
        | ⟨.inl (.inl (.inl _)), z⟩ => .inl (.inl (.inl z))
        | ⟨.inl (.inl (.inr _)), z⟩ => .inl (.inl (.inr z))
        | ⟨.inl (.inr _), z⟩ => .inl (.inr z)
        | ⟨.inr _, z⟩ => .inr z
      invFun := Sum.elim (Sum.elim (Sum.elim
        (fun z => ⟨.inl (.inl (.inl ())), z⟩) (fun z => ⟨.inl (.inl (.inr ())), z⟩))
        (fun z => ⟨.inl (.inr ()), z⟩)) (fun z => ⟨.inr (), z⟩)
      left_inv := by rintro ⟨((_ | _) | _) | _, z⟩ <;> rfl
      right_inv := by rintro (((z | z) | z) | z) <;> rfl
      continuous_toFun := by
        refine continuous_sigma ?_
        rintro (((_ | _) | _) | _)
        · exact continuous_inl.comp (continuous_inl.comp continuous_inl)
        · exact continuous_inl.comp (continuous_inl.comp continuous_inr)
        · exact continuous_inl.comp continuous_inr
        · exact continuous_inr
      continuous_invFun := by
        have h (i) :=
          continuous_sigmaMk (σ := fun i => (SFT.anFunctor x).obj (X i)) (i := i)
        exact (((h (.inl (.inl (.inl ())))).sumElim (h (.inl (.inl (.inr ()))))).sumElim
          (h (.inl (.inr ())))).sumElim (h (.inr ())) }
  have hf : IsHomeomorph
      (fun y : Σ i, (SFT.anFunctor x).obj (X i) => (SFT.anFunctor x).map (f y.1) y.2) := by
    have he : (fun y : Σ i, (SFT.anFunctor x).obj (X i) => (SFT.anFunctor x).map (f y.1) y.2) =
        (Sum.elim (Sum.elim (Sum.elim (fun z : O.pt x => o.an x z) (fun z : A.pt x => a.an x z))
          (fun z : T.pt x => s.an x z)) (fun z : U.pt x => t.an x z)) ∘ e := by
      funext y
      rcases y with ⟨((_ | _) | _) | _, z⟩ <;> rfl
    rw [he]
    exact hE.comp e.isHomeomorph
  have H := Cell.bijective_pullS_single_of_sigma R (SFT.anFunctor x) f hf n
  constructor
  · intro y z h
    have h₁ := congrArg (Cell.pullB x R n (Cell.plus.inl _ _)) h
    rw [pull_inl_desc, pull_inl_desc] at h₁
    have h₂ := congrArg (Cell.pullB x R n (Cell.plus.inl _ _)) h₁
    rw [pull_inl_desc, pull_inl_desc] at h₂
    apply H.injective
    funext i
    rcases i with ((_ | _) | _) | _
    · have h' := congrArg (Cell.pullB x R n (Cell.plus.inl _ _)) h₂
      rwa [pull_inl_desc, pull_inl_desc] at h'
    · have h' := congrArg (Cell.pullB x R n (Cell.plus.inr _ _)) h₂
      rwa [pull_inr_desc, pull_inr_desc] at h'
    · have h' := congrArg (Cell.pullB x R n (Cell.plus.inr _ _)) h₁
      rwa [pull_inr_desc, pull_inr_desc] at h'
    · have h' := congrArg (Cell.pullB x R n (Cell.plus.inr _ _)) h
      rwa [pull_inr_desc, pull_inr_desc] at h'
  · intro w
    let w₁ := Cell.pullB x R n (Cell.plus.inl _ _) w
    let w₂ := Cell.pullB x R n (Cell.plus.inl _ _) w₁
    obtain ⟨y, hy⟩ := H.surjective (fun i => match i with
      | .inl (.inl (.inl _)) => Cell.pullB x R n (Cell.plus.inl _ _) w₂
      | .inl (.inl (.inr _)) => Cell.pullB x R n (Cell.plus.inr _ _) w₂
      | .inl (.inr _) => Cell.pullB x R n (Cell.plus.inr _ _) w₁
      | .inr _ => Cell.pullB x R n (Cell.plus.inr _ _) w)
    refine ⟨y, plus_ext x R ?_ ?_⟩
    · rw [pull_inl_desc]
      refine plus_ext x R ?_ ?_
      · rw [pull_inl_desc]
        refine plus_ext x R ?_ ?_
        · rw [pull_inl_desc]
          exact congrFun hy (.inl (.inl (.inl ())))
        · rw [pull_inr_desc]
          exact congrFun hy (.inl (.inl (.inr ())))
      · rw [pull_inr_desc]
        exact congrFun hy (.inl (.inr ()))
    · rw [pull_inr_desc]
      exact congrFun hy (.inr ())

/-- A strict square of cells whose vertical maps are bijective on Betti cohomology in every
degree induces a bijection on the cohomology of the cones. -/
theorem bijective_coneMap {X Y X' Y' : Cell (SFT S)} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (w : a ≫ f' = f ≫ b)
    (ha : ∀ n, Function.Bijective (Cell.pullB x R n a))
    (hb : ∀ n, Function.Bijective (Cell.pullB x R n b)) (n : ℤ) :
    Function.Bijective (Cell.pullB x R n (Cell.coneMap f f' a b w)) :=
  Cell.qiso_pull_coneMap (Betti.via (SFT.anFunctor x) R) f f' a b w ha hb n

end LabelledIncidence

open LabelledIncidence in
/-- Here O indexes the self-nodes, A the other attachments and T a single label.
The branch on C is positive at every attachment. The reduced Q row is Q − P,
hence the positive graph coordinate on Q → P is −δ(1). The separate de Rham
comparison retains the line term F_J(j_Q) − F_J(j_P). -/
theorem labelled_incidence [BettiExcision]
    {S : Scheme.{0}} {C J O A T N E B Z : SFT S}
    (i : E ⟶ Z) (π : N ⟶ Z) (q : B ⟶ E) (j : B ⟶ N)
    [IsClosedImmersion j.hom]
    (he : IsProperExcision i.hom π.hom)
    (hsq : q ≫ i = j ≫ π)
    (hc : π.hom ⁻¹' Set.range i.hom ⊆ Set.range j.hom)
    (p : Bool → (E ⟶ B)) (hp : ∀ a, p a ≫ q = 𝟙 E)
    (hb : ∀ x : S.pt ℂ,
      IsHomeomorph (fun y : Σ _ : Bool, E.pt x => (p y.1).an x y.2))
    (c : C ⟶ N) (l : J ⟶ N)
    (o : O ⟶ E) (a : A ⟶ E) (eQ eP : T ⟶ E)
    (hN : ∀ x : S.pt ℂ, IsHomeomorph
      (Sum.elim (fun z : C.pt x => c.an x z) (fun z : J.pt x => l.an x z)))
    (hE : ∀ x : S.pt ℂ, IsHomeomorph
      (Sum.elim (Sum.elim (Sum.elim (fun z : O.pt x => o.an x z) (fun z : A.pt x => a.an x z))
        (fun z : T.pt x => eQ.an x z)) (fun z : T.pt x => eP.an x z)))
    (r : Bool → (O ⟶ C)) (b : A ⟶ C) (k : A ⟶ J)
    (Q P : T ⟶ C) (jQ jP : T ⟶ J) (t : J ⟶ T)
    (htQ : jQ ≫ t = 𝟙 T) (htP : jP ≫ t = 𝟙 T)
    (ho : ∀ z, o ≫ p z ≫ j = r z ≫ c)
    (haC : a ≫ p true ≫ j = b ≫ c) (haJ : a ≫ p false ≫ j = k ≫ l)
    (hQC : eQ ≫ p true ≫ j = Q ≫ c) (hQJ : eQ ≫ p false ≫ j = jQ ≫ l)
    (hPC : eP ≫ p true ≫ j = P ≫ c) (hPJ : eP ≫ p false ≫ j = jP ≫ l) :
    let K₀ := (Cell.single O).plus (Cell.single A)
    let K := K₀.plus (Cell.single T)
    let D := (Cell.single C).plus (Cell.single J)
    let f₀ : K₀ ⟶ D := Cell.plus.desc
      (Cell.plus.lift (Cell.singleMap (r true) - Cell.singleMap (r false)) 0)
      (Cell.plus.lift (Cell.singleMap b) (-Cell.singleMap k))
    let f : K.plus (Cell.single T) ⟶ D := Cell.plus.desc
      (Cell.plus.desc f₀ (Cell.plus.lift (Cell.singleMap Q) (-Cell.singleMap jQ)))
      (Cell.plus.lift (Cell.singleMap P) (-Cell.singleMap jP))
    let α := Cell.plus.desc (Cell.plus.desc
      (Cell.plus.desc (Cell.singleMap o) (Cell.singleMap a))
      (Cell.singleMap eQ)) (Cell.singleMap eP)
    let β := Cell.plus.desc (Cell.singleMap c) (Cell.singleMap l)
    let d := Cell.singleMap (p true ≫ j) - Cell.singleMap (p false ≫ j)
    let γ := Cell.plus.desc (𝟙 (Cell.single C)) (Cell.singleMap t ≫ Cell.singleMap P)
    let g := Cell.plus.inl K (Cell.single T) ≫ f ≫ γ
    ∃ (w : α ≫ d = f ≫ β) (z : d ≫ Cell.singleMap π = 0)
      (s : Cell.plus.fst K (Cell.single T) ≫ g = f ≫ γ),
      let u := Cell.coneMap f g (Cell.plus.fst K (Cell.single T)) γ s
      let v := Cell.coneMap f d α β w ≫ Cell.coneDesc d (Cell.singleMap π) z
      Cell.plus.inr K₀ (Cell.single T) ≫ g = Cell.singleMap Q - Cell.singleMap P ∧
      ∀ (x : S.pt ℂ) (R : Type) [CommRing R],
        Function.Bijective (Cell.pullB x R 1 v) ∧
        (Function.Surjective (Cell.pullB x R 0 (Cell.singleMap t)) →
          Subsingleton ((Cell.single J).HB x R 1) →
          Function.Bijective (Cell.pullB x R 1 u)) := by
  intro K₀ K D f₀ f α β d γ g
  obtain ⟨z, hz⟩ := normalization_augmentation i π q j he hsq hc p hp hb
  obtain ⟨s, hs⟩ := contract_attachment f (Cell.singleMap P) (Cell.singleMap jP)
    (Cell.singleMap t) (by rw [← Cell.singleMap_comp, htP, Cell.singleMap_id])
    (Cell.plus.inr_desc _ _)
  have w : α ≫ d = f ≫ β := by
    apply Cell.plus.hom_ext'
    · rw [Cell.plus.inl_desc_assoc, Cell.plus.inl_desc_assoc]
      apply Cell.plus.hom_ext'
      · rw [Cell.plus.inl_desc_assoc, Cell.plus.inl_desc_assoc]
        apply Cell.plus.hom_ext'
        · rw [Cell.plus.inl_desc_assoc, Cell.plus.inl_desc_assoc, lift_desc]
          simp only [d, Preadditive.comp_sub, Preadditive.sub_comp, ← Cell.singleMap_comp, ho,
            Limits.zero_comp, add_zero]
        · rw [Cell.plus.inr_desc_assoc, Cell.plus.inr_desc_assoc, lift_desc,
            Preadditive.neg_comp, ← sub_eq_add_neg]
          simp only [d, Preadditive.comp_sub, ← Cell.singleMap_comp, haC, haJ]
      · rw [Cell.plus.inr_desc_assoc, Cell.plus.inr_desc_assoc, lift_desc,
          Preadditive.neg_comp, ← sub_eq_add_neg]
        simp only [d, Preadditive.comp_sub, ← Cell.singleMap_comp, hQC, hQJ]
    · rw [Cell.plus.inr_desc_assoc, Cell.plus.inr_desc_assoc, lift_desc,
        Preadditive.neg_comp, ← sub_eq_add_neg]
      simp only [d, Preadditive.comp_sub, ← Cell.singleMap_comp, hPC, hPJ]
  refine ⟨w, z, s, ?_, fun x R _ => ⟨?_, hs x R⟩⟩
  · have hQ : Cell.singleMap jQ ≫ Cell.singleMap t = 𝟙 (Cell.single T) := by
      rw [← Cell.singleMap_comp, htQ, Cell.singleMap_id]
    simp only [g, f, γ]
    rw [Cell.plus.inl_desc_assoc, Cell.plus.inr_desc_assoc, lift_desc, Category.comp_id,
      Preadditive.neg_comp, reassoc_of% hQ, sub_eq_add_neg]
  · have h₁ := bijective_coneMap x R f d α β w
      (bijective_four x R o a eQ eP (hE x)) (bijective_two x R c l (hN x)) 1
    rw [Cell.pullB, Cell.pullS_comp]
    exact h₁.comp (hz x R 1)

end SectionConjecture.LogBound.PlaneAnchor.Relative
