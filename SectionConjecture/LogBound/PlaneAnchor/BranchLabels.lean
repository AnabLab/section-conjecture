import SectionConjecture.LogBound.PlaneAnchor.IncidencePlane

/-!
# Branch labels on the two components

For trperiod, Lemma `lem:gen`, C2.5 and C2.16 of #2721. Keep the
given edge labels, including the extra tree edge at P, on both sides
of the normalization. No finiteness assumption on the labels is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- Label every preimage of the nodes on each normalized component.
The true branches lie on the original curve. The false branches lie
there precisely at the self-nodes. The extra joining edge is the tree. -/
theorem IncidenceSpread.branch_labels {H : Hall} (I : IncidenceSpread H)
    (s : (Sp H.A).pt ℂ) {G : Type} (join : G → Prop)
    (label : Option G ≃ I.E.pt s)
    (u : Option G → I.C.pt s) (v : {i // ¬ join i} → I.C.pt s)
    (j : Option {i // join i} → I.J.pt s)
    (up : ∀ i, I.c.an s (u i) = (I.branch true).an s (label i))
    (lo : ∀ i, I.c.an s (v i) = (I.branch false).an s (label (some i.val)))
    (line : ∀ i, I.l.an s (j i) = (I.branch false).an s (label (i.map Subtype.val))) :
    ∃ (a : (Option G ⊕ {i // ¬ join i}) ≃
          ↥((I.c ≫ I.π).an s ⁻¹' Set.range (I.i.an s)))
      (b : Option {i // join i} ≃ ↥((I.l ≫ I.π).an s ⁻¹' Set.range (I.i.an s))),
      (∀ i, (a (.inl i)).val = u i) ∧ (∀ i, (a (.inr i)).val = v i) ∧
        ∀ i, (b i).val = j i := by
  have over_node (b : Bool) (e : I.E.pt s) :
      I.π.an s ((I.branch b).an s e) = I.i.an s e := by
    rw [← I.branch_π b, SFT.comp_an]
    rfl
  have separate {b b' : Bool} {i i' : Option G}
      (h : (I.branch b).an s (label i) = (I.branch b').an s (label i')) :
      i = i' ∧ b = b' := by
    have same : i = i' := by
      apply label.injective
      apply (I.i.isClosedEmbedding_pt s).injective
      exact (over_node b _).symm.trans ((congrArg (I.π.an s) h).trans (over_node b' _))
    subst i'
    exact ⟨rfl, (I.onNodes s _ _ (over_node b' (label i))).unique h rfl⟩
  let f : Option G ⊕ {i // ¬ join i} →
      ↥((I.c ≫ I.π).an s ⁻¹' Set.range (I.i.an s)) :=
    Sum.elim (fun i => ⟨u i, label i, by
      rw [SFT.comp_an, ContinuousMap.comp_apply, up, over_node]⟩)
      (fun i => ⟨v i, label (some i.val), by
        rw [SFT.comp_an, ContinuousMap.comp_apply, lo, over_node]⟩)
  let g : Option {i // join i} → ↥((I.l ≫ I.π).an s ⁻¹' Set.range (I.i.an s)) :=
    fun i => ⟨j i, label (i.map Subtype.val), by
      rw [SFT.comp_an, ContinuousMap.comp_apply, line, over_node]⟩
  have hf : Function.Injective f := by
    rintro (i | i) (k | k) h
    · have e : u i = u k := congrArg Subtype.val h
      exact congrArg Sum.inl (separate ((up i).symm.trans ((congrArg (I.c.an s) e).trans (up k)))).1
    · have e : u i = v k := congrArg Subtype.val h
      have bad := (separate ((up i).symm.trans ((congrArg (I.c.an s) e).trans (lo k)))).2
      contradiction
    · have e : v i = u k := congrArg Subtype.val h
      have bad := (separate ((lo i).symm.trans ((congrArg (I.c.an s) e).trans (up k)))).2
      contradiction
    · have e : v i = v k := congrArg Subtype.val h
      exact congrArg Sum.inr (Subtype.ext (Option.some.inj
        (separate ((lo i).symm.trans ((congrArg (I.c.an s) e).trans (lo k)))).1))
  have hg : Function.Injective g := by
    intro i k h
    have e : j i = j k := congrArg Subtype.val h
    have eq := (separate ((line i).symm.trans ((congrArg (I.l.an s) e).trans (line k)))).1
    exact Option.map_injective Subtype.val_injective eq
  have ontoC : Function.Surjective f := by
    rintro ⟨x, e, he⟩
    rw [SFT.comp_an, ContinuousMap.comp_apply] at he
    obtain ⟨i, rfl⟩ := label.surjective e
    obtain ⟨b, hb, -⟩ := I.onNodes s _ _ he.symm
    cases b
    · cases i with
      | none => exact (I.curve_ne_line x _ (hb.symm.trans (line none).symm)).elim
      | some i =>
        by_cases hi : join i
        · exact (I.curve_ne_line x _ (hb.symm.trans (line (some ⟨i, hi⟩)).symm)).elim
        · exact ⟨.inr ⟨i, hi⟩, Subtype.ext (I.curve_injective s ((lo ⟨i, hi⟩).trans hb))⟩
    · exact ⟨.inl i, Subtype.ext (I.curve_injective s ((up i).trans hb))⟩
  have ontoJ : Function.Surjective g := by
    rintro ⟨x, e, he⟩
    rw [SFT.comp_an, ContinuousMap.comp_apply] at he
    obtain ⟨i, rfl⟩ := label.surjective e
    obtain ⟨b, hb, -⟩ := I.onNodes s _ _ he.symm
    have lift (k : Option {i // join i}) (hk : k.map Subtype.val = i) : j k = x := by
      apply Sum.inr.inj (α := I.C.pt s)
      apply (I.hN s).injective
      change I.l.an s (j k) = I.l.an s x
      rw [line, hk]
      cases b
      · exact hb
      · exact (I.curve_ne_line _ x ((up i).trans hb)).elim
    cases i with
    | none => exact ⟨none, Subtype.ext (lift none rfl)⟩
    | some i =>
      by_cases hi : join i
      · exact ⟨some ⟨i, hi⟩, Subtype.ext (lift (some ⟨i, hi⟩) rfl)⟩
      · cases b
        · exact (I.curve_ne_line _ x ((lo ⟨i, hi⟩).trans hb)).elim
        · exact (I.curve_ne_line _ x ((up _).trans hb)).elim
  exact ⟨Equiv.ofBijective f ⟨hf, ontoC⟩, Equiv.ofBijective g ⟨hg, ontoJ⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative
