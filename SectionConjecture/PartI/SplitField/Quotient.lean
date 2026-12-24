import SectionConjecture.PartI.SplitLocalStatements

/-! # Transporting a quotient of a level cover (draft §4, lines 52–62) -/

open AlgebraicGeometry CategoryTheory Limits

namespace SectionConjecture.LocalCover.CoverQuotient

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem}
  {k : Type} [Field k] [Algebra K k] {z : X.Point k} {Ω : Type} [Field Ω] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω] {N : ℕ} {H : AddSubgroup (Torsion 𝒥 Ω N)}

/-- In §4 (splitlocal.tex l.52–60), a candidate for the quotient with the geometric universal
property also satisfies the universal property over the base field if the quotient exists. -/
theorem desc_of_descΩ (q : CoverQuotient 𝒥 z Ω N H)
    {Y : SmoothProjCurve k} (π : cover 𝒥 z N ⟶ Y.toOver)
    (hinv : ∀ t ∈ H,
      translateT 𝒥 z t ≫ (baseChangeOver k Ω).map π = (baseChangeOver k Ω).map π)
    (hdescΩ : ∀ {V : Over (Spec (.of Ω))} (f : (baseChangeOver k Ω).obj (cover 𝒥 z N) ⟶ V),
      (∀ t ∈ H, translateT 𝒥 z t ≫ f = f) →
        ∃! g : Y.baseChange Ω ⟶ V, (baseChangeOver k Ω).map π ≫ g = f)
    {V : Over (Spec (.of k))} (f : cover 𝒥 z N ⟶ V)
    (hf : ∀ t ∈ H,
      translateT 𝒥 z t ≫ (baseChangeOver k Ω).map f = (baseChangeOver k Ω).map f) :
    ∃! g : Y.toOver ⟶ V, π ≫ g = f := by
  let r := q.lift π hinv
  let B := baseChangeOver k Ω
  have hr : q.π ≫ r = π := q.π_lift π hinv
  have hrΩ : B.map q.π ≫ B.map r = B.map π := by rw [← Functor.map_comp, hr]
  obtain ⟨s, hs, _⟩ := hdescΩ (B.map q.π) q.invariant
  have : IsIso (B.map r) := by
    refine ⟨⟨s, q.homΩ_ext ?_, ?_⟩⟩
    · rw [← Category.assoc, hrΩ, hs, Category.comp_id]
    · exact (hdescΩ (B.map π) hinv).unique
        (by rw [← Category.assoc, hs, hrΩ]) (Category.comp_id _)
  let i := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  have hb : IsPullback (B.map r).left (pullback.fst q.curve.toOver.hom i)
      (pullback.fst Y.toOver.hom i) r.left := by
    have hfst : (B.map r).left ≫ pullback.fst Y.toOver.hom i =
        pullback.fst q.curve.toOver.hom i ≫ r.left := pullback.lift_fst _ _ _
    refine IsPullback.of_right ?_ hfst (IsPullback.of_hasPullback Y.toOver.hom i).flip
    change IsPullback ((B.map r).left ≫ (B.obj Y.toOver).hom)
      (pullback.fst q.curve.toOver.hom i) i (r.left ≫ Y.toOver.hom)
    rw [Over.w (B.map r), Over.w r]
    exact (IsPullback.of_hasPullback q.curve.toOver.hom i).flip
  have hflat : Flat i ∧ Surjective i := by
    rw [flat_and_surjective_SpecMap_iff]
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  let Q : MorphismProperty Scheme := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have : Surjective i := hflat.2
  have : Flat i := hflat.1
  have : QuasiCompact i := inferInstance
  have hchange : Q (pullback.fst Y.toOver.hom i) :=
    ⟨⟨inferInstanceAs (Surjective (pullback.fst Y.toOver.hom i)),
      inferInstanceAs (Flat (pullback.fst Y.toOver.hom i))⟩,
      inferInstanceAs (QuasiCompact (pullback.fst Y.toOver.hom i))⟩
  have hrΩleft : IsIso (B.map r).left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (.of Ω))).map (B.map r)))
  have : (MorphismProperty.isomorphisms Scheme).DescendsAlong Q :=
    descendsAlong_isomorphisms_surjective_inf_flat_inf_quasicompact
  have hrleft : IsIso r.left :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.isomorphisms Scheme) (Q := Q) hb hchange hrΩleft
  have : IsIso ((Over.forget (Spec (.of k))).map r) := hrleft
  have : IsIso r := isIso_of_reflects_iso r (Over.forget (Spec (.of k)))
  obtain ⟨g, hg, hg'⟩ := q.desc f hf
  refine ⟨inv r ≫ g, ?_, fun l hl ↦ ?_⟩
  · change π ≫ (inv r ≫ g) = f
    rw [← hr, Category.assoc, IsIso.hom_inv_id_assoc, hg]
  · apply (cancel_epi r).mp
    rw [IsIso.hom_inv_id_assoc]
    apply hg'
    rwa [← Category.assoc, hr]

end SectionConjecture.LocalCover.CoverQuotient

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pointwise

namespace SectionConjecture.SplitPieces

open LocalCover SplitLocal

variable {Ω : Type} [Field Ω]
variable {k K : Type} [Field k] [Field K] [Algebra k Ω] [Algebra K Ω]
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {X' : SmoothProjCurve K} {𝒥' : X'.AbelJacobiSystem} {z' : X'.Point K}
  {O' : ValuationSubring K} {𝒢' : GoodModels 𝒥' z' O'}
  {V : ValuationSubring Ω} {hV : V.comap (algebraMap k Ω) = O}
  {hV' : V.comap (algebraMap K Ω) = O'} {p : ℕ} [Fact p.Prime] {b n : ℕ}

/-- A Galois-stable connected Tate module gives quotients at all levels. -/
theorem nonempty_ZQuotient [CharZero k] [IsAlgClosed Ω]
    (hL : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected 𝒥 z 𝒢 hV p,
      galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 hV p) :
    Nonempty (ZQuotient 𝒥 z 𝒢 Ω hV p b n) := by
  refine exists_coverQuotient 𝒥 z (pow_pos (Fact.out : p.Prime).pos _) _ ?_
  rintro σ _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨_, galoisTate_mem_levelSubmodule σ (hL σ) ht, torsionPoint_galoisTate σ t⟩

variable (q : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
  (e : tate 𝒥' Ω p ≃ₗ[ℤ_[p]] tate 𝒥 Ω p)
  (hS : (levelSubmodule 𝒥' z' 𝒢' hV' p b n).map e.toLinearMap =
    levelSubmodule 𝒥 z 𝒢 hV p b n)
  (c : (baseChangeOver K Ω).obj (cover 𝒥' z' (p ^ n)) ≅
    (baseChangeOver k Ω).obj (cover 𝒥 z (p ^ n)))
  (hc : ∀ t, translateT 𝒥' z' (torsionPoint 𝒥' p n t) ≫ c.hom =
    c.hom ≫ translateT 𝒥 z (torsionPoint 𝒥 p n (e t)))

section Candidate

variable {Y : SmoothProjCurve K} (π : cover 𝒥' z' (p ^ n) ⟶ Y.toOver)
  (i : Y.baseChange Ω ≅ q.curve.baseChange Ω)
  (hπ : (baseChangeOver K Ω).map π ≫ i.hom = c.hom ≫ (baseChangeOver k Ω).map q.π)

include hS hc hπ

/-- Transport translation invariance along isomorphisms of the cover and quotient. -/
theorem invariant_of_cover_iso :
    ∀ t ∈ subgroupOf 𝒥' p (levelSubmodule 𝒥' z' 𝒢' hV' p b n) n,
      translateT 𝒥' z' t ≫ (baseChangeOver K Ω).map π = (baseChangeOver K Ω).map π := by
  rintro _ ⟨t, ht, rfl⟩
  have ht' : e t ∈ levelSubmodule 𝒥 z 𝒢 hV p b n := hS ▸ Submodule.mem_map_of_mem ht
  apply (cancel_mono i.hom).mp
  rw [Category.assoc, hπ, ← Category.assoc, hc, Category.assoc,
    q.invariant _ ⟨e t, ht', rfl⟩]

/-- Every invariant geometric map factors uniquely through the transported quotient. -/
theorem descΩ_of_cover_iso {U : Over (Spec (.of Ω))}
    (f : (baseChangeOver K Ω).obj (cover 𝒥' z' (p ^ n)) ⟶ U)
    (hf : ∀ t ∈ subgroupOf 𝒥' p (levelSubmodule 𝒥' z' 𝒢' hV' p b n) n,
      translateT 𝒥' z' t ≫ f = f) :
    ∃! g : Y.baseChange Ω ⟶ U, (baseChangeOver K Ω).map π ≫ g = f := by
  have hh : ∀ t ∈ subgroupOf 𝒥 p (levelSubmodule 𝒥 z 𝒢 hV p b n) n,
      translateT 𝒥 z t ≫ c.inv ≫ f = c.inv ≫ f := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hS.ge ht
    change translateT 𝒥 z (torsionPoint 𝒥 p n (e s)) ≫ c.inv ≫ f = c.inv ≫ f
    apply (cancel_epi c.hom).mp
    rw [← Category.assoc, ← hc s, Category.assoc, Iso.hom_inv_id_assoc,
      hf _ ⟨s, hs, rfl⟩]
  obtain ⟨g, hg, hu⟩ := q.descΩ _ hh
  refine ⟨i.hom ≫ g, ?_, ?_⟩
  · change (baseChangeOver K Ω).map π ≫ i.hom ≫ g = f
    rw [← Category.assoc, hπ, Category.assoc, hg, Iso.hom_inv_id_assoc]
  · intro l hl
    have hu' : i.inv ≫ l = g := by
      apply hu
      apply (cancel_epi c.hom).mp
      rw [← Category.assoc, ← hπ, Category.assoc, Iso.hom_inv_id_assoc, hl, Iso.hom_inv_id_assoc]
    rw [← hu', Iso.hom_inv_id_assoc]

end Candidate

include hc in
/-- The descended deck transformations correspond under the same isomorphism. -/
theorem deckTate_of_cover_iso (q' : ZQuotient 𝒥' z' 𝒢' Ω hV' p b n)
    (i : q'.curve.baseChange Ω ≅ q.curve.baseChange Ω)
    (hπ : (baseChangeOver K Ω).map q'.π ≫ i.hom = c.hom ≫ (baseChangeOver k Ω).map q.π)
    (t : tate 𝒥' Ω p) :
    (Additive.toMul (deckTate q' t)).hom ≫ i.hom =
      i.hom ≫ (Additive.toMul (deckTate q (e t))).hom := by
  change q'.deckHom (torsionPoint 𝒥' p n t) ≫ i.hom =
    i.hom ≫ q.deckHom (torsionPoint 𝒥 p n (e t))
  apply q'.homΩ_ext
  rw [q'.π_deckHom_assoc, hπ, ← Category.assoc, hc, Category.assoc,
    ← Category.assoc _ i.hom, hπ, Category.assoc, q.π_deckHom]

end SectionConjecture.SplitPieces
