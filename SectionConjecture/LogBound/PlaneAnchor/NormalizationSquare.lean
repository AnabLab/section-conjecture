import OAI.NumberTheory.Transcendence.Geo.An.Coprod
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.Scheme.Radicial
import OAI.NumberTheory.Transcendence.MixedTate.DA.GeomPoints
import OAI.NumberTheory.Transcendence.Deep.Artin.BettiProof

/-!
# The ordered normalization square

Construct the algebraic and analytic normalization square from its complex fibres.
This is C2.16 of the curve construction on issue #2721, as specified in issue #3455.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

namespace NormalizationSquare

/-- A finite type morphism over ℚ bijective on complex points is bijective on field points. -/
lemma bijective_field {X Y : Scheme.{0}} (f : X ⟶ Y) (r : Y ⟶ Sp ℚ)
    [LocallyOfFiniteType r] [LocallyOfFiniteType f]
    (h : Function.Bijective (f.pt : X.pt ℂ → Y.pt ℂ))
    (K : Type) [Field K] : Function.Bijective (f.pt : X.pt K → Y.pt K) := by
  have : Surjective f := f.surjective_of_complex r h.2
  have hu : UniversallyInjective f := by
    apply (UniversallyInjective.iff_diagonal f).mpr
    apply Scheme.Hom.surjective_of_complex _ (pullback.fst f f ≫ f ≫ r)
    intro x
    have e : (pullback.fst f f).pt x = (pullback.snd f f).pt x := by
      apply h.1
      change (pullback.fst f f ≫ f).pt x = (pullback.snd f f ≫ f).pt x
      rw [pullback.condition]
    refine ⟨(pullback.fst f f).pt x, Scheme.pt.ext ?_⟩
    change (x.hom ≫ _) ≫ _ = _
    apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      exact congrArg Scheme.pt.hom e
  constructor
  · intro x y e
    apply Scheme.pt.ext
    have hi : ∀ (L : Type) [Field L],
        Function.Injective (fun g : Sp L ⟶ X ↦ g ≫ f) :=
      ((tfae_universallyInjective f).out 1 2).mp hu
    exact hi K (congrArg Scheme.pt.hom e)
  · intro y
    obtain ⟨x, hx⟩ := f.surjective y.support
    have : CharZero (Y.residueField (f x)) := r.charZero_residueField _
    obtain ⟨a, _, ha⟩ := Scheme.pt.exists_of_surjective_mapRes f
      (f.surjective_mapRes_of_universallyInjective x) hx.symm
    exact ⟨a, ha⟩

/-- The complement fibre test over ℂ gives proper excision over every field. -/
lemma proper_excision {Z N E : Scheme.{0}} (r : Z ⟶ Sp ℚ)
    [LocallyOfFiniteType r] (i : E ⟶ Z) (π : N ⟶ Z)
    [IsClosedImmersion i] [IsProper π]
    (off : ∀ z : Z.pt ℂ, z ∉ Set.range i.pt → ∃! y, π.pt y = z) :
    IsProperExcision i π := by
  let U : Z.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let u := U.ι
  have mem (K : Type) [Field K] (z : Z.pt K) :
      z ∈ Set.range u.pt ↔ z ∉ Set.range i.pt := by
    rw [u.range_pt_support, i.range_pt_support]
    change z.support ∈ Set.range U.ι ↔ _
    rw [U.range_ι]
    rfl
  have hc : Function.Bijective ((pullback.snd π u).pt (A := ℂ)) := by
    rw [← Scheme.Hom.unique_iff_snd]
    exact fun z ↦ off _ ((mem ℂ _).mp ⟨z, rfl⟩)
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro K _ z hz
  obtain ⟨x, rfl⟩ := (mem K z).mpr hz
  exact (Scheme.Hom.unique_iff_snd π u K).mpr
    (bijective_field (pullback.snd π u) (u ≫ r) hc K) x

/-- A finite disjoint family of closed immersions gives a closed immersion from its coproduct. -/
lemma closed_desc {S : Scheme.{0}} {E N : SFT S} (a : Bool → (E ⟶ N))
    [∀ b, IsClosedImmersion (a b).hom]
    (disj : ∀ b c, b ≠ c → Disjoint (Set.range (a b).hom) (Set.range (a c).hom)) :
    IsClosedImmersion (Sigma.desc (f := fun _ : Bool ↦ E) a).hom := by
  let B : Bool → SFT S := fun _ ↦ E
  let p : Bool → (E ⟶ ∐ B) := Sigma.ι B
  let j : (∐ B) ⟶ N := Sigma.desc a
  have hp (b) : (p b).hom ≫ j.hom = (a b).hom := by
    change (Sigma.ι B b ≫ Sigma.desc a).hom = _
    rw [Sigma.ι_comp_desc]
  have hs : SurjectiveOnStalks j.hom := by
    apply (IsZariskiLocalAtSource.iff_of_openCover
      (P := @SurjectiveOnStalks) (SFT.sigmaCover B)).mpr
    change ∀ b : Bool, SurjectiveOnStalks ((p b).hom ≫ j.hom)
    intro b
    rw [hp b]
    infer_instance
  have hi : Function.Injective j.hom := by
    intro x y h
    obtain ⟨b, x, rfl⟩ := SFT.exists_sigmaι B x
    obtain ⟨c, y, rfl⟩ := SFT.exists_sigmaι B y
    have e : (a b).hom x = (a c).hom y := by
      change j.hom ((p b).hom x) = j.hom ((p c).hom y) at h
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hp b, hp c] at h
      exact h
    by_cases hbc : b = c
    · subst c
      exact congrArg (p b).hom ((a b).hom.isClosedEmbedding.injective e)
    · exact (Set.disjoint_left.mp (disj b c hbc) ⟨x, rfl⟩ ⟨y, e.symm⟩).elim
  have hc : IsClosedMap j.hom := by
    intro F hF
    have e : j.hom '' F = ⋃ b, (a b).hom '' ((p b).hom ⁻¹' F) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨b, x, rfl⟩ := SFT.exists_sigmaι B x
        exact Set.mem_iUnion.mpr ⟨b, x, hx, by rw [← Scheme.Hom.comp_apply, hp]⟩
      · intro h
        obtain ⟨b, x, hx, rfl⟩ := Set.mem_iUnion.mp h
        exact ⟨(p b).hom x, hx, by rw [← Scheme.Hom.comp_apply, hp]⟩
    rw [e]
    exact isClosed_iUnion_of_finite fun b ↦
      (a b).hom.isClosedEmbedding.isClosedMap _ (hF.preimage (p b).hom.continuous)
  exact ⟨Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    j.hom.continuous hi hc⟩

end NormalizationSquare

/-- The ordered branches may lie on the same normalized component.
The two fibre tests are only on complex points. -/
theorem normalization_square {S : Scheme.{0}} (r : S ⟶ Sp ℚ) [LocallyOfFiniteType r]
    {Z N E : SFT S} (i : E ⟶ Z) (π : N ⟶ Z)
    [IsClosedImmersion i.hom] [IsProper π.hom]
    (a : Bool → (E ⟶ N)) (ha : ∀ b, a b ≫ π = i)
    (off : ∀ (s : S.pt ℂ) (z : Z.pt s), z ∉ Set.range (i.an s) →
      ∃! y : N.pt s, π.an s y = z)
    (over : ∀ (s : S.pt ℂ) (e : E.pt s) (y : N.pt s), π.an s y = i.an s e →
      ∃! b : Bool, (a b).an s e = y) :
    let B : Bool → SFT S := fun _ => E
    let p : Bool → (E ⟶ ∐ B) := Sigma.ι B
    let q : (∐ B) ⟶ E := Sigma.desc (f := B) (fun _ => 𝟙 E)
    let j : (∐ B) ⟶ N := Sigma.desc (f := B) a
    IsClosedImmersion j.hom ∧ IsProperExcision i.hom π.hom ∧
    q ≫ i = j ≫ π ∧ π.hom ⁻¹' Set.range i.hom ⊆ Set.range j.hom ∧
    (∀ b, p b ≫ q = 𝟙 E) ∧ (∀ b, p b ≫ j = a b) ∧
    (∀ s : S.pt ℂ, IsHomeomorph (fun y : Σ _ : Bool, E.pt s => (p y.1).an s y.2)) ∧
    ∀ s : S.pt ℂ, Excises (q.an s) (j.an s) (i.an s) (π.an s) := by
  classical
  dsimp only
  let B : Bool → SFT S := fun _ => E
  let p : Bool → (E ⟶ ∐ B) := Sigma.ι B
  let q : (∐ B) ⟶ E := Sigma.desc (f := B) (fun _ => 𝟙 E)
  let j : (∐ B) ⟶ N := Sigma.desc (f := B) a
  have hpq (b) : p b ≫ q = 𝟙 E := Sigma.ι_comp_desc _ _
  have hpj (b) : p b ≫ j = a b := Sigma.ι_comp_desc _ _
  have ha_pt (b) (s : S.pt ℂ) (e : E.pt s) : π.pt ((a b).pt e) = i.pt e := by
    rw [← SFT.pt_comp, ha b]
  have hac (b) : IsClosedImmersion (a b).hom := by
    have : IsClosedImmersion ((a b).hom ≫ π.hom) := by
      rw [← SFT.comp_hom, ha b]
      infer_instance
    exact IsClosedImmersion.of_comp (a b).hom π.hom
  have hdis : ∀ b c, b ≠ c →
      Disjoint (Set.range (a b).hom) (Set.range (a c).hom) := by
    intro b c hbc
    rw [Set.disjoint_left]
    intro y hyb hyc
    obtain ⟨v, hv⟩ := (N.π ≫ r).complex_point y
    let s := N.π.pt v
    let y' : N.pt s := ⟨v, rfl⟩
    obtain ⟨eb, heb⟩ := ((a b).ac_mem_range y').mpr (by
      change v.support ∈ Set.range (a b).hom
      rwa [hv])
    obtain ⟨ec, hec⟩ := ((a c).ac_mem_range y').mpr (by
      change v.support ∈ Set.range (a c).hom
      rwa [hv])
    have he : eb = ec := by
      apply (i.isClosedEmbedding_pt s).injective
      rw [← ha_pt b s eb, heb, ← hec, ha_pt c s ec]
    have hπ : π.an s y' = i.an s eb := by
      change π.pt y' = i.pt eb
      rw [← heb, ha_pt]
    exact hbc ((over s eb y' hπ).unique heb (by rw [he]; exact hec))
  have hj : IsClosedImmersion j.hom := NormalizationSquare.closed_desc a hdis
  have hexc : IsProperExcision i.hom π.hom := by
    apply NormalizationSquare.proper_excision (Z.π ≫ r)
    intro z hz
    let s := Z.π.pt z
    let z' : Z.pt s := ⟨z, rfl⟩
    have hz' : z' ∉ Set.range (i.an s) := by
      rintro ⟨e, he⟩
      exact hz ⟨e.val, congrArg Subtype.val he⟩
    obtain ⟨y, hy, hu⟩ := off s z' hz'
    refine ⟨y.val, congrArg Subtype.val hy, ?_⟩
    intro v hv
    let v' : N.pt s := ⟨v, by rw [← π.pt_over, hv]⟩
    exact congrArg Subtype.val (hu v' (Subtype.ext hv))
  have hw : q ≫ i = j ≫ π := by
    apply Sigma.hom_ext
    intro b
    change p b ≫ (q ≫ i) = p b ≫ (j ≫ π)
    rw [← Category.assoc, ← Category.assoc, hpq b, hpj b, Category.id_comp, ha b]
  have hsub : π.hom ⁻¹' Set.range i.hom ⊆ Set.range j.hom := by
    intro y hy
    obtain ⟨v, hv⟩ := (N.π ≫ r).complex_point y
    let s := N.π.pt v
    let y' : N.pt s := ⟨v, rfl⟩
    obtain ⟨e, he⟩ := (i.ac_mem_range (π.pt y')).mpr (by
      change π.hom v.support ∈ Set.range i.hom
      rwa [hv])
    obtain ⟨b, hb, _⟩ := over s e y' he.symm
    refine ⟨(p b).hom e.val.support, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, hpj]
    exact (congrArg (fun z : N.pt s ↦ z.val.support) hb).trans hv
  refine ⟨hj, hexc, hw, hsub, hpq, hpj, ?_, ?_⟩
  · intro s
    exact (SFT.sigmaPtHomeo B s).isHomeomorph
  · intro s
    exact excises_an s hexc.lifts hw hsub

end SectionConjecture.LogBound.PlaneAnchor.Relative
