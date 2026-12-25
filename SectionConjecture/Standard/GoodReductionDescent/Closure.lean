import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import OAI.ArithmeticGeometry.Models.SpreadingOut.SchematicClosure
import OAI.AlgebraicGeometry.FormalGeometry.Completion.SchemeImageDominance

/-!
# Descent of a model by scheme-theoretic closure

Let `b : S' → S` be flat, surjective and quasi-compact, `j : K → S` a quasi-compact preimmersion
and `K' = K ×_S S'`. Let `A` be proper over `K` and `Z` a separated scheme over `S'` with
`Z ×_{S'} K' ≅ A ×_K K'`, in which this generic fibre is schematically dense. Suppose that `Z` is
embedded in `S' × P` by a morphism `g' : Z → P` that agrees on the generic fibre with a morphism
`g : A → P`. Then `Z` descends to `S`: the scheme-theoretic closure `X` of `A` in `S × P`
satisfies `X ×_S K ≅ A` and `X ×_S S' ≅ Z` (`exists_isPullback_of_embedding`), because
scheme-theoretic closures commute with flat base change. No descent datum is needed.

Also: monomorphisms descend along faithfully flat quasi-compact morphisms (`mono_of_isPullback`),
and geometric connectedness along surjective ones (`geometricallyConnected_of_isPullback`).
-/

open CategoryTheory Limits AlgebraicGeometry
open OAI.ArithmeticGeometry.Models.SpreadingOut.SchematicClosure.Construction
open OAI.AlgebraicGeometry.FormalGeometry.Completion.SchemeImageDominance.Construction

namespace SectionConjecture.Standard.GoodReductionDescent

/-- Geometric connectedness descends along a surjective base change. -/
theorem geometricallyConnected_of_isPullback {X' X Y' Y : Scheme.{0}} {p : X' ⟶ X}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {q : Y' ⟶ Y} (h : IsPullback p f' f q) [Surjective q]
    [GeometricallyConnected f'] : GeometricallyConnected f := by
  refine ⟨fun K _ y Z fst snd hZ ↦ ?_⟩
  -- a common extension of `K` and of the residue field of a point of `Y'` over `y`
  obtain ⟨t, ht⟩ := (pullback.fst y q).surjective (IsLocalRing.closedPoint K)
  let L := (pullback y q).residueField t
  let l : Spec (.of L) ⟶ pullback y q := (pullback y q).fromSpecResidueField t
  have h1 : IsPullback (pullback.fst snd (l ≫ pullback.fst y q) ≫ fst)
      (pullback.snd snd (l ≫ pullback.fst y q)) f ((l ≫ pullback.fst y q) ≫ y) :=
    (IsPullback.of_hasPullback _ _).paste_horiz hZ |>.flip.flip
  have hw : (l ≫ pullback.fst y q) ≫ y = (l ≫ pullback.snd y q) ≫ q := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  rw [hw] at h1
  have h2 := h.lift_fst (pullback.fst snd (l ≫ pullback.fst y q) ≫ fst)
    (pullback.snd snd (l ≫ pullback.fst y q) ≫ l ≫ pullback.snd y q)
    (by rw [h1.w]; simp only [Category.assoc])
  have h3 : IsPullback (h.lift (pullback.fst snd (l ≫ pullback.fst y q) ≫ fst)
      (pullback.snd snd (l ≫ pullback.fst y q) ≫ l ≫ pullback.snd y q)
      (by rw [h1.w]; simp only [Category.assoc])) (pullback.snd snd (l ≫ pullback.fst y q)) f'
      (l ≫ pullback.snd y q) := by
    refine IsPullback.of_right (h₁₂ := p) (h₂₂ := q) (v₁₃ := f) ?_ (h.lift_snd _ _ _) h
    rw [h2]
    exact h1
  have : ConnectedSpace (pullback snd (l ≫ pullback.fst y q) : Scheme.{0}) :=
    GeometricallyConnected.geometrically_connectedSpace (f := f') _ _ _ h3
  have : Surjective (l ≫ pullback.fst y q) := by
    refine ⟨fun x ↦ ?_⟩
    refine ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩
  exact (pullback.fst snd (l ≫ pullback.fst y q)).surjective.connectedSpace
    (pullback.fst snd (l ≫ pullback.fst y q)).continuous

/-- Monomorphisms descend along faithfully flat quasi-compact base change. -/
theorem mono_of_isPullback {X' X Y' Y : Scheme.{0}} {p : X' ⟶ X}
    {f' : X' ⟶ Y'} {f : X ⟶ Y} {q : Y' ⟶ Y} (h : IsPullback p f' f q) [Surjective q] [Flat q]
    [QuasiCompact q] [Mono f'] : Mono f := by
  refine ⟨fun {W} u v huv ↦ ?_⟩
  have : Epi (pullback.fst (u ≫ f) q) := Flat.epi_of_flat_of_surjective _
  rw [← cancel_epi (pullback.fst (u ≫ f) q)]
  have hu : (pullback.fst (u ≫ f) q ≫ u) ≫ f = pullback.snd (u ≫ f) q ≫ q := by
    rw [Category.assoc, pullback.condition]
  have hv : (pullback.fst (u ≫ f) q ≫ v) ≫ f = pullback.snd (u ≫ f) q ≫ q := by
    rw [Category.assoc, ← huv, pullback.condition]
  have key : h.lift _ _ hu = h.lift _ _ hv := by
    rw [← cancel_mono f', h.lift_snd, h.lift_snd]
  rw [← h.lift_fst _ _ hu, key, h.lift_fst]

/-- The square `X × P → Y × P`, `X → Y` is cartesian. -/
theorem isPullback_prod_map {X Y : Scheme.{0}} (f : X ⟶ Y) (P : Scheme.{0}) :
    IsPullback (prod.map f (𝟙 P)) (prod.fst : X ⨯ P ⟶ X) prod.fst f := by
  refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ prod.lift s.snd (s.fst ≫ prod.snd)) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m h1 h2 ↦ ?_))
  · ext
    · simp [s.condition]
    · simp
  · simp
  · ext
    · simpa using h2
    · simp [← h1]

theorem isSeparated_prod_fst (Y P : Scheme.{0}) [P.IsSeparated] :
    IsSeparated (prod.fst : Y ⨯ P ⟶ Y) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' Y P).flip
    (inferInstanceAs (IsSeparated (terminal.from P)))

/-- An embedding of `A' = A ×_K K'` in `K' × P` that comes from a morphism `g : A → P` descends to
an embedding of `A` in `K × P`. -/
theorem isClosedImmersion_lift {K K' A A' P : Scheme.{0}} {q : K' ⟶ K} [Flat q] [Surjective q]
    [QuasiCompact q] {a : A ⟶ K} [IsProper a] {a' : A' ⟶ K'} {p : A' ⟶ A}
    (hA : IsPullback p a' a q) (g : A ⟶ P) [P.IsSeparated] [Mono (prod.lift a' (p ≫ g))] :
    IsClosedImmersion (prod.lift a g) := by
  have hsq := isPullback_prod_map q P
  have hi' : IsPullback p (prod.lift a' (p ≫ g)) (prod.lift a g) (prod.map q (𝟙 P)) := by
    refine IsPullback.of_bot ?_ ?_ hsq
    · rw [prod.lift_fst, prod.lift_fst]
      exact hA
    · ext
      · simp [hA.w]
      · simp
  have : Flat (prod.map q (𝟙 P)) := MorphismProperty.of_isPullback hsq.flip inferInstance
  have : Surjective (prod.map q (𝟙 P)) := MorphismProperty.of_isPullback hsq.flip inferInstance
  have : QuasiCompact (prod.map q (𝟙 P)) :=
    MorphismProperty.of_isPullback hsq.flip inferInstance
  have : Mono (prod.lift a g) := mono_of_isPullback hi'
  have := isSeparated_prod_fst K P
  have : IsProper (prod.lift a g) := by
    have : IsProper (prod.lift a g ≫ prod.fst) := by rwa [prod.lift_fst]
    exact IsProper.of_comp _ prod.fst
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨‹_›, ‹_›⟩

/-- Two closed subschemes `X → S × P` and `Z → S' × P`, for `S' → S` flat, agree after base change
to `S'` if some `A' → Z` is schematically dominant and a base change of a schematically dominant
`A → X`. -/
theorem isPullback_of_dominant {S S' X Z A A' P : Scheme.{0}} {b : S' ⟶ S} [Flat b]
    [P.IsSeparated] {x : X ⟶ S} {y : X ⟶ P} [IsClosedImmersion (prod.lift x y)]
    {z : Z ⟶ S'} {g' : Z ⟶ P} [IsClosedImmersion (prod.lift z g')]
    {t : A ⟶ X} [IsSchemeTheoreticallyDominant t] [QuasiCompact t]
    {w : A' ⟶ Z} [IsSchemeTheoreticallyDominant w] {p : A' ⟶ A}
    (h : IsPullback (w ≫ z) p b (t ≫ x)) (hg : w ≫ g' = p ≫ t ≫ y) :
    ∃ r : Z ⟶ X, IsPullback r z x b ∧ w ≫ r = p ≫ t := by
  have := isSeparated_prod_fst S P
  have := isSeparated_prod_fst S' P
  let ζ : Z ⟶ S ⨯ P := prod.lift (z ≫ b) g'
  have hζ : w ≫ ζ = (p ≫ t) ≫ prod.lift x y := by
    ext
    · simpa [ζ] using h.w
    · simpa [ζ] using hg
  have hker : (prod.lift x y).ker ≤ ζ.ker := by
    have h1 : (w ≫ ζ).ker = ζ.ker := by
      rw [Scheme.Hom.ker_comp, w.ker_eq_bot, Scheme.IdealSheafData.map_bot]
    rw [← h1, hζ]
    exact Scheme.Hom.le_ker_comp _ _
  let r : Z ⟶ X := IsClosedImmersion.lift (prod.lift x y) ζ hker
  have hr : r ≫ prod.lift x y = ζ := IsClosedImmersion.lift_fac _ _ _
  have hrx : r ≫ x = z ≫ b := by simpa [ζ] using congrArg (· ≫ prod.fst) hr
  have hry : r ≫ y = g' := by simpa [ζ] using congrArg (· ≫ prod.snd) hr
  have hwr : w ≫ r = p ≫ t := by
    rw [← cancel_mono (prod.lift x y), Category.assoc, hr, hζ]
  have : IsSeparated x := by
    have : IsSeparated (prod.lift x y ≫ prod.fst) := inferInstance
    rwa [prod.lift_fst] at this
  let ρ : Z ⟶ pullback x b := pullback.lift r z hrx
  have hdom : IsSchemeTheoreticallyDominant (w ≫ ρ) := by
    have hsq : IsPullback (w ≫ ρ) p (pullback.fst x b) t := by
      refine IsPullback.of_right (h₁₂ := pullback.snd x b) (h₂₂ := x) (v₁₃ := b) ?_ ?_
        (IsPullback.of_hasPullback x b).flip
      · rw [Category.assoc, pullback.lift_snd]
        exact h
      · rw [Category.assoc, pullback.lift_fst, hwr]
    exact .of_isPullback hsq.flip
  have : IsSchemeTheoreticallyDominant ρ := by
    constructor
    refine le_bot_iff.mp ((Scheme.Hom.le_ker_comp w ρ).trans ?_)
    rw [hdom.ker_eq_bot]
  have : IsClosedImmersion ρ := by
    have hc : ρ ≫ prod.lift (pullback.snd x b) (pullback.fst x b ≫ y) = prod.lift z g' := by
      ext
      · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
        exact pullback.lift_snd _ _ _
      · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Category.assoc, ← hry]
        exact congrArg (· ≫ y) (pullback.lift_fst _ _ _)
    have : IsSeparated (prod.lift (pullback.snd x b) (pullback.fst x b ≫ y) ≫ prod.fst) := by
      rw [prod.lift_fst]
      infer_instance
    have : IsSeparated (prod.lift (pullback.snd x b) (pullback.fst x b ≫ y)) :=
      IsSeparated.of_comp (prod.lift (pullback.snd x b) (pullback.fst x b ≫ y)) prod.fst
    have : IsClosedImmersion (ρ ≫ prod.lift (pullback.snd x b) (pullback.fst x b ≫ y)) := by
      rwa [hc]
    exact IsClosedImmersion.of_comp ρ
      (prod.lift (pullback.snd x b) (pullback.fst x b ≫ y))
  have : IsIso ρ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr ρ.ker_eq_bot
  exact ⟨r, IsPullback.of_iso_pullback ⟨hrx⟩ (asIso ρ) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _), hwr⟩

/-- **Descent by scheme-theoretic closure.** See the header of this file. -/
theorem exists_isPullback_of_embedding {S S' K K' A A' Z P : Scheme.{0}} {b : S' ⟶ S}
    {j : K ⟶ S} {j' : K' ⟶ S'} {q : K' ⟶ K} (hK : IsPullback j' q b j)
    [Flat b] [Surjective b] [QuasiCompact b] [IsPreimmersion j] [QuasiCompact j]
    {a : A ⟶ K} [IsProper a] {a' : A' ⟶ K'} {p : A' ⟶ A} (hA : IsPullback p a' a q)
    {z : Z ⟶ S'} {w : A' ⟶ Z} (hZ : IsPullback w a' z j')
    [IsSchemeTheoreticallyDominant w] (g : A ⟶ P) (g' : Z ⟶ P) (hg : w ≫ g' = p ≫ g)
    [P.IsSeparated] [IsClosedImmersion (prod.lift z g')] :
    ∃ (X : Scheme.{0}) (x : X ⟶ S) (y : X ⟶ P) (i : A ⟶ X) (r : Z ⟶ X),
      IsClosedImmersion (prod.lift x y) ∧ IsPullback i a x j ∧ IsPullback r z x b ∧
        w ≫ r = p ≫ i := by
  have : Mono j' := ⟨fun u v h ↦ hK.hom_ext h (by
    rw [← cancel_mono j, Category.assoc, Category.assoc, ← hK.w, reassoc_of% h])⟩
  have : Flat q := MorphismProperty.of_isPullback hK inferInstance
  have : Surjective q := MorphismProperty.of_isPullback hK inferInstance
  have : QuasiCompact q := MorphismProperty.of_isPullback hK inferInstance
  have : Mono (prod.lift a' (p ≫ g)) := by
    refine ⟨fun u v h ↦ hZ.hom_ext ?_ ?_⟩
    · rw [← cancel_mono (prod.lift z g')]
      have h1 : u ≫ a' = v ≫ a' := by simpa using congrArg (· ≫ prod.fst) h
      have h2 : u ≫ p ≫ g = v ≫ p ≫ g := by simpa using congrArg (· ≫ prod.snd) h
      ext
      · simp only [Category.assoc, prod.lift_fst, hZ.w, reassoc_of% h1]
      · simp only [Category.assoc, prod.lift_snd, hg, h2]
    · simpa using congrArg (· ≫ prod.fst) h
  have : IsClosedImmersion (prod.lift a g) := isClosedImmersion_lift hA g
  -- the closure of `A` in `S × P`
  have hjP := isPullback_prod_map j P
  have : IsPreimmersion (prod.map j (𝟙 P)) := MorphismProperty.of_isPullback hjP.flip inferInstance
  have : QuasiCompact (prod.map j (𝟙 P)) := MorphismProperty.of_isPullback hjP.flip inferInstance
  obtain ⟨X, i, e, hi, he, hie, hX⟩ : ∃ (X : Scheme.{0}) (i : A ⟶ X) (e : X ⟶ S ⨯ P),
      IsSchemeTheoreticallyDominant i ∧ IsClosedImmersion e ∧
        i ≫ e = prod.lift a g ≫ prod.map j (𝟙 P) ∧
          IsPullback (prod.lift a g) i (prod.map j (𝟙 P)) e :=
    ⟨_, _, _, toImage_schemeTheoreticallyDominant _, inferInstance,
      Scheme.Hom.toImage_imageι _, schematicClosure_isPullback _ _⟩
  have hX' : IsPullback i a (e ≫ prod.fst) j := by
    have := hX.flip.paste_vert hjP
    rwa [prod.lift_fst] at this
  have heq : prod.lift (e ≫ prod.fst) (e ≫ prod.snd) = e := by ext <;> simp
  have hcl : IsClosedImmersion (prod.lift (e ≫ prod.fst) (e ≫ prod.snd)) := by rwa [heq]
  have : QuasiCompact i := by
    have : QuasiCompact (i ≫ e) := by rw [hie]; infer_instance
    exact QuasiCompact.of_comp i e
  obtain ⟨r, hr, hwr⟩ := isPullback_of_dominant (b := b) (x := e ≫ prod.fst)
    (y := e ≫ prod.snd) (z := z) (g' := g') (t := i) (w := w) (p := p) (by
      rw [hZ.w, hX'.w]
      exact hA.flip.paste_horiz hK) (by
      rw [hg, reassoc_of% hie]
      simp)
  exact ⟨X, e ≫ prod.fst, e ≫ prod.snd, i, r, hcl, hX', hr, hwr⟩

end SectionConjecture.Standard.GoodReductionDescent
