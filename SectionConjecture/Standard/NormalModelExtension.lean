import SectionConjecture.Standard.AbelianSchemeSections.Graph
import SectionConjecture.Standard.NeronExtension
import SectionConjecture.Standard.NormalModelContract
import SectionConjecture.PartI.SpecialFibreStalk

/-!
# Extending a generic map across a normal local ring

The graph argument for uniqueness of normal models (Liu, §4.4 and
§8.3, Proposition 3.4). A valuation with centre at the given closed point
has closed centre on the other model. Hence its centre in the product
is closed as well. Finiteness of the graph over the local base gives
the extension.
-/

namespace SectionConjecture.SectionExtension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open SpecialFibreStalk

local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)

-- Over the affine base the projection to the second factor is affine.
-- A closed image there puts the whole closure in one affine chart.
set_option backward.isDefEq.respectTransparency.types false in
private theorem isClosed_pullback_point {S Y : Scheme.{0}} [IsAffine S]
    {R : CommRingCat.{0}} (p : Spec R ⟶ S) (q : Y ⟶ S) [IsProper q]
    (z : ↑(pullback p q)) (ha : IsClosed ({pullback.fst p q z} : Set (Spec R)))
    (hb : IsClosed ({pullback.snd p q z} : Set Y)) :
    IsClosed ({z} : Set ↑(pullback p q)) := by
  obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (pullback.snd p q z))
  have : IsAffineHom p := isAffineHom_of_isAffine p
  have : IsAffineHom (pullback.snd p q) := MorphismProperty.pullback_snd _ _ ‹_›
  refine SmoothProjCurve.isClosed_singleton_of_closure_subset (pullback.fst p q)
    (hU.preimage (pullback.snd p q)) ?_ ha
  have hc := closure_minimal
    (show ({z} : Set ↑(pullback p q)) ⊆ pullback.snd p q ⁻¹' {pullback.snd p q z} from
      Set.singleton_subset_iff.mpr rfl) (hb.preimage (pullback.snd p q).continuous)
  intro w hw
  change pullback.snd p q w ∈ U
  rwa [show pullback.snd p q w = pullback.snd p q z from hc hw]

private theorem exists_fraction_map {X : Scheme.{0}} [IsIntegral X]
    {F : Type} [Field F] (g : Spec (.of F) ⟶ X) [Flat g] [Mono g] (x : X) :
    ∃ ρ : X.presheaf.stalk x →+* F,
      sp[ρ] ≫ X.fromSpecStalk x = g ∧
        letI := ρ.toAlgebra
        IsFractionRing (X.presheaf.stalk x) F := by
  have hgy := base_closedPoint_eq_genericPoint g
  have hy : g (closedPoint F) ⤳ x := by rw [hgy]; exact genericPoint_specializes _
  let ψ := Scheme.stalkClosedPointTo g
  have hψ : Function.Bijective ψ := bijective_of_mono _ hgy ψ (by
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    infer_instance)
  let ρ := X.presheaf.stalkSpecializes hy ≫ ψ
  refine ⟨ρ.hom, ?_, ?_⟩
  · change Spec.map ρ ≫ _ = _
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  · let : Algebra (X.presheaf.stalk x) F := ρ.hom.toAlgebra
    let := (X.presheaf.stalkSpecializes hy).hom.toAlgebra
    have := isFractionRing_stalkSpecializes hy hgy
    exact IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective ψ.hom hψ) fun b => rfl)

private theorem exists_extension_of_fraction_map {X Y S : Scheme.{0}} [IsAffine S]
    {R : CommRingCat.{0}} [IsLocalRing R] [IsNoetherianRing R]
    [IsDomain R] [IsIntegrallyClosed R]
    (p : X ⟶ S) (q : Y ⟶ S) [IsProper q] {F : Type} [Field F]
    (g : Spec (.of F) ⟶ X) (h : Spec (.of F) ⟶ Y)
    (e : g ≫ p = h ≫ q)
    (hc : ∀ (v : ValuationSubring F) (a : Spec (.of v) ⟶ X) (b : Spec (.of v) ⟶ Y),
      sp[v.subtype] ≫ a = g → sp[v.subtype] ≫ b = h → a ≫ p = b ≫ q →
      IsClosed ({a (closedPoint v)} : Set X) → IsClosed ({b (closedPoint v)} : Set Y))
    (u : Spec R ⟶ X) (hx : IsClosed ({u (closedPoint R)} : Set X))
    (hf : ∃ ρ : R →+* F, sp[ρ] ≫ u = g ∧
      letI := ρ.toAlgebra
      IsFractionRing R F) :
    ∃ (f : Spec R ⟶ Y) (a : Spec (.of F) ⟶ Spec R),
      f ≫ q = u ≫ p ∧ a ≫ u = g ∧ a ≫ f = h := by
  obtain ⟨ρ, hρ, hfrac⟩ := hf
  let : Algebra R F := ρ.toAlgebra
  have : IsFractionRing R F := hfrac
  let t := u ≫ p
  let l := pullback.lift sp[ρ] h (show sp[ρ] ≫ t = h ≫ q by
    rw [← e, ← hρ, Category.assoc])
  have hl₁ : l ≫ pullback.fst t q = sp[ρ] := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd t q = h := pullback.lift_snd _ _ _
  suffices ∃ z : Spec R ⟶ pullback t q,
      z ≫ pullback.fst t q = 𝟙 _ ∧ sp[ρ] ≫ z = l by
    obtain ⟨z, hz, hz'⟩ := this
    refine ⟨z ≫ pullback.snd t q, sp[ρ], ?_, hρ, ?_⟩
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hz, Category.id_comp]
    · rw [← Category.assoc, hz', hl₂]
  refine exists_extension_of_closed_centers_of_normal (R := R) (pullback.fst t q) l hl₁ ?_
  intro v i hi hcomp w hw hw'
  have hpt : sp[i] (closedPoint v) = closedPoint R := comap_closedPoint i
  apply isClosed_pullback_point t q
  · have hwc : pullback.fst t q (w (closedPoint v)) = closedPoint R :=
      (congrArg (fun f : Spec (.of v) ⟶ Spec R ↦ f (closedPoint v)) hw).trans hpt
    rw [hwc]
    exact isClosed_singleton_closedPoint R
  · change IsClosed ({(w ≫ pullback.snd t q) (closedPoint v)} : Set Y)
    refine hc v (sp[i] ≫ u) _ ?_ ?_ ?_ ?_
    · rw [← Category.assoc, ← Spec.map_comp]
      change sp[v.subtype.comp i] ≫ u = g
      change v.subtype.comp i = ρ at hcomp
      rw [hcomp, hρ]
    · rw [← Category.assoc, hw', hl₂]
    · rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc w, hw]
    · change IsClosed ({u (sp[i] (closedPoint v))} : Set X)
      rw [hpt]
      exact hx

/-- The generic map extends at a closed point of the source if valuations
centred there have closed centres in the target. For uniqueness of normal
models it suffices to check this on the component valuations of the target. -/
theorem exists_stalk_of_closed_centers {X Y S : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [OAI.NumericalDimensionOne.StalkwiseNormal X] [IsAffine S]
    (p : X ⟶ S) (q : Y ⟶ S) [IsProper q] {F : Type} [Field F]
    (g : Spec (.of F) ⟶ X) [Flat g] [Mono g] (h : Spec (.of F) ⟶ Y)
    (e : g ≫ p = h ≫ q)
    (hc : ∀ (v : ValuationSubring F) (a : Spec (.of v) ⟶ X) (b : Spec (.of v) ⟶ Y),
      sp[v.subtype] ≫ a = g → sp[v.subtype] ≫ b = h → a ≫ p = b ≫ q →
      IsClosed ({a (closedPoint v)} : Set X) → IsClosed ({b (closedPoint v)} : Set Y))
    (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ (f : Spec (X.presheaf.stalk x) ⟶ Y) (a : Spec (.of F) ⟶ Spec (X.presheaf.stalk x)),
      f ≫ q = X.fromSpecStalk x ≫ p ∧ a ≫ X.fromSpecStalk x = g ∧ a ≫ f = h := by
  apply exists_extension_of_fraction_map p q g h e hc (X.fromSpecStalk x)
  · rwa [Scheme.fromSpecStalk_closedPoint]
  · exact exists_fraction_map g x

universe u

/-- A morphism from a dominant field point to a separated, locally finite-type
target over the base extends if it extends over each closed-point stalk.
Spreading out gives a cover by neighborhoods of closed points, and
separatedness identifies the local extensions on overlaps. This is the
gluing step for comparing normal models by their component valuations. -/
theorem exists_hom_of_closed_stalks {X Y S : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] (p : X ⟶ S) (q : Y ⟶ S) [IsSeparated q] [LocallyOfFiniteType q]
    {F : Type u} [Field F] (g : Spec (.of F) ⟶ X) [IsDominant g]
    (h : Spec (.of F) ⟶ Y)
    (he : ∀ x : X, IsClosed ({x} : Set X) →
      ∃ (f : Spec (X.presheaf.stalk x) ⟶ Y)
        (a : Spec (.of F) ⟶ Spec (X.presheaf.stalk x)),
        f ≫ q = X.fromSpecStalk x ≫ p ∧ a ≫ X.fromSpecStalk x = g ∧ a ≫ f = h) :
    ∃ f : X ⟶ Y, f ≫ q = p ∧ g ≫ f = h := by
  classical
  let I := {x : X // IsClosed ({x} : Set X)}
  have hloc (i : I) : ∃ (W : X.Opens) (f : W.toScheme ⟶ Y)
      (b : Spec (.of F) ⟶ W.toScheme),
      i.val ∈ W ∧ f ≫ q = W.ι ≫ p ∧ b ≫ W.ι = g ∧ b ≫ f = h := by
    obtain ⟨f, a, hf, ha, hah⟩ := he i.val i.property
    obtain ⟨W, hi, f', hff', hf'⟩ := spread_out_of_isGermInjective' p q f hf
    refine ⟨W, f', a ≫ W.fromSpecStalkOfMem i.val hi, hi, hf', ?_, ?_⟩
    · simpa only [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι] using ha
    · rw [Category.assoc, ← hff', hah]
  choose W f b hmem hf hb hbh using hloc
  have hrange (i : I) : Set.range g ⊆ (W i : Set X) := by
    rw [← (W i).range_ι, ← hb i]
    exact Set.range_comp_subset_range (b i) (W i).ι
  have hagree (i j : I) :
      X.homOfLE (inf_le_left : W i ⊓ W j ≤ W i) ≫ f i =
        X.homOfLE inf_le_right ≫ f j := by
    let V := W i ⊓ W j
    have hr : Set.range g ⊆ Set.range V.ι := by
      rw [V.range_ι]
      exact Set.subset_inter (hrange i) (hrange j)
    let k := IsOpenImmersion.lift V.ι g hr
    have hk : k ≫ V.ι = g := IsOpenImmersion.lift_fac _ _ _
    have : IsDominant (k ≫ V.ι) := by rw [hk]; infer_instance
    have : IsDominant k := IsDominant.of_comp_of_isOpenImmersion k V.ι
    have hrestrict (a : I) (hle : V ≤ W a) : k ≫ X.homOfLE hle = b a := by
      rw [← cancel_mono (W a).ι, Category.assoc, Scheme.homOfLE_ι, hk, hb]
    refine ext_of_isDominant_of_isSeparated q ?_ k ?_
    · simp only [Category.assoc, hf, Scheme.homOfLE_ι_assoc]
    · rw [← Category.assoc, hrestrict i inf_le_left, ← Category.assoc,
        hrestrict j inf_le_right, hbh, hbh]
  obtain ⟨G, hG, hGW⟩ := NeronExtension.exists_glue_opens p q W f hf hagree
  let U : X.Opens := ⨆ i, W i
  have hU : U = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    by_contra hx
    obtain ⟨y, hy, hyc⟩ := U.isOpen.isClosed_compl.exists_closed_singleton ⟨x, hx⟩
    exact hy (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hyc⟩, hmem _⟩)
  have : IsIso U.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (U.opensRange_ι.trans hU)
  let inv := CategoryTheory.inv U.ι
  have hinv : inv ≫ U.ι = 𝟙 X := IsIso.inv_hom_id _
  refine ⟨inv ≫ G, ?_, ?_⟩
  · have hhG : G ≫ q = U.ι ≫ p := hG
    rw [Category.assoc, hhG, ← Category.assoc, hinv, Category.id_comp]
  · obtain ⟨x, _, hxc⟩ := isClosed_univ.exists_closed_singleton
      (Set.univ_nonempty : (Set.univ : Set X).Nonempty)
    let i : I := ⟨x, hxc⟩
    have hginv : g ≫ inv = b i ≫ X.homOfLE (le_iSup W i) := by
      apply (cancel_mono U.ι).mp
      calc (g ≫ inv) ≫ U.ι = g := by rw [Category.assoc, hinv, Category.comp_id]
        _ = (b i ≫ X.homOfLE (le_iSup W i)) ≫ U.ι := by
          rw [Category.assoc, Scheme.homOfLE_ι, hb]
    rw [← Category.assoc, hginv, Category.assoc, hGW, hbh]

end SectionConjecture.SectionExtension
