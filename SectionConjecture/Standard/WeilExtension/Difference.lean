import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import SectionConjecture.Standard.WeilExtension.Fibre
import SectionConjecture.Standard.WeilExtension.NearPoint
import SectionConjecture.Standard.WeilExtension.SmoothDescent

/-!
# Weil’s difference map and extension by smooth descent

Bosch–Lütkebohmert–Raynaud, *Néron Models*, §4.4, proof of Theorem 1.
The difference of a map with itself is the identity on the diagonal. Thus a chart
around the identity contains the image of every point of codimension at most one
generalizing a given diagonal point.

We then restrict the second factor to the initial open and multiply the difference
by the value on that factor. Smooth descent recovers the desired morphism.
-/

noncomputable section

namespace SectionConjecture.WeilExtension

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped MonObj CategoryTheory.Obj

variable {S : Scheme.{u}} {Z G : Over S} [GrpObj G]

/-- An open subscheme with the induced structure map. -/
abbrev sub (Z : Over S) (U : Z.left.Opens) : Over S := Over.mk (U.ι ≫ Z.hom)

/-- Inclusion of the open over the base scheme. -/
abbrev incl (Z : Over S) (U : Z.left.Opens) : sub Z U ⟶ Z := Over.homMk U.ι rfl

/-- The difference of the two pullbacks, in multiplicative notation. -/
def diffMap {Y : Over S} (g : Y ⟶ G) : Y ⊗ Y ⟶ G :=
  (fst Y Y ≫ g) * (snd Y Y ≫ g)⁻¹

private theorem diffMap_diag {Y : Over S} (g : Y ⟶ G) :
    pullback.diagonal Y.hom ≫ (diffMap g).left = Y.hom ≫ η[G].left := by
  have he : lift (𝟙 Y) (𝟙 Y) ≫ diffMap g = 1 := by
    simp [diffMap, MonObj.comp_mul, GrpObj.comp_inv]
  exact congrArg Over.Hom.left he

private theorem diag_comp {Y : Over S} (j : Y ⟶ Z) :
    pullback.diagonal Y.hom ≫ (j ⊗ₘ j).left = j.left ≫ pullback.diagonal Z.hom := by
  have he : lift (𝟙 Y) (𝟙 Y) ≫ (j ⊗ₘ j) = j ≫ lift (𝟙 Z) (𝟙 Z) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  exact congrArg Over.Hom.left he

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The difference map extends near each point of the diagonal. -/
theorem exists_difference (Z G : Over (Spec (.of R))) [Smooth Z.hom] [GrpObj G]
    [Smooth G.hom] [IsSeparated G.hom] (U : Z.left.Opens)
    (hU : ∀ t : Z.left, Order.coheight t ≤ 1 → t ∈ U) (g : sub Z U ⟶ G) (z : Z.left) :
    ∃ V : (Z ⊗ Z).left.Opens, pullback.diagonal Z.hom z ∈ V ∧
      ∃ f : sub (Z ⊗ Z) V ⟶ G, ∀ {T : Over (Spec (.of R))}
        (a : T ⟶ sub (Z ⊗ Z) V) (b : T ⟶ sub Z U ⊗ sub Z U),
        a ≫ incl (Z ⊗ Z) V = b ≫ (incl Z U ⊗ₘ incl Z U) → a ≫ f = b ≫ diffMap g := by
  let i := incl Z U
  let j := i ⊗ₘ i
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsOpenImmersion j.left := by
    rw [show j = i ⊗ₘ i from rfl, Over.tensorHom_left]
    infer_instance
  have : Smooth (Z ⊗ Z).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : IsLocallyNoetherian (Z ⊗ Z).left :=
    LocallyOfFiniteType.isLocallyNoetherian (Z ⊗ Z).hom
  have : IsReduced (Z ⊗ Z).left := Smooth.isReduced (Z ⊗ Z).hom
  let δ := pullback.diagonal Z.hom
  have : IsRegularLocalRing ((Z ⊗ Z).left.presheaf.stalk (δ z)) :=
    regular_stalk_dvr (Z ⊗ Z).hom _
  obtain ⟨H, hH, hz, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top ((Z.hom ≫ η[G].left) z))
  have chart (y : (Z ⊗ Z).left) (hy : y ⤳ δ z) (hc : Order.coheight y ≤ 1) :
      ∃ w : (sub Z U ⊗ sub Z U).left, j.left w = y ∧ (diffMap g).left w ∈ H := by
    obtain ⟨t, ht, ht₁, hyt⟩ := exists_specialization_along (X := (Z ⊗ Z).left) δ z hy hc
    let u : (sub Z U).left := ⟨t, hU t ht₁⟩
    have hu : δ t ∈ (((diffMap g).left ⁻¹ᵁ H).ι ≫ j.left).opensRange := by
      have hmem : (diffMap g).left (pullback.diagonal (sub Z U).hom u) ∈ H := by
        rw [← Scheme.Hom.comp_apply, diffMap_diag]
        exact ((ht.map (Z.hom ≫ η[G].left).continuous).mem_open H.isOpen hz)
      refine ⟨⟨_, hmem⟩, ?_⟩
      change j.left (pullback.diagonal (sub Z U).hom u) = _
      rw [← Scheme.Hom.comp_apply, diag_comp i]
      rfl
    obtain ⟨w, hw⟩ := hyt.mem_open (((diffMap g).left ⁻¹ᵁ H).ι ≫ j.left).opensRange.isOpen hu
    exact ⟨w.val, hw, w.property⟩
  have hv : (diffMap g).left ≫ G.hom = j.left ≫ (Z ⊗ Z).hom :=
    (diffMap g).w.trans j.w.symm
  obtain ⟨V, hx, f, hf, he⟩ := exists_extension_in_chart (Z ⊗ Z).hom G.hom
    j.left (diffMap g).left hv (δ z) H hH chart
  refine ⟨V, hx, Over.homMk f hf, ?_⟩
  intro T a b e
  have hab : a.left ≫ V.ι = b.left ≫ j.left := congrArg Over.Hom.left e
  apply Over.OverMorphism.ext
  change a.left ≫ f = b.left ≫ (diffMap g).left
  simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
    congrArg (fun m => pullback.lift a.left b.left hab ≫ m) he

/-- A difference map near the diagonal yields a lift on a smooth neighbourhood
by restricting the second projection to the given open. -/
theorem smooth_local_map [Smooth Z.hom] (U : Z.left.Opens) (g : sub Z U ⟶ G)
    (V : (Z ⊗ Z).left.Opens) (f : sub (Z ⊗ Z) V ⟶ G)
    (he : ∀ {T : Over S} (a : T ⟶ sub (Z ⊗ Z) V) (b : T ⟶ sub Z U ⊗ sub Z U),
      a ≫ incl (Z ⊗ Z) V = b ≫ (incl Z U ⊗ₘ incl Z U) → a ≫ f = b ≫ diffMap g)
    (z : Z.left) (hz : pullback.diagonal Z.hom z ∈ V)
    (t : Z.left) (ht : t ∈ U) (htz : t ⤳ z) (hp : Z.hom t = Z.hom z) :
    ∃ (D : Scheme.{u}) (p : D ⟶ Z.left), Smooth p ∧ z ∈ Set.range p ∧
      ∃ q : D ⟶ G.left, q ≫ G.hom = p ≫ Z.hom ∧
        pullback.fst p U.ι ≫ q = pullback.snd p U.ι ≫ g.left := by
  let B := sub (Z ⊗ Z) V
  let k := incl (Z ⊗ Z) V
  let x := k ≫ fst Z Z
  let y := k ≫ snd Z Z
  let W := y.left ⁻¹ᵁ U
  let D := sub B W
  let a := incl B W
  let p := a ≫ x
  let l := IsOpenImmersion.lift U.ι (a.left ≫ y.left) (by
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨_, w.property⟩, rfl⟩)
  have hl : l ≫ U.ι = a.left ≫ y.left := IsOpenImmersion.lift_fac _ _ _
  let b : D ⟶ sub Z U := Over.homMk l (by
    change l ≫ U.ι ≫ Z.hom = D.hom
    rw [← Category.assoc, hl, Category.assoc, y.w, a.w])
  have hb : b ≫ incl Z U = a ≫ y := Over.OverMorphism.ext hl
  let q := (a ≫ f) * (b ≫ g)
  refine ⟨D.left, p.left, ?_, ?_, q.left, q.w.trans p.w.symm, ?_⟩
  · change Smooth (W.ι ≫ V.ι ≫ pullback.fst Z.hom Z.hom)
    infer_instance
  · obtain ⟨w, hw, hwz, hwt⟩ := exists_pair_generalization Z.hom htz hp
    have hwV := hw.mem_open V.isOpen hz
    have hwW : (⟨w, hwV⟩ : V.toScheme) ∈ W := by
      change pullback.snd Z.hom Z.hom w ∈ U
      rwa [hwt]
    exact ⟨⟨⟨w, hwV⟩, hwW⟩, hwz⟩
  · let T := Over.mk (pullback.fst p.left U.ι ≫ D.hom)
    let c : T ⟶ D := Over.homMk (pullback.fst p.left U.ι) rfl
    let d : T ⟶ sub Z U := Over.homMk (pullback.snd p.left U.ι) (by
      change pullback.snd p.left U.ι ≫ U.ι ≫ Z.hom = pullback.fst p.left U.ι ≫ D.hom
      rw [← pullback.condition_assoc, p.w])
    have hd : c ≫ p = d ≫ incl Z U := Over.OverMorphism.ext pullback.condition
    have eq : (c ≫ a) ≫ k = lift d (c ≫ b) ≫ (incl Z U ⊗ₘ incl Z U) := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa [p, x] using hd
      · simp [hb, y]
    have hq : c ≫ q = d ≫ g := by
      dsimp only [q]
      rw [MonObj.comp_mul, ← Category.assoc c a f, he _ _ eq]
      simp [diffMap, MonObj.comp_mul, GrpObj.comp_inv]
    exact congrArg Over.Hom.left hq

end SectionConjecture.WeilExtension
