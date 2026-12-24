import SectionConjecture.PartI.JetGluing
import SectionConjecture.PartI.AffineJets

/-!
# Representability of first jets

We construct the jet scheme of §2, Lemma 2.3, by gluing the affine models.
On each affine test scheme the local point correspondences agree on overlaps,
as can be checked after refining to smaller affine charts in the original scheme.
Descent for both kinds of points gives the required natural equivalence.
-/

noncomputable section
namespace SectionConjecture.LocalCover.JetScheme

open AlgebraicGeometry CategoryTheory Limits TestPoints

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
local notation "F̄" => AlgebraicClosure (ZMod p)
variable {θ : O →+* WittVector p (AlgebraicClosure (ZMod p))}
  {S : Over (Spec (.of O))} (𝒰 : S.left.OpenCover) [Category 𝒰.I₀] [𝒰.LocallyDirected]
  (L : ∀ i, JetScheme p θ (chart (S := S) 𝒰 i)) (h : Squares 𝒰 L)
  [Small.{0} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀]

/-- Compare points that are represented on one chart. -/
def comparePoints : Rel (ordinary (globalJet 𝒰 L h)) (witt θ S) where
  holds {R} _ _ x y := ∃ (i : 𝒰.I₀) (v : SAV.spec F̄ R ⟶ (L i).sch),
    v ≫ incl 𝒰 L h i = x ∧ (L i).equiv R v ≫ baseIncl 𝒰 i = y
  restrict := by
    intro R T _ _ _ _ f x y hv
    obtain ⟨i, v, rfl, rfl⟩ := hv
    refine ⟨i, SAV.specMap f ≫ v, Category.assoc _ _ _, ?_⟩
    exact (congrArg (· ≫ baseIncl 𝒰 i) ((L i).equiv_naturality f v)).trans
      (Category.assoc _ _ _)

/-- Every test point of the glued scheme is locally represented on a chart. -/
theorem local_chart : (comparePoints 𝒰 L h).Local := by
  intro R _ _ x
  change SAV.spec F̄ R ⟶ globalJet 𝒰 L h at x
  obtain ⟨r, i, hr, hri⟩ := exists_basicOpen_refinement 𝒰
    (x.left ≫ (glueData 𝒰 L h).toBase)
  refine ⟨_, r, hr, fun a ↦ ?_⟩
  obtain ⟨v, hv⟩ := lift_incl 𝒰 L h (SAV.specMap (loc F̄ (r a)) ≫ x) (i a) (hri a)
  exact ⟨_, i a, v, hv, rfl⟩

private theorem witt_res_comp {R T : Type} [CommRing R] [Algebra F̄ R] [CommRing T]
    [Algebra F̄ T] (f : R →ₐ[F̄] T) (y : specOver (wittBase p θ R) ⟶ S) :
    Spec.map (CommRingCat.ofHom (wittZero p T)) ≫
      (specOverMap (truncatedWittMap p f.toRingHom)
        (truncatedWittMap_comp_wittBase p θ f) ≫ y).left =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (wittZero p R)) ≫ y.left := by
  rw [Over.comp_left]
  change _ ≫ Spec.map (CommRingCat.ofHom (truncatedWittMap p f.toRingHom)) ≫ _ = _
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, wittZero_comp_truncatedWittMap]

/-- Every Witt-vector point is locally represented on a chart jet. -/
theorem local_witt : (comparePoints 𝒰 L h).flip.Local := by
  intro R _ _ y
  change specOver (wittBase p θ R) ⟶ S at y
  obtain ⟨r, i, hr, hri⟩ := exists_basicOpen_refinement 𝒰
    (Spec.map (CommRingCat.ofHom (wittZero p R)) ≫ y.left)
  refine ⟨_, r, hr, fun a ↦ ?_⟩
  let f := loc F̄ (r a)
  let y' := specOverMap (truncatedWittMap p f.toRingHom)
        (truncatedWittMap_comp_wittBase p θ f) ≫ y
  let t := Spec.map (CommRingCat.ofHom f.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (wittZero p R)) ≫ y.left
  let l := IsOpenImmersion.lift (𝒰.f (i a)) t (hri a)
  have he : Spec.map (CommRingCat.ofHom (wittZero p (Localization.Away (r a)))) ≫ y'.left =
      l ≫ (baseIncl (S := S) 𝒰 (i a)).left :=
    (witt_res_comp f y).trans (IsOpenImmersion.lift_fac (𝒰.f (i a)) t (hri a)).symm
  obtain ⟨z, hz, -⟩ := exists_wittLift_of_reduction (baseIncl 𝒰 (i a)) _ y' l he
  refine ⟨_, i a, ((L (i a)).equiv _).symm z, rfl, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hz

variable {R : Type} [CommRing R] [Algebra (AlgebraicClosure (ZMod p)) R] {i j k : 𝒰.I₀}

/-- A point on a chart is compatible with a point on any smaller chart exactly when
their Witt-vector points coincide in the original scheme. -/
private theorem compare_transition (f : k ⟶ i)
    (z : SAV.spec F̄ R ⟶ (L k).sch) (u : SAV.spec F̄ R ⟶ (L i).sch) :
    z ≫ incl 𝒰 L h k = u ≫ incl 𝒰 L h i ↔
      (L k).equiv R z ≫ baseIncl 𝒰 k = (L i).equiv R u ≫ baseIncl 𝒰 i := by
  have : Mono (incl 𝒰 L h i) := Over.mono_of_mono_left _
  have : Mono (baseIncl (S := S) 𝒰 i) := Over.mono_of_mono_left _
  rw [← incl_comp 𝒰 L h f, ← transition_baseIncl 𝒰 f, ← Category.assoc, ← Category.assoc,
    cancel_mono, cancel_mono, ← map_apply]
  exact ((L i).equiv R).injective.eq_iff.symm

private theorem compare_transitive (fi : k ⟶ i) (fj : k ⟶ j)
    (u : SAV.spec F̄ R ⟶ (L i).sch) (v : SAV.spec F̄ R ⟶ (L j).sch)
    (l : Spec (.of R) ⟶ 𝒰.X k) (hl : l ≫ 𝒰.trans fi = u.left ≫ (L i).reduction) :
    u ≫ incl 𝒰 L h i = v ≫ incl 𝒰 L h j ↔
      (L i).equiv R u ≫ baseIncl 𝒰 i = (L j).equiv R v ≫ baseIncl 𝒰 j := by
  have : IsOpenImmersion (transition (S := S) 𝒰 fi).left := 𝒰.property_trans fi
  obtain ⟨z, hz, -⟩ := exists_wittLift_of_reduction (transition 𝒰 fi) R
    ((L i).equiv R u) l (((L i).reduction_apply R u).symm.trans hl.symm)
  let t := ((L k).equiv R).symm z
  have hy : (L k).equiv R t ≫ baseIncl 𝒰 k = (L i).equiv R u ≫ baseIncl 𝒰 i := by
    rw [← transition_baseIncl 𝒰 fi, ← Category.assoc, show (L k).equiv R t = z from
      Equiv.apply_symm_apply _ _, hz]
  rw [← (compare_transition 𝒰 L h fi t u).mpr hy, ← hy]
  exact compare_transition 𝒰 L h fj t v

private theorem compare_same (u : SAV.spec F̄ R ⟶ (L i).sch)
    (v : SAV.spec F̄ R ⟶ (L j).sch) :
    u ≫ incl 𝒰 L h i = v ≫ incl 𝒰 L h j ↔
      (L i).equiv R u ≫ baseIncl 𝒰 i = (L j).equiv R v ≫ baseIncl 𝒰 j := by
  let A := ordinary (globalJet 𝒰 L h)
  let B := witt θ S
  let x := u ≫ incl 𝒰 L h i
  let x' := v ≫ incl 𝒰 L h j
  let y := (L i).equiv R u ≫ baseIncl 𝒰 i
  let y' := (L j).equiv R v ≫ baseIncl 𝒰 j
  let a := u.left ≫ (L i).reduction
  let b := v.left ≫ (L j).reduction
  have check (hab : a ≫ 𝒰.f i = b ≫ 𝒰.f j) : x = x' ↔ y = y' := by
    obtain ⟨r, k, hr, hri⟩ := exists_basicOpen_refinement_of_agree 𝒰 a b hab
    have e (q : PrimeSpectrum R) : A.res (loc F̄ (r q)) x = A.res (loc F̄ (r q)) x' ↔
        B.res (loc F̄ (r q)) y = B.res (loc F̄ (r q)) y' := by
      obtain ⟨fi, fj, l, hl, -⟩ := hri q
      let g := loc F̄ (r q)
      have hl' : l ≫ 𝒰.trans fi = (SAV.specMap g ≫ u).left ≫ (L i).reduction := by
        rw [Over.comp_left, Category.assoc]
        exact hl
      have hh := compare_transitive 𝒰 L h fi fj (SAV.specMap g ≫ u) (SAV.specMap g ≫ v) l hl'
      have hi := (L i).equiv_naturality g u
      have hj := (L j).equiv_naturality g v
      change (L i).equiv _ (SAV.specMap g ≫ u) = _ at hi
      change (L j).equiv _ (SAV.specMap g ≫ v) = _ at hj
      rw [hi, hj] at hh
      simp only [Category.assoc] at hh
      exact hh
    exact ⟨fun hx ↦ Glues.ext (A := B) (witt_glues θ S) r hr (x := y) (y := y')
        fun q ↦ (e q).mp (congrArg (A.res (loc F̄ (r q))) hx),
      fun hy ↦ (Glues.ext (A := A) (ordinary_glues _) r hr (x := x) (y := x')
        fun q ↦ (e q).mpr (congrArg (B.res (loc F̄ (r q))) hy))⟩

  have first {i : 𝒰.I₀} (u : SAV.spec F̄ R ⟶ (L i).sch) :
      (u.left ≫ (L i).reduction) ≫ 𝒰.f i =
        (u ≫ incl 𝒰 L h i).left ≫ (glueData 𝒰 L h).toBase := by
    rw [Over.comp_left, Category.assoc, (incl_pullback 𝒰 L h i).w]
    exact (Category.assoc _ _ _).symm
  have second {i : 𝒰.I₀} (u : SAV.spec F̄ R ⟶ (L i).sch) :
      (u.left ≫ (L i).reduction) ≫ 𝒰.f i =
        Spec.map (CommRingCat.ofHom (wittZero p R)) ≫
          ((L i).equiv R u ≫ baseIncl 𝒰 i).left := by
    rw [reduction_apply, Over.comp_left, Category.assoc]
    rfl
  constructor
  · intro hx
    apply (check ?_).mp hx
    dsimp only [a, b]
    rw [first u, first v, hx]
  · intro hy
    apply (check ?_).mpr hy
    dsimp only [a, b]
    rw [second u, second v, hy]

/-- Local comparison on the chart jets specifies a natural equivalence on all points. -/
theorem nonempty_of_charts (h : Squares 𝒰 L) : Nonempty (JetScheme p θ S) := by
  have hu : (comparePoints 𝒰 L h).Unique := by
    intro R _ _ x y z hy hz
    obtain ⟨i, u, rfl, rfl⟩ := hy
    obtain ⟨j, v, hx, rfl⟩ := hz
    exact (compare_same 𝒰 L h u v).mp hx.symm
  have hu' : (comparePoints 𝒰 L h).flip.Unique := by
    intro R _ _ x y z hy hz
    obtain ⟨i, u, rfl, rfl⟩ := hy
    obtain ⟨j, v, rfl, hx⟩ := hz
    exact (compare_same 𝒰 L h u v).mpr hx.symm
  obtain ⟨e, he⟩ := (comparePoints 𝒰 L h).exists_equiv
    (ordinary_glues _) (witt_glues _ _) hu (local_chart 𝒰 L h) hu' (local_witt 𝒰 L h)
  exact ⟨⟨globalJet 𝒰 L h, e, fun f x ↦ he f x⟩⟩

end SectionConjecture.LocalCover.JetScheme

end

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory
variable (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O]

local notation "F̄" => AlgebraicClosure (ZMod p)

/-- **Representability of first jets** (draft §2 l.237–249; Greenberg, *Schemata over local
rings*, Ann. of Math. 73 (1961)). For a scheme `𝒵` locally of finite type over `O`, the functor
`R ↦ 𝒵(W₂(R))` on `F̄_p`-algebras is represented by an `F̄_p`-scheme. In affine coordinates one
replaces each coordinate by a pair and each equation by its two Witt components; the affine
pieces glue because a Witt vector is invertible exactly when its first coordinate is. -/
theorem JetScheme.nonempty (θ : O →+* WittVector p F̄) (𝒵 : Over (Spec (.of O)))
    [LocallyOfFiniteType 𝒵.hom] : Nonempty (JetScheme p θ 𝒵) := by
  let 𝒰 := 𝒵.left.directedAffineCover
  have ha (i : 𝒰.I₀) : IsAffine (JetScheme.chart (S := 𝒵) 𝒰 i).left :=
    (show 𝒵.left.affineOpens from i).property
  choose L _ using fun i : 𝒰.I₀ ↦ JetScheme.exists_affine p θ (JetScheme.chart (S := 𝒵) 𝒰 i)
  apply JetScheme.nonempty_of_charts 𝒰 L
  intro i j f
  have : IsOpenImmersion (JetScheme.transition (S := 𝒵) 𝒰 f).left := 𝒰.property_trans f
  exact JetScheme.isPullback_map_reduction (L i) (L j) (JetScheme.transition 𝒰 f)

end SectionConjecture.LocalCover
