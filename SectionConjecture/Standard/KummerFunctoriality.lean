import SectionConjecture.Standard.KummerNaturality
import SectionConjecture.Standard.KummerDefect
import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Functoriality of global Kummer data in the abelian variety

`Standard/KummerNaturality.lean` gives, for a homomorphism `f : A → B` of abelian varieties over
`k`, the morphism `tateRepHom` of local Tate representations over `L̄` and the naturality of the
local Kummer map. This file adds the global side, over an algebraic closure `K̄` of `k`:
* `globalTateRepHom`: the morphism `T_pA(K̄) → T_pB(K̄)` of `Gal(K̄/k)`-representations;
* `locTate_coeffMap`: localization `H¹(Gal(K̄/k), T_p) → H¹(G_L, T_p)` commutes with `f_*`;
* `unramifiedOutside_map_le`: `f_*` preserves the classes unramified outside `S`;
* `kummerImage_map_le`: `f_*` maps the integral Kummer image of `A` over `L` into that of `B`.

These are the functoriality steps of Lemma 5.3 (draft §5, `lem:kcost`, `splitglobal.tex`
l.471–498: "functoriality of Kummer under the inclusion up to isogeny in `J_n`").
-/

open TauCeti SAV CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.ContinuousCohomology (coeffMap coeffMap_def)

namespace SectionConjecture.Standard

section CocycleClass

universe v

variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {X Y : TopRep R G}

/-- **Coefficient maps on cocycle classes**: `f_*` sends the class of `c` to the class of a
cocycle `c'` with `c' g = f (c g)`. The case `φ = id` of `map_cocycleClass`. -/
theorem exists_coeffMap_cocycleClass (f : X ⟶ Y) (hX : Continuous fun q : G × X ↦ X.ρ q.1 q.2)
    (hY : Continuous fun q : G × Y ↦ Y.ρ q.1 q.2) (c : contZ1 X) :
    ∃ c' : contZ1 Y, cocycleClass hY c' = coeffMap f 1 (cocycleClass hX c) ∧
      ∀ g, (c' : G → Y) g = f.hom ((c : G → X) g) :=
  ⟨_, (map_cocycleClass (ContinuousMonoidHom.id G) f hX hY c).symm, fun _ ↦ rfl⟩

end CocycleClass

namespace KummerNaturality

open SectionConjecture.AbelianVariety PartI

noncomputable section

variable {k : Type} [Field k] {A B : AbelianVariety k} (Kb : Type) [Field Kb] [Algebra k Kb]
  [IsAlgClosure k Kb] (p : ℕ) [Fact p.Prime]

/-- **The morphism `T_pA(K̄) → T_pB(K̄)` of `Gal(K̄/k)`-representations** induced by a homomorphism
`f : A → B` of abelian varieties: `T_p` of `f : A(K̄) → B(K̄)`. -/
def globalTateRepHom (f : A ⟶ B) : globalTateRep (ofTC A) Kb p ⟶ globalTateRep (ofTC B) Kb p :=
  TopRep.ofHom
    { toLinearMap := TateModule.mapLinearMap (pointHom f Kb)
      cont := TateModule.continuous_map _
      isIntertwining' σ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (pointHom_map f σ.toAlgHom _) }

variable {Kb p}

omit [IsAlgClosure k Kb] in
/-- `globalTateRepHom f` is levelwise `f`. -/
theorem proj_globalTateRepHom (f : A ⟶ B) (x : globalTateRep (ofTC A) Kb p) (n : ℕ) :
    (TateModule.proj n ((globalTateRepHom Kb p f).hom x) : (ofTC B).Point Kb) =
      pointHom f Kb (TateModule.proj n (x : TateModule p ((ofTC A).Point Kb))) :=
  rfl

variable {L : Type} [Field L] [Algebra k L]

/-- The comparison `T_p(K̄) → T_p(L̄)` along `ι : K̄ → L̄` commutes with the maps induced by `f`. -/
theorem tateComparison_comp_tateRepHom (ι : Kb →ₐ[k] AlgebraicClosure L) (f : A ⟶ B) :
    (TopRep.resFunctor (decompHom ι : Field.absoluteGaloisGroup L →* Gal(Kb/k))).map
        (globalTateRepHom Kb p f) ≫ tateComparison ι =
      tateComparison ι ≫ tateRepHom L p f := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  exact ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
    (pointHom_map f ι _).symm

/-- **Localization commutes with `f_*`**: `loc (f_* c) = f_* (loc c)` in `H¹(G_L, T_pB)`. -/
theorem locTate_coeffMap (ι : Kb →ₐ[k] AlgebraicClosure L) (f : A ⟶ B)
    (c : continuousCohomology 1 (globalTateRep (ofTC A) Kb p)) :
    locTate ι 1 (coeffMap (globalTateRepHom Kb p f) 1 c) =
      coeffMap (tateRepHom L p f) 1 (locTate ι 1 c) :=
  (ConcreteCategory.congr_hom (ContinuousCohomology.map_comp_coeffMap (decompHom ι)
    (tateComparison ι) (tateComparison ι) (globalTateRepHom Kb p f) (tateRepHom L p f)
    (tateComparison_comp_tateRepHom ι f) 1) c).symm

variable (Kb p) in
/-- `f_*` maps the classes of `A` unramified outside `S` to classes of `B` unramified outside
`S`: it sends the class of a cocycle vanishing on `ramKernel` to the class of its image under
`f`, which vanishes there too. -/
theorem unramifiedOutside_map_le (S : Set ℕ) (f : A ⟶ B) :
    (unramifiedOutside p (ofTC A) Kb S).map
        (ConcreteCategory.hom (coeffMap (globalTateRepHom Kb p f) 1)).toLinearMap ≤
      unramifiedOutside p (ofTC B) Kb S := by
  unfold unramifiedOutside
  rw [Submodule.map_span_le]
  rintro _ ⟨z, rfl, hz⟩
  obtain ⟨z', hz', hz'z⟩ := exists_coeffMap_cocycleClass (globalTateRepHom Kb p f)
    (continuous_globalTateRep _ Kb p) (continuous_globalTateRep _ Kb p) z
  exact Submodule.subset_span ⟨z', hz', fun τ hτ ↦ by rw [hz'z, hz τ hτ, map_zero]⟩

variable [CharZero k]

variable (L p) in
/-- `f_*` maps the integral Kummer image of `A` over `L` into that of `B`, by the naturality of
the Kummer map (`kummer_pointHom`). -/
theorem kummerImage_map_le (f : A ⟶ B) :
    (kummerImage (ofTC A) L p).map
        (ConcreteCategory.hom (coeffMap (tateRepHom L p f) 1)).toLinearMap ≤
      kummerImage (ofTC B) L p := by
  unfold kummerImage
  rw [Submodule.map_span_le]
  rintro _ ⟨P, rfl⟩
  exact Submodule.subset_span ⟨_, kummer_pointHom f P⟩

end

end KummerNaturality

end SectionConjecture.Standard
