import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.PartI.Defect
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import SectionConjecture.Foundations.ImageProper

/-!
# Arithmetic first-jet schemes (#1244, the steps of Lemma 2.3 `lem:firstjet`)

Draft §2, `intnorms.tex` l.237–311. For a scheme `𝒵` over a ring `O` with a ring map
`θ : O → W(F̄_p)`, `jet(𝒵)` is the `F̄_p`-scheme representing `R ↦ 𝒵(W₂(R))` on `F̄_p`-algebras,
where `W₂(R)` is an `O`-algebra through `θ` (`wittBase`).

* `JetScheme θ 𝒵` is an `F̄_p`-scheme with bijections `jet(𝒵)(R) ≃ 𝒵(W₂(R))`, natural in `R`.
  Natural bijections on all affine points determine it up to unique isomorphism.
* `JetScheme.IsHom J J' f g` says that `g : jet(𝒵) → jet(𝒵')` is the jet of `f : 𝒵 → 𝒵'`.

The steps of the proof of Lemma 2.3 are stated here with `sorry`:
* `JetScheme.nonempty`: jet schemes exist (draft l.237–249, Greenberg).
* `JetScheme.exists_isHom`: jets of morphisms exist.
* `JetScheme.isClosedImmersion_of_isHom`: jets preserve closed immersions (draft l.249).
* `GoodModels.isClosedImmersion_abel`: the Abel map `𝒳 → 𝒜` is a closed immersion (l.3–9).
* `JetScheme.isProper_image_pow`: the scheme-theoretic image of `[p]` on `jet(𝒜)` is proper
  (draft l.264–267).
* `JetScheme.isFinite_of_isProper_curve`: closed subschemes of `jet(𝒳)` proper over `F̄_p` are
  finite, that is `jet(𝒳)` contains no complete curve (draft l.259–310).

Searched Mathlib, TauCeti and OAI: Mathlib has (truncated) Witt vectors and scheme-theoretic
images, but no Greenberg functor or arithmetic jet space.
-/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Limits
open scoped MonObj

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

/-- The ring map `W₂(R) → W₂(R')` induced by a ring map `R → R'`. -/
def truncatedWittMap {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') :
    TruncatedWittVector p 2 R →+* TruncatedWittVector p 2 R' :=
  (WittVector.truncate 2).liftOfSurjective (WittVector.truncate_surjective p 2 R)
    ⟨(WittVector.truncate 2).comp (WittVector.map φ), fun x hx ↦ by
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, hx i hi, map_zero]⟩

theorem truncatedWittMap_truncate {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (x : WittVector p R) :
    truncatedWittMap p φ (WittVector.truncate 2 x) = WittVector.truncate 2 (WittVector.map φ x) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ x

variable {O : Type} [CommRing O]

/-- The structure map `O → W(F̄_p) → W(R) → W₂(R)` of `W₂(R)`-points, for an `F̄_p`-algebra `R` and
a ring map `θ : O → W(F̄_p)`. -/
def wittBase (θ : O →+* WittVector p F̄) (R : Type) [CommRing R] [Algebra F̄ R] :
    O →+* TruncatedWittVector p 2 R :=
  (WittVector.truncate 2).comp ((WittVector.map (algebraMap F̄ R)).comp θ)

theorem truncatedWittMap_comp_wittBase (θ : O →+* WittVector p F̄) {R R' : Type} [CommRing R]
    [Algebra F̄ R] [CommRing R'] [Algebra F̄ R'] (φ : R →ₐ[F̄] R') :
    (truncatedWittMap p φ.toRingHom).comp (wittBase p θ R) = wittBase p θ R' := by
  ext c
  simp only [wittBase, RingHom.comp_apply, truncatedWittMap_truncate]
  congr 1
  ext n
  simp [WittVector.map_coeff]

/-- **The first-jet scheme** of `𝒵` over `O` (draft §2 l.237–249): an `F̄_p`-scheme `jet(𝒵)`
with bijections `jet(𝒵)(R) ≃ 𝒵(W₂(R))` for `F̄_p`-algebras `R`, natural in `R`. Here `W₂(R)` is
an `O`-algebra through `θ : O → W(F̄_p)`. -/
structure JetScheme (θ : O →+* WittVector p F̄) (𝒵 : Over (Spec (.of O))) where
  /-- The scheme `jet(𝒵)` over `F̄_p`. -/
  sch : Over (Spec (.of F̄))
  /-- `jet(𝒵)(R) ≃ 𝒵(W₂(R))`. -/
  equiv (R : Type) [CommRing R] [Algebra F̄ R] :
    (specOver (algebraMap F̄ R) ⟶ sch) ≃ (specOver (wittBase p θ R) ⟶ 𝒵)
  /-- The bijections are natural in the `F̄_p`-algebra `R`. -/
  equiv_naturality {R R' : Type} [CommRing R] [Algebra F̄ R] [CommRing R'] [Algebra F̄ R']
    (φ : R →ₐ[F̄] R') (ξ : specOver (algebraMap F̄ R) ⟶ sch) :
    equiv R' (specOverMap φ.toRingHom φ.comp_algebraMap ≫ ξ) =
      specOverMap (truncatedWittMap p φ.toRingHom) (truncatedWittMap_comp_wittBase p θ φ) ≫
        equiv R ξ

variable {p}

/-- `g : jet(𝒵) → jet(𝒵')` is the jet of `f : 𝒵 → 𝒵'`: on `R`-points it is `f` on
`W₂(R)`-points. -/
def JetScheme.IsHom {θ : O →+* WittVector p F̄} {𝒵 𝒵' : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) (J' : JetScheme p θ 𝒵') (f : 𝒵 ⟶ 𝒵') (g : J.sch ⟶ J'.sch) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra F̄ R] (ξ : specOver (algebraMap F̄ R) ⟶ J.sch),
    J'.equiv R (ξ ≫ g) = J.equiv R ξ ≫ f

variable (p) in
/-- **Representability of first jets** (draft §2 l.237–249; Greenberg, *Schemata over local
rings*, Ann. of Math. 73 (1961)). For a scheme `𝒵` locally of finite type over `O`, the functor
`R ↦ 𝒵(W₂(R))` on `F̄_p`-algebras is represented by an `F̄_p`-scheme. In affine coordinates one
replaces each coordinate by a pair and each equation by its two Witt components; the affine
pieces glue because a Witt vector is invertible exactly when its first coordinate is. -/
theorem JetScheme.nonempty (θ : O →+* WittVector p F̄) (𝒵 : Over (Spec (.of O)))
    [LocallyOfFiniteType 𝒵.hom] : Nonempty (JetScheme p θ 𝒵) := by
  sorry

/-- **Jets of morphisms** (draft §2 l.237–249: `jet` is a functor). Every morphism `f : 𝒵 → 𝒵'`
over `O` has a jet `jet(𝒵) → jet(𝒵')` over `F̄_p`. It is the morphism that the natural map
`𝒵(W₂(R)) → 𝒵'(W₂(R))` defines by the Yoneda lemma, as a scheme is determined by its points
with values in rings. -/
theorem JetScheme.exists_isHom {θ : O →+* WittVector p F̄} {𝒵 𝒵' : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) (J' : JetScheme p θ 𝒵') (f : 𝒵 ⟶ 𝒵') :
    ∃ g : J.sch ⟶ J'.sch, J.IsHom J' f g := by
  sorry

/-- **Jets preserve closed immersions** (draft §2 l.249). If `f : 𝒵 → 𝒵'` is a closed immersion,
so is its jet: a `W₂(R)`-point of `𝒵'` lies on `𝒵` exactly when the two Witt components of the
local equations of `𝒵` vanish on it. -/
theorem JetScheme.isClosedImmersion_of_isHom {θ : O →+* WittVector p F̄}
    {𝒵 𝒵' : Over (Spec (.of O))} (J : JetScheme p θ 𝒵) (J' : JetScheme p θ 𝒵') (f : 𝒵 ⟶ 𝒵')
    [IsClosedImmersion f.left] (g : J.sch ⟶ J'.sch) (hg : J.IsHom J' f g) :
    IsClosedImmersion g.left := by
  sorry

/-- **Jets are separated** (Bertapelle–González-Avilés, *The Greenberg functor revisited*,
Eur. J. Math. 4 (2018), arXiv:1311.0051, Prop. 11.3(iii); Greenberg, *Schemata over local rings*,
Ann. of Math. 73 (1961)). If `𝒵` is separated over `O`, then `jet(𝒵)` is separated over `F̄_p`:
by Yoneda `jet(𝒵)` is the Greenberg realization (loc. cit. Prop.-Def. 7.10) over `W₂(F̄_p)` of the
base change of `𝒵` along `O → W(F̄_p) → W₂(F̄_p)`, and the Greenberg functor preserves fibre
products and closed immersions, hence the diagonal being a closed immersion. Searched Mathlib,
TauCeti and OAI: no Greenberg functor or arithmetic jet space. -/
theorem JetScheme.isSeparated {θ : O →+* WittVector p F̄} {𝒵 : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) [IsSeparated 𝒵.hom] : IsSeparated J.sch.hom := by
  sorry

/-- **Jets are locally of finite type** (Bertapelle–González-Avilés, *The Greenberg functor
revisited*, Eur. J. Math. 4 (2018), arXiv:1311.0051, Prop.-Def. 7.10 and Prop. 11.3(iv);
Greenberg, *Schemata over local rings*, Ann. of Math. 73 (1961)). If `𝒵` is locally of finite
type over `O`, then so is `jet(𝒵)` over `F̄_p`: on an affine chart `O[x₁, …, xₙ]/(fⱼ)` it is
`F̄_p[x₁₀, x₁₁, …, xₙ₀, xₙ₁]` modulo the two Witt components of each `fⱼ` (draft §2 l.244–246).
Searched Mathlib, TauCeti and OAI: no Greenberg functor or arithmetic jet space. -/
theorem JetScheme.locallyOfFiniteType {θ : O →+* WittVector p F̄} {𝒵 : Over (Spec (.of O))}
    (J : JetScheme p θ 𝒵) [LocallyOfFiniteType 𝒵.hom] : LocallyOfFiniteType J.sch.hom := by
  sorry

variable (p) in
/-- The special fibre `𝒵 ⊗_O F̄_p` of `𝒵`, along `O → W(F̄_p) → F̄_p` (`θ`, then the first Witt
coordinate). Its `R`-points are the `R`-points of `𝒵`, where `R` is an `O`-algebra through
`O → F̄_p → R`, that is through `wittBase` and `W₂(R) → R`. -/
def jetSpecialFibre (θ : O →+* WittVector p F̄) (𝒵 : Over (Spec (.of O))) : Over (Spec (.of F̄)) :=
  Over.mk (Limits.pullback.snd 𝒵.hom
    (Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ))))

instance {θ : O →+* WittVector p F̄} {𝒵 : Over (Spec (.of O))} [IsProper 𝒵.hom] :
    IsProper (jetSpecialFibre p θ 𝒵).hom := by
  dsimp [jetSpecialFibre]; infer_instance

/-- **`[p]` on `jet(𝒜)` factors through the special fibre** (draft §2 l.259–267: "the kernel of
`W₂(R) → R` is square-zero with scalar action by `p`-th powers … For `jet(𝒜)` the kernel over
zero is a vector group killed by `p`. Thus `[p]` factors through the projective special fibre of
`𝒜`"). Let `𝒜` be an abelian scheme over `O` and `P` the jet of `[p]`. Then `P = r ≫ s` with
`r : jet(𝒜) → 𝒜 ⊗ F̄_p` the reduction `𝒜(W₂(R)) → 𝒜(R)` and `s : 𝒜 ⊗ F̄_p → jet(𝒜)` sending
`a ∈ 𝒜(R)` to `p·ã` for any lift `ã ∈ 𝒜(W₂(R))`.

Needs further decomposition: (1) the ideal `V(R) = ker(W₂(R) → R)` is square-zero and killed by
`p`, so the kernel of `𝒜(W₂(R)) → 𝒜(R)` is `Hom(e^*Ω_𝒜, V(R))` and is killed by `p` (deformation
theory; Bertapelle–González-Avilés, arXiv:1311.0051, (14.16)–(14.17)); (2) lifts `ã` exist since
`𝒜` is smooth (Stacks 02H6); (3) the natural maps on `R`-points glue to `r` and `s`
(`AffinePoints.glue`). -/
theorem JetScheme.exists_pow_eq_comp {k : Type} [Field k] {A : SAV.AbVar k}
    {O : ValuationSubring k} {θ : O →+* WittVector p F̄} (𝒜 : A.GoodModel O)
    (J : JetScheme p θ 𝒜.sch) (P : J.sch ⟶ J.sch) (hP : J.IsHom J (𝟙 𝒜.sch ^ p) P) :
    ∃ (r : J.sch ⟶ jetSpecialFibre p θ 𝒜.sch) (s : jetSpecialFibre p θ 𝒜.sch ⟶ J.sch),
      P = r ≫ s := by
  sorry

/-- **The image of `[p]` on `jet(𝒜)` is proper** (draft §2 l.264–267). Let `𝒜` be an abelian
scheme over `O`. The kernel of `𝒜(W₂(R)) → 𝒜(R)` is a vector group killed by `p`, so `[p]` on
`jet(𝒜)` factors through the special fibre `𝒜 ⊗ F̄_p`, which is proper. Hence the
scheme-theoretic image of the jet of `[p]` is proper over `F̄_p`. -/
theorem JetScheme.isProper_image_pow {k : Type} [Field k] {A : SAV.AbVar k}
    {O : ValuationSubring k} {θ : O →+* WittVector p F̄} (𝒜 : A.GoodModel O)
    (J : JetScheme p θ 𝒜.sch) (P : J.sch ⟶ J.sch) (hP : J.IsHom J (𝟙 𝒜.sch ^ p) P) :
    IsProper (P.left.imageι ≫ J.sch.hom) := by
  obtain ⟨r, s, rfl⟩ := J.exists_pow_eq_comp 𝒜 P hP
  have := J.isSeparated
  have := J.locallyOfFiniteType
  have : IsProper (s.left ≫ J.sch.hom) := by rw [Over.w s]; infer_instance
  exact Scheme.Hom.isProper_imageι_comp_of_comp r.left s.left J.sch.hom

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
  [IsScalarTower ℚ_[p] k ℂ_[p]] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **The Abel map on the good models is a closed immersion** (draft §2 l.3–9: "the good models
are `𝒳, 𝒜` over `O_k`, with the closed immersion denoted again by `ι`"). For `X` of genus
`g ≥ 2`, the map `𝒳 → 𝒜` extending the Abel embedding is a closed immersion: by the Néron
property `𝒜 = Pic⁰(𝒳/O_k)`, so on the special fibre it is the Abel map of `X₀`, a closed
immersion, and a proper morphism that is a closed immersion on fibres is one. -/
theorem GoodModels.isClosedImmersion_abel (hg : 2 ≤ (ofTC 𝒥.J).dimNat)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) :
    IsClosedImmersion 𝒢.abel.left := by
  sorry

/-- **`jet(𝒳)` contains no complete curve** (draft §2 l.259–310). Let `p` be odd, `k/ℚ_p` finite
unramified, `X/k` of genus `g ≥ 2` with good models `𝒳 → 𝒜` over `O_k`, and `θ : O_k → W(F̄_p)` a
Witt lift. Then every closed subscheme of `jet(𝒳)` that is proper over `F̄_p` is finite over `F̄_p`.

Proof in the draft: `jet(𝒳) → X₀` is a torsor under `F^* T_{X₀^{(p)}}` (l.259–264). It has no
section, since a section would lift Frobenius modulo `p²` (l.269–282), and stays nontrivial on
every finite cover by a smooth connected curve (l.284–303). So a complete curve in `jet(𝒳)` is not
vertical, and its normalization would give a section on a finite cover (l.305–307). A proper
scheme over `F̄_p` without complete curves is finite. Needs further decomposition: the torsor
structure, the absence of sections on finite covers, and the passage to complete curves. -/
theorem JetScheme.isFinite_of_isProper_curve (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄} (J : JetScheme p θ 𝒢.curve.sch)
    {Z : Scheme} (i : Z ⟶ J.sch.left) [IsClosedImmersion i] [IsProper (i ≫ J.sch.hom)] :
    IsFinite (i ≫ J.sch.hom) := by
  sorry

end SectionConjecture.LocalCover
