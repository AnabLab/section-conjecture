import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.PartI.SplitSpecialFibre
import SectionConjecture.Foundations.DeckAction
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange

/-!
# The special fibre of a Jacobian with compact-type reduction (S1 of Lemma 4.1, strong form)

Step (a)+(d) of the split of #1977 (`splitlocal.tex` l.146–151). The draft computes the stable
reduction of the curves `D_{χ,n}` through type-II valuations of their function fields over `ℂ_p`
(§3, `metrodisks.tex`, and D4). This file states the model-free standard result that turns such
valuations into good reduction of the Jacobian, together with homomorphisms between the
geometric special fibre and the Jacobians of the residue curves:

`exists_goodModel_specialFibre_splitting`: let `D` be a curve over `K₀ ⊆ E ⊆ ℂ_p` of genus at
least `2`, and `w_i` distinct valuations of its function field `F` over `ℂ_p`, each defined over
`E`, whose residue fields are function fields over `κ = 𝔽̄_p` with `Σ g(κ(w_i)) = g(D)`. Given
curves `C_i` over `κ̄_E` with function fields `κ(w_i)`, the Jacobian of `D_E` has a good model
`𝒜` over `O_E` with homomorphisms `φ_i : 𝒜₀ → J(C_i)` and `ψ_i : J(C_i) → 𝒜₀` such that
`Σ_i ψ_i φ_i = 1`. If an endomorphism of `J` over `K₀` is, over `ℂ_p`, a sum of `m` automorphisms
of `D_{ℂ_p}` that fix `w_i` and act trivially on `κ(w_i)`, then its extension to `𝒜` acts on the
`i`-th factor as multiplication by `m`, on both sides.

It strengthens S1 (`exists_goodModel_of_valuations`, #1232, #1233), which identifies only the
groups of points of the special fibre. That gives no homomorphisms `φ_i`, `ψ_i`, and #1977 needs
them.

Searched Mathlib, TauCeti and openai/math. TauCeti has bare models of curves over a discrete
valuation ring, node algebras and numerical types of special fibres. openai/math has Picard
schemes and Néron models over curves over finite fields (`FunctionFieldBSD`). None of them has
semistable curves, their Picard schemes, or Néron models of Jacobians over a discrete valuation
ring.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti
  TauCeti.AlgebraicGeometry CpExt
open OAI.NumberTheory.Transcendence
open scoped MonObj CategoryTheory.Obj

variable {p : ℕ} [Fact p.Prime]

section CompactType

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
  [IsScalarTower ℚ_[p] k ℂ_[p]]
  {K₀ : IntermediateField k ℂ_[p]} (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E]
  [Algebra K₀ E] [IsScalarTower K₀ E ℂ_[p]]
  {D : SmoothProjCurve K₀} (𝒥 : D.AbelJacobiSystem)
  {FK : Type} [Field FK] [Algebra K₀ FK] (hFK : IsCurveFunctionField K₀ FK)
  (ηK : SAV.spec K₀ FK ⟶ D.toOver) (hηK : Flat ηK.left ∧ Mono ηK.left)
  {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FK F] [IsScalarTower K₀ FK F]
  (hF : IsCurveFunctionField ℂ_[p] F)
  (hgen : IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FK F)) = ⊤)
  (ηΩ : SAV.spec ℂ_[p] F ⟶ D.baseChange ℂ_[p]) (hηΩ : Flat ηΩ.left ∧ Mono ηΩ.left)
  (hηΩη : ηΩ.left ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (algebraMap FK F)) ≫ ηK.left)
  {FE : Type} [Field FE] [Algebra E FE] [Algebra FE F] [IsScalarTower E FE F]
  (hFE : Set.range (algebraMap FE F) =
    (Subfield.closure (Set.range (algebraMap FK F) ∪ Set.range (algebraMap E F)) : Set F))
  {I : Type} [Fintype I] (w : I → ValuationSubring F) (hinj : Function.Injective w)
  (hw : ∀ i, (w i).comap (algebraMap ℂ_[p] F) = PadicComplexInt p)
  (hκ : ∀ i, letI := residueAlgebra (hw i)
    TauCeti.IsFunctionField (ResidueField (PadicComplexInt p)) (ResidueField (w i)))
  (hgenus : ∑ i, (letI := residueAlgebra (hw i)
    TauCeti.genus (ResidueField (PadicComplexInt p)) (ResidueField (w i))) =
      TauCeti.genus ℂ_[p] F)
  (hg : 2 ≤ TauCeti.genus ℂ_[p] F)
  (hdef : ∀ i, IsDefinedOver E FE (w i) (hw i))
  (j : AlgebraicClosure (ResidueField (intSubring p E)) →+* ResidueField (PadicComplexInt p))
  (hj : j.comp (specialGeometric (intSubring p E)) =
    residueMap (comap_padicComplexInt_intSubring E))
  (C : I → SmoothProjCurve (AlgebraicClosure (ResidueField (intSubring p E))))
  (𝒥C : ∀ i, (C i).AbelJacobiSystem)
  (ηC : ∀ i, letI := residueAlgebra (hw i)
    letI : Algebra (AlgebraicClosure (ResidueField (intSubring p E))) (ResidueField (w i)) :=
      ((algebraMap (ResidueField (PadicComplexInt p)) (ResidueField (w i))).comp j).toAlgebra
    SAV.spec (AlgebraicClosure (ResidueField (intSubring p E))) (ResidueField (w i)) ⟶
      (C i).toOver)
  (hηC : ∀ i, Flat (ηC i).left ∧ Mono (ηC i).left)

include hFK hηK hF hgen hηΩ hηΩη hFE hinj hκ hgenus hg hdef hj hηC in
/-- **Standard result.** (S1 of Lemma 4.1, strong form; step (a)+(d) of #1977,
`splitlocal.tex` l.146–151.) Let `k ⊆ ℂ_p` be finite over `ℚ_p`, `K₀ ⊆ E ⊆ ℂ_p` with `E`
finite over `k`, and `D` a curve over `K₀` with function field `F_{K₀}` and function field `F`
over `ℂ_p`, through compatible generic points `η_{K₀}` and `η_Ω`. Let `F_E ⊆ F` be the function
field of `D_E`, generated by `F_{K₀}` and `E`. Let `w_1, …, w_r` be distinct valuation subrings of
`F` over `𝒪_{ℂ_p}`, each defined over `E` (`IsDefinedOver`), whose residue fields are function
fields over `κ = 𝒪_{ℂ_p}/𝔪 = 𝔽̄_p`, with `Σ g(κ(w_i)) = g(F) ≥ 2`. Fix an embedding
`j : κ̄_E → κ` over the residue field of `O_E`. For each `i` let `C_i` be a curve over `κ̄_E`
whose function field is `κ(w_i)` (through `j`), with Jacobian `J(C_i)`.

Then the Jacobian `J` of `D`, base changed to `E`, has a good model `𝒜` over `O_E`. Its
geometric special fibre `𝒜₀` carries homomorphisms `φ_i : 𝒜₀ → J(C_i)` and
`ψ_i : J(C_i) → 𝒜₀` with `Σ_i ψ_i φ_i = 1`.

Let `(τ_s)_{s ∈ M}` be automorphisms of `D_{ℂ_p}`, acting on `F` by `τ_{s,F}`, each of which
fixes `w_i` and acts trivially on `κ(w_i)`. Let `ν` be an endomorphism of `J` over `K₀` with
`ν_{ℂ_p} = Σ_s τ_{s,*}`, and `Ν` its extension to `𝒜`. Then `Ν₀` acts on the `i`-th factor as
multiplication by `|M|`, on both sides: `φ_i Ν₀ = |M| φ_i` and `Ν₀ ψ_i = |M| ψ_i` (written
multiplicatively, as powers in the monoid of morphisms to a group object). For one automorphism
this says that `τ` acts trivially on the `i`-th factor; the sums are the norms of #1977.

Proof in the literature.
* The inertia group of `E` fixes each `w_i` and acts trivially on `κ(w_i)`. For `σ` in inertia,
  `σ w_i` and `w_i` both extend `v_i = w_i ∩ F_E`, whose value group is that of `E` (first
  condition of `IsDefinedOver`). Take `E'/E` finite Galois with `w_i`, `σ w_i` defined over
  `E'`, and `E''` its maximal unramified subextension; `σ` fixes `E''`, and over `F_{E''}` the
  value group is still that of `E''`. As `E'/E''` is totally ramified, every extension to
  `F_{E'}` has ramification index `[E' : E'']`, so it is unique and `σ w_i = w_i`.
  Inertia is trivial on `κ`, and `κ(w_i)` is generated over `κ` by residues of `F_E` (second
  condition), so it acts trivially on `κ(w_i)`.
* By the genus formula `g(D) = b₁(Γ) + Σ_x g(x)`, the skeleton of a semistable vertex set
  containing the `w_i` is a tree, and its positive-genus points are among the `w_i`:
  M. Baker, S. Payne, J. Rabinoff, *On the structure of non-archimedean analytic curves*,
  Contemp. Math. 605 (2013), formula (4.1), and Theorem 4.22 for the corresponding semistable
  model over a finite extension of `E`. So `J` has potentially good reduction, with
  `T_ℓ J ≅ ⊕_i T_ℓ J(C_i)` as inertia modules, inertia acts trivially, and `J_E` has good
  reduction over `O_E` (J.-P. Serre, J. Tate, *Good reduction of abelian varieties*,
  Ann. of Math. 88 (1968), §1, Theorem 1).
* Then `D_E` has stable reduction over `O_E` (P. Deligne, D. Mumford, *The irreducibility of
  the space of curves of given genus*, Publ. Math. IHÉS 36 (1969), Theorem 2.4). The stable
  model `𝒟` is of compact type, and its components of positive genus have function fields the
  `κ(w_i)`.
* `Pic⁰_{𝒟/O_E}` is the good model of `J_E`: S. Bosch, W. Lütkebohmert, M. Raynaud,
  *Néron Models*, Springer, 1990, §9.5, Theorem 4. Its special fibre `Pic⁰(𝒟_s)` is
  `∏ Pic⁰` of the components, since the dual graph is a tree (ibid., §9.2, Example 8). The
  maps `φ_i` restrict line bundles to the `i`-th component, and `ψ_i` extends them by the
  trivial bundle on the other components.
* `Aut(D_{ℂ_p})` is finite since `g ≥ 2`, and its elements are defined over a finite extension
  `E'/E`. Over the discrete valuation ring `O_{E'}` each `τ_s` extends to the stable model, which
  is unique (Deligne–Mumford, op. cit., Lemma 1.11 and Theorem 2.5). It maps the component of
  `w_i` to itself and acts on it through `τ_{s,F}` on `κ(w_i)`, hence trivially. Restriction and
  extension of line bundles commute with it. So, after base change to `O_{E'}`, where
  `Ν = Σ_s τ_{s,*}` by uniqueness of extensions of homomorphisms
  (`neron_extension_of_abelian_hom`), `Ν₀` is `|M|` on the `i`-th factor. If `M` is infinite,
  `∑ᶠ` is `0` and `|M| = 0`, and both sides are trivial.

Genus-`0` valuations contribute zero factors.

This needs further decomposition, along roed-math's proposal on #1977:
(i) stable reduction over `O_E` from the valuations;
(ii) `Pic⁰` of a proper curve of compact type over a field is `∏ Pic⁰` of its components,
functorially;
(iii) `Pic⁰` of the stable model is the good model of `J_E`. -/
theorem exists_goodModel_specialFibre_splitting :
    ∃ (𝒜 : (ofTC (𝒥.J.baseChange E)).GoodModel (intSubring p E))
      (φ : ∀ i, 𝒜.specialFibre ⟶ (ofTC (𝒥C i).J).sch)
      (ψ : ∀ i, (ofTC (𝒥C i).J).sch ⟶ 𝒜.specialFibre),
      (∀ i, IsMonHom (φ i)) ∧ (∀ i, IsMonHom (ψ i)) ∧ ∏ i, (φ i ≫ ψ i) = 𝟙 _ ∧
      ∀ (M : Type) (τ : M → Aut (D.baseChange ℂ_[p])) (τF : M → F ≃ₐ[ℂ_[p]] F),
        (∀ s, ηΩ ≫ (τ s).hom = SAV.specMap (τF s).toAlgHom ≫ ηΩ) →
        ∀ i, (∀ s, (w i).comap (τF s : F →+* F) = w i) →
          (∀ s, ∀ x ∈ w i, (w i).valuation (τF s x - x) < 1) →
          ∀ (y₀ : D.Point ℂ_[p]) (ν : AbelianVariety.End 𝒥.J),
            AbelianVariety.End.baseChange 𝒥.J ℂ_[p] ν = ∑ᶠ s, 𝒥.autAction ℂ_[p] y₀ (τ s) →
            ∀ Ν : 𝒜.sch ⟶ 𝒜.sch,
              𝒜.IsExtension 𝒜
                (AbelianVariety.Hom.baseChange (AbelianVariety.End.toHom ν) E) Ν →
              (Over.pullback (specialPoint (intSubring p E))).map Ν ≫ φ i =
                  φ i ^ Nat.card M ∧
                ψ i ≫ (Over.pullback (specialPoint (intSubring p E))).map Ν =
                  ψ i ^ Nat.card M := by
  sorry

end CompactType

end SectionConjecture.Standard
