import Mathlib.AlgebraicGeometry.Sites.Representability
import SectionConjecture.Standard.NoetherianValuativeCriterion
import SectionConjecture.Standard.RelativePicFunctor
import SectionConjecture.Standard.RelativePicYoneda
import SectionConjecture.Standard.ReducedCurvePicZero
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# The relative `Pic⁰` of a curve whose special fibre has abelian `Pic⁰`

This file reduces the representability of the relative rigidified `Pic⁰` (P1 of #1937) for a
curve `𝒳` over a strictly henselian discrete valuation ring `R` whose special fibre `X_s` is
reduced and satisfies `h¹(𝒪_{X_s}) = Σ_v h¹(𝒪_{C_v})`, where `C_v` are the normalizations of its
components (`RelPic.exists_representsZero_of_h1_eq`). This is the case S1 (#1977) needs, and
a smooth special fibre is the case of #1937.

Under this hypothesis `Pic⁰(X_s)` is an abelian variety, and the construction of S. Bosch,
W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, §9.3, needs no birational group law:
`Pic⁰` is glued from translates of one open subfunctor. The pieces:

* (a) `RelPic.isZariskiSheaf`: families glue along open covers of the parameter scheme;
* (b) `RelPic.exists_isOpenChart`: an open part `W` of the symmetric power of the smooth locus
  maps by an open immersion of functors to `Pic⁰` (`RelPic.IsOpenChart`);
* (c) `RelPic.IsOpenChart.exists_translate`: translates of such a chart by finitely many of its
  own `R`-points cover `Pic⁰`;
* (d) `RelPic.isSeparatedFunctor`: the functor is separated;
* (e) `ReducedCurve.exists_representsZero`: `Pic⁰(X_s)` is represented, over the residue field;
* the gluing, `RelPic.exists_representsZero_of_isCoveredBy`: a Zariski sheaf covered by finitely
  many open charts and separated is represented (Mathlib's
  `AlgebraicGeometry.Scheme.LocalRepresentability.isRepresentable`, The Stacks Project, Tag 01JJ,
  for sheaves on all schemes).

Over the generic fibre `Pic⁰` is represented by openai/math's `PicCore.Picard.exists_rep`.
`RelPic.exists_representsZero_of_h1_eq` is proved from these.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.ReducedCurve

variable {κ : Type} [Field κ] {X : SchFT κ} {V : Type} [Fintype V] {C : V → SmoothProjCurve κ}

/-- **Standard result.** (Piece (e) of `RelPic.exists_representsZero_of_h1_eq`.) Let `X` be a
reduced connected proper curve over an algebraically closed field `κ`, with normalizations
`ν_v : C_v → X` of its components, such that `h¹(𝒪_X) = Σ_v h¹(𝒪_{C_v})`, and `x` a point of
`X`. Then the rigidified `Pic⁰` of `X` is represented (`PicCore.RepresentsZero`); with
`ReducedCurve.exists_picZero_splitting` the representing group is `∏_v Pic⁰(C_v)`.

Proof in the literature. Let `D_v` with `P_v` represent `Pic⁰(C_v)`, rigidified at a point `y_v`
(openai/math's `PicCore.Picard.exists_rep`), and `ν = ⊔_v ν_v`. Since
`h¹(𝒪_X) − Σ_v h¹(𝒪_{C_v}) = Σ_p δ_p − (#V − 1)`, the equality means that each singular point `p`
has `δ_p = r_p − 1` for its number `r_p` of branches, with the branches on different components,
and that the graph of components and singular points is a tree. Then `ν_* 𝒪^× / 𝒪^×` is
`𝔾_m^{r_p} / 𝔾_m` at `p`, and the sequence `1 → 𝒪^× → ν_* 𝒪^× → ν_* 𝒪^× / 𝒪^× → 1` on `X × T`
shows that pullback along the `ν_v` identifies neutral based families on `X × T` with tuples of
neutral based families on the `C_v × T`. So `∏_v D_v` represents `Pic⁰(X)`, with the universal
family glued from the `P_v` at the singular points. S. Bosch, W. Lütkebohmert, M. Raynaud,
*Néron Models*, Springer 1990, §9.2, Proposition 9 and Corollary 11 (over a field, for the sheaf
`Pic⁰`); roed-math on #1937. The statement holds without the hypothesis on `h¹`:
`Pic_{X/κ}` is represented by a scheme locally of finite type (BLR 8.2/3, p. 211, Murre and
Oort), which is the rigidified functor since `X(κ) ≠ ∅` and `H⁰(𝒪_X) = κ` (BLR 8.1/4, p. 204), and
its identity component `Pic⁰_{X/κ}`, whose points are the algebraically trivial classes, is an
open and closed group subscheme of finite type (S. L. Kleiman, *The Picard scheme*, in
*Fundamental Algebraic Geometry*, AMS 2005, Proposition 9.5.3).
Searched Mathlib, TauCeti and openai/math: openai/math represents `Pic⁰` of geometrically
integral projective curves only (`PicCore.Picard.exists_rep`). -/
theorem exists_representsZero [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X]
    (hd : topologicalKrullDim X.X = 1) (ν : ∀ v, (C v).toSFT ⟶ X) (hν : IsNormalization ν)
    (hh : h1 X = ∑ v, h1 (C v).toSFT) (x : PicCore.star κ ⟶ X) :
    ∃ (D : AGp (Sp κ)) (P : PicCore.Lines X (PicCore.over D.alg)),
      PicCore.RepresentsZero X x D P := by
  sorry

end SectionConjecture.ReducedCurve

namespace SectionConjecture.RelPic

/-- The special fibre of `𝒳` over a local ring `R`, a scheme over the residue field. -/
abbrev specialFibre {R : Type} [CommRing R] [IsLocalRing R] (𝒳 : SFT (Spec (.of R))) :
    SchFT (IsLocalRing.ResidueField R) :=
  𝒳.baseChange (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))

/-- The generic fibre of `𝒳` over a domain `R`, a scheme over the fraction field. -/
abbrev genericFibre {R : Type} [CommRing R] [IsDomain R] (𝒳 : SFT (Spec (.of R))) :
    SchFT (FractionRing R) :=
  𝒳.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))))

section Charts

variable {S : Scheme.{0}} (𝒳 : SFT S) (s : SFT.base S ⟶ 𝒳)

/-- An open subscheme `V ⊆ T` as a parameter scheme. -/
abbrev restrictTo (T : Over S) (V : T.left.Opens) : Over S :=
  Over.mk (V.ι ≫ T.hom)

/-- The inclusion of an open subscheme `V ⊆ T` of parameter schemes. -/
abbrev restrictToι (T : Over S) (V : T.left.Opens) : restrictTo T V ⟶ T :=
  Over.homMk V.ι

/-- The inclusion `V ⊓ V' ⊆ V` of open subschemes of a parameter scheme. -/
abbrev restrictToInfLeft (T : Over S) (V V' : T.left.Opens) :
    restrictTo T (V ⊓ V') ⟶ restrictTo T V :=
  Over.homMk (T.left.homOfLE inf_le_left) (by simp)

/-- The inclusion `V ⊓ V' ⊆ V'` of open subschemes of a parameter scheme. -/
abbrev restrictToInfRight (T : Over S) (V V' : T.left.Opens) :
    restrictTo T (V ⊓ V') ⟶ restrictTo T V' :=
  Over.homMk (T.left.homOfLE inf_le_right) (by simp)

/-- The structure map `T → S` of a parameter scheme, as a map to the base. -/
abbrev toBaseOver (T : Over S) : T ⟶ RelPic.over (SFT.base S) :=
  Over.homMk T.hom (by simp)

/-- **An open chart of the rigidified `Pic⁰`.** The family `Q` on `𝒳 ×_S W` is neutral and based,
and the map `W → Pic⁰` it classifies is an open immersion of functors: two maps to `W` with the
same pullback of `Q` agree, and for every neutral based family `L` on `𝒳 ×_S T` there is an open
`V ⊆ T` such that a map `f : T' → T` factors through `V` exactly when the pullback of `L` to `T'`
comes from `W`. -/
structure IsOpenChart (W : SFT S) (Q : Lines 𝒳 (RelPic.over W)) : Prop where
  neutral : Neutral 𝒳 Q
  based : Based 𝒳 s Q
  injective {T : Over S} (g g' : T ⟶ RelPic.over W) :
    specializeLine 𝒳 g Q = specializeLine 𝒳 g' Q → g = g'
  locus {T : Over S} (L : Lines 𝒳 T) : Neutral 𝒳 L → Based 𝒳 s L →
    ∃ V : T.left.Opens, ∀ {T' : Over S} (f : T' ⟶ T),
      (∃ g : T' ⟶ RelPic.over W, specializeLine 𝒳 g Q = specializeLine 𝒳 f L) ↔
        Set.range f.left.base ⊆ (V : Set T.left)


/-- **The rigidified `Pic⁰` is a Zariski sheaf**: neutral based families on the members of an open
cover of a parameter scheme that agree on the overlaps come from a unique neutral based family. -/
def IsZariskiSheaf : Prop :=
  ∀ {T : Over S} {ι : Type} (U : ι → T.left.Opens), ⨆ i, U i = ⊤ →
    ∀ L : ∀ i, Lines 𝒳 (restrictTo T (U i)), (∀ i, Neutral 𝒳 (L i)) → (∀ i, Based 𝒳 s (L i)) →
    (∀ i j, specializeLine 𝒳 (restrictToInfLeft T (U i) (U j)) (L i) =
      specializeLine 𝒳 (restrictToInfRight T (U i) (U j)) (L j)) →
    ∃! M : Lines 𝒳 T, Neutral 𝒳 M ∧ Based 𝒳 s M ∧
      ∀ i, specializeLine 𝒳 (restrictToι T (U i)) M = L i

/-- The generic point `Spec Frac(V) → Spec V` of a discrete valuation ring `V` over `S`, as a map
of parameter schemes. -/
abbrev genericOver {V : Type} [CommRing V] [IsDomain V] (f : Spec (.of V) ⟶ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V))) ≫ f) ⟶ Over.mk f :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap V (FractionRing V)))) rfl

/-- **The valuative criterion of separatedness** for the rigidified `Pic⁰`: two neutral based
families over a discrete valuation ring that agree over its fraction field are equal. -/
def IsSeparatedFunctor : Prop :=
  ∀ {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (f : Spec (.of V) ⟶ S)
    {L M : Lines 𝒳 (Over.mk f)}, Neutral 𝒳 L → Neutral 𝒳 M → Based 𝒳 s L → Based 𝒳 s M →
    specializeLine 𝒳 (genericOver f) L = specializeLine 𝒳 (genericOver f) M → L = M

/-- **Charts that cover the rigidified `Pic⁰`**: near every point of the parameter scheme, every
neutral based family is the pullback of one of the families `Q i` on `𝒳 ×_S W i`. -/
def IsCoveredBy {I : Type} (W : I → SFT S) (Q : ∀ i, Lines 𝒳 (RelPic.over (W i))) : Prop :=
  ∀ {T : Over S} (L : Lines 𝒳 T), Neutral 𝒳 L → Based 𝒳 s L → ∀ t : T.left,
    ∃ (i : I) (V : T.left.Opens) (g : restrictTo T V ⟶ RelPic.over (W i)),
      t ∈ V ∧ specializeLine 𝒳 g (Q i) = specializeLine 𝒳 (restrictToι T V) L

variable {𝒳 s}

@[reassoc (attr := simp)] lemma comp_toBaseOver {T T' : Over S} (f : T ⟶ T') :
    f ≫ toBaseOver T' = toBaseOver T := by
  ext
  simp

lemma Neutral.add {T : Over S} {L M : Lines 𝒳 T} (hL : Neutral 𝒳 L) (hM : Neutral 𝒳 M) :
    Neutral 𝒳 (L + M) := by
  intro K _ _ i t
  rw [map_add]
  exact (hL i t).add (hM i t)

lemma Neutral.neg {T : Over S} {L : Lines 𝒳 T} (hL : Neutral 𝒳 L) : Neutral 𝒳 (-L) := by
  intro K _ _ i t
  rw [map_neg]
  exact (hL i t).neg

lemma Neutral.sub {T : Over S} {L M : Lines 𝒳 T} (hL : Neutral 𝒳 L) (hM : Neutral 𝒳 M) :
    Neutral 𝒳 (L - M) := by
  rw [sub_eq_add_neg]
  exact Neutral.add hL (Neutral.neg hM)

/-- The translate of an open chart by a neutral based family on the base is an open chart. -/
lemma IsOpenChart.translate {W : SFT S} {Q : Lines 𝒳 (RelPic.over W)} (hc : IsOpenChart 𝒳 s W Q)
    {a : Lines 𝒳 (RelPic.over (SFT.base S))} (ha : Neutral 𝒳 a) (has : Based 𝒳 s a) :
    IsOpenChart 𝒳 s W (Q + specializeLine 𝒳 (toBaseOver _) a) where
  neutral := Neutral.add hc.neutral (Neutral.specialize _ ha _)
  based := by
    have h₁ : atBase 𝒳 s Q = 0 := hc.based
    have h₂ : atBase 𝒳 s (specializeLine 𝒳 (toBaseOver (RelPic.over W)) a) = 0 :=
      Based.specialize _ _ _ has
    show atBase 𝒳 s _ = 0
    rw [map_add, h₁, h₂, add_zero]
  injective g g' h := hc.injective g g' (by
    simpa only [map_add, specializeLine_specializeLine, comp_toBaseOver, add_left_inj] using h)
  locus {T} L hL hLs := by
    have h₂ : atBase 𝒳 s (specializeLine 𝒳 (toBaseOver T) a) = 0 := Based.specialize _ _ _ has
    obtain ⟨V, hV⟩ := hc.locus (L - specializeLine 𝒳 (toBaseOver T) a)
      (Neutral.sub hL (Neutral.specialize _ ha _)) (by
        show atBase 𝒳 s _ = 0
        rw [map_sub, h₂, sub_zero]
        exact hLs)
    refine ⟨V, fun {T'} f ↦ ?_⟩
    rw [← hV f]
    simp only [map_add, map_sub, specializeLine_specializeLine, comp_toBaseOver,
      eq_sub_iff_add_eq]

end Charts

/-- **Standard result.** (Piece (a) of `RelPic.exists_representsZero_of_h1_eq`.) Let `𝒳` be a
proper flat curve over a discrete valuation ring `R` with geometrically reduced and connected
fibres, and `s` a section. Neutral based families on `𝒳 ×_R U_i`, for an open cover `(U_i)` of a
parameter scheme `T`, that agree on the overlaps come from a unique neutral based family on
`𝒳 ×_R T` (`RelPic.IsZariskiSheaf`).

Proof in the literature. Since the fibres are geometrically reduced and connected,
`f_* 𝒪_{𝒳_T} = 𝒪_T` for every `T` (The Stacks Project, Tag 0E0L; A. Grothendieck,
J. Dieudonné, EGA III₂, 7.8.6). So an automorphism of a line bundle on `𝒳_T` is a unit on `T`,
and an isomorphism of line bundles that respects trivializations along `s` is unique. The
isomorphisms on the overlaps that respect the trivializations along `s` then satisfy the cocycle
condition, and the bundles glue. Neutrality is a condition on the geometric fibres, hence local
on `T`. S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, 8.1/4, p. 204 (the
rigidified Picard functor is a Zariski sheaf); S. L. Kleiman, *The Picard scheme*, in
*Fundamental Algebraic Geometry*, AMS 2005 (arXiv:math/0504020), Lemma 9.2.10.
Searched Mathlib, TauCeti and openai/math: openai/math proves the statement over a field
(`PicCore`), not over a base. -/
theorem isZariskiSheaf {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (𝒳 : SFT (Spec (.of R))) [IsProper 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π]
    [GeometricallyReduced 𝒳.π] (s : SFT.base _ ⟶ 𝒳) : IsZariskiSheaf 𝒳 s := by
  sorry

/-- (Piece (b) of `RelPic.exists_representsZero_of_h1_eq`.) Under the
hypotheses of `RelPic.exists_representsZero_of_h1_eq`, there is a smooth `R`-scheme `W` of finite
type, surjective onto `Spec R`, with an open chart `(W, Q)` of the rigidified `Pic⁰`
(`RelPic.IsOpenChart`).

Proof: the chart construction of S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer
1990, §9.3, pp. 254–257, adapted to reducible special fibres; no source states this version.
Let `X′` be the smooth locus of
`𝒳`, `g = h¹(𝒪_{X_s})` and `g_v = h¹(𝒪_{C_v})`.
* The symmetric power `(X′/R)^{(g)}` is smooth over `R` (BLR pp. 254–255, by étale localization and
  the theorem on symmetric functions) and represents relative effective Cartier divisors of
  degree `g` in `X′` (BLR 9.3/3, from SGA 4, Exp. XVII, 6.3.9); it is open in the relative
  Hilbert scheme, which openai/math constructs (`projective_hilbert_representation`).
* `W₀ = {D : h¹(𝒪(D)) = 0}` is open (EGA III₂, 7.7.5) and surjects onto `Spec R` (BLR 9.3/4).
* The change: `W` is `W₀` minus the components of its special fibre other than
  `∏_v (C_v ∩ X′)^{(g_v)}`, which meets `W₀` because of the hypothesis on `h¹`. Choose sections
  `s_v` of `X′` through `C_v` (they exist by Hensel's lemma, BLR 2.3/5), and let `Q` be the
  normalization along `s` of `𝒪(D − Σ_v g_v s_v)`, which has multidegree `0` on the special fibre.
* `(W, Q)` is an open chart (BLR 9.3/5 and 9.3/6). The inputs: cohomology and base change where
  `h¹ = 0`, which makes `f_* 𝒪(D)` locally free of rank `1` and compatible with base change
  (openai/math's `ModSh.FiberDim.baseChange` with `i = 1` and `d = 0`, over a noetherian affine
  base); the fibrewise criterion for relative effective Cartier divisors (The Stacks Project,
  Tag 062Y), for the zero scheme of a generator; and BLR 8.1/3 and 8.2/6.
Searched Mathlib, TauCeti and openai/math: none has symmetric powers of a relative curve or Abel
maps over a base that is not a field. This needs further decomposition. -/
theorem exists_isOpenChart {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] (𝒳 : SFT (Spec (.of R))) [IsProjective 𝒳.π]
    [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    [Smooth (genericFibre 𝒳).π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    (s : SFT.base _ ⟶ 𝒳) {V : Type} [Fintype V]
    {C : V → SmoothProjCurve (IsLocalRing.ResidueField R)} (ν : ∀ v, (C v).toSFT ⟶ specialFibre 𝒳)
    (hν : ReducedCurve.IsNormalization ν)
    (hh : ReducedCurve.h1 (specialFibre 𝒳) = ∑ v, ReducedCurve.h1 (C v).toSFT) :
    ∃ (W : SFT (Spec (.of R))) (Q : Lines 𝒳 (RelPic.over W)),
      IsOpenChart 𝒳 s W Q ∧ Smooth W.π ∧ Surjective W.π := by
  sorry

/-- (Piece (c) of `RelPic.exists_representsZero_of_h1_eq`.) Let `R` be a
strictly henselian discrete valuation ring with algebraically closed residue field, and `𝒳` a
proper flat curve over `R` with geometrically reduced and connected fibres and a section `s`,
such that the rigidified `Pic⁰` of the special and of the generic fibre are represented over the
residue field and the fraction field. Let `(W, Q)` be an open chart (`RelPic.IsOpenChart`) with
`W` smooth and surjective onto `Spec R`. Then translates of the chart by finitely many points of
`W(R)` cover `Pic⁰`: there are `w_1, …, w_n ∈ W(R)` such that for a neutral based family `L` on
`𝒳 ×_R T` and a point `t ∈ T` there are an `i` and an open neighbourhood `V` of `t` on which
`L − Q_{w_i}` comes from `W`.

Proof (no source states this relative covering theorem; the steps are standard).
Let `t` lie over `x ∈ Spec R` and let `D_x` represent `Pic⁰` of the
fibre `𝒳_x`; it is a smooth connected group, and `W_x` is a non-empty open subscheme of it, so
`W_x` is dense. The `a ∈ D_x ⊗ κ(t)` with `L_t − a ∈ W` form a non-empty open set, whose image
`O ⊆ D_x` is open, as the projection is universally open. The points of `W(R)` are dense in
`W_x`: `W(R) → W_s(κ_s)` is onto by Hensel's lemma (S. Bosch, W. Lütkebohmert, M. Raynaud,
*Néron Models*, Springer 1990, 2.3/5), the `κ_s`-points are dense in `W_s`, and near each
`R`-point `W` is étale over affine space, whose `R`-points are dense in the generic fibre. So some
`w ∈ W(R)` has `w_x ∈ O`. The fibre of `D_x ⊗ κ(t) → D_x` over the rational point `Q_w` is a
single point, so `L_t − Q_w ∈ W`. The `V` of `RelPic.IsOpenChart.locus` for `L − Q_w` contains
`t`. Each `D_x` is quasi-compact and covered by the translates `W_x + Q_w`, so finitely many of
them cover the two fibres. This replaces BLR's birational group law (§5.2–5.3) for the curves of
`RelPic.exists_representsZero_of_h1_eq`; it is the covering step of the classical construction
of the Jacobian by translates of open parts of the symmetric power (J. S. Milne, *Jacobian
Varieties*, in *Arithmetic Geometry*, Springer 1986, §4, pp. 179–182).
Searched Mathlib, TauCeti and openai/math: no such covering statement. -/
theorem IsOpenChart.exists_translate {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] {𝒳 : SFT (Spec (.of R))} [IsProper 𝒳.π]
    [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) {s : SFT.base _ ⟶ 𝒳}
    (hs : ∃ (y : PicCore.star _ ⟶ specialFibre 𝒳) (D : AGp (Sp (IsLocalRing.ResidueField R)))
      (P : PicCore.Lines (specialFibre 𝒳) (PicCore.over D.alg)),
      PicCore.RepresentsZero (specialFibre 𝒳) y D P)
    (hη : ∃ (y : PicCore.star _ ⟶ genericFibre 𝒳) (D : AGp (Sp (FractionRing R)))
      (P : PicCore.Lines (genericFibre 𝒳) (PicCore.over D.alg)),
      PicCore.RepresentsZero (genericFibre 𝒳) y D P)
    {W : SFT (Spec (.of R))} {Q : Lines 𝒳 (RelPic.over W)} (hc : IsOpenChart 𝒳 s W Q)
    [Smooth W.π] [Surjective W.π] :
    ∃ (n : ℕ) (w : Fin n → (RelPic.over (SFT.base _) ⟶ RelPic.over W)),
      ∀ {T : Over (Spec (.of R))} (L : Lines 𝒳 T), Neutral 𝒳 L → Based 𝒳 s L → ∀ t : T.left,
        ∃ (i : Fin n) (V : T.left.Opens) (g : restrictTo T V ⟶ RelPic.over W),
          t ∈ V ∧ specializeLine 𝒳 g Q = specializeLine 𝒳 (restrictToι T V)
            (L - specializeLine 𝒳 (toBaseOver T) (specializeLine 𝒳 (w i) Q)) := by
  sorry

/-- **Standard result.** (Piece (d) of `RelPic.exists_representsZero_of_h1_eq`.) Let `𝒳` be a
proper flat curve over a discrete valuation ring `R` with geometrically reduced and connected
fibres, smooth generic fibre and a section `s`. Two neutral based families on `𝒳 ×_R Spec V`, for
a discrete valuation ring `V` over `R`, that agree over the fraction field of `V` are equal
(`RelPic.IsSeparatedFunctor`). This is the valuative criterion for the separatedness of the
representing object.

Proof in the literature (roed-math on #1937). The difference `N` is trivial on the generic fibre
of `𝒳_V`, so `N = 𝒪(D)` for a Cartier divisor `D` supported on the closed fibre.
* If the generic point of `Spec V` maps to the generic point of `Spec R`, then `𝒳_V` is normal:
  it is flat over `V` with reduced closed fibre and smooth generic fibre, so it is regular in
  codimension `1` and `S₂` (Serre's criterion, A. Grothendieck, J. Dieudonné, EGA IV₂,
  5.8.6). So `D = Σ_v n_v C_v` over the components `C_v` of the closed fibre, of multidegree
  `0` as `N` is neutral. If not all `n_v` are equal, subtract the largest; some `C_w` with
  coefficient `0` meets a component with negative coefficient, and `𝒪(−D)` restricted to `C_w`
  has a non-zero section with a zero, so positive degree: a contradiction. Hence `D` is a
  multiple of the closed fibre, which is principal.
* If the generic point of `Spec V` maps to the closed point, then `𝒳_V = X_s ×_κ V`. It is
  reduced, Cohen–Macaulay (so `S₂`), and a discrete valuation ring at the generic points of its
  closed fibre, so `D` again has coefficients `n_v` along the components of the closed fibre.
  (`div((π^{n_v})_v)` is not Cartier when the `n_v` differ, so `D` cannot be split off that way.)
  The argument of the first case shows that all `n_v` are equal: by `S₂`, a Cartier divisor with
  coefficients `≥ 0` is effective. Then `D` minus that multiple of the closed fibre has all
  coefficients `0`, so its local equations are units at the points of codimension `1`, hence
  units by `S₂` (roed-math on #2228).
The statement itself is S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990,
9.4/2, pp. 259–260 (Raynaud: for normal `𝒳` with `f_* 𝒪_𝒳 = 𝒪_R`, `Pic⁰` is represented by a
separated scheme when the geometric multiplicities of the components of the special fibre have
greatest common divisor `1`), with the valuative criterion of separatedness (EGA II, 7.2.3): `𝒳` is
normal by the argument of the first case, and its special fibre is reduced.
Searched Mathlib, TauCeti and openai/math: none treats line bundles on a curve over a base that is
not a field. -/
theorem isSeparatedFunctor {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (𝒳 : SFT (Spec (.of R))) [IsProper 𝒳.π] [Flat 𝒳.π]
    [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π] [Smooth (genericFibre 𝒳).π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) (s : SFT.base _ ⟶ 𝒳) :
    IsSeparatedFunctor 𝒳 s := by
  sorry

section Gluing

open Opposite

variable {S : Scheme.{0}} {𝒳 : SFT S} {s : SFT.base S ⟶ 𝒳}

/-- **The rigidified `Pic⁰` is a sheaf on all schemes.** If neutral based families glue along open
covers of parameter schemes (`RelPic.IsZariskiSheaf`), then `RelPic.famFunctor`, which also records
the map to `S`, is a sheaf for the Zariski topology on the category of all schemes. -/
theorem isSheaf_famFunctor (hsh : IsZariskiSheaf 𝒳 s) :
    Presieve.IsSheaf Scheme.zariskiTopology (famFunctor 𝒳 s) := by
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small.{0}]
  intro T 𝒰
  rw [PreZeroHypercover.presieve₀, Presieve.isSheafFor_arrows_iff]
  intro (x : ∀ i, Fam 𝒳 s (𝒰.X i)) hx
  have hx' (i j : 𝒰.I₀) {Z : Scheme.{0}} (gi : Z ⟶ 𝒰.X i) (gj : Z ⟶ 𝒰.X j)
      (h : gi ≫ 𝒰.f i = gj ≫ 𝒰.f j) : (x i).pull gi = (x j).pull gj := hx i j Z gi gj h
  let φ : T ⟶ S := Scheme.Cover.glueMorphisms 𝒰 (fun i ↦ (x i).1) fun i j ↦
    congrArg Sigma.fst (hx' i j _ _ pullback.condition)
  have hφ (i : 𝒰.I₀) : 𝒰.f i ≫ φ = (x i).1 := Scheme.Cover.ι_glueMorphisms 𝒰 _ _ i
  let U (i : 𝒰.I₀) : T.Opens := (𝒰.f i).opensRange
  let e (i : 𝒰.I₀) : 𝒰.X i ≅ U i := (𝒰.f i).isoOpensRange
  let T' : Over S := Over.mk φ
  let L (i : 𝒰.I₀) : famSubgroup 𝒳 s (restrictTo T' (U i)) :=
    famSpec (Over.homMk (e i).inv (by
      simp only [Over.mk_hom, T']
      rw [← hφ i, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]) :
      restrictTo T' (U i) ⟶ Over.mk (x i).1) (x i).2
  have hL (i : 𝒰.I₀) : Fam.mk (L i) = (x i).pull (e i).inv := (Fam.pull_mk _ (x i).2).symm
  have hcompat (i j : 𝒰.I₀) : specializeLine 𝒳 (restrictToInfLeft T' (U i) (U j)) (L i).1 =
      specializeLine 𝒳 (restrictToInfRight T' (U i) (U j)) (L j).1 := by
    have h := hx' i j (T.homOfLE inf_le_left ≫ (e i).inv) (T.homOfLE inf_le_right ≫ (e j).inv)
      (by simp [e, U])
    have h' := Fam.mk_injective (L := famSpec (restrictToInfLeft T' (U i) (U j)) (L i))
      (M := famSpec (restrictToInfRight T' (U i) (U j)) (L j)) (by
        rw [← Fam.pull_mk (restrictToInfLeft T' (U i) (U j)) (L i),
          ← Fam.pull_mk (restrictToInfRight T' (U i) (U j)) (L j), hL i, hL j, Fam.pull_pull,
          Fam.pull_pull]
        exact h)
    exact congrArg Subtype.val h'
  obtain ⟨M, ⟨hMn, hMb, hML⟩, huniq⟩ := hsh (T := T') U (Scheme.OpenCover.iSup_opensRange 𝒰)
    (fun i ↦ (L i).1) (fun i ↦ (L i).2.1) (fun i ↦ (L i).2.2) hcompat
  have hM (i : 𝒰.I₀) : (Fam.mk (T := T') ⟨M, hMn, hMb⟩).pull (U i).ι = (x i).pull (e i).inv := by
    rw [← hL i]
    exact (Fam.pull_mk (restrictToι T' (U i)) _).trans (congrArg Fam.mk (Subtype.ext (hML i)))
  refine ⟨Fam.mk (T := T') ⟨M, hMn, hMb⟩, fun i ↦ ?_, fun (t : Fam 𝒳 s T) ht ↦ ?_⟩
  · change (Fam.mk (T := T') ⟨M, hMn, hMb⟩).pull (𝒰.f i) = x i
    rw [← Scheme.Hom.isoOpensRange_hom_ι (𝒰.f i), ← Fam.pull_pull]
    change ((Fam.mk (T := T') ⟨M, hMn, hMb⟩).pull (U i).ι).pull (e i).hom = x i
    rw [hM i, Fam.pull_pull, Iso.hom_inv_id, Fam.pull_id]
  · have ht' (i : 𝒰.I₀) : t.pull (𝒰.f i) = x i := ht i
    have h1 : t.1 = φ := Scheme.Cover.hom_ext 𝒰 _ _ fun i ↦
      (congrArg Sigma.fst (ht' i)).trans (hφ i).symm
    let N : famSubgroup 𝒳 s T' :=
      famSpec (Over.homMk (𝟙 T) (by simp [T', h1]) : T' ⟶ Over.mk t.1) t.2
    have hN : Fam.mk N = t := (Fam.pull_mk _ t.2).symm.trans (Fam.pull_id t)
    rw [← hN]
    refine congrArg Fam.mk (Subtype.ext (huniq N.1 ⟨N.2.1, N.2.2, fun i ↦ ?_⟩))
    have h' := Fam.mk_injective (L := famSpec (restrictToι T' (U i)) N) (M := L i) (by
      rw [← Fam.pull_mk (restrictToι T' (U i)) N, hN, hL i, ← ht' i, Fam.pull_pull,
        Scheme.Hom.isoOpensRange_inv_comp]
      rfl)
    exact congrArg Subtype.val h'

/-- The section of `RelPic.famFunctor` over `W` given by an open chart. -/
abbrev chartFam {W : SFT S} {Q : Lines 𝒳 («over» W)} (hc : IsOpenChart 𝒳 s W Q) :
    Fam 𝒳 s W.X :=
  Fam.mk (T := «over» W) ⟨Q, hc.neutral, hc.based⟩

/-- The map of presheaves `W → Pic⁰` given by an open chart. -/
abbrev chartMap {W : SFT S} {Q : Lines 𝒳 («over» W)} (hc : IsOpenChart 𝒳 s W Q) :
    yoneda.obj W.X ⟶ famFunctor 𝒳 s :=
  (yonedaEquiv (X := W.X) (F := famFunctor 𝒳 s)).symm (chartFam hc)

/-- **An open chart is a relatively representable open immersion.** The pullback of the map
`W → Pic⁰` of an open chart (`RelPic.chartMap`) along a family over a scheme `T` is the open
subscheme of `T` given by `RelPic.IsOpenChart.locus`. -/
theorem IsOpenChart.isOpenImmersion_chartMap {W : SFT S} {Q : Lines 𝒳 («over» W)}
    (hc : IsOpenChart 𝒳 s W Q) : IsOpenImmersion.presheaf (chartMap hc) := by
  apply MorphismProperty.relative.of_exists
  intro a g
  obtain ⟨p, rfl⟩ := yonedaEquiv.symm.surjective g
  change Fam 𝒳 s a at p
  let Q' : famSubgroup 𝒳 s («over» W) := ⟨Q, hc.neutral, hc.based⟩
  obtain ⟨V, hV⟩ := hc.locus p.2.1 p.2.2.1 p.2.2.2
  obtain ⟨g₀, hg₀⟩ := (hV (restrictToι (Over.mk p.1) V)).mpr (by simp)
  have key : (Fam.mk Q').pull g₀.left = p.pull V.ι :=
    (Fam.pull_mk g₀ Q').trans ((congrArg Fam.mk (Subtype.ext hg₀)).trans
      (Fam.pull_mk (restrictToι (Over.mk p.1) V) p.2).symm)
  refine ⟨V, yoneda.map g₀.left, V.ι, ?_, inferInstance⟩
  refine IsPullback.of_forall_isPullback_app fun Y ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext z
    change (Fam.mk Q').pull (z ≫ g₀.left) = p.pull (z ≫ V.ι)
    rw [← Fam.pull_pull, ← Fam.pull_pull, key]
  · rintro z₁ z₂ ⟨-, h⟩
    exact (cancel_mono V.ι).mp h
  · intro (w : Y.unop ⟶ W.X) (y : Y.unop ⟶ a) (hwy : (Fam.mk Q').pull w = p.pull y)
    have h1 : w ≫ W.π = y ≫ p.1 := congrArg Sigma.fst hwy
    let hT : Over.mk (y ≫ p.1) ⟶ Over.mk p.1 := Over.homMk y rfl
    let g' : Over.mk (y ≫ p.1) ⟶ «over» W := Over.homMk w h1
    have hg' : famSpec g' Q' = famSpec hT p.2 :=
      Fam.mk_injective ((Fam.pull_mk g' Q').symm.trans (hwy.trans (Fam.pull_mk hT p.2)))
    have hrange := (hV hT).mp ⟨g', congrArg Subtype.val hg'⟩
    let z : Y.unop ⟶ V := IsOpenImmersion.lift V.ι y (by simpa [hT] using hrange)
    have hz : z ≫ V.ι = y := IsOpenImmersion.lift_fac _ _ _
    have hzw : (z ≫ g₀.left) ≫ W.π = y ≫ p.1 := by
      have := Over.w g₀
      simp only [«over», Over.mk_hom, restrictTo] at this
      rw [Category.assoc, this, ← Category.assoc, hz]
    let g'' : Over.mk (y ≫ p.1) ⟶ «over» W := Over.homMk (z ≫ g₀.left) hzw
    have hg'' : famSpec g'' Q' = famSpec g' Q' := by
      refine Fam.mk_injective ?_
      rw [← Fam.pull_mk g'' Q', ← Fam.pull_mk g' Q']
      change (Fam.mk Q').pull (z ≫ g₀.left) = (Fam.mk Q').pull w
      rw [← Fam.pull_pull, key, Fam.pull_pull, hz, hwy]
    refine ⟨z, ?_, hz⟩
    exact congrArg CommaMorphism.left (hc.injective g'' g' (congrArg Subtype.val hg''))

/-- **Covering charts are jointly surjective.** If the charts `W i` cover the rigidified `Pic⁰`
(`RelPic.IsCoveredBy`), the map to `RelPic.famFunctor` from the disjoint union of the `W i` is
locally surjective for the Zariski topology. -/
theorem isLocallySurjective_sigmaDesc_chartMap {I : Type} (W : I → SFT S)
    {Q : ∀ i, Lines 𝒳 («over» (W i))} (hQ : ∀ i, IsOpenChart 𝒳 s (W i) (Q i))
    (hcov : IsCoveredBy 𝒳 s W Q) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc fun i ↦ chartMap (hQ i)) := by
  constructor
  intro U (p : Fam 𝒳 s U)
  choose j V g ht hg using fun t : U ↦ hcov p.2.1 p.2.2.1 p.2.2.2 t
  let 𝒱 : U.OpenCover := Scheme.Cover.mkOfCovers U (fun t ↦ V t) (fun t ↦ (V t).ι)
    fun t ↦ ⟨t, ⟨t, ht t⟩, rfl⟩
  refine GrothendieckTopology.superset_covering _ ?_ 𝒱.mem_grothendieckTopology
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨t⟩
  change U at t
  refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (W i).X) (j t)).app _ (g t).left, ?_⟩
  change ((Sigma.ι (fun i ↦ yoneda.obj (W i).X) (j t)).app (op (V t : Scheme)) ≫
    (Sigma.desc fun i ↦ chartMap (hQ i)).app (op (V t : Scheme))) (g t).left = _
  rw [← NatTrans.comp_app, Sigma.ι_comp_desc]
  change (chartFam (hQ (j t))).pull (g t).left = p.pull (V t).ι
  exact (Fam.pull_mk (g t) _).trans ((congrArg Fam.mk (Subtype.ext (hg t))).trans
    (Fam.pull_mk (restrictToι (Over.mk p.1) (V t)) p.2).symm)

end Gluing

/-- (Gluing.) Let `𝒳` be a curve over a noetherian ring `R` with a section
`s`. Suppose that the rigidified `Pic⁰` is a Zariski sheaf (`RelPic.IsZariskiSheaf`), covered by
finitely many open charts `(W_i, Q_i)` (`RelPic.IsOpenChart`, `RelPic.IsCoveredBy`), and satisfies
the valuative criterion of separatedness for discrete valuation rings
(`RelPic.IsSeparatedFunctor`). Then it is represented by a commutative group scheme, separated and
of finite type over `R` (`RelPic.RepresentsZero`).

Proof, from standard results (no source states this combination).
A Zariski sheaf with a jointly surjective family of relatively
representable open immersions is represented by the scheme glued from them (The Stacks Project,
Tag 01JJ; Mathlib's `AlgebraicGeometry.Scheme.LocalRepresentability.isRepresentable`, for sheaves
on all schemes; over `Spec R`, apply it to the sheaf of pairs of a map to `Spec R` and a family).
The glued scheme `J` is of finite type over `R`, as finitely many `W_i` of finite type cover it,
hence noetherian; so it is separated if maps from the spectrum of a discrete valuation ring are
determined by their restriction to the generic point (A. Grothendieck, J. Dieudonné, EGA II,
7.2.3), which is `RelPic.IsSeparatedFunctor`. Neutral based families form a group under tensor
product (openai/math's `PicCore.AlgTrivial.add`), so by the Yoneda lemma `J` is a commutative group
scheme whose group law is the tensor product.
Searched Mathlib, TauCeti and openai/math: Mathlib glues sheaves on all schemes, but neither it nor
openai/math represents a functor of families of line bundles over a base that is not a field.
Proof: from `AlgebraicGeometry.Scheme.LocalRepresentability.representableBy`,
`Standard.isSeparated_of_valuativeCriterion_dvr` and `RelPic.representsZero_groupScheme`. -/
theorem exists_representsZero_of_isCoveredBy {R : Type} [CommRing R] [IsNoetherianRing R]
    (𝒳 : SFT (Spec (.of R))) (s : SFT.base _ ⟶ 𝒳) (hsh : IsZariskiSheaf 𝒳 s) {n : ℕ}
    (W : Fin n → SFT (Spec (.of R))) (Q : ∀ i, Lines 𝒳 (RelPic.over (W i)))
    (hQ : ∀ i, IsOpenChart 𝒳 s (W i) (Q i)) (hcov : IsCoveredBy 𝒳 s W Q)
    (hsep : IsSeparatedFunctor 𝒳 s) :
    ∃ (𝒥 : AGp (Spec (.of R))) (P : Lines 𝒳 (RelPic.over 𝒥.alg)), RepresentsZero 𝒳 s 𝒥 P := by
  let F : Sheaf Scheme.zariskiTopology Type :=
    ⟨famFunctor 𝒳 s, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_famFunctor hsh)⟩
  have hf (i : Fin n) : IsOpenImmersion.presheaf (Y := F.obj) (chartMap (hQ i)) :=
    (hQ i).isOpenImmersion_chartMap
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc fun i ↦ chartMap (hQ i) : _ ⟶ F.obj) :=
    isLocallySurjective_sigmaDesc_chartMap W hQ hcov
  let J := (Scheme.LocalRepresentability.glueData hf).glued
  let e : (famFunctor 𝒳 s).RepresentableBy J :=
    Scheme.LocalRepresentability.representableBy (F := F) hf
  let u : Fam 𝒳 s J := e.homEquiv (𝟙 J)
  have hπ (i : Fin n) : Scheme.LocalRepresentability.toGlued hf i ≫ u.1 = (W i).π := by
    have h1 : e.homEquiv (Scheme.LocalRepresentability.toGlued hf i) = chartFam (hQ i) := by
      change (Scheme.LocalRepresentability.yonedaGluedToSheaf hf).hom.app (Opposite.op (W i).X)
        (Scheme.LocalRepresentability.toGlued hf i) = _
      exact (Scheme.LocalRepresentability.yonedaGluedToSheaf_app_toGlued hf).trans
        (yonedaEquiv.apply_symm_apply _)
    exact congrArg Sigma.fst ((homEquiv_eq_pull_of_representableBy e _).symm.trans h1)
  have : LocallyOfFiniteType u.1 := by
    let : IsZariskiLocalAtSource @LocallyOfFiniteType :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ RingHom.FiniteType inferInstance
    refine IsZariskiLocalAtSource.of_openCover
      (Scheme.LocalRepresentability.glueData hf).openCover fun i ↦ ?_
    change LocallyOfFiniteType (Scheme.LocalRepresentability.toGlued hf i ≫ u.1)
    rw [hπ i]
    infer_instance
  have : CompactSpace J := by
    have hW (i : Fin n) : CompactSpace (W i).X := QuasiCompact.compactSpace_of_compactSpace (W i).π
    have (i : (Scheme.LocalRepresentability.glueData hf).openCover.I₀) :
        CompactSpace ((Scheme.LocalRepresentability.glueData hf).openCover.X i) :=
      hW i
    have : Finite (Scheme.LocalRepresentability.glueData hf).openCover.I₀ :=
      inferInstanceAs (Finite (Fin n))
    refine ⟨?_⟩
    rw [← Scheme.Cover.iUnion_range (Scheme.LocalRepresentability.glueData hf).openCover]
    exact isCompact_iUnion fun i ↦
      isCompact_range ((Scheme.LocalRepresentability.glueData hf).openCover.f i).continuous
  have : IsSeparated u.1 := by
    refine Standard.isSeparated_of_valuativeCriterion_dvr u.1 fun A _ _ _ a b hab hK ↦ ?_
    apply e.homEquiv.injective
    rw [homEquiv_eq_pull_of_representableBy e a, homEquiv_eq_pull_of_representableBy e b]
    let ga : Over.mk (a ≫ u.1) ⟶ Over.mk u.1 := Over.homMk a rfl
    let gb : Over.mk (a ≫ u.1) ⟶ Over.mk u.1 := Over.homMk b hab.symm
    have key : famSpec ga u.2 = famSpec gb u.2 := by
      refine Subtype.ext (hsep (a ≫ u.1) (famSpec ga u.2).2.1 (famSpec gb u.2).2.1
        (famSpec ga u.2).2.2 (famSpec gb u.2).2.2 ?_)
      have := (famSpec_famSpec (genericOver (a ≫ u.1)) ga u.2).trans
        ((famSpec_congr (g := genericOver (a ≫ u.1) ≫ gb) hK u.2).trans
          (famSpec_famSpec _ gb u.2).symm)
      exact congrArg Subtype.val this
    exact (Fam.pull_mk ga u.2).trans ((congrArg Fam.mk key).trans (Fam.pull_mk gb u.2).symm)
  have : IsSFT u.1 := ⟨⟩
  let Jsft : SFT (Spec (.of R)) := ⟨J, u.1⟩
  have hP : u.2.1 ∈ famSubgroup 𝒳 s («over» Jsft) := u.2.2
  have hu : ∀ {T : Over (Spec (.of R))} (L : Lines 𝒳 T), Neutral 𝒳 L → Based 𝒳 s L →
      ∃! g : T ⟶ «over» Jsft, specializeLine 𝒳 g u.2.1 = L := by
    intro T L hn hb
    obtain ⟨g, hg, huniq⟩ :=
      existsUnique_of_representableBy e (⟨L, hn, hb⟩ : famSubgroup 𝒳 s T)
    exact ⟨g, congrArg Subtype.val hg, fun g' hg' ↦ huniq g' (Subtype.ext hg')⟩
  exact ⟨groupScheme hP hu, u.2.1, representsZero_groupScheme hP hu⟩

/-- (P1 of #1937, under the hypothesis of S1.) Let `R` be a strictly
henselian discrete valuation ring with algebraically closed residue field, and `𝒳` a projective
flat curve over `R` with geometrically reduced and connected fibres, smooth generic fibre and a
section `s`. Suppose that the normalizations `ν_v : C_v → X_s` of the components of the special
fibre satisfy `h¹(𝒪_{X_s}) = Σ_v h¹(𝒪_{C_v})`. Then the relative `Pic⁰` of `𝒳`, rigidified along
`s`, is represented by a commutative group scheme `𝒥`, separated and of finite type over `R`
(`RelPic.RepresentsZero`).

Compare S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, 9.3/7, p. 258 (the
identity component of the group constructed there); BLR leave the representability of `Pic⁰`
open there, and no source states this version.
The hypothesis on the special fibre makes `Pic⁰(X_s)` an abelian
variety, `∏_v Pic⁰(C_v)` (BLR §9.2, Corollary 11). The proof glues translates of one chart:
* `Pic⁰` is a Zariski sheaf (`RelPic.isZariskiSheaf`);
* an open part `W` of the symmetric power of the smooth locus is an open subfunctor
  (`RelPic.exists_isOpenChart`, BLR 9.3/4–9.3/6, pp. 255–257);
* translates of `W` by points of `W(R)` cover `Pic⁰` (`RelPic.IsOpenChart.exists_translate`); this
  uses the representability of `Pic⁰` of both fibres over their fields
  (`ReducedCurve.exists_representsZero`, and openai/math's `PicCore.Picard.exists_rep` for the
  generic fibre);
* the functor is separated (`RelPic.isSeparatedFunctor`);
* a Zariski sheaf covered by finitely many open charts and separated is represented
  (`RelPic.exists_representsZero_of_isCoveredBy`).
Searched Mathlib, TauCeti and openai/math: none represents a Picard functor over a base that is
not a field. The proof below assembles the pieces. -/
theorem exists_representsZero_of_h1_eq {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] (𝒳 : SFT (Spec (.of R))) [IsProjective 𝒳.π]
    [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    [Smooth (genericFibre 𝒳).π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    (s : SFT.base _ ⟶ 𝒳) {V : Type} [Fintype V]
    {C : V → SmoothProjCurve (IsLocalRing.ResidueField R)} (ν : ∀ v, (C v).toSFT ⟶ specialFibre 𝒳)
    (hν : ReducedCurve.IsNormalization ν)
    (hh : ReducedCurve.h1 (specialFibre 𝒳) = ∑ v, ReducedCurve.h1 (C v).toSFT) :
    ∃ (𝒥 : AGp (Spec (.of R))) (P : Lines 𝒳 (RelPic.over 𝒥.alg)), RepresentsZero 𝒳 s 𝒥 P := by
  have : IsProper 𝒳.π := IsProjective.isProper _
  obtain ⟨W, Q, hc, hW, hW'⟩ := exists_isOpenChart 𝒳 hd s ν hν hh
  have hs : ∃ (y : PicCore.star _ ⟶ specialFibre 𝒳) (D : AGp (Sp (IsLocalRing.ResidueField R)))
      (P : PicCore.Lines (specialFibre 𝒳) (PicCore.over D.alg)),
      PicCore.RepresentsZero (specialFibre 𝒳) y D P := by
    have : IsProper (specialFibre 𝒳).π := by dsimp [specialFibre, SFT.baseChange]; infer_instance
    have : IsReduced (specialFibre 𝒳).X :=
      GeometricallyReduced.geometrically_isReduced (f := 𝒳.π) _ _ _ (.of_hasPullback _ _)
    have : ConnectedSpace (specialFibre 𝒳).X :=
      GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
    obtain ⟨D, P, r⟩ := ReducedCurve.exists_representsZero hd ν hν hh
      ((SFT.baseChangeBaseIso _).inv ≫ s.baseChange _)
    exact ⟨_, D, P, r⟩
  have hη : ∃ (y : PicCore.star _ ⟶ genericFibre 𝒳) (D : AGp (Sp (FractionRing R)))
      (P : PicCore.Lines (genericFibre 𝒳) (PicCore.over D.alg)),
      PicCore.RepresentsZero (genericFibre 𝒳) y D P := by
    have : IsProjective (genericFibre 𝒳).π := by
      dsimp [genericFibre, SFT.baseChange]; infer_instance
    have : GeometricallyConnected (genericFibre 𝒳).π := by
      dsimp [genericFibre, SFT.baseChange]; infer_instance
    obtain ⟨D, P, -, -, r⟩ := PicCore.Picard.exists_rep (genericFibre 𝒳)
      ((SFT.baseChangeBaseIso _).inv ≫ s.baseChange _)
    exact ⟨_, D, P, r⟩
  obtain ⟨n, w, hw⟩ := hc.exists_translate hd hs hη
  have ha : ∀ i, Neutral 𝒳 (specializeLine 𝒳 (w i) Q) ∧ Based 𝒳 s (specializeLine 𝒳 (w i) Q) :=
    fun i ↦ ⟨Neutral.specialize _ hc.neutral _, Based.specialize _ _ _ hc.based⟩
  refine exists_representsZero_of_isCoveredBy 𝒳 s (isZariskiSheaf 𝒳 s) (fun _ ↦ W)
    (fun i ↦ Q + specializeLine 𝒳 (toBaseOver _) (specializeLine 𝒳 (w i) Q))
    (fun i ↦ hc.translate (ha i).1 (ha i).2) ?_ (isSeparatedFunctor 𝒳 hd s)
  intro T L hL hLs t
  obtain ⟨i, V, g, htV, hg⟩ := hw L hL hLs t
  refine ⟨i, V, g, htV, ?_⟩
  rw [map_add, hg]
  simp only [map_sub, specializeLine_specializeLine, comp_toBaseOver_assoc, sub_add_cancel]

end SectionConjecture.RelPic
