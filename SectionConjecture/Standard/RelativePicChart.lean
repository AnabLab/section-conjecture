import SectionConjecture.Standard.EulerSpecialFibre
import SectionConjecture.Standard.GenericFibreDimension
import SectionConjecture.Standard.NeutralLocus
import SectionConjecture.Standard.RelativePicFunctor
import SectionConjecture.Standard.RelativePicParam
import SectionConjecture.Standard.RelativePicSheaf
import SectionConjecture.Standard.RelativePic.Functions
import SectionConjecture.Standard.SpecialFibreDivisor
import SectionConjecture.Standard.SectionSpreading
import SectionConjecture.Standard.CartierLifting
import SectionConjecture.Standard.PointHilbert.Divisor
import SectionConjecture.Standard.ReducedCurvePicZero
import SectionConjecture.Standard.HypersurfaceRigidity
import SectionConjecture.Standard.RelativePicSemicontinuity
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import SectionConjecture.Standard.RelativeDivisorLocus

/-!
# An open chart of the relative `Pic⁰`

This file splits piece (b) of `RelPic.exists_representsZero_of_h1_eq`, the open chart
`RelPic.exists_isOpenChart` (proved in `RelativePicGluing.lean` from the pieces below), following
S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990 (BLR), §9.3, pp. 252–258.
Let `X′` be the smooth locus of a curve `𝒳` over a discrete valuation ring `R` and
`g = h¹(𝒪_{X_s})`. The chart is the open part `W` of the scheme `Div^g(X′/R)` of relative
divisors `D` of degree `g` in `X′` where `h¹(𝒪(D)) = 0` and `𝒪(D − D₀)` is algebraically trivial
on the fibres, for a fixed divisor `D₀` over `R`; the family on it is `𝒪(D − D₀)`, normalized
along the section.

Definitions:
* `RelPic.smoothLocus 𝒳`: the open set where `𝒳 → S` is smooth (D1);
* `RelPic.IsRelDivisor 𝒳 g i`: `i : Z → 𝒳 ×_S T` is a relative effective Cartier divisor of
  degree `g` over `T` in the smooth locus (D2);
* `RelPic.divLine 𝒳 hi`: its line bundle `𝒪(Z)` (D3);
* `RelPic.IsUniversalDivisor 𝒳 g H 𝒟`: `H` represents relative divisors of degree `g`;
* `RelPic.HasFibreH 𝒳 L t i n`: `h^i` of the family `L` on the fibre at `t` is `n`;
* `RelPic.NeutralAt 𝒳 L t`: `L` is algebraically trivial on the geometric fibres at `t`.

Pieces:
* (b1) `RelPic.exists_isUniversalDivisor`: `Div^g(X′/R)` exists;
* (b2) `RelPic.IsUniversalDivisor.smooth`: it is smooth over `R`;
* (b3) `RelPic.isOpen_hasFibreH_one_zero` and `RelPic.IsRelDivisor.exists_iso_of_divLine_eq`:
  semicontinuity, and cohomology and base change where `h¹ = 0`;
* (b4) `RelPic.exists_isRelDivisor_locus`: where the zero scheme of a section is a relative
  divisor in `X′`;
* (b5) `RelPic.exists_isRelDivisor_hasFibreH`: a divisor `D₀` over `R` with `h¹(𝒪(D₀)) = 0`;
* (b7) `ReducedCurve.algTrivial_iff`: algebraic triviality is multidegree `0`;
* `RelPic.exists_neutralAt_locus`: the neutral locus is open;
* `RelPic.IsRelDivisor.hasFibreH_zero_one`: Riemann–Roch on the fibres;
* `RelPic.exists_locus_of_isUniversalDivisor`: the locus of the chart, by cohomology and base
  change;
* (b8) `RelPic.exists_isOpenChart_of_isUniversalDivisor`: the chart.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.ReducedCurve

variable {κ : Type} [Field κ] {X : SchFT κ} {V : Type} [Fintype V] {C : V → SmoothProjCurve κ}

/-- On each smooth component in the tree Jacobian computation of `splitlocal.tex`, lines 136–160
(#1977), algebraic triviality is degree zero, expressed by equality of Euler characteristics
(BLR §9.2, Corollary 13). -/
private lemma algTrivial_iff_euler [IsAlgClosed κ] (D : SmoothProjCurve κ)
    (y : PicCore.star κ ⟶ D.toSFT) (p : D.toSFT.X.Pic) :
    PicCore.AlgTrivial D.toSFT p ↔ ∃ M : D.toSFT.X.Line, D.toSFT.X.pic M = p ∧
      ModSh.euler M.toMod D.toSFT.π = ModSh.euler (RingSh.free D.toSFT.X.𝒪 Unit) D.toSFT.π := by
  have : IsIntegral D.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton D.toOver.hom
  have : Smooth D.toSFT.π := D.smooth
  have : IsProper D.toSFT.π := D.proper
  have : SmoothOfRelativeDimension 1 D.toSFT.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨D.smooth, fun z ↦ by
      exact_mod_cast (D.toOver.hom.rdim_eq_dim z).trans D.dim_eq_one⟩
  have : ConnectedSpace (D.toSFT.π.fiber (IsLocalRing.closedPoint κ)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have : IsProjective D.toSFT.π := PeriodRelations.Proper.Curve.projective _ y.hom y.over
  obtain ⟨J, P, hproj, hconn, r⟩ := PicCore.Picard.exists_rep D.toSFT y
  have : IsProper J.alg.π := hproj.isProper
  have hd : Order.krullDim D.toSFT.X = 1 :=
    (Scheme.topologicalKrullDim_eq _).symm.trans D.dim_eq_one
  let s : (Sp κ).pt κ := ⟨𝟙 _⟩
  let c : SFT.Cart s.hom D.toSFT D.toSFT := SFT.Cart.id D.toSFT
  rw [← r.mem_range_onField c, ← r.range_onPt c, r.range_iff_degree hd c]
  have hdeg (M : D.toSFT.X.Line) : (D.toSFT.X.pic M).degree D.toSFT.π = 0 ↔
      M.toMod.euler D.toSFT.π = (D.toSFT.X.𝒪.free Unit).euler D.toSFT.π := by
    rw [Scheme.Pic.degree_pic, LineBundle.degree, sub_eq_zero, LineBundle.euler,
      LineBundle.euler, LineBundle.toMod_one, (ModSh.freePi _ Unit).euler_eq D.toSFT.π,
      ModSh.euler_pi D.toSFT.π fun _ ↦ D.toSFT.X.𝒪.vb_self.fp, Fintype.sum_unique]
  constructor
  · obtain ⟨M, rfl⟩ := D.toSFT.X.pic_surjective p
    exact fun h ↦ ⟨M, rfl, (hdeg M).mp h⟩
  · rintro ⟨M, rfl, h⟩
    exact (hdeg M).mpr h

/-- **Standard result.** (Piece (b7) of `RelPic.exists_isOpenChart`.) Let `X` be a reduced
connected proper curve over an algebraically closed field `κ`, with normalizations
`ν_v : C_v → X` of its components, such that `h¹(𝒪_X) = Σ_v h¹(𝒪_{C_v})`. A line bundle `L` on `X`
is algebraically trivial exactly when
`ν_v^* L` has degree `0` for every `v`, that is, Euler characteristic equal to that of `𝒪_{C_v}`
(Riemann–Roch on `C_v`).

BLR §9.2, Corollary 13, p. 251: `Pic⁰_{X/κ}` consists of the elements of `Pic_{X/κ}` whose partial
degree on each irreducible component of `X` is `0`.

The equality of `h¹` makes `X` a tree of smooth curves (`isTree`). By `IsTree.algTrivial_iff`,
`L` is algebraically trivial exactly when each pullback `ν_v^* L` is algebraically trivial.
On each `C_v`, `algTrivial_iff_euler` expresses this condition as equality of Euler
characteristics. -/
theorem algTrivial_iff [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X]
    (hd : topologicalKrullDim X.X = 1) (ν : ∀ v, (C v).toSFT ⟶ X) (hν : IsNormalization ν)
    (hh : h1 X = ∑ v, h1 (C v).toSFT) (L : X.X.Pic) :
    PicCore.AlgTrivial X L ↔ ∀ v, ∃ M : (C v).toSFT.X.Line,
      (C v).toSFT.X.pic M = (ν v).hom.picMap L ∧
        ModSh.euler M.toMod (C v).toSFT.π = ModSh.euler (RingSh.free (C v).toSFT.X.𝒪 Unit)
          (C v).toSFT.π := by
  let y (v : V) := Classical.choice (exists_star (C v))
  obtain ⟨v, -⟩ := hν.surjective (Classical.arbitrary X.X)
  rw [(isTree hd hν hh).algTrivial_iff (y v ≫ ν v) y L]
  exact forall_congr' fun w ↦ algTrivial_iff_euler (C w) (y w) _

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

/-- **D1.** The smooth locus `X′` of `𝒳 → S`: the union of the opens on which the structure
morphism is smooth. -/
def smoothLocus : 𝒳.X.Opens :=
  ⨆ (U : 𝒳.X.Opens) (_ : Smooth (U.ι ≫ 𝒳.π)), U

/-- **D2.** `i : Z → 𝒳 ×_S T` is a relative effective Cartier divisor of degree `g` over `T`
inside the smooth locus `X′` (BLR §9.3, p. 252; The Stacks Project, Tag 062T):
* `cartier`: `Z` is cut out by a section `σ` of a line bundle `M` which is a non-zero-divisor
  in every local ring, so `Z` is an effective Cartier divisor and `M ≅ 𝒪(Z)`;
* `flat`, `finite`: `Z` is finite and flat over `T`;
* `degree`: every fibre `Z_t` has length `g` over `κ(t)`, that is, `h⁰(𝒪_{Z_t}) = g`;
* `le_smoothLocus`: `Z` lies in `X′ ×_S T`. -/
structure IsRelDivisor (g : ℕ) {T : Over S} {Z : Scheme.{0}} (i : Z ⟶ pullback 𝒳.π T.hom) :
    Prop where
  cartier : ∃ (M : (pullback 𝒳.π T.hom).Line) (σ : (pullback 𝒳.π T.hom).Raw),
    M.Reg σ ∧ (∀ x, IsRegular (σ x)) ∧ i.IsHypersurface σ
  flat : Flat (i ≫ pullback.snd 𝒳.π T.hom)
  finite : IsFinite (i ≫ pullback.snd 𝒳.π T.hom)
  degree (t : T.left) :
    (RingSh.free ((i ≫ pullback.snd 𝒳.π T.hom).fiber t).𝒪 Unit).h (k := T.left.residueField t)
      ((i ≫ pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t) 0 = g
  le_smoothLocus (z : Z) : (i ≫ pullback.fst 𝒳.π T.hom).base z ∈ smoothLocus 𝒳

/-- **D3.** The class of the line bundle `𝒪(Z)` of a relative divisor: the line bundle of its
`cartier` field, which does not depend on the choice (`pic_eq_of_isHypersurface`). -/
def divLine {g : ℕ} {T : Over S} {Z : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom}
    (hi : IsRelDivisor 𝒳 g i) : Lines 𝒳 T :=
  (pullback 𝒳.π T.hom).pic hi.cartier.choose

/-- The family `𝒪(D − D₀)` on `𝒳 ×_S T`, for a relative divisor `D` over `T` and a relative
divisor `D₀` over `S`. -/
def diffLine {g g₀ : ℕ} {T : Over S} {Z Z₀ : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom}
    {i₀ : Z₀ ⟶ pullback 𝒳.π (RelPic.over (SFT.base S)).hom} (hi : IsRelDivisor 𝒳 g i)
    (hi₀ : IsRelDivisor 𝒳 g₀ i₀) : Lines 𝒳 T :=
  divLine 𝒳 hi - specializeLine 𝒳 (toBaseOver T) (divLine 𝒳 hi₀)

/-- `𝒟 ⊆ 𝒳 ×_S H` is a universal relative divisor of degree `g`: `H` represents the functor of
relative divisors of degree `g` in `X′` (the scheme `Div^g_{X′/S}` of BLR §9.3), the pullback of
`𝒟` along `f : T → H` being the relative divisor that `f` classifies. -/
structure IsUniversalDivisor (g : ℕ) (H : SFT S) {Z : Scheme.{0}}
    (𝒟 : Z ⟶ pullback 𝒳.π (RelPic.over H).hom) : Prop where
  isRelDivisor : IsRelDivisor 𝒳 g 𝒟
  universal {T : Over S} {Z' : Scheme.{0}} (i : Z' ⟶ pullback 𝒳.π T.hom) :
    IsRelDivisor 𝒳 g i → ∃! f : T ⟶ RelPic.over H,
      ∃ e : Z' ≅ pullback 𝒟 (changeParam 𝒳 f), e.hom ≫ pullback.snd _ _ = i

/-- `h^i` of the family `L` on the fibre of `𝒳 ×_S T → T` at `t` is `n`, for one (equivalently
every) line bundle in the class. -/
def HasFibreH {T : Over S} (L : Lines 𝒳 T) (t : T.left) (i : ℤ) (n : ℕ) : Prop :=
  ∃ M : ((pullback.snd 𝒳.π T.hom).fiber t).Line,
    ((pullback.snd 𝒳.π T.hom).fiber t).pic M = ((pullback.snd 𝒳.π T.hom).fiberι t).picMap L ∧
      ModSh.h (k := T.left.residueField t) M.toMod
        ((pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t) i = n

/-- The family `L` is algebraically trivial on every geometric fibre over the point `t`. -/
def NeutralAt {T : Over S} (L : Lines 𝒳 T) (t : T.left) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] (i : Sp K ⟶ S) (x : Over.mk i ⟶ T),
    t ∈ Set.range x.left.base → PicCore.AlgTrivial (𝒳.baseChange i) (specializeLine 𝒳 x L)

end Charts

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (𝒳 : SFT (Spec (.of R)))

/-- A point of the smooth locus is a smooth point. -/
lemma smoothAt_of_mem_smoothLocus {S : Scheme.{0}} (𝒳 : SFT S) {x : 𝒳.X}
    (hx : x ∈ smoothLocus 𝒳) : 𝒳.π.SmoothAt x := by
  simp only [smoothLocus, TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨U, hU, hxU⟩ := hx
  exact ((U.ι ≫ 𝒳.π).smoothAt ⟨x, hxU⟩).of_open

/-- A relative divisor of degree `g` is a finite flat family of closed subschemes of rank `g`. -/
lemma IsRelDivisor.isFam {S : Scheme.{0}} {𝒳 : SFT S} {g : ℕ} {T : Over S} {Z : Scheme.{0}}
    {i : Z ⟶ pullback 𝒳.π T.hom} (hi : IsRelDivisor 𝒳 g i) : PointHilbert.IsFam 𝒳 g i where
  closed := by
    obtain ⟨M, σ, -, -, h⟩ := hi.cartier
    exact h.closed
  flat := hi.flat
  finite := hi.finite
  rank t := by
    have := hi.flat
    have := hi.finite
    exact (PointHilbert.finrank_eq_h _ t).trans (hi.degree t)

/-- A finite flat family of closed subschemes of rank `g` in the smooth locus is a relative divisor
of degree `g` if its ideal is locally generated by a non-zero-divisor. -/
lemma isRelDivisor_of_isCartier {S : Scheme.{0}} {𝒳 : SFT S} {g : ℕ} {T : Over S}
    (y : PointHilbert.Fam 𝒳 g T) (hc : y.1.IsCartier)
    (hy : Set.range (y.1.subschemeι ≫ pullback.fst 𝒳.π T.hom) ⊆ (smoothLocus 𝒳 : Set 𝒳.X)) :
    IsRelDivisor 𝒳 g y.1.subschemeι where
  cartier := by
    obtain ⟨M, σ, hM, hσ⟩ := hc.exists_line
    refine ⟨M, σ, hM, fun x ↦ ?_, ⟨inferInstance, fun x ↦ ?_⟩⟩
    · obtain ⟨a, ha, hx⟩ := hc.exists_stalk x
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
        ((hx.symm.trans (hσ x)).le (Ideal.mem_span_singleton_self a))
      refine isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff_right.mpr fun z hz ↦ ?_)
      refine (mul_right_mem_nonZeroDivisors_eq_zero_iff ha).mp ?_
      rw [← hc, mul_left_comm, hz, mul_zero]
    · rw [Scheme.IdealSheafData.ker_subschemeι]
      exact hσ x
  flat := y.2.flat
  finite := y.2.finite
  degree t := by
    have := y.2.flat
    have := y.2.finite
    exact (PointHilbert.finrank_eq_h _ t).symm.trans (y.2.rank t)
  le_smoothLocus z := hy ⟨z, rfl⟩

/-- **Standard result.** (Piece (b1) of `RelPic.exists_isOpenChart`.) Let `𝒳` be a projective
flat curve over a discrete valuation ring `R` with geometrically connected and geometrically
reduced fibres, smooth generic fibre and special fibre of dimension `1`. For every `g`, the
relative divisors of degree `g` in the smooth locus `X′` are represented by an `R`-scheme of
finite type `Div^g(X′/R)`.

BLR §9.3, pp. 253–254, for a faithfully flat projective curve with reduced connected geometric
fibres.

Proof. The Hilbert functor of closed subschemes finite and flat of degree `g` over the base is
represented by a separated `R`-scheme of finite type: it is glued from affine charts, over each of
which `g` fixed functions on an affine open of `𝒳` form a basis of the algebra of the family
(`PointHilbert.exists_hilbert`; `𝒳` is projective, so that any `g` points lie in an affine open).
The families contained in `X′` form an open subscheme, as the image of the closed set `Z ∖ X′_T`
under the finite map `Z → T` is closed (`PointHilbert.exists_hilbert_open`). On `X′` the relative
dimension is `1` (`PointHilbert.rdim_eq_one`), so these families are Cartier divisors by the
fibrewise criterion (BLR 8.2/6; `PointHilbert.isCartier`). -/
theorem exists_isUniversalDivisor [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π]
    [GeometricallyReduced 𝒳.π] [Smooth (genericFibre 𝒳).π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) (g : ℕ) :
    ∃ (H : SFT (Spec (.of R))) (Z : Scheme.{0}) (𝒟 : Z ⟶ pullback 𝒳.π (RelPic.over H).hom),
      IsUniversalDivisor 𝒳 g H 𝒟 := by
  obtain ⟨H, v, hc, hv, hu⟩ := PointHilbert.exists_universal_divisor 𝒳 hd (smoothLocus 𝒳)
    (fun x ↦ smoothAt_of_mem_smoothLocus 𝒳) g
  refine ⟨H, _, v.1.subschemeι, isRelDivisor_of_isCartier v hc hv, fun i hi ↦ ?_⟩
  simp only [← PointHilbert.pull_eq_toFam_iff v _ hi.isFam]
  refine hu _ ?_
  -- the family of `i` lies in the smooth locus
  have := hi.isFam.closed
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, hw⟩ : i.ker.subschemeι z ∈ Set.range i := by
    have h : i.ker.subschemeι z ∈ Set.range i.ker.subschemeι := ⟨z, rfl⟩
    rwa [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker,
      i.isClosedEmbedding.isClosed_range.closure_eq] at h
  have h := hi.le_smoothLocus w
  rw [Scheme.Hom.comp_apply] at h ⊢
  exact hw ▸ h

/-- Relative effective Cartier divisors are stable under base change: if `i : Z → 𝒳 ×_S U` is a
relative divisor of degree `g`, so is its pullback along `𝒳 ×_S T → 𝒳 ×_S U` for `T → U`. -/
theorem IsRelDivisor.of_isPullback {S : Scheme.{0}} {𝒳 : SFT S} {g : ℕ} {T U : Over S}
    {Z Z' : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π U.hom} (hi : IsRelDivisor 𝒳 g i) (f : T ⟶ U)
    {a : Z' ⟶ Z} {i' : Z' ⟶ pullback 𝒳.π T.hom} (sq : IsPullback a i' i (changeParam 𝒳 f)) :
    IsRelDivisor 𝒳 g i' := by
  have hf := hi.flat
  have hfin := hi.finite
  have sq' : IsPullback a (i' ≫ pullback.snd 𝒳.π T.hom) (i ≫ pullback.snd 𝒳.π U.hom) f.left :=
    sq.paste_vert (isPullback_changeParam 𝒳 f)
  refine ⟨?_, MorphismProperty.of_isPullback sq' hf, MorphismProperty.of_isPullback sq' hfin,
    fun t ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨M, σ, hM, hσ, h⟩ := hi.cartier
    exact ⟨_, _, hM.pull (changeParam 𝒳 f),
      CartierLifting.isRegular_rawMap (isPullback_changeParam 𝒳 f) hσ h, h.pull sq⟩
  · exact (CartierLifting.h_fiber_eq sq' t 0).trans (hi.degree _)
  · have := hi.le_smoothLocus (a z)
    have e : i' ≫ pullback.fst 𝒳.π T.hom = a ≫ i ≫ pullback.fst 𝒳.π U.hom := by
      rw [← changeParam_fst 𝒳 f, ← Category.assoc, ← sq.w, Category.assoc]
    rw [e]
    exact this

/-- **Relative divisors lift along Artinian thickenings** `Spec B₀ → Spec B` over `S`
(`CartierLifting.exists_lift`): every relative divisor of degree `n` over `B₀` is the restriction
of one over `B`. -/
theorem IsRelDivisor.exists_lift {S : Scheme.{0}} {𝒳 : SFT S} [IsProper 𝒳.π] [Flat 𝒳.π] {n : ℕ}
    {B B₀ : Type} [CommRing B] [CommRing B₀] [IsLocalRing B] [IsArtinianRing B] [Nontrivial B₀]
    (g : B →+* B₀) (hg : Function.Surjective g) (b : Spec (.of B) ⟶ S)
    {Z₀ : Scheme.{0}}
    {i₀ : Z₀ ⟶ pullback 𝒳.π (Over.mk (Spec.map (CommRingCat.ofHom g) ≫ b) : Over S).hom}
    (hi₀ : IsRelDivisor 𝒳 n i₀) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ pullback 𝒳.π (Over.mk b).hom) (c : Z₀ ⟶ Z), IsRelDivisor 𝒳 n i ∧
      IsPullback c i₀ i (changeParam 𝒳 (Over.homMk (Spec.map (CommRingCat.ofHom g)) :
        Over.mk (Spec.map (CommRingCat.ofHom g) ≫ b) ⟶ Over.mk b)) := by
  let γ : Over.mk (Spec.map (CommRingCat.ofHom g) ≫ b) ⟶ Over.mk b :=
    Over.homMk (Spec.map (CommRingCat.ofHom g))
  have sq : IsPullback (changeParam 𝒳 γ) (pullback.snd 𝒳.π (Spec.map (CommRingCat.ofHom g) ≫ b))
      (pullback.snd 𝒳.π b) (Spec.map (CommRingCat.ofHom g)) := isPullback_changeParam 𝒳 γ
  have hsurj : Surjective (Spec.map (CommRingCat.ofHom g)) := ArtinianLifting.surjective_specMap g
  have : Surjective (changeParam 𝒳 γ) := MorphismProperty.of_isPullback sq.flip hsurj
  have hnil : IsNilpotent (RingHom.ker g) := by
    obtain ⟨m, hm⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal B).mp ‹_›
    exact ⟨m, le_bot_iff.mp ((Ideal.pow_right_mono (IsLocalRing.le_maximalIdeal
      (RingHom.ker_ne_top g)) m).trans hm.le)⟩
  -- `Z₀` is a finite discrete space.
  have : IsLocalRing B₀ := IsLocalRing.of_surjective' g hg
  have : IsArtinianRing B₀ := hg.isArtinianRing
  have hsub : Subsingleton (Spec (.of B₀)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum B₀))
  let q₀ : Z₀ ⟶ Spec (.of B₀) := i₀ ≫ pullback.snd 𝒳.π (Spec.map (CommRingCat.ofHom g) ≫ b)
  have : IsFinite q₀ := hi₀.finite
  have : Flat q₀ := hi₀.flat
  let t₀ : Spec (.of B₀) := IsLocalRing.closedPoint B₀
  have huniv : q₀ ⁻¹' {t₀} = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim _ _
  have : Finite Z₀ := Set.finite_univ_iff.mp (huniv ▸ q₀.finite_preimage_singleton t₀)
  have : DiscreteTopology Z₀ := by
    have := q₀.isDiscrete_preimage_singleton t₀
    rw [huniv] at this
    exact isDiscrete_univ_iff.mp this
  obtain ⟨M₀, σ₀, hM₀, hσ₀, hZ₀⟩ := hi₀.cartier
  have := hZ₀.closed
  obtain ⟨L, σ, Z, i, c, hL, hσ, hZ, hfl, hc⟩ := CartierLifting.exists_lift g hg hnil sq hM₀ hσ₀ hZ₀
    fun z ↦ by simpa using i₀.isClosedEmbedding.isClosedMap {z} (isClosed_discrete _)
  have hcs : Surjective c := MorphismProperty.of_isPullback hc.flip ‹_›
  have := hZ.closed
  refine ⟨Z, i, c, ⟨⟨L, σ, hL, hσ, hZ⟩, hfl, ?_, fun t ↦ ?_, fun z ↦ ?_⟩, hc⟩
  · have : Finite Z := Finite.of_surjective c c.surjective
    let q : Z ⟶ Spec (.of B) := i ≫ pullback.snd 𝒳.π b
    have : LocallyQuasiFinite q := .of_finite_preimage_singleton q fun _ ↦ Set.toFinite _
    exact IsFinite.of_isProper_of_locallyQuasiFinite q
  · obtain ⟨t₀, rfl⟩ := hsurj.surj t
    exact (CartierLifting.h_fiber_eq (hc.paste_vert sq) t₀ 0).symm.trans (hi₀.degree t₀)
  · obtain ⟨z₀, rfl⟩ := c.surjective z
    have e : i₀ ≫ pullback.fst 𝒳.π (Spec.map (CommRingCat.ofHom g) ≫ b) =
        c ≫ i ≫ pullback.fst 𝒳.π b := by
      rw [← Category.assoc, hc.w, Category.assoc]
      congr 1
      exact (changeParam_fst 𝒳 γ).symm
    have := hi₀.le_smoothLocus z₀
    change (i₀ ≫ pullback.fst 𝒳.π (Spec.map (CommRingCat.ofHom g) ≫ b)) z₀ ∈ smoothLocus 𝒳 at this
    rw [e] at this
    exact this

/-- **Standard result.** (Piece (b2) of `RelPic.exists_isOpenChart`.) Under the hypotheses of
`RelPic.exists_isUniversalDivisor`, the scheme `Div^g(X′/R)` is smooth over `R`.

BLR §9.3, p. 254: étale locally on `X′`, `(X′/R)^{(g)}` is the `g`-th symmetric power of
`𝔸¹`, which is `𝔸^g` by the theorem on symmetric functions.
Searched Mathlib and openai/math: neither has symmetric powers of a scheme over a base.

Proof: symmetric powers are not needed. By the infinitesimal criterion
(`ArtinianLifting.smooth_of_artinian_lift`) and the universal property it is enough to lift a
relative divisor along a thickening `Spec B₀ → Spec B` of local Artinian schemes over `R`. It
consists of finitely many closed points; any lift of its local equations is a relative divisor over
`B` by the local criterion of flatness (`IsRelDivisor.exists_lift`). -/
theorem IsUniversalDivisor.smooth [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π]
    [GeometricallyReduced 𝒳.π] [Smooth (genericFibre 𝒳).π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) {g : ℕ} {H : SFT (Spec (.of R))}
    {Z : Scheme.{0}} {𝒟 : Z ⟶ pullback 𝒳.π (RelPic.over H).hom}
    (h𝒟 : IsUniversalDivisor 𝒳 g H 𝒟) : Smooth H.π := by
  have : IsProper 𝒳.π := IsProjective.isProper 𝒳.π
  have : CompactSpace H.X := inferInstance
  refine ArtinianLifting.smooth_of_artinian_lift H.π fun B B₀ _ _ _ _ _ g hg a b _ hab ↦ ?_
  -- `a` classifies a relative divisor over `B₀`; lift it to `B`.
  let T₀ : Over (Spec (.of R)) := Over.mk (Spec.map (CommRingCat.ofHom g) ≫ b)
  let T : Over (Spec (.of R)) := Over.mk b
  let γ : T₀ ⟶ T := Over.homMk (Spec.map (CommRingCat.ofHom g))
  let α : T₀ ⟶ RelPic.over H := Over.homMk a hab
  have sq₀ := IsPullback.of_hasPullback 𝒟 (changeParam 𝒳 α)
  have hi₀ := h𝒟.isRelDivisor.of_isPullback α sq₀
  obtain ⟨Z', i, c, hi, hc⟩ := hi₀.exists_lift g hg b
  obtain ⟨l, ⟨e, he⟩, -⟩ := h𝒟.universal i hi
  -- `γ ≫ l` and `α` classify the same divisor over `B₀`.
  have hl : γ ≫ l = α := by
    refine (h𝒟.universal _ hi₀).unique ?_ ⟨Iso.refl _, Category.id_comp _⟩
    have sq₁ : IsPullback (e.hom ≫ pullback.fst _ _) i 𝒟 (changeParam 𝒳 l) :=
      .of_iso (IsPullback.of_hasPullback 𝒟 (changeParam 𝒳 l)) e.symm (.refl _) (.refl _) (.refl _)
        (by simp) (by simp [← he]) (by simp) (by simp)
    have hcomp {U V W : Over (Spec (.of R))} (f : U ⟶ V) (f' : V ⟶ W) :
        changeParam 𝒳 f ≫ changeParam 𝒳 f' = changeParam 𝒳 (f ≫ f') :=
      pullback.hom_ext (by simp) (by simp)
    have sq₂ := hc.paste_horiz sq₁
    rw [hcomp γ l] at sq₂
    exact ⟨sq₂.isoPullback, sq₂.isoPullback_hom_snd⟩
  exact ⟨l.left, congrArg CommaMorphism.left hl, Over.w l⟩

/-- (Piece (b3) of `RelPic.exists_isOpenChart`.) Semicontinuity: for a
proper flat `𝒳` over a noetherian ring and a family of line bundles `L` on `𝒳 ×_R T`, the points
`t` of `T` with `h¹(𝒳_t, L_t) = 0` form an open set.

EGA III₂, 7.7.5 (I), states it for a noetherian `T`; for an arbitrary `T`,
`𝒳 ×_R T → T` is of finite presentation and `L` descends to a noetherian `T₀` locally
(EGA IV₃, 8.5.2 and 8.9.1).
Searched Mathlib and openai/math: openai/math's `ModSh.FiberDim.baseChange` treats constant fibre
dimension over a noetherian affine base; no semicontinuity statement. -/
theorem isOpen_hasFibreH_one_zero {R : Type} [CommRing R] [IsNoetherianRing R]
    (𝒳 : SFT (Spec (.of R))) [IsProper 𝒳.π] [Flat 𝒳.π] {T : Over (Spec (.of R))}
    (L : Lines 𝒳 T) : IsOpen {t : T.left | HasFibreH 𝒳 L t 1 0} :=
  isOpen_setOf_fibreH_zero 𝒳 L 1

/-- `HasFibreH` in terms of the pullback to the fibre of a line bundle in the class. -/
lemma HasFibreH.h_lineMap {S : Scheme.{0}} {𝒳 : SFT S} {T : Over S}
    {M : (pullback 𝒳.π T.hom).Line} {t : T.left} {i : ℤ} {n : ℕ}
    (h : HasFibreH 𝒳 ((pullback 𝒳.π T.hom).pic M) t i n) :
    ModSh.h (k := T.left.residueField t)
      (((pullback.snd 𝒳.π T.hom).fiberι t).lineMap M).toMod
      ((pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t) i = n := by
  obtain ⟨M', hM', hh⟩ := h
  obtain ⟨e⟩ := LineBundle.isomorphic_iff_equiv.mp
    (Scheme.pic_eq _ |>.mp (hM'.trans (Scheme.Hom.picMap_pic _ _)))
  rw [← e.h_eq, hh]

/-- A line bundle pulled back from the base is trivial on the fibres. -/
lemma picMap_fiberι_snd {S : Scheme.{0}} (𝒳 : SFT S) {T : Over S} (N : T.left.Pic) (t : T.left) :
    ((pullback.snd 𝒳.π T.hom).fiberι t).picMap ((pullback.snd 𝒳.π T.hom).picMap N) = 0 := by
  have h : (T.left.fromSpecResidueField t).picMap N = 0 :=
    HypersurfaceRigidity.pic_eq_zero_of_isLocalRing (A := T.left.residueField t) _
  rw [Scheme.Hom.picMap_picMap, show (pullback.snd 𝒳.π T.hom).fiberι t ≫ pullback.snd 𝒳.π T.hom =
    (pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t ≫ T.left.fromSpecResidueField t from
      pullback.condition, ← Scheme.Hom.picMap_picMap, h, map_zero]

/-- One half of `RelPic.IsRelDivisor.exists_iso_of_divLine_eq`: `D ⊆ D′`. -/
lemma IsRelDivisor.exists_fac_of_divLine_eq {R : Type} [CommRing R] [IsNoetherianRing R]
    (𝒳 : SFT (Spec (.of R))) [IsProper 𝒳.π] [Flat 𝒳.π] {g : ℕ} {T : Over (Spec (.of R))}
    {Z Z' : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom} {j : Z' ⟶ pullback 𝒳.π T.hom}
    (hi : IsRelDivisor 𝒳 g i) (hj : IsRelDivisor 𝒳 g j)
    (h0 : ∀ t, HasFibreH 𝒳 (divLine 𝒳 hi) t 0 1) (h1 : ∀ t, HasFibreH 𝒳 (divLine 𝒳 hi) t 1 0)
    (N : T.left.Pic) (hN : divLine 𝒳 hj = divLine 𝒳 hi + (pullback.snd 𝒳.π T.hom).picMap N) :
    ∃ b : Z ⟶ Z', b ≫ j = i := by
  obtain ⟨s, hs, hreg, his⟩ := hi.cartier.choose_spec
  obtain ⟨t, ht, -, hjt⟩ := hj.cartier.choose_spec
  have := hi.finite
  have := hi.flat
  exact HypersurfaceRigidity.exists_fac 𝒳.π T.hom hs hreg his ht hjt
    (fun x => (h0 x).h_lineMap) (fun x => (h1 x).h_lineMap) N hN

/-- (Piece (b3) of `RelPic.exists_isOpenChart`.) Cohomology and base change
where `h¹ = 0`: let `D, D′` be relative divisors of degree `g` over `T` with
`𝒪(D′) ≅ 𝒪(D) ⊗ f^* N` for a line bundle `N` on `T`, and suppose `h⁰(𝒪(D_t)) = 1` and
`h¹(𝒪(D_t)) = 0` on every fibre. Then `D = D′`.

Compare EGA III₂, 7.7.5 (II) and 7.7.10: `f_* 𝒪(D)` is a line bundle whose formation commutes with
base change, and the canonical sections of `𝒪(D)` and `𝒪(D′)` both generate it fibrewise.

Proof, for an arbitrary `T` and without noetherian approximation: `D ⊆ D′` may be checked over the
local rings `A` of `T`, where `N` is trivial. There the canonical section `𝒪 → 𝒪(D)` is onto on
global sections (`LocalBaseChange.surjective_H_zero`): its cokernel `𝒪_D(D)` is finite and flat
over `A`, and `RΓ(𝒳_A, 𝒪)` is the base change of `RΓ(𝒳, 𝒪)`, which has finite cohomology over the
noetherian ring `R`. So the canonical section of `𝒪(D′) ≅ 𝒪(D)` is a multiple of that of `𝒪(D)`
and vanishes on `D`. The other inclusion is the same statement with `D` and `D′` exchanged. -/
theorem IsRelDivisor.exists_iso_of_divLine_eq {R : Type} [CommRing R] [IsNoetherianRing R]
    (𝒳 : SFT (Spec (.of R))) [IsProper 𝒳.π] [Flat 𝒳.π] {g : ℕ} {T : Over (Spec (.of R))}
    {Z Z' : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom} {j : Z' ⟶ pullback 𝒳.π T.hom}
    (hi : IsRelDivisor 𝒳 g i) (hj : IsRelDivisor 𝒳 g j)
    (h0 : ∀ t, HasFibreH 𝒳 (divLine 𝒳 hi) t 0 1) (h1 : ∀ t, HasFibreH 𝒳 (divLine 𝒳 hi) t 1 0)
    (N : T.left.Pic) (hN : divLine 𝒳 hj = divLine 𝒳 hi + (pullback.snd 𝒳.π T.hom).picMap N) :
    ∃ e : Z ≅ Z', e.hom ≫ j = i := by
  obtain ⟨a, ha⟩ := hi.exists_fac_of_divLine_eq 𝒳 hj h0 h1 N hN
  have hfib (t : T.left) (n : ℤ) (m : ℕ) (h : HasFibreH 𝒳 (divLine 𝒳 hi) t n m) :
      HasFibreH 𝒳 (divLine 𝒳 hj) t n m := by
    obtain ⟨M, hM, hh⟩ := h
    exact ⟨M, by rw [hN, map_add, picMap_fiberι_snd, add_zero, hM], hh⟩
  obtain ⟨b, hb⟩ := hj.exists_fac_of_divLine_eq 𝒳 hi (fun t => hfib t _ _ (h0 t))
    (fun t => hfib t _ _ (h1 t)) (-N) (by rw [hN, map_neg, add_neg_cancel_right])
  have : IsClosedImmersion i := hi.cartier.choose_spec.choose_spec.2.2.closed
  have : IsClosedImmersion j := hj.cartier.choose_spec.choose_spec.2.2.closed
  exact ⟨⟨a, b, by rw [← cancel_mono i, Category.assoc, hb, ha, Category.id_comp],
    by rw [← cancel_mono j, Category.assoc, ha, hb, Category.id_comp]⟩, ha⟩

/-- Under the hypotheses of `RelPic.exists_isUniversalDivisor`, let `Z` be the zero scheme of a
section `σ` of a line bundle on `𝒳 ×_R T`. If all fibres of `Z → T` are finite, then `σ` is a
non-zero-divisor in every local ring and `Z` is finite and flat over `T`
(`Standard.FibrewiseCartier.isRegular_and_flat_of_locallyQuasiFinite`). -/
lemma isRegular_flat_finite_of_fibres [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π]
    [GeometricallyReduced 𝒳.π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    {T : Over (Spec (.of R))} {σ : (pullback 𝒳.π T.hom).Raw} {Z : Scheme.{0}}
    {i : Z ⟶ pullback 𝒳.π T.hom} (hi : i.IsHypersurface σ)
    (hfin : ∀ t, IsFinite ((i ≫ pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t)) :
    (∀ y, IsRegular (σ y)) ∧ Flat (i ≫ pullback.snd 𝒳.π T.hom) ∧
      IsFinite (i ≫ pullback.snd 𝒳.π T.hom) := by
  have := hi.closed
  have : IsProper 𝒳.π := IsProjective.isProper _
  have : IsProper (i ≫ pullback.snd 𝒳.π T.hom) := inferInstance
  -- two points of the special fibre, one a specialization of the other
  obtain ⟨w₀, w₁, hw⟩ : ∃ w₀ w₁ : (specialFibre 𝒳).X, w₀ < w₁ := by
    rw [← Order.krullDim_pos_iff, ← Scheme.topologicalKrullDim_eq, hd]
    exact zero_lt_one
  let j := pullback.fst 𝒳.π (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :=
    IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have hj : IsClosedImmersion j := inferInstance
  have hjπ (w : (specialFibre 𝒳).X) : 𝒳.π (j w) = IsLocalRing.closedPoint R :=
    (congr($(pullback.condition (f := 𝒳.π)
      (g := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) w)).trans
      (IsLocalRing.PrimeSpectrum.comap_residue R _)
  have : LocallyQuasiFinite (i ≫ pullback.snd 𝒳.π T.hom) :=
    locallyQuasiFinite_iff_isFinite_fiber.mpr hfin
  have key := Standard.FibrewiseCartier.isRegular_and_flat_of_locallyQuasiFinite
    (IsPullback.of_hasPullback 𝒳.π T.hom) (hw.le.map j.continuous)
    (fun e ↦ hw.ne' (hj.isClosedEmbedding.injective e)) (hjπ _) (hjπ _) hi
  exact ⟨key.1, key.2, .of_isProper_of_locallyQuasiFinite _⟩

/-- (Piece (b4) of `RelPic.exists_isOpenChart`.) Under the hypotheses of
`RelPic.exists_isUniversalDivisor`, let `σ` be a section of a line bundle `M` on `𝒳 ×_R T` with
zero scheme `i : Z → 𝒳 ×_R T`. The points `t` of `T` over which `Z_t` is finite and contained in
`X′` form an open set `V`, and over `V` the zero scheme is a relative divisor (of degree `g` if its
fibres over `V` have length `g`).

Openness: `Z → T` is proper, the points of `Z` isolated in their fibre form an open set
(EGA IV₃, 13.1.4), and the image of its complement and of `Z ∖ X′_T` is closed. Over `V`: `Z` is
finite, as it is proper with finite fibres. No point of a fibre `𝒳_t` is isolated, since the special
fibre has dimension `1` and the fibres are connected, and the fibres are reduced; so `σ_t` is a
non-zero-divisor where its zero scheme is finite. By the fibrewise criterion (The Stacks Project,
Lemma 31.19.9, Tag 062Y) `Z` is then a relative effective Cartier divisor, flat over `V`. The
lemmas are in `RelativeDivisorLocus.lean` and `FibrewiseCartier.lean`. -/
theorem exists_isRelDivisor_locus [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π]
    [GeometricallyReduced 𝒳.π] [Smooth (genericFibre 𝒳).π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) {T : Over (Spec (.of R))}
    (M : (pullback 𝒳.π T.hom).Line) (σ : (pullback 𝒳.π T.hom).Raw) (hM : M.Reg σ)
    {Z : Scheme.{0}} (i : Z ⟶ pullback 𝒳.π T.hom) (hi : i.IsHypersurface σ) :
    ∃ V : T.left.Opens, (∀ t, t ∈ V ↔
        IsFinite ((i ≫ pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t) ∧
          ∀ z, (i ≫ pullback.snd 𝒳.π T.hom).base z = t →
            (i ≫ pullback.fst 𝒳.π T.hom).base z ∈ smoothLocus 𝒳) ∧
      ∀ g : ℕ, (∀ t ∈ V, (RingSh.free ((i ≫ pullback.snd 𝒳.π T.hom).fiber t).𝒪 Unit).h
          (k := T.left.residueField t)
          ((i ≫ pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t) 0 = g) →
        IsRelDivisor 𝒳 g (pullback.snd i (changeParam 𝒳 (restrictToι T V))) := by
  have := hi.closed
  have : IsProper 𝒳.π := IsProjective.isProper _
  have : IsProper (i ≫ pullback.snd 𝒳.π T.hom) := inferInstance
  obtain ⟨V, hV⟩ := Standard.FibrewiseCartier.exists_opens_mem_iff (i ≫ pullback.snd 𝒳.π T.hom)
    ((i ≫ pullback.fst 𝒳.π T.hom) ⁻¹ᵁ smoothLocus 𝒳)
  refine ⟨V, hV, fun g hg ↦ ?_⟩
  -- the zero scheme over `V`
  let c := changeParam 𝒳 (restrictToι T V)
  have sqc := isPullback_changeParam 𝒳 (restrictToι T V)
  have sqi : IsPullback (pullback.fst i c) (pullback.snd i c) i c := .of_hasPullback i c
  have sq := sqi.paste_vert sqc
  have hσ := hi.pull sqi
  have hfin (t : (restrictTo T V).left) : IsFinite
      ((pullback.snd i c ≫ pullback.snd 𝒳.π (restrictTo T V).hom).fiberToSpecResidueField t) :=
    MorphismProperty.of_isPullback (isPullback_fiberToSpecResidueField_of_isPullback sq t)
      ((hV _).mp t.2).1
  have key := isRegular_flat_finite_of_fibres 𝒳 hd hσ hfin
  refine ⟨⟨_, _, hM.pull c, key.1, hσ⟩, key.2.1, key.2.2, fun t ↦ ?_,
    fun z ↦ ?_⟩
  · exact (Standard.FibrewiseCartier.h_fiber_of_isPullback sq t 0).trans (hg _ t.2)
  · have h : pullback.snd i c ≫ pullback.fst 𝒳.π (restrictTo T V).hom =
        pullback.fst i c ≫ i ≫ pullback.fst 𝒳.π T.hom := by
      rw [← changeParam_fst 𝒳 (restrictToι T V), ← sqi.w_assoc]
    rw [h]
    refine ((hV _).mp (pullback.snd 𝒳.π (restrictTo T V).hom (pullback.snd i c z)).2).2
      (pullback.fst i c z) ?_
    exact congr($(sq.w) z)

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- **Relative divisors lift from the special fibre.** Let `R` be strictly henselian and `H` a
smooth `R`-scheme that represents the relative divisors of degree `g` in `X′`. Then every relative
divisor of degree `g` over the residue field `κ` is the restriction of one over `R`: it is a
`κ`-point of `H`, which lifts to an `R`-point by Hensel's lemma (BLR 2.3/5; openai/math's
`Hensel.smooth_section`). -/
theorem IsUniversalDivisor.exists_lift_of_residueField [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] {g : ℕ} {H : SFT (Spec (.of R))} [Smooth H.π]
    {Z : Scheme.{0}} {𝒟 : Z ⟶ pullback 𝒳.π (RelPic.over H).hom} (h𝒟 : IsUniversalDivisor 𝒳 g H 𝒟)
    {Z₀ : Scheme.{0}} {i₀ : Z₀ ⟶ pullback 𝒳.π (Over.mk (SpecialFibre.closedPt R)).hom}
    (hi₀ : IsRelDivisor 𝒳 g i₀) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ pullback 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom)
      (c : Z₀ ⟶ Z), IsRelDivisor 𝒳 g i ∧
        IsPullback c i₀ i (changeParam 𝒳 (toBaseOver (Over.mk (SpecialFibre.closedPt R)))) := by
  have : StrictHenselian R := { toHenselianLocalRing := inferInstance, sepClosed := inferInstance }
  obtain ⟨a, ⟨e, he⟩, -⟩ := h𝒟.universal i₀ hi₀
  obtain ⟨s, hs, hsa⟩ := Hensel.smooth_section H.π a.left (Over.w a)
  let γ := toBaseOver (Over.mk (SpecialFibre.closedPt R))
  let b : RelPic.over (SFT.base (Spec (.of R))) ⟶ RelPic.over H := Over.homMk s hs
  have hb : γ ≫ b = a := by
    ext : 1
    exact hsa
  have sq := IsPullback.of_hasPullback 𝒟 (changeParam 𝒳 b)
  have sq₀ : IsPullback (e.hom ≫ pullback.fst _ _) i₀ 𝒟
      (changeParam 𝒳 γ ≫ changeParam 𝒳 b) := by
    rw [← PointHilbert.changeParam_comp, hb]
    exact .of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, reassoc_of% he]⟩ e rfl he
  refine ⟨_, pullback.snd 𝒟 (changeParam 𝒳 b),
    sq.lift (e.hom ≫ pullback.fst _ _) (i₀ ≫ changeParam 𝒳 γ)
      (sq₀.w.trans (Category.assoc _ _ _).symm), h𝒟.isRelDivisor.of_isPullback b sq, ?_⟩
  exact IsPullback.of_right ((sq.lift_fst ..).symm ▸ sq₀) (sq.lift_snd ..) sq

/-- **A non-special relative divisor on the special fibre.** If the special fibre of a flat
projective family over a local ring is a reduced connected curve over an algebraically closed field,
then there is a relative divisor of degree `g = h¹(𝒪_{X_s})` over the residue field, the zero scheme
of a section of a line bundle `L` with `h¹(L) = 0`. The divisor is that of
`NonspecialDivisor.exists_divisor` (compare BLR 9.3/4). -/
theorem exists_isRelDivisor_specialFibre [IsAlgClosed (IsLocalRing.ResidueField R)]
    [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) :
    ∃ (Z₀ : Scheme.{0}) (i₀ : Z₀ ⟶ pullback 𝒳.π (Over.mk (SpecialFibre.closedPt R)).hom)
      (L : (specialFibre 𝒳).X.Line) (σ : (specialFibre 𝒳).X.Raw),
      IsRelDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) i₀ ∧ L.Reg σ ∧ i₀.IsHypersurface σ ∧
        (∀ x, IsRegular (σ x)) ∧ L.toMod.h (specialFibre 𝒳).π 1 = 0 := by
  have hXpb : IsPullback (pullback.fst 𝒳.π (SpecialFibre.closedPt R)) (specialFibre 𝒳).π 𝒳.π
    (SpecialFibre.closedPt R) := IsPullback.of_hasPullback _ _
  have : IsProjective (specialFibre 𝒳).π :=
    inferInstanceAs (IsProjective (pullback.snd 𝒳.π (SpecialFibre.closedPt R)))
  have : IsProper (specialFibre 𝒳).π := IsProjective.isProper _
  have : IsReduced (specialFibre 𝒳).X :=
    GeometricallyReduced.geometrically_isReduced (SpecialFibre.closedPt R) _ _ hXpb
  have : ConnectedSpace (specialFibre 𝒳).X :=
    GeometricallyConnected.geometrically_connectedSpace (SpecialFibre.closedPt R) _ _ hXpb
  obtain ⟨Z₀, i₀, L, σ, hσ, hreg, hi, hfin, hsm, hdeg, h1⟩ :=
    NonspecialDivisor.exists_divisor (specialFibre 𝒳).π
      ((Scheme.topologicalKrullDim_eq _).symm.trans hd)
  have hfl : Flat (i₀ ≫ (specialFibre 𝒳).π) := inferInstance
  refine ⟨Z₀, i₀, L, σ, ⟨⟨L, σ, hσ, hreg, hi⟩, hfl, hfin, fun t ↦ ?_, fun z ↦ ?_⟩,
    hσ, hi, hreg, h1⟩
  · exact ((PointHilbert.finrank_eq_h (i₀ ≫ (specialFibre 𝒳).π) t).symm.trans
      (PointHilbert.finrank_eq_h_of_field _ t)).trans hdeg
  · obtain ⟨U, hU, hs⟩ := (SpecialFibre.smoothAt 𝒳.π hXpb (hsm z)).nhds
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨U, TopologicalSpace.Opens.mem_iSup.mpr ⟨hs, hU⟩⟩

/-- (Piece (b5) of `RelPic.exists_isOpenChart`.) Under the hypotheses of
`RelPic.exists_isOpenChart` (a strictly henselian `R`, and `h¹(𝒪_{X_s}) = Σ_v h¹(𝒪_{C_v})`), there
is a relative divisor `D₀` of degree `g = h¹(𝒪_{X_s})` over `R` with `h¹(𝒪(D₀)) = 0` on both
fibres.

Proof: the special fibre has an effective divisor of degree `g` in its smooth locus with `h¹ = 0`
(`RelPic.exists_isRelDivisor_specialFibre`, which doesn't need `hh`). It is a `κ`-point of the
smooth `R`-scheme `H` that represents the relative divisors of degree `g`
(`RelPic.exists_isUniversalDivisor`, `RelPic.IsUniversalDivisor.smooth`), so it lifts to `R` by
Hensel's lemma (BLR 2.3/5). On the generic fibre `h¹ = 0` by semicontinuity
(`RelPic.isOpen_hasFibreH_one_zero`). Compare BLR 9.3/4 and the proof of 9.3/5, pp. 255–257. -/
theorem exists_isRelDivisor_hasFibreH [HenselianLocalRing R]
    [IsAlgClosed (IsLocalRing.ResidueField R)] [IsProjective 𝒳.π] [Flat 𝒳.π]
    [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π] [Smooth (genericFibre 𝒳).π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) {V : Type} [Fintype V]
    {C : V → SmoothProjCurve (IsLocalRing.ResidueField R)} (ν : ∀ v, (C v).toSFT ⟶ specialFibre 𝒳)
    (hν : ReducedCurve.IsNormalization ν)
    (hh : ReducedCurve.h1 (specialFibre 𝒳) = ∑ v, ReducedCurve.h1 (C v).toSFT) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ pullback 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom)
      (hi : IsRelDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) i),
      ∀ t, HasFibreH 𝒳 (divLine 𝒳 hi) t 1 0 := by
  have : IsProper 𝒳.π := IsProjective.isProper 𝒳.π
  obtain ⟨Z₀, i₀, L, σ, hi₀, hσ, hiσ, hσr, h1⟩ := exists_isRelDivisor_specialFibre 𝒳 hd
  -- lift the divisor to `R`
  obtain ⟨H, Z', 𝒟, h𝒟⟩ := exists_isUniversalDivisor 𝒳 hd (ReducedCurve.h1 (specialFibre 𝒳))
  have := h𝒟.smooth 𝒳 hd
  obtain ⟨Z, i, c, hi, sq⟩ := h𝒟.exists_lift_of_residueField 𝒳 hi₀
  refine ⟨Z, i, hi, fun t ↦ ?_⟩
  -- the points with `h¹ = 0` form an open set, which contains the closed point
  have ht : t ⤳ IsLocalRing.closedPoint R :=
    (PrimeSpectrum.le_iff_specializes _ _).mp (IsLocalRing.le_maximalIdeal t.2.ne_top)
  refine ht.mem_open (isOpen_hasFibreH_one_zero 𝒳 (divLine 𝒳 hi)) ?_
  obtain ⟨τ, hτ, hτr, hiτ⟩ := hi.cartier.choose_spec
  let γ := toBaseOver (Over.mk (SpecialFibre.closedPt R))
  have hL : (specialFibre 𝒳).X.pic L = (changeParam 𝒳 γ).picMap (divLine 𝒳 hi) :=
    pic_eq_of_isHypersurface hσ (hτ.pull (changeParam 𝒳 γ)) hσr hiσ (hiτ.pull sq)
  have : IsProper (specialFibre 𝒳).π :=
    inferInstanceAs (IsProper (pullback.snd 𝒳.π (SpecialFibre.closedPt R)))
  have sqX : IsPullback (changeParam 𝒳 γ) (specialFibre 𝒳).π
      (pullback.snd 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom) (SpecialFibre.closedPt R) :=
    PointHilbert.isPullback_changeParam 𝒳 γ
  obtain ⟨N, hN, hh⟩ := SpecialFibre.h_fiber (X₀ := (specialFibre 𝒳).X)
    (π₀ := (specialFibre 𝒳).π) (t := IsLocalRing.closedPoint R)
    (pullback.snd 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom) sqX (divLine 𝒳 hi) rfl L hL 1
  exact ⟨N, hN, hh.trans h1⟩

section NeutralLocus

/-- The class of the line bundle of a relative divisor is compatible with base change. -/
private lemma specialize_divLine {S : Scheme.{0}} (𝒳 : SFT S) {T U : Over S} (f : T ⟶ U)
    {g g' : ℕ} {Z Z' : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π U.hom} {j : Z' ⟶ pullback 𝒳.π T.hom}
    (hi : IsRelDivisor 𝒳 g i) (hj : IsRelDivisor 𝒳 g' j) {b : Z' ⟶ Z}
    (sq : IsPullback b j i (changeParam 𝒳 f)) :
    specializeLine 𝒳 f (divLine 𝒳 hi) = divLine 𝒳 hj := by
  obtain ⟨σ, hσ, -, hiσ⟩ := hi.cartier.choose_spec
  obtain ⟨τ, hτ, hτr, hjτ⟩ := hj.cartier.choose_spec
  exact (pic_eq_of_isHypersurface hτ (hσ.pull (changeParam 𝒳 f)) hτr hjτ (hiσ.pull sq)).symm

private lemma specialize_diffLine {S : Scheme.{0}} (𝒳 : SFT S) {T U : Over S} (f : T ⟶ U)
    {g g' g₀ : ℕ} {Z Z' Z₀ : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π U.hom}
    {j : Z' ⟶ pullback 𝒳.π T.hom} {i₀ : Z₀ ⟶ pullback 𝒳.π (RelPic.over (SFT.base S)).hom}
    (hi : IsRelDivisor 𝒳 g i) (hj : IsRelDivisor 𝒳 g' j) (hi₀ : IsRelDivisor 𝒳 g₀ i₀)
    {b : Z' ⟶ Z} (sq : IsPullback b j i (changeParam 𝒳 f)) :
    specializeLine 𝒳 f (diffLine 𝒳 hi hi₀) = diffLine 𝒳 hj hi₀ := by
  rw [diffLine, map_sub, specialize_divLine 𝒳 f hi hj sq, specializeLine_specializeLine, diffLine]
  congr 3
  ext
  exact Over.w f

/-- At a geometric point whose fibre is an integral curve, the degree of the line bundle of a
relative divisor of degree `g` is `g`. -/
private lemma degree_specialize_divLine {S : Scheme.{0}} (𝒳 : SFT S) [IsProper 𝒳.π] {T : Over S}
    {g : ℕ} {Z : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom} (hi : IsRelDivisor 𝒳 g i) {K : Type}
    [Field K] {a : Sp K ⟶ S} (x : Over.mk a ⟶ T) [IsIntegral (𝒳.baseChange a).X]
    (hd : Order.krullDim (𝒳.baseChange a).X = 1) :
    Scheme.Pic.degree (X := (𝒳.baseChange a).X) (specializeLine 𝒳 x (divLine 𝒳 hi))
      (𝒳.baseChange a).π = g := by
  obtain ⟨σ, hσ, -, hiσ⟩ := hi.cartier.choose_spec
  have := hi.finite
  refine (Scheme.Pic.degree_pic _ _).trans ?_
  exact NeutralLocus.degree_of_isHypersurface (pullback.snd 𝒳.π T.hom) hσ hiσ x.left
    (hi.degree _) (isPullback_changeParam 𝒳 x) hd

/-- **The generic case of the neutral locus.** Over the generic point of `R` the geometric fibres
are smooth and connected, and `𝒪(D − D₀)` has degree `0`, so it is algebraically trivial. -/
private lemma algTrivial_diffLine_of_injective [IsProper 𝒳.π] [GeometricallyConnected 𝒳.π]
    [Smooth (genericFibre 𝒳).π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) {g : ℕ}
    {T : Over (Spec (.of R))} {Z Z₀ : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom}
    {i₀ : Z₀ ⟶ pullback 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom}
    (hi : IsRelDivisor 𝒳 g i) (hi₀ : IsRelDivisor 𝒳 g i₀) {K : Type} [Field K] [IsAlgClosed K]
    (φ : R →+* K) (hφ : Function.Injective φ) (x : Over.mk (Sp.map φ) ⟶ T) :
    PicCore.AlgTrivial (𝒳.baseChange (Sp.map φ)) (specializeLine 𝒳 x (diffLine 𝒳 hi hi₀)) := by
  let X := 𝒳.baseChange (Sp.map φ)
  let v : Sp K ⟶ Sp (FractionRing R) := Sp.map (IsFractionRing.lift (K := FractionRing R) hφ)
  have hv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) = Sp.map φ := by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext a
    exact IsFractionRing.lift_algebraMap hφ a
  have : Smooth X.π := by
    have sq := IsPullback.of_hasPullback 𝒳.π
      (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))))
    have sq' : IsPullback (pullback.fst 𝒳.π (Sp.map φ)) X.π 𝒳.π
        (v ≫ Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))) :=
      hv.symm ▸ IsPullback.of_hasPullback 𝒳.π (Sp.map φ)
    have sq'' := IsPullback.of_right (h₁₁ := sq.lift (pullback.fst 𝒳.π (Sp.map φ)) (X.π ≫ v)
      (sq'.w.trans (Category.assoc _ _ _).symm)) (by rw [sq.lift_fst]; exact sq')
      (sq.lift_snd ..) sq
    exact MorphismProperty.of_isPullback sq'' (inferInstanceAs (Smooth (genericFibre 𝒳).π))
  have : IsProper X.π := inferInstanceAs (IsProper (pullback.snd 𝒳.π (Sp.map φ)))
  have : ConnectedSpace X.X :=
    GeometricallyConnected.geometrically_connectedSpace (Sp.map φ) _ _
      (IsPullback.of_hasPullback 𝒳.π (Sp.map φ))
  have := X.π.isIntegral_of_smooth
  have hdX : Order.krullDim X.X ≤ 1 := by
    refine GenericFibreDimension.krullDim_fibre_le_one 𝒳.π ?_ φ
    rw [← Scheme.topologicalKrullDim_eq]
    exact hd.le
  refine NeutralLocus.algTrivial_of_degree_eq_zero hdX _ fun h1 ↦ ?_
  have h := degree_specialize_divLine 𝒳 hi x h1
  have h₀ := degree_specialize_divLine 𝒳 hi₀ (x ≫ toBaseOver T) h1
  rw [diffLine, map_sub, specializeLine_specializeLine]
  let deg := Scheme.Pic.degreeHom X.π hdX
  refine (map_sub deg _ _).trans ?_
  exact (congrArg₂ (· - ·) h h₀).trans (sub_self _)

/-- **Algebraic triviality descends** from an algebraically closed extension for line bundles on the
curves of `ReducedCurve.algTrivial_iff`: the degrees on the normalizations of the components do not
change under extension of the field. -/
private lemma _root_.SectionConjecture.ReducedCurve.algTrivial_of_baseChange {κ : Type} [Field κ]
    [IsAlgClosed κ] {X : SchFT κ} {V : Type} [Fintype V] {C : V → SmoothProjCurve κ}
    [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X] (hd : topologicalKrullDim X.X = 1)
    (ν : ∀ v, (C v).toSFT ⟶ X) (hν : ReducedCurve.IsNormalization ν)
    (hh : ReducedCurve.h1 X = ∑ v, ReducedCurve.h1 (C v).toSFT) {K : Type} [Field K]
    (i : Sp K ⟶ Sp κ) (p : X.X.Pic)
    (hp : PicCore.AlgTrivial (X.baseChange i) ((X.cart i).hom.picMap p)) :
    PicCore.AlgTrivial X p := by
  rw [ReducedCurve.algTrivial_iff hd ν hν hh]
  intro v
  let Y := (C v).toSFT
  obtain ⟨M, hM⟩ := Scheme.pic_surjective _ ((ν v).hom.picMap p)
  refine ⟨M, hM, ?_⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : κ →+* K, Sp.map σ = i := ⟨(Spec.preimage i).hom, Spec.map_preimage _⟩
  have : IsProper (Y.baseChange (Sp.map σ)).π :=
    inferInstanceAs (IsProper (pullback.snd Y.π (Sp.map σ)))
  have hdY : Order.krullDim (Y.baseChange (Sp.map σ)).X ≤ 1 := by
    rw [AlgTrivialDegree.krullDim_eq_of_isPullback (Y.cart (Sp.map σ)).pb,
      ← Scheme.topologicalKrullDim_eq]
    exact (C v).dim_eq_one.le
  have h := (hp.pull ((ν v).baseChange (Sp.map σ))).degree_eq_zero hdY
  have e : ((ν v).baseChange (Sp.map σ)).hom.picMap ((X.cart (Sp.map σ)).hom.picMap p) =
      (Y.baseChange (Sp.map σ)).X.pic ((Y.cart (Sp.map σ)).hom.lineMap M) := by
    rw [← Scheme.Hom.picMap_pic, hM, Scheme.Hom.picMap_picMap, Scheme.Hom.picMap_picMap,
      SFT.baseChange_cart]
  have := Y.π.noetherian_dom
  rw [e, Scheme.Pic.degree_pic, LineBundle.degree_baseChange (Y.cart (Sp.map σ)).pb,
    LineBundle.degree, sub_eq_zero, LineBundle.euler, LineBundle.euler, LineBundle.toMod_one] at h
  rw [h, (ModSh.freePi _ Unit).euler_eq Y.π, ModSh.euler_pi Y.π fun _ ↦ Y.X.𝒪.vb_self.fp]
  simp

/-- A geometric point of a base change `Y` of `A` to a field, and algebraic triviality there. -/
private lemma exists_point_baseLine {S : Scheme.{0}} {𝒳 : SFT S} {k K : Type} [Field k] [Field K]
    {u : Sp k ⟶ S} {X : SchFT k} (c : SFT.Cart u X 𝒳) {A : SFT S} {Y : SchFT k}
    (d : SFT.Cart u Y A) (Q : Lines 𝒳 (RelPic.over A)) (a : Sp K ⟶ Sp k)
    (x : Over.mk (a ≫ u) ⟶ RelPic.over A) :
    ∃ y : Over.mk a ⟶ PicCore.over Y, y.left ≫ d.hom = x.left ∧
      (PicCore.AlgTrivial (X.baseChange a) (PicCore.specializeLine X y (baseLine c d Q)) ↔
        PicCore.AlgTrivial (𝒳.baseChange (a ≫ u)) (specializeLine 𝒳 x Q)) := by
  let y : Over.mk a ⟶ PicCore.over Y :=
    Over.homMk (d.pb.lift x.left a (Over.w x)) (d.pb.lift_snd _ _ _)
  have hy : downMap u y ≫ cartParam d = x := by
    ext
    exact d.pb.lift_fst _ _ _
  refine ⟨y, d.pb.lift_fst _ _ _, ?_⟩
  rw [specialize_baseLine, hy]
  refine ⟨fun h ↦ ?_, fun h ↦ h.pull (promoteFiber c a)⟩
  have := h.pull (promoteFiberInv c a)
  rwa [promoteFiberInv_picMap] at this

/-- Every point of a scheme is the image of a geometric point. -/
private lemma exists_geometricPoint {Y : Scheme.{0}} (y : Y) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (x : Sp K ⟶ Y),
      x (IsLocalRing.closedPoint K) = y := by
  let K := AlgebraicClosure (Y.residueField y)
  refine ⟨K, inferInstance, inferInstance,
    Sp.map (algebraMap (Y.residueField y) K) ≫ Y.fromSpecResidueField y, ?_⟩
  exact Y.fromSpecResidueField_apply y _

/-- A geometric point of `Spec R` lies over the generic point or over the closed point. -/
private lemma geometricPoint_cases {K : Type} [Field K] (i : Sp K ⟶ Spec (.of R)) :
    (∃ φ : R →+* K, Function.Injective φ ∧ i = Sp.map φ ∧
      i (IsLocalRing.closedPoint K) ≠ IsLocalRing.closedPoint R) ∨
    ∃ a : Sp K ⟶ Sp (IsLocalRing.ResidueField R),
      i = a ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
  obtain ⟨φ, rfl⟩ : ∃ φ : R →+* K, Sp.map φ = i := ⟨(Spec.preimage i).hom, Spec.map_preimage _⟩
  by_cases h : RingHom.ker φ = ⊥
  · refine .inl ⟨φ, (RingHom.injective_iff_ker_eq_bot φ).mpr h, rfl, fun e ↦ ?_⟩
    have e' : (IsLocalRing.maximalIdeal K).comap φ = IsLocalRing.maximalIdeal R :=
      congrArg PrimeSpectrum.asIdeal e
    rw [IsLocalRing.maximalIdeal_eq_bot] at e'
    exact IsDiscreteValuationRing.not_a_field R (e'.symm.trans h)
  · have hm := IsLocalRing.eq_maximalIdeal
      ((RingHom.ker_isPrime φ).isMaximal h)
    refine .inr ⟨Sp.map (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) φ
      fun a ha ↦ (hm ▸ ha : a ∈ RingHom.ker φ)), ?_⟩
    refine Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _)
    ext a
    rfl

end NeutralLocus

/-- (Open neutral locus, for `RelPic.exists_isOpenChart`.) Under the hypotheses of
`RelPic.exists_isUniversalDivisor`, with an algebraically closed residue field and
`h¹(𝒪_{X_s}) = Σ_v h¹(𝒪_{C_v})` for the normalizations `ν_v : C_v → X_s` of the components, let
`D` be a relative divisor of degree `g` over `T` and `D₀` one over `R`. The points of `T` where
`𝒪(D − D₀)` is algebraically trivial on the geometric fibres form an open set.

Proof (after roed-math, #1937): over the generic point of `R` the degree is `0`, so `𝒪(D − D₀)` is
algebraically trivial on the smooth connected fibres. Over the closed point, `D` is the pullback of
the universal divisor along a map `T → H = Div^g(X′/R)` (`RelPic.exists_isUniversalDivisor`), so one
may take `T = H`, of finite type over `R`. On a connected component of `H_s` the family
`𝒪(D − D₀)` differs from a constant one by an algebraically trivial family, so it is neutral
at all points of the component or at none: algebraic triviality of the constant family does not
depend on the algebraically closed field, by the multidegree criterion
`ReducedCurve.algTrivial_iff`. So the non-neutral points form a closed subset of `H_s`, hence of
`H`. -/
theorem exists_neutralAt_locus [IsAlgClosed (IsLocalRing.ResidueField R)] [IsProjective 𝒳.π]
    [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π] [Smooth (genericFibre 𝒳).π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    {V : Type} [Fintype V] {C : V → SmoothProjCurve (IsLocalRing.ResidueField R)}
    (ν : ∀ v, (C v).toSFT ⟶ specialFibre 𝒳) (hν : ReducedCurve.IsNormalization ν)
    (hh : ReducedCurve.h1 (specialFibre 𝒳) = ∑ v, ReducedCurve.h1 (C v).toSFT) {g : ℕ}
    {T : Over (Spec (.of R))}
    {Z Z₀ : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom}
    {i₀ : Z₀ ⟶ pullback 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom}
    (hi : IsRelDivisor 𝒳 g i) (hi₀ : IsRelDivisor 𝒳 g i₀) :
    ∃ V : T.left.Opens, ∀ t, t ∈ V ↔ NeutralAt 𝒳 (diffLine 𝒳 hi hi₀) t := by
  have : IsProper 𝒳.π := IsProjective.isProper 𝒳.π
  -- `D` is the pullback of the universal relative divisor `𝒟` along a map `f : T → H`
  obtain ⟨H, Z', 𝒟, h𝒟⟩ := exists_isUniversalDivisor 𝒳 hd g
  obtain ⟨f, ⟨e, he⟩, -⟩ := h𝒟.universal i hi
  have hD := h𝒟.isRelDivisor
  let Q := diffLine 𝒳 hD hi₀
  have hQ : specializeLine 𝒳 f Q = diffLine 𝒳 hi hi₀ :=
    specialize_diffLine 𝒳 f hD hi hi₀ (b := e.hom ≫ pullback.fst _ _)
      (.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, reassoc_of% he]⟩ e rfl he)
  -- the special fibres `X` of `𝒳` and `Y` of `H`, and the family on `X × Y`
  let u : Sp (IsLocalRing.ResidueField R) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let X := specialFibre 𝒳
  let Y := H.baseChange u
  let F := baseLine (𝒳.cart u) (H.cart u) Q
  have hXpb : IsPullback (pullback.fst 𝒳.π u) X.π 𝒳.π u := IsPullback.of_hasPullback 𝒳.π u
  have : IsProper X.π := inferInstanceAs (IsProper (pullback.snd 𝒳.π u))
  have : IsReduced X.X := GeometricallyReduced.geometrically_isReduced u _ _ hXpb
  have : ConnectedSpace X.X := GeometricallyConnected.geometrically_connectedSpace u _ _ hXpb
  have : IsClosedImmersion u := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hj : IsClosedImmersion (H.cart u).hom :=
    inferInstanceAs (IsClosedImmersion (pullback.fst H.π u))
  -- the points of `Y` with an algebraically trivial geometric fibre form an open set
  let N : Set Y.X := {y | ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K)
    (a : Sp K ⟶ Sp (IsLocalRing.ResidueField R)) (x : Over.mk a ⟶ PicCore.over Y),
      x.left (IsLocalRing.closedPoint K) = y ∧
        PicCore.AlgTrivial (X.baseChange a) (PicCore.specializeLine X x F)}
  have key {y y' : Y.X} (hy : y ∈ N) (h : y' ∈ connectedComponent y) {K : Type} [Field K]
      [IsAlgClosed K] {a : Sp K ⟶ Sp (IsLocalRing.ResidueField R)}
      (x : Over.mk a ⟶ PicCore.over Y) (hx : x.left (IsLocalRing.closedPoint K) = y') :
      PicCore.AlgTrivial (X.baseChange a) (PicCore.specializeLine X x F) := by
    obtain ⟨K₁, _, _, a₁, x₁, rfl, h₁⟩ := hy
    subst hx
    exact NeutralLocus.algTrivial_specialize_of_mem_connectedComponent
      (fun i p ↦ ReducedCurve.algTrivial_of_baseChange hd ν hν hh i p) F x₁ x h h₁
  have hN : IsOpen N := by
    refine isOpen_iff_forall_mem_open.mpr fun y hy ↦ ⟨connectedComponent y, fun y' hy' ↦ ?_,
      NeutralLocus.isOpen_connectedComponent Y y, mem_connectedComponent⟩
    obtain ⟨K, _, _, x, hx⟩ := exists_geometricPoint y'
    exact ⟨K, _, ‹_›, x ≫ Y.π, Over.homMk x, hx, key hy hy' _ hx⟩
  let W : H.X.Opens := ⟨((H.cart u).hom '' Nᶜ)ᶜ,
    ((H.cart u).hom.isClosedEmbedding.isClosedMap _ hN.isClosed_compl).isOpen_compl⟩
  refine ⟨f.left ⁻¹ᵁ W, fun t ↦ ⟨fun ht K _ _ i' x hx ↦ ?_, fun ht ht' ↦ ?_⟩⟩
  · obtain ⟨w, rfl⟩ := hx
    obtain rfl := Subsingleton.elim (α := PrimeSpectrum K) w (IsLocalRing.closedPoint K)
    obtain ⟨φ, hφ, rfl, -⟩ | ⟨a, rfl⟩ := geometricPoint_cases i'
    · exact algTrivial_diffLine_of_injective 𝒳 hd hi hi₀ φ hφ x
    · obtain ⟨y, hy, h⟩ := exists_point_baseLine (𝒳.cart u) (H.cart u) Q a (x ≫ f)
      rw [← hQ, specializeLine_specializeLine]
      refine h.mp (key (y := y.left (IsLocalRing.closedPoint K)) ?_ mem_connectedComponent y rfl)
      by_contra hn
      exact ht ⟨_, hn, congrArg (fun q : Sp K ⟶ H.X ↦ q (IsLocalRing.closedPoint K)) hy⟩
  · obtain ⟨y, hy, hyt⟩ := ht'
    obtain ⟨K, _, _, x, hx⟩ := exists_geometricPoint t
    generalize hi' : x ≫ T.hom = i'
    let x' : Over.mk i' ⟶ T := Over.homMk x hi'
    have hx' := ht i' x' ⟨_, hx⟩
    obtain ⟨φ, hφ, -, hne⟩ | ⟨a, rfl⟩ := geometricPoint_cases i'
    · refine hne ?_
      have h₁ : T.hom t = H.π (f.left t) := congrArg (fun q : T.left ⟶ _ ↦ q t) (Over.w f).symm
      have h₂ : H.π ((H.cart u).hom y) = u (Y.π y) :=
        congrArg (fun q : Y.X ⟶ _ ↦ q y) (H.cart u).over
      rw [← hi']
      refine (congrArg T.hom hx).trans (h₁.trans ((congrArg H.π hyt.symm).trans (h₂.trans ?_)))
      rw [Subsingleton.elim (α := PrimeSpectrum _) (Y.π y) (IsLocalRing.closedPoint _)]
      exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
    · obtain ⟨z, hz, h⟩ := exists_point_baseLine (𝒳.cart u) (H.cart u) Q a (x' ≫ f)
      rw [← hQ, specializeLine_specializeLine] at hx'
      have hzy : z.left (IsLocalRing.closedPoint K) = y := by
        refine (H.cart u).hom.isClosedEmbedding.injective (Eq.trans ?_ hyt.symm)
        exact (congrArg (fun q : Sp K ⟶ H.X ↦ q (IsLocalRing.closedPoint K)) hz).trans
          (congrArg f.left hx)
      exact hy ⟨K, _, ‹_›, a, z, hzy, h.mpr hx'⟩

/-- `h^i` of a family on the fibres does not change under a change of parameter scheme: the
fibre of `𝒳 ×_S T′ → T′` at `t` is the base change of the fibre of `𝒳 ×_S T → T` at `f t` along
`κ(f t) → κ(t)`, and `h^i` does not change under an extension of the base field
(`ModSh.Map.IsBC.h_eq`). -/
theorem hasFibreH_specializeLine_iff {S : Scheme.{0}} (𝒳 : SFT S) {T T' : Over S} (f : T' ⟶ T)
    (L : Lines 𝒳 T) (t : T'.left) (i : ℤ) (n : ℕ) :
    HasFibreH 𝒳 (specializeLine 𝒳 f L) t i n ↔ HasFibreH 𝒳 L (f.left t) i n :=
  fibreH_specialize_iff 𝒳 f L t i n

/-- Let `D′` be a relative divisor over `T′` whose closed subscheme is the pullback, along
`f : T′ → T`, of the zero scheme `Z` of a section `σ` of a line bundle `M` on `𝒳 ×_S T`. Then
`𝒪(D′)` is the pullback of `M`: the pullback of `σ` also cuts out `D′`
(`SectionConjecture.pic_eq_of_isHypersurface`). -/
theorem divLine_eq_specializeLine {S : Scheme.{0}} (𝒳 : SFT S) {g : ℕ} {T T' : Over S}
    {Z Z' : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom} {M : (pullback 𝒳.π T.hom).Line}
    {σ : (pullback 𝒳.π T.hom).Raw} (hM : M.Reg σ) (hi : i.IsHypersurface σ) (f : T' ⟶ T)
    {i' : Z' ⟶ pullback 𝒳.π T'.hom} (hi' : IsRelDivisor 𝒳 g i')
    (e : Z' ≅ pullback i (changeParam 𝒳 f)) (he : e.hom ≫ pullback.snd _ _ = i') :
    divLine 𝒳 hi' = specializeLine 𝒳 f ((pullback 𝒳.π T.hom).pic M) := by
  obtain ⟨hM', hσ', hi''⟩ := hi'.cartier.choose_spec.choose_spec
  have sq : IsPullback (e.hom ≫ pullback.fst _ _) i' i (changeParam 𝒳 f) :=
    IsPullback.of_iso_pullback ⟨by rw [← he]; simp [pullback.condition]⟩ e rfl he
  exact pic_eq_of_isHypersurface hM' (hM.pull _) hσ' hi'' (hi.pull sq)

/-- `HasFibreH` can be computed on any fibre product: if `Y` is a fibre product of
`𝒳 ×_S T → T` and `Spec κ(t) → T`, then `h^i` of the family `L` on the fibre at `t` is `n`
exactly when the pullback of `L` to `Y` has a representative with `h^i = n` over `κ(t)`. -/
theorem hasFibreH_iff_of_isPullback {S : Scheme.{0}} (𝒳 : SFT S) {T : Over S} (L : Lines 𝒳 T)
    (t : T.left) (i : ℤ) (n : ℕ) {Y : Scheme.{0}} {q : Y ⟶ pullback 𝒳.π T.hom}
    {g : Y ⟶ Spec (T.left.residueField t)}
    (sq : IsPullback q g (pullback.snd 𝒳.π T.hom) (T.left.fromSpecResidueField t)) :
    HasFibreH 𝒳 L t i n ↔ ∃ M : Y.Line, Y.pic M = q.picMap L ∧
      ModSh.h (k := T.left.residueField t) M.toMod g i = n := by
  have fib : IsPullback ((pullback.snd 𝒳.π T.hom).fiberι t)
      ((pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t) (pullback.snd 𝒳.π T.hom)
      (T.left.fromSpecResidueField t) := IsPullback.of_hasPullback _ _
  have : QuasiSeparatedSpace ((pullback.snd 𝒳.π T.hom).fiber t) :=
    (quasiSeparatedSpace_of_quasiSeparated (pullback.snd (pullback.snd 𝒳.π T.hom)
      (T.left.fromSpecResidueField t)) : QuasiSeparatedSpace
        ↥(pullback (pullback.snd 𝒳.π T.hom) (T.left.fromSpecResidueField t)))
  have hh (M : ((pullback.snd 𝒳.π T.hom).fiber t).Line) :
      ModSh.h (k := T.left.residueField t) ((sq.isoIsPullback _ _ fib).hom.lineMap M).toMod g i =
      ModSh.h (k := T.left.residueField t) M.toMod
        ((pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t) i :=
    h_lineMap_eq_of_isIso _ (IsPullback.isoIsPullback_hom_snd ..) M i
  have hpic (M : ((pullback.snd 𝒳.π T.hom).fiber t).Line)
      (hM : ((pullback.snd 𝒳.π T.hom).fiber t).pic M =
        ((pullback.snd 𝒳.π T.hom).fiberι t).picMap L) :
      Y.pic ((sq.isoIsPullback _ _ fib).hom.lineMap M) = q.picMap L := by
    rw [← Scheme.Hom.picMap_pic, hM, Scheme.Hom.picMap_picMap, IsPullback.isoIsPullback_hom_fst]
  constructor
  · rintro ⟨M, hM, hn⟩
    exact ⟨_, hpic M hM, (hh M).trans hn⟩
  · rintro ⟨M', hM', hn⟩
    obtain ⟨M, hM⟩ := Scheme.pic_surjective _ (((pullback.snd 𝒳.π T.hom).fiberι t).picMap L)
    refine ⟨M, hM, ?_⟩
    obtain ⟨e⟩ := LineBundle.isomorphic_iff_equiv.mp
      (Scheme.pic_eq _ |>.mp ((hpic M hM).trans hM'.symm))
    rw [← hh, e.h_eq, hn]

/-- Let `q : T₁ → T` be an open immersion and `V ⊆ T₁` open. If the pullback to `V` of a family `M`
on `𝒳 ×_S T` is the line bundle of a relative divisor, so is its restriction to the image of `V` in
`T`. -/
lemma IsRelDivisor.exists_of_isOpenImmersion {S : Scheme.{0}} {𝒳 : SFT S} {g : ℕ} {T₁ T : Over S}
    (q : T₁ ⟶ T) [IsOpenImmersion q.left] (V : T₁.left.Opens) (M : Lines 𝒳 T) {Z : Scheme.{0}}
    {i : Z ⟶ pullback 𝒳.π (restrictTo T₁ V).hom} (hi : IsRelDivisor 𝒳 g i)
    (hM : divLine 𝒳 hi = specializeLine 𝒳 (restrictToι T₁ V) (specializeLine 𝒳 q M)) :
    ∃ (Z' : Scheme.{0}) (i' : Z' ⟶ pullback 𝒳.π (restrictTo T (q.left ''ᵁ V)).hom)
      (hi' : IsRelDivisor 𝒳 g i'),
        divLine 𝒳 hi' = specializeLine 𝒳 (restrictToι T (q.left ''ᵁ V)) M := by
  let ρ : restrictTo T (q.left ''ᵁ V) ⟶ restrictTo T₁ V :=
    Over.homMk (q.left.isoImage V).inv (by
      change _ ≫ V.ι ≫ T₁.hom = (q.left ''ᵁ V).ι ≫ T.hom
      rw [← Over.w q, Scheme.Hom.isoImage_inv_ι_assoc])
  have hρ : ρ ≫ restrictToι T₁ V ≫ q = restrictToι T (q.left ''ᵁ V) :=
    Over.OverMorphism.ext (Scheme.Hom.isoImage_inv_ι q.left V)
  have hi' := hi.of_isPullback ρ (IsPullback.of_hasPullback i (changeParam 𝒳 ρ))
  refine ⟨_, _, hi', ?_⟩
  have hc := hi.cartier.choose_spec.choose_spec
  rw [divLine_eq_specializeLine 𝒳 hc.1 hc.2.2 ρ hi' (Iso.refl _) (Category.id_comp _)]
  change specializeLine 𝒳 ρ (divLine 𝒳 hi) = _
  rw [hM, specializeLine_specializeLine, specializeLine_specializeLine, Category.assoc, hρ]

/-- `RelPic.exists_isRelDivisor_of_residueField` over `T = Spec B`, for `B` noetherian and a family
with `h¹ = 0` on every fibre. The section of `𝒪(D_x)` that cuts out `D_x` extends to `𝒳_B`, up to a
factor in `κ(x)ˣ` (`SectionSpreading.exists_reg_rawMap_eq`), and the zero scheme of the extension is
finite and flat of constant degree near `x`. -/
private lemma exists_isRelDivisor_of_residueField_affine [IsProjective 𝒳.π] [Flat 𝒳.π]
    [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) {g : ℕ} {B : Type} [CommRing B]
    [IsNoetherianRing B] (π : Sp B ⟶ Spec (.of R)) (M : Lines 𝒳 (Over.mk π)) (x : Sp B)
    {Z : Scheme.{0}}
    {i : Z ⟶ pullback 𝒳.π (Over.mk ((Sp B).fromSpecResidueField x ≫ π)).hom}
    (hi : IsRelDivisor 𝒳 g i)
    (hM : divLine 𝒳 hi = specializeLine 𝒳 (Over.homMk ((Sp B).fromSpecResidueField x) rfl :
      Over.mk ((Sp B).fromSpecResidueField x ≫ π) ⟶ Over.mk π) M)
    (h1 : ∀ t : Sp B, HasFibreH 𝒳 M t 1 0) :
    ∃ (V : (Sp B).Opens) (Z' : Scheme.{0})
      (i' : Z' ⟶ pullback 𝒳.π (restrictTo (Over.mk π) V).hom) (hi' : IsRelDivisor 𝒳 g i'),
        x ∈ V ∧ divLine 𝒳 hi' = specializeLine 𝒳 (restrictToι (Over.mk π) V) M := by
  have : IsProper 𝒳.π := IsProjective.isProper _
  obtain ⟨L, rfl⟩ := Scheme.pic_surjective _ M
  let Tx : Over (Spec (.of R)) := Over.mk ((Sp B).fromSpecResidueField x ≫ π)
  let p : Tx ⟶ Over.mk π := Over.homMk ((Sp B).fromSpecResidueField x) rfl
  let f : pullback 𝒳.π π ⟶ Sp B := pullback.snd 𝒳.π π
  have sqp : IsPullback (changeParam 𝒳 p) (pullback.snd 𝒳.π Tx.hom) f
      ((Sp B).fromSpecResidueField x) := isPullback_changeParam 𝒳 p
  -- the equation of `D_x`, as a section of the pullback of `L`
  obtain ⟨hs, -, his⟩ := hi.cartier.choose_spec.choose_spec
  obtain ⟨u, hu⟩ := (Scheme.pic_eq _).mp (hM.trans (Scheme.Hom.picMap_pic _ _))
  let w : (pullback 𝒳.π Tx.hom).Raw := u.val
  have hw (y) : IsUnit (w y) := (show IsUnit w from u.isUnit).map (Pi.evalRingHom _ y)
  have hs' : ((changeParam 𝒳 p).lineMap L).Reg (w * hi.cartier.choose_spec.choose) := by
    rw [← hu]
    exact LineBundle.reg_principalLine_mul.mpr hs
  -- up to a unit, it extends to a section `t` of `L`
  have : IsProper f := inferInstance
  have : Flat f := inferInstance
  have hres : Sp.map ((Sp B).ptRes x).toRingHom = (Sp B).fromSpecResidueField x :=
    Spec.map_preimage _
  obtain ⟨t, v, ht, hv, htv⟩ := SectionSpreading.exists_reg_rawMap_eq f L
    (fun q ↦ (h1 q).h_lineMap) (SectionSpreading.exists_mul_eq x) (hres.symm ▸ sqp) hs'
  have hinv {A : Type} [CommRing A] {a b c : A} (h : IsUnit (b * c)) :
      a = b * a * c * Ring.inverse (b * c) := by
    rw [mul_right_comm b, mul_right_comm, Ring.mul_inverse_cancel _ h, one_mul]
  have hix : i.IsHypersurface ((changeParam 𝒳 p).rawMap t) :=
    (his.of_mul_unit (t := (changeParam 𝒳 p).rawMap t) (u := fun y ↦ Ring.inverse (w y * v y))
      (fun y ↦ ((hw y).mul (hv y)).ringInverse) <| by
        funext y
        rw [htv]
        exact hinv ((hw y).mul (hv y)))
  -- the zero scheme `Z₁` of `t`, with fibre `D_x` at `x`
  obtain ⟨Z₁, i₁, hi₁⟩ := ht.exists_isHypersurface
  obtain ⟨b, sqb⟩ := hi₁.exists_pullback hix
  have := hi₁.closed
  have sqx : IsPullback b (i ≫ pullback.snd 𝒳.π Tx.hom) (i₁ ≫ f)
      ((Sp B).fromSpecResidueField x) := sqb.paste_vert sqp
  have : IsProper (i₁ ≫ f) := inferInstance
  obtain ⟨V₀, hV₀⟩ := Standard.FibrewiseCartier.exists_opens_mem_iff (i₁ ≫ f)
    ((i₁ ≫ pullback.fst 𝒳.π π) ⁻¹ᵁ smoothLocus 𝒳)
  have hx₀ : x ∈ V₀ := by
    refine (hV₀ x).mpr ⟨?_, fun z hz ↦ ?_⟩
    · have e : (i₁ ≫ f).fiberToSpecResidueField x =
          sqx.isoPullback.inv ≫ i ≫ pullback.snd 𝒳.π Tx.hom :=
        (sqx.isoPullback_inv_snd).symm
      rw [e]
      let a : Z ⟶ Spec ((Sp B).residueField x) := i ≫ pullback.snd 𝒳.π Tx.hom
      have : IsFinite a := hi.finite
      exact inferInstanceAs (IsFinite (sqx.isoPullback.inv ≫ a))
    · obtain ⟨z', rfl, -⟩ := Scheme.exists_preimage_of_isPullback sqx z
        (IsLocalRing.closedPoint ((Sp B).residueField x))
        (hz.trans ((Sp B).fromSpecResidueField_apply x _).symm)
      have h := hi.le_smoothLocus z'
      have e : i ≫ pullback.fst 𝒳.π Tx.hom = b ≫ i₁ ≫ pullback.fst 𝒳.π π := by
        rw [← changeParam_fst 𝒳 p, ← sqb.w_assoc]
        rfl
      rw [e] at h
      exact h
  -- over `V₀` it is finite and flat, so its degree is locally constant
  let T₀ := restrictTo (Over.mk π) V₀
  let c := changeParam 𝒳 (restrictToι (Over.mk π) V₀)
  have sq₀ : IsPullback (pullback.fst i₁ c) (pullback.snd i₁ c) i₁ c := .of_hasPullback i₁ c
  have sq₁ : IsPullback (pullback.fst i₁ c) (pullback.snd i₁ c ≫ pullback.snd 𝒳.π T₀.hom)
      (i₁ ≫ f) V₀.ι := sq₀.paste_vert (isPullback_changeParam 𝒳 (restrictToι (Over.mk π) V₀))
  let r := pullback.snd i₁ c ≫ pullback.snd 𝒳.π T₀.hom
  obtain ⟨-, hflat, hfin⟩ := isRegular_flat_finite_of_fibres 𝒳 hd (hi₁.pull sq₀)
    fun t ↦ MorphismProperty.of_isPullback (isPullback_fiberToSpecResidueField_of_isPullback sq₁ t)
      ((hV₀ _).mp t.2).1
  have : Flat r := hflat
  have : IsFinite r := hfin
  have : IsLocallyNoetherian T₀.left :=
    inferInstanceAs (IsLocallyNoetherian (V₀ : Scheme.{0}))
  have : LocallyOfFinitePresentation r :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hdeg (t : T₀.left) : r.finrank t = (RingSh.free ((i₁ ≫ f).fiber (V₀.ι t)).𝒪 Unit).h
      (k := (Sp B).residueField (V₀.ι t)) ((i₁ ≫ f).fiberToSpecResidueField (V₀.ι t)) 0 :=
    (PointHilbert.finrank_eq_h r t).trans
      (Standard.FibrewiseCartier.h_fiber_of_isPullback sq₁ t 0)
  have hdx : r.finrank ⟨x, hx₀⟩ = g := by
    let x' : Spec ((Sp B).residueField x) := IsLocalRing.closedPoint ((Sp B).residueField x)
    have h := (Standard.FibrewiseCartier.h_fiber_of_isPullback sqx x' 0).symm.trans (hi.degree x')
    rw [(Sp B).fromSpecResidueField_apply] at h
    exact (hdeg ⟨x, hx₀⟩).trans h
  let W : T₀.left.Opens := ⟨{t | r.finrank t = g}, r.isLocallyConstant_finrank.isOpen_fiber g⟩
  -- restrict to the open set `V` where the degree is `g`
  let V : (Sp B).Opens := V₀.ι ''ᵁ W
  have hV (t : V) : ∃ t₀ : T₀.left, r.finrank t₀ = g ∧ V₀.ι t₀ = V.ι t := t.2
  let c' := changeParam 𝒳 (restrictToι (Over.mk π) V)
  have sq₂ : IsPullback (pullback.fst i₁ c') (pullback.snd i₁ c') i₁ c' := .of_hasPullback i₁ c'
  have sq₃ : IsPullback (pullback.fst i₁ c')
      (pullback.snd i₁ c' ≫ pullback.snd 𝒳.π (restrictTo (Over.mk π) V).hom)
      (i₁ ≫ f) V.ι := sq₂.paste_vert (isPullback_changeParam 𝒳 (restrictToι (Over.mk π) V))
  have hV' (t : V) : V.ι t ∈ V₀ := by
    obtain ⟨t₀, -, e⟩ := hV t
    exact e ▸ t₀.2
  have key := isRegular_flat_finite_of_fibres 𝒳 hd (hi₁.pull sq₂)
    fun t ↦ MorphismProperty.of_isPullback (isPullback_fiberToSpecResidueField_of_isPullback sq₃ t)
      ((hV₀ _).mp (hV' t)).1
  have hrel : IsRelDivisor 𝒳 g (pullback.snd i₁ c') := by
    refine ⟨⟨_, _, ht.pull c', key.1, hi₁.pull sq₂⟩, key.2.1, key.2.2, fun t ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨t₀, h, e⟩ := hV t
      refine (Standard.FibrewiseCartier.h_fiber_of_isPullback sq₃ t 0).trans ?_
      rw [← e, ← hdeg, h]
    · have h : pullback.snd i₁ c' ≫ pullback.fst 𝒳.π (restrictTo (Over.mk π) V).hom =
          pullback.fst i₁ c' ≫ i₁ ≫ pullback.fst 𝒳.π π := by
        rw [← changeParam_fst 𝒳 (restrictToι (Over.mk π) V), ← sq₂.w_assoc]
        rfl
      rw [h]
      exact ((hV₀ _).mp (hV' _)).2 (pullback.fst i₁ c' z) congr($(sq₃.w) z)
  exact ⟨V, _, _, hrel, ⟨⟨x, hx₀⟩, hdx, rfl⟩,
    divLine_eq_specializeLine 𝒳 ht hi₁ _ hrel (Iso.refl _) (Category.id_comp _)⟩

/-- Under the hypotheses of `RelPic.exists_isUniversalDivisor`, the pullback of a relative divisor
`D` of degree `g` over `T₀` along `a : T → T₀` is a relative divisor of degree `g` over `T` (here
over the open subscheme `⊤` of `T`). Its fibres are base changes of those of `D`, so they are
finite, of length `g` and contained in `X′`: the open set of `RelPic.exists_isRelDivisor_locus` is
all of `T`. -/
theorem IsRelDivisor.restrictTo_top [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π]
    [GeometricallyReduced 𝒳.π] [Smooth (genericFibre 𝒳).π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) {g : ℕ} {T₀ T : Over (Spec (.of R))}
    {Z : Scheme.{0}} {D : Z ⟶ pullback 𝒳.π T₀.hom} (hD : IsRelDivisor 𝒳 g D) (a : T ⟶ T₀) :
    IsRelDivisor 𝒳 g (pullback.snd (pullback.snd D (changeParam 𝒳 a))
      (changeParam 𝒳 (restrictToι T ⊤))) := by
  obtain ⟨M, σ, hM, -, hσ⟩ := hD.cartier
  have sq := (IsPullback.of_hasPullback D (changeParam 𝒳 a)).paste_vert
    (isPullback_changeParam 𝒳 a)
  obtain ⟨V, hV, hrel⟩ := exists_isRelDivisor_locus 𝒳 hd ((changeParam 𝒳 a).lineMap M)
    ((changeParam 𝒳 a).rawMap σ) (hM.pull _) (pullback.snd D (changeParam 𝒳 a))
    (hσ.pull (IsPullback.of_hasPullback D (changeParam 𝒳 a)))
  have := hD.finite
  have hfin : IsFinite (pullback.snd D (changeParam 𝒳 a) ≫ pullback.snd 𝒳.π T.hom) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback sq this
  have hfst : pullback.snd D (changeParam 𝒳 a) ≫ pullback.fst 𝒳.π T.hom =
      pullback.fst D (changeParam 𝒳 a) ≫ D ≫ pullback.fst 𝒳.π T₀.hom := by
    rw [← changeParam_fst 𝒳 a, ← Category.assoc, ← pullback.condition, Category.assoc]
  obtain rfl : V = ⊤ := by
    refine eq_top_iff.mpr fun t _ ↦ (hV t).mpr ⟨?_, fun z _ ↦ ?_⟩
    · exact (inferInstance : IsFinite (pullback.snd
        (pullback.snd D (changeParam 𝒳 a) ≫ pullback.snd 𝒳.π T.hom)
        (T.left.fromSpecResidueField t)))
    · rw [hfst]
      exact hD.le_smoothLocus _
  refine hrel g fun t _ ↦ ?_
  obtain ⟨q, fsq⟩ : ∃ q, IsPullback q
      ((pullback.snd D (changeParam 𝒳 a) ≫ pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t)
      ((D ≫ pullback.snd 𝒳.π T₀.hom).fiberToSpecResidueField (a.left t))
      (Spec.map (a.left.residueFieldMap t)) :=
    ⟨_, isPullback_fiberToSpecResidueField_of_isPullback sq t⟩
  rw [← (ModSh.pbFree Unit q).h_eq]
  exact (ModSh.h_pb fsq (RingSh.qc_free _ Unit) 0).trans (hD.degree (a.left t))

/-- If `𝒳` is proper over the discrete valuation ring `R` and its special fibre has dimension `1`,
every fibre of `𝒳` over a field point `Spec k → Spec R` has dimension at most `1`
(`GenericFibreDimension.krullDim_fibre_le_one`). -/
theorem krullDim_le_one_of_isPullback [IsProper 𝒳.π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) {k : Type} [Field k] {Y : Scheme.{0}}
    {q : Y ⟶ 𝒳.X} {g : Y ⟶ Sp k} {y : Sp k ⟶ Spec (.of R)} (sq : IsPullback q g 𝒳.π y) :
    Order.krullDim Y ≤ 1 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R →+* k, Sp.map ψ = y := ⟨(Spec.preimage y).hom, Spec.map_preimage y⟩
  have h : Order.krullDim ↥(pullback 𝒳.π y) ≤ 1 := by
    rw [← hψ]
    refine GenericFibreDimension.krullDim_fibre_le_one 𝒳.π ?_ ψ
    rw [← Scheme.topologicalKrullDim_eq]
    exact hd.le
  rw [← Scheme.topologicalKrullDim_eq,
    sq.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    Scheme.topologicalKrullDim_eq]
  exact h

/-- Let `𝒳` be a proper flat curve over the discrete valuation ring `R` with geometrically
connected and geometrically reduced fibres, algebraically closed residue field and special fibre of
dimension `1`. Then `χ(𝒪) = 1 − g`, `g = h¹(𝒪_{X_s})`, on every fibre of `𝒳` over a field point
`Spec k → Spec R`. The fibre is a base change of the special or of the generic fibre
(`RelPic.exists_eq_sp_map_comp_residue_or_fractionRing`), along which `χ` does not change
(`ModSh.euler_pb`); the two have the same `χ(𝒪)` (`Standard.EulerSpecialFibre.euler_eq`), and
`χ(𝒪_{X_s}) = 1 − g` (`ReducedCurve.euler_eq_one_sub_h1`). -/
theorem euler_free_eq_of_isPullback [IsAlgClosed (IsLocalRing.ResidueField R)] [IsProper 𝒳.π]
    [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) {k : Type} [Field k] {Y : Scheme.{0}}
    {q : Y ⟶ 𝒳.X} {g : Y ⟶ Sp k} {y : Sp k ⟶ Spec (.of R)} (sq : IsPullback q g 𝒳.π y) :
    (RingSh.free Y.𝒪 Unit).euler g = 1 - (ReducedCurve.h1 (specialFibre 𝒳) : ℤ) := by
  have key {K : Type} [Field K] (B : Sp K ⟶ Spec (.of R)) (ψ : K →+* k)
      (hy : y = Sp.map ψ ≫ B) :
      (RingSh.free Y.𝒪 Unit).euler g =
        (RingSh.free (𝒳.baseChange B).X.𝒪 Unit).euler (𝒳.baseChange B).π := by
    have : QuasiSeparatedSpace (𝒳.baseChange B).X :=
      quasiSeparatedSpace_of_quasiSeparated (𝒳.baseChange B).π
    exact ((ModSh.pbFree Unit _).euler_eq g).symm.trans
      (ModSh.euler_pb (isPullback_baseChange_of_isPullback 𝒳 sq B ψ hy) (RingSh.qc_free _ Unit))
  have : IsProper (specialFibre 𝒳).π := by dsimp [specialFibre, SFT.baseChange]; infer_instance
  have : IsReduced (specialFibre 𝒳).X :=
    GeometricallyReduced.geometrically_isReduced (f := 𝒳.π) _ _ _ (.of_hasPullback _ _)
  have : ConnectedSpace (specialFibre 𝒳).X :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have hs := ReducedCurve.euler_eq_one_sub_h1 (X := specialFibre 𝒳) hd
  rcases exists_eq_sp_map_comp_residue_or_fractionRing y with ⟨ψ, hy⟩ | ⟨ψ, hy⟩
  · rw [key _ ψ hy]
    exact hs
  · rw [key _ ψ hy, ← Standard.EulerSpecialFibre.euler_eq 𝒳 (IsLocalRing.residue R)
      IsLocalRing.ker_residue]
    exact hs

/-- (Riemann–Roch on the fibres, for `RelPic.exists_isOpenChart_of_isUniversalDivisor`.) Under
the hypotheses of `RelPic.exists_isUniversalDivisor`, with an algebraically closed residue field,
let `D` be a relative divisor of degree `g = h¹(𝒪_{X_s})` over `T`, and `t` a point of `T` with
`h¹(𝒪(D_t)) = 0` on the fibre `X_t`. Then `h⁰(𝒪(D_t)) = 1`.

The fibre `X_t` is a proper curve over `κ(t)`, and `D_t` is an effective Cartier divisor of length
`g` on it. By the Riemann–Roch theorem on `X_t` (Q. Liu, *Algebraic Geometry and Arithmetic
Curves*, Oxford 2002, Theorem 7.3.17), `χ(𝒪(D_t)) = g + χ(𝒪_{X_t})`. The Euler characteristic of
`𝒪` is the same on all fibres of the proper flat `𝒳` and does not change under extension of the
base field (R. Hartshorne, *Algebraic Geometry*, Springer GTM 52, 1977, III, Theorem 9.9), and
`χ(𝒪_{X_s}) = 1 − g` as `h⁰(𝒪_{X_s}) = 1`. So `χ(𝒪(D_t)) = 1`, and `χ = h⁰ − h¹` on a curve.

Proof: from `RelPic.IsRelDivisor.restrictTo_top` (over `Spec κ(t)`: `D_t` is cut out by a
non-zero-divisor), openai/math's `Scheme.Hom.IsHypersurface.degree_eq_euler` (Riemann–Roch) and
`ModSh.euler_dim_one`, `RelPic.euler_free_eq_of_isPullback` (`χ(𝒪_{X_t}) = 1 − g`) and
`RelPic.krullDim_le_one_of_isPullback` (`dim X_t ≤ 1`). -/
theorem IsRelDivisor.hasFibreH_zero_one [IsAlgClosed (IsLocalRing.ResidueField R)]
    [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    [Smooth (genericFibre 𝒳).π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    {T : Over (Spec (.of R))} {Z : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π T.hom}
    (hi : IsRelDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) i) {t : T.left}
    (h1 : HasFibreH 𝒳 (divLine 𝒳 hi) t 1 0) : HasFibreH 𝒳 (divLine 𝒳 hi) t 0 1 := by
  have : IsProper 𝒳.π := IsProjective.isProper _
  -- The point `t` as a parameter scheme `Spec κ(t)`, with fibre `X_t = 𝒳 ×_R κ(t)`.
  let T' : Over (Spec (.of R)) := Over.mk (T.left.fromSpecResidueField t ≫ T.hom)
  let a : T' ⟶ T := Over.homMk (T.left.fromSpecResidueField t) rfl
  let b : restrictTo T' ⊤ ⟶ T := restrictToι T' ⊤ ≫ a
  let g : pullback 𝒳.π (restrictTo T' ⊤).hom ⟶ Sp (T.left.residueField t) :=
    pullback.snd 𝒳.π (restrictTo T' ⊤).hom ≫ (⊤ : T'.left.Opens).ι
  have sqT : IsPullback (changeParam 𝒳 b) g (pullback.snd 𝒳.π T.hom)
      (T.left.fromSpecResidueField t) :=
    (isPullback_changeParam 𝒳 b).of_iso (Iso.refl _) (Iso.refl _) (Scheme.topIso _)
      (Iso.refl _) (by simp) (by simp [g]) (by simp) (by simp [b, a])
  have sqR := sqT.paste_horiz (IsPullback.of_hasPullback 𝒳.π T.hom)
  have hdim := krullDim_le_one_of_isPullback 𝒳 hd sqR
  have : IsProper g := MorphismProperty.of_isPullback sqR inferInstance
  have := g.noetherian_dom
  -- The divisor `D_t ⊆ X_t`, cut out by a regular section.
  have hD := IsRelDivisor.restrictTo_top 𝒳 hd hi a
  obtain ⟨hM, hσ, hiD⟩ := hD.cartier.choose_spec.choose_spec
  have hcls : (pullback 𝒳.π (restrictTo T' ⊤).hom).pic hD.cartier.choose =
      (changeParam 𝒳 b).picMap (divLine 𝒳 hi) := by
    obtain ⟨hM₀, -, hi₀⟩ := hi.cartier.choose_spec.choose_spec
    change divLine 𝒳 hD = specializeLine 𝒳 b (divLine 𝒳 hi)
    rw [divLine_eq_specializeLine 𝒳 (hM₀.pull _)
      (hi₀.pull (IsPullback.of_hasPullback i (changeParam 𝒳 a))) (restrictToι T' ⊤) hD
      (Iso.refl _) (Category.id_comp _), ← specializeLine_specializeLine]
    rfl
  -- `χ(𝒪_{D_t}) = g`.
  have sZ : IsPullback (pullback.fst _ _ ≫ pullback.fst i (changeParam 𝒳 a))
      (pullback.snd (pullback.snd i (changeParam 𝒳 a)) (changeParam 𝒳 (restrictToι T' ⊤)) ≫ g)
      (i ≫ pullback.snd 𝒳.π T.hom) (T.left.fromSpecResidueField t) := by
    have s := (IsPullback.of_hasPullback (pullback.snd i (changeParam 𝒳 a))
      (changeParam 𝒳 (restrictToι T' ⊤))).paste_horiz
        (IsPullback.of_hasPullback i (changeParam 𝒳 a))
    rw [← changeParam_comp] at s
    exact s.paste_vert sqT
  have hZ : LineBundle.euler 1
      (pullback.snd (pullback.snd i (changeParam 𝒳 a)) (changeParam 𝒳 (restrictToι T' ⊤)) ≫ g) =
      (ReducedCurve.h1 (specialFibre 𝒳) : ℤ) := by
    have := hiD.closed
    have := (pullback.snd (pullback.snd i (changeParam 𝒳 a))
      (changeParam 𝒳 (restrictToι T' ⊤)) ≫ g).noetherian_dom
    have hdZ := hiD.krullDim_le hσ (n := 0) (by simpa using hdim)
    have := hi.finite
    have fsq : IsPullback ((i ≫ pullback.snd 𝒳.π T.hom).fiberι t)
        ((i ≫ pullback.snd 𝒳.π T.hom).fiberToSpecResidueField t) (i ≫ pullback.snd 𝒳.π T.hom)
        (T.left.fromSpecResidueField t) := IsPullback.of_hasPullback _ _
    rw [LineBundle.euler, LineBundle.toMod_one, ModSh.euler_dim_zero _ _ hdZ, ← hi.degree t,
      ← h_free_eq_of_isPullback sZ fsq 0, (ModSh.freePi _ Unit).h_eq,
      ModSh.h_pi _ fun _ ↦ (RingSh.vb_self _).fp]
    simp
  -- `χ(𝒪_{X_t}) = 1 - g`.
  have hX : LineBundle.euler (1 : (pullback 𝒳.π (restrictTo T' ⊤).hom).Line) g =
      1 - (ReducedCurve.h1 (specialFibre 𝒳) : ℤ) := by
    rw [LineBundle.euler, LineBundle.toMod_one, ← euler_free_eq_of_isPullback 𝒳 hd sqR,
      (ModSh.freePi _ Unit).euler_eq g, ModSh.euler_pi g fun _ ↦ (RingSh.vb_self _).fp]
    simp
  rw [hasFibreH_iff_of_isPullback 𝒳 _ t 1 0 sqT] at h1
  rw [hasFibreH_iff_of_isPullback 𝒳 _ t 0 1 sqT]
  obtain ⟨M₁, hM₁, h10⟩ := h1
  obtain ⟨e⟩ := LineBundle.isomorphic_iff_equiv.mp
    (Scheme.pic_eq _ |>.mp (hM₁.trans hcls.symm))
  refine ⟨hD.cartier.choose, hcls, ?_⟩
  have h11 : ModSh.h (hD.cartier.choose).toMod g 1 = 0 := by
    rw [← e.h_eq, h10]
  have hdeg := hiD.degree_eq_euler hM hσ g hdim
  rw [LineBundle.degree, hZ, hX, LineBundle.euler, ModSh.euler_dim_one g _ hdim, h11] at hdeg
  omega

/-- **Uniqueness of the classifying map** (BLR 9.3/5, p. 256). Let `b, b' : T → H` be maps whose
divisors have `h¹ = 0` on every fibre (for `b`), and whose families `𝒪(D − D₀)` differ by a class
from `T`. Then `b = b'`: by Riemann–Roch (`RelPic.IsRelDivisor.hasFibreH_zero_one`) the divisor
of `b` has `h⁰ = 1` on the fibres, so the two divisors are isomorphic
(`RelPic.IsRelDivisor.exists_iso_of_divLine_eq`), and the universality of `𝒟` identifies the maps.
-/
theorem eq_of_diffLine_eq_add_twist [IsAlgClosed (IsLocalRing.ResidueField R)]
    [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    [Smooth (genericFibre 𝒳).π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    {H : SFT (Spec (.of R))} {Z Z₀ : Scheme.{0}} {𝒟 : Z ⟶ pullback 𝒳.π (RelPic.over H).hom}
    (h𝒟 : IsUniversalDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) H 𝒟)
    {i₀ : Z₀ ⟶ pullback 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom}
    (hi₀ : IsRelDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) i₀)
    {T : Over (Spec (.of R))} {b b' : T ⟶ RelPic.over H}
    (hb : ∀ t, HasFibreH 𝒳 (divLine 𝒳 h𝒟.isRelDivisor) (b.left t) 1 0) {N₀ : T.left.Pic}
    (h : specializeLine 𝒳 b' (diffLine 𝒳 h𝒟.isRelDivisor hi₀) =
      specializeLine 𝒳 b (diffLine 𝒳 h𝒟.isRelDivisor hi₀) + twist 𝒳 N₀) : b = b' := by
  have : IsProper 𝒳.π := IsProjective.isProper _
  have hc := h𝒟.isRelDivisor.cartier.choose_spec.choose_spec
  set E := diffLine 𝒳 h𝒟.isRelDivisor hi₀ with hE
  have hE' {T' : Over (Spec (.of R))} (b : T' ⟶ RelPic.over H) :
      specializeLine 𝒳 b E = specializeLine 𝒳 b (divLine 𝒳 h𝒟.isRelDivisor) -
        specializeLine 𝒳 (toBaseOver T') (divLine 𝒳 hi₀) := by
    rw [hE, diffLine, map_sub, specializeLine_specializeLine,
      show b ≫ toBaseOver (RelPic.over H) = toBaseOver T' by ext; simpa using Over.w b]
  set ι := restrictToι T ⊤ with hι
  have key : ι ≫ b = ι ≫ b' := by
    have hN₀ := congrArg (specializeLine 𝒳 ι) h
    simp only [map_add, specializeLine_specializeLine, specialize_twist] at hN₀
    have hD := IsRelDivisor.restrictTo_top 𝒳 hd h𝒟.isRelDivisor b
    have hD' := IsRelDivisor.restrictTo_top 𝒳 hd h𝒟.isRelDivisor b'
    have hdD (b : T ⟶ RelPic.over H)
        (hb : IsRelDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳))
          (pullback.snd (pullback.snd 𝒟 (changeParam 𝒳 b)) (changeParam 𝒳 ι))) :
        divLine 𝒳 hb = specializeLine 𝒳 (ι ≫ b) (divLine 𝒳 h𝒟.isRelDivisor) := by
      rw [divLine_eq_specializeLine 𝒳 (hc.1.pull _)
        (hc.2.2.pull (IsPullback.of_hasPullback 𝒟 (changeParam 𝒳 b))) ι hb (Iso.refl _)
        (Category.id_comp _), ← specializeLine_specializeLine]
      rfl
    have h1D (t : (restrictTo T ⊤).left) : HasFibreH 𝒳 (divLine 𝒳 hD) t 1 0 := by
      rw [hdD _ hD, hasFibreH_specializeLine_iff]
      exact hb _
    obtain ⟨e, he⟩ := IsRelDivisor.exists_iso_of_divLine_eq 𝒳 hD hD'
      (fun t ↦ IsRelDivisor.hasFibreH_zero_one 𝒳 hd hD (h1D t)) h1D (ι.left.picMap N₀) (by
        rw [hdD _ hD, hdD _ hD']
        rw [hE', hE'] at hN₀
        show _ = _ + twist 𝒳 _
        exact sub_left_inj.mp (hN₀.trans (by abel)))
    have hcls (b : T ⟶ RelPic.over H) :
        ∃ e : pullback (pullback.snd 𝒟 (changeParam 𝒳 b)) (changeParam 𝒳 ι) ≅
          pullback 𝒟 (changeParam 𝒳 (ι ≫ b)),
          e.hom ≫ pullback.snd _ _ = pullback.snd (pullback.snd 𝒟 (changeParam 𝒳 b))
            (changeParam 𝒳 ι) := by
      rw [changeParam_comp]
      exact ⟨pullbackLeftPullbackSndIso _ _ _, pullbackLeftPullbackSndIso_hom_snd _ _ _⟩
    obtain ⟨e₁, he₁⟩ := hcls b
    obtain ⟨e₂, he₂⟩ := hcls b'
    exact (h𝒟.universal _ hD).unique ⟨e₁, he₁⟩
      ⟨e ≪≫ e₂, by rw [Iso.trans_hom, Category.assoc, he₂, he]⟩
  apply Over.OverMorphism.ext
  have hl := congrArg (fun m ↦ T.left.topIso.inv ≫ m.left) key
  simp only [Over.comp_left, hι, Over.homMk_left, Scheme.toIso_inv_ι_assoc] at hl
  exact hl

/-- The condition of `RelPic.exists_locus_of_isUniversalDivisor` on a family `M` on `𝒳 ×_R T`:
`M` is `𝒪(D − D₀)` up to a class from `T`, for a family `D` of divisors over `T` with
`h¹(𝒪(D_t)) = 0` and `𝒪(D_t − D₀)` neutral on every fibre. -/
private def LocusCond {H : SFT (Spec (.of R))} {Z Z₀ : Scheme.{0}}
    {𝒟 : Z ⟶ pullback 𝒳.π (RelPic.over H).hom}
    {i₀ : Z₀ ⟶ pullback 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom} {g : ℕ}
    (h𝒟 : IsRelDivisor 𝒳 g 𝒟) (hi₀ : IsRelDivisor 𝒳 g i₀) {T : Over (Spec (.of R))}
    (M : Lines 𝒳 T) : Prop :=
  ∃ (a : T ⟶ RelPic.over H) (N : T.left.Pic),
    (∀ t, HasFibreH 𝒳 (divLine 𝒳 h𝒟) (a.left t) 1 0 ∧
      NeutralAt 𝒳 (diffLine 𝒳 h𝒟 hi₀) (a.left t)) ∧
    specializeLine 𝒳 a (diffLine 𝒳 h𝒟 hi₀) = M + twist 𝒳 N

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The condition `LocusCond` is stable under base change. -/
private lemma LocusCond.specialize {H : SFT (Spec (.of R))} {Z Z₀ : Scheme.{0}}
    {𝒟 : Z ⟶ pullback 𝒳.π (RelPic.over H).hom}
    {i₀ : Z₀ ⟶ pullback 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom} {g : ℕ}
    {h𝒟 : IsRelDivisor 𝒳 g 𝒟} {hi₀ : IsRelDivisor 𝒳 g i₀} {T T' : Over (Spec (.of R))}
    {M : Lines 𝒳 T} (hM : LocusCond 𝒳 h𝒟 hi₀ M) (f : T' ⟶ T) :
    LocusCond 𝒳 h𝒟 hi₀ (specializeLine 𝒳 f M) := by
  obtain ⟨a, N, ha, hE⟩ := hM
  refine ⟨f ≫ a, f.left.picMap N, fun t ↦ ha (f.left t), ?_⟩
  rw [← specializeLine_specializeLine, hE, map_add, specialize_twist]

/-- The condition `LocusCond` is local on the base, for a pointed `𝒳` and a universal divisor:
the classifying maps glue by their uniqueness (`RelPic.eq_of_diffLine_eq_add_twist`), and the
classes from the base glue as the section rigidifies them (`RelPic.based_family_ext`). -/
private lemma LocusCond.of_cover [IsAlgClosed (IsLocalRing.ResidueField R)]
    [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    [Smooth (genericFibre 𝒳).π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    (s : SFT.base _ ⟶ 𝒳) {H : SFT (Spec (.of R))} {Z Z₀ : Scheme.{0}}
    {𝒟 : Z ⟶ pullback 𝒳.π (RelPic.over H).hom}
    (h𝒟 : IsUniversalDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) H 𝒟)
    {i₀ : Z₀ ⟶ pullback 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom}
    (hi₀ : IsRelDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) i₀)
    {T : Over (Spec (.of R))} (M : Lines 𝒳 T) {ι : Type} (O : ι → T.left.Opens)
    (cov : ∀ t : T.left, ∃ i, t ∈ O i)
    (hO : ∀ i, LocusCond 𝒳 h𝒟.isRelDivisor hi₀ (specializeLine 𝒳 (restrictToι T (O i)) M)) :
    LocusCond 𝒳 h𝒟.isRelDivisor hi₀ M := by
  have : IsProper 𝒳.π := IsProjective.isProper _
  choose a N ha hE using hO
  have hcov : TopologicalSpace.IsOpenCover O := by
    refine TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr ?_)
    intro t _
    exact TopologicalSpace.Opens.mem_iSup.mpr (cov t)
  let 𝒰 := T.left.openCoverOfIsOpenCover O hcov
  -- The classifying maps agree on overlaps.
  have compat (i j : ι) : pullback.fst (𝒰.f i) (𝒰.f j) ≫ (a i).left =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ (a j).left := by
    let T₂ : Over (Spec (.of R)) := Over.mk (pullback.fst (O i).ι (O j).ι ≫ (O i).ι ≫ T.hom)
    let p : T₂ ⟶ restrictTo T (O i) := Over.homMk (pullback.fst (O i).ι (O j).ι) rfl
    let q : T₂ ⟶ restrictTo T (O j) := Over.homMk (pullback.snd (O i).ι (O j).ι) (by
      change _ ≫ (O j).ι ≫ T.hom = _ ≫ (O i).ι ≫ T.hom
      rw [pullback.condition_assoc])
    have hpq : p ≫ restrictToι T (O i) = q ≫ restrictToι T (O j) :=
      Over.OverMorphism.ext (pullback.condition (f := (O i).ι) (g := (O j).ι))
    have hpq' := eq_of_diffLine_eq_add_twist 𝒳 hd h𝒟 hi₀ (b := p ≫ a i) (b' := q ≫ a j)
      (fun t ↦ (ha i (p.left t)).1) (N₀ := q.left.picMap (N j) - p.left.picMap (N i)) (by
        rw [← specializeLine_specializeLine, ← specializeLine_specializeLine, hE i, hE j,
          map_add, map_add, specialize_twist, specialize_twist, specializeLine_specializeLine,
          specializeLine_specializeLine, hpq, map_sub]
        abel)
    exact congrArg CommaMorphism.left hpq'
  let a₀ : T.left ⟶ (RelPic.over H).left := 𝒰.glueMorphisms (fun i ↦ (a i).left) compat
  have ha₀ (i : ι) : (O i).ι ≫ a₀ = (a i).left := 𝒰.ι_glueMorphisms _ compat i
  let A : T ⟶ RelPic.over H := Over.homMk a₀ (𝒰.hom_ext _ _ fun i ↦ by
    change (O i).ι ≫ a₀ ≫ _ = (O i).ι ≫ T.hom
    rw [reassoc_of% (ha₀ i)]
    exact Over.w (a i))
  have hA (i : ι) : restrictToι T (O i) ≫ A = a i := Over.OverMorphism.ext (ha₀ i)
  -- The difference is locally a class from the base, hence globally by the section.
  obtain ⟨E', hE'⟩ : ∃ E', E' = specializeLine 𝒳 A (diffLine 𝒳 h𝒟.isRelDivisor hi₀) - M :=
    ⟨_, rfl⟩
  have hn : normalize 𝒳 s E' = 0 := by
    refine based_family_ext O cov
      (fun Q ↦ isIso_appTop_baseChange 𝒳.π s.hom s.over Q.left Q.hom)
      (based_normalize 𝒳 s E') (by simp [Based]) fun i ↦ ?_
    rw [specialize_normalize, hE', map_sub, specializeLine_specializeLine, hA i, hE i,
      add_sub_cancel_left, map_zero, normalize_apply, atBase_twist, sub_self]
  refine ⟨A, atBase 𝒳 s E', fun t ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := cov t
    have h : A.left t = (a i).left ⟨t, hi⟩ := by
      rw [← ha₀ i]
      rfl
    rw [h]
    exact ha i _
  · rw [normalize_apply, sub_eq_zero] at hn
    rw [← hn, hE']
    abel

/-- A map of parameter schemes whose image lies in an open subscheme `V` factors through `V`. -/
private lemma exists_lift_restrictToι {S : Scheme.{0}} {T T' : Over S} (V : T.left.Opens)
    (f : T' ⟶ T) (hf : Set.range f.left.base ⊆ (V : Set T.left)) :
    ∃ f' : T' ⟶ restrictTo T V, f' ≫ restrictToι T V = f :=
  ⟨Over.homMk (IsOpenImmersion.lift V.ι f.left (by rwa [Scheme.Opens.range_ι])) (by
    change _ ≫ V.ι ≫ T.hom = _
    rw [IsOpenImmersion.lift_fac_assoc]
    exact Over.w f), Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

/-- (For `RelPic.exists_isRelDivisor_of_fieldExtension`.) **Relative divisors descend along an
extension of fields.** Let `𝒳` be proper over `S`, let `e : Spec K → Spec k` be a map of
`S`-schemes, for fields `k` and `K`, and let `i : Z → 𝒳_k` be the zero scheme of a section `σ` of
a line bundle `L` on `𝒳_k`. If the base change `i′ : Z′ → 𝒳_K` of `i` along `𝒳_K → 𝒳_k` is a
relative divisor of degree `g` in the smooth locus `X′`, so is `i`.

This is the descent step of the converse direction of BLR 9.3/5–9.3/6, pp. 256–257: the
conditions hold at `f(t′)` because they hold after the field extension `κ(f(t′)) → κ(t′)`. They
descend along the flat and surjective map `𝒳_K → 𝒳_k`, a base change of `Spec K → Spec k`, and
along its base change `Z′ → Z`.

Proof:
* `σ` is a non-zero-divisor in every local ring of `𝒳_k`: at a point `x′` of `𝒳_K` over `x`, the
  pullback of `σ` and the section of the `cartier` field of `i′` generate the same ideal
  (`Scheme.Hom.IsHypersurface.pull`), so they differ by a unit
  (`Scheme.IdealSheafData.exists_unit_of_span_eq`), and the map of local rings
  `𝒪_{𝒳_k,x} → 𝒪_{𝒳_K,x′}` is injective (`HypersurfaceRigidity.mapOs_injective`);
* `Z` is flat over the field `k`;
* `Z` is finite over `k`: it is proper over `k`, and it has finitely many points, as `Z′ → Z` is
  onto and `Z′` is finite over `K` (The Stacks Project, Lemma 37.44.1, Tag 02LS;
  `IsFinite.of_isProper_of_locallyQuasiFinite`);
* `Z` has length `g`, as `h⁰(𝒪_Z)` does not change under base change
  (`CartierLifting.h_fiber_eq`);
* `Z` lies in `X′`, as `Z′ → Z` is onto and `Z′` lies in `X′`. -/
theorem IsRelDivisor.of_fieldExtension {S : Scheme.{0}} {𝒳 : SFT S} [IsProper 𝒳.π] {g : ℕ}
    {k K : Type} [Field k] [Field K] {u : Sp k ⟶ S} {v : Sp K ⟶ S} (e : Over.mk v ⟶ Over.mk u)
    {Z Z' : Scheme.{0}} {i : Z ⟶ pullback 𝒳.π (Over.mk u).hom}
    {i' : Z' ⟶ pullback 𝒳.π (Over.mk v).hom} {a : Z' ⟶ Z}
    (sq : IsPullback a i' i (changeParam 𝒳 e)) (hi' : IsRelDivisor 𝒳 g i')
    {L : (pullback 𝒳.π (Over.mk u).hom).Line} {σ : (pullback 𝒳.π (Over.mk u).hom).Raw}
    (hL : L.Reg σ) (hσ : i.IsHypersurface σ) : IsRelDivisor 𝒳 g i := by
  have := hσ.closed
  have : Subsingleton (Over.mk u).left := inferInstanceAs (Subsingleton (Sp k))
  have : IsIntegral (Over.mk u).left := inferInstanceAs (IsIntegral (Sp k))
  have he : Surjective e.left := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Surjective (changeParam 𝒳 e) :=
    MorphismProperty.of_isPullback (isPullback_changeParam 𝒳 e).flip he
  have : Flat (changeParam 𝒳 e) :=
    MorphismProperty.of_isPullback (isPullback_changeParam 𝒳 e).flip inferInstance
  have ha : Surjective a := MorphismProperty.of_isPullback sq.flip ‹_›
  have sq' : IsPullback a (i' ≫ pullback.snd 𝒳.π (Over.mk v).hom)
      (i ≫ pullback.snd 𝒳.π (Over.mk u).hom) e.left :=
    sq.paste_vert (isPullback_changeParam 𝒳 e)
  refine ⟨⟨L, σ, hL, fun x ↦ ?_, hσ⟩, inferInstance, ?_, fun t ↦ ?_, fun z ↦ ?_⟩
  · -- `σ` is regular at `x` as its pullback is regular at a point `x′` over `x`
    obtain ⟨x', rfl⟩ := (changeParam 𝒳 e).surjective x
    obtain ⟨N, τ, -, hτ, hi'τ⟩ := hi'.cartier
    obtain ⟨w, hw, hwτ⟩ := Scheme.IdealSheafData.exists_unit_of_span_eq
      (isRegular_iff_mem_nonZeroDivisors.mp (hτ x'))
      ((hi'τ.stalk x').symm.trans ((hσ.pull sq).stalk x'))
    have hreg : IsRegular ((changeParam 𝒳 e).rawMap σ x') := by
      rw [← hwτ]
      exact hw.isRegular.mul (hτ x')
    rw [Scheme.Hom.rawMap_apply] at hreg
    refine isRegular_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_right.mpr fun z hz ↦ ?_)
    refine HypersurfaceRigidity.mapOs_injective (changeParam 𝒳 e) x' ?_
    rw [map_zero]
    refine (mul_right_mem_nonZeroDivisors_eq_zero_iff
      (isRegular_iff_mem_nonZeroDivisors.mp hreg)).mp ?_
    rw [← map_mul, hz, map_zero]
  · -- `Z` is proper over `k` with finitely many points, as `Z′ → Z` is onto
    have := hi'.finite
    have hZ' : (Set.univ : Set Z').Finite :=
      ((i' ≫ pullback.snd 𝒳.π (Over.mk v).hom).finite_preimage_singleton
        (IsLocalRing.closedPoint K)).subset fun _ _ ↦
          Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (Subsingleton.elim (α := Sp K) _ _))
    have : Finite Z' := Set.finite_univ_iff.mp hZ'
    have : Finite Z := Finite.of_surjective a a.surjective
    have : LocallyQuasiFinite (i ≫ pullback.snd 𝒳.π (Over.mk u).hom) :=
      .of_finite_preimage_singleton _ fun _ ↦ Set.toFinite _
    exact .of_isProper_of_locallyQuasiFinite _
  · -- the length of `Z` does not change under the field extension
    obtain rfl : t = e.left (IsLocalRing.closedPoint K) := Subsingleton.elim _ _
    exact (CartierLifting.h_fiber_eq sq' _ 0).symm.trans (hi'.degree _)
  · -- `Z′ → Z` is onto
    obtain ⟨z', rfl⟩ := a.surjective z
    have h := hi'.le_smoothLocus z'
    rwa [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← changeParam_fst 𝒳 e, ← Category.assoc,
      ← sq.w, Category.assoc, Scheme.Hom.comp_apply] at h

/-- (For `RelPic.exists_isRelDivisor_of_fieldExtension`.) **The divisor `D′` is cut out by a
section defined over `k`.** Under the hypotheses of `RelPic.exists_isRelDivisor_of_fieldExtension`
(`𝒳` proper over `S`, `e : Spec K → Spec k` a map of `S`-schemes for fields `k` and `K`, and `M`
a family on `𝒳_k` whose pullback to `𝒳_K` is `𝒪(D′)` for a relative divisor `D′` of degree `g`,
with `h⁰(𝒪(D′)) = 1`), there are a line bundle `L` on `𝒳_k` in the class `M` and a section `σ` of
`L` whose pullback to `𝒳_K` cuts out `D′`.

BLR 9.3/5–9.3/6, pp. 256–257: the only divisor in the linear system of `M_K` is defined over `k`.

Proof: let `L` be a line bundle in the class `M`. The fibre of `𝒳_K → Spec K` at its point is the
base change of `𝒳_K` along `Spec κ(t) → Spec K`, so `h⁰(𝒳_K, L_K) = 1` by `h0`
(`RelPic.HasFibreH.h_lineMap`, `ModSh.Map.IsBC.h_eq`), and `h⁰(𝒳_k, L) = h⁰(𝒳_K, L_K)` by flat
base change along `Spec K → Spec k` (The Stacks Project, Lemma 30.5.2, Tag 02KH;
`ModSh.Map.IsBC.h_eq` for the square `RelPic.isPullback_changeParam`). So `L` has a nonzero
section `σ` (`ModSh.finrank_sections`). Its pullback `σ_K` is nonzero, as `𝒳_K → 𝒳_k` is flat and
onto (`HypersurfaceRigidity.mapOs_injective`), so it spans the line `H⁰(𝒳_K, L_K)`. Let `τ` be the
section of the `cartier` field of `D′` and `w` the unit that `Scheme.pic_eq` gives from `hM`; the
section `w τ` of `L_K` is then `c σ_K` for a constant `c ∈ K` (`Scheme.Hom.spCoord`), and `c ≠ 0`
as `τ` is a non-zero-divisor in every local ring. So `σ_K` is a unit multiple of `τ` and also cuts
out `D′` (`Scheme.Hom.IsHypersurface.of_mul_unit`). -/
theorem exists_reg_isHypersurface_of_fieldExtension {S : Scheme.{0}} (𝒳 : SFT S) [IsProper 𝒳.π]
    {g : ℕ} {k K : Type} [Field k] [Field K] {u : Sp k ⟶ S} {v : Sp K ⟶ S}
    (e : Over.mk v ⟶ Over.mk u) (M : Lines 𝒳 (Over.mk u)) {Z' : Scheme.{0}}
    {i' : Z' ⟶ pullback 𝒳.π (Over.mk v).hom} (hi' : IsRelDivisor 𝒳 g i')
    (hM : divLine 𝒳 hi' = specializeLine 𝒳 e M) (h0 : ∀ t, HasFibreH 𝒳 (divLine 𝒳 hi') t 0 1) :
    ∃ (L : (pullback 𝒳.π (Over.mk u).hom).Line) (σ : (pullback 𝒳.π (Over.mk u).hom).Raw),
      (pullback 𝒳.π (Over.mk u).hom).pic L = M ∧ L.Reg σ ∧
        i'.IsHypersurface ((changeParam 𝒳 e).rawMap σ) := by
  obtain ⟨hN, hτ, hi'τ⟩ := hi'.cartier.choose_spec.choose_spec
  obtain ⟨L, rfl⟩ := (pullback 𝒳.π (Over.mk u).hom).pic_surjective M
  have hM' : (pullback 𝒳.π (Over.mk v).hom).pic hi'.cartier.choose =
      (pullback 𝒳.π (Over.mk v).hom).pic ((changeParam 𝒳 e).lineMap L) := hM
  -- the section `w τ` of `L_K` that cuts out `D′`
  obtain ⟨w, hw⟩ := (Scheme.pic_eq _).mp hM'
  let w' : (pullback 𝒳.π (Over.mk v).hom).Raw := w.val
  have hτ' : ((changeParam 𝒳 e).lineMap L).Reg (w' * hi'.cartier.choose_spec.choose) := by
    rw [← hw]
    exact LineBundle.reg_principalLine_mul.mpr hN
  -- `𝒳_K → 𝒳_k` is flat and onto
  have : Subsingleton (Over.mk u).left := inferInstanceAs (Subsingleton (Sp k))
  have : IsIntegral (Over.mk u).left := inferInstanceAs (IsIntegral (Sp k))
  have he : Surjective e.left := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Surjective (changeParam 𝒳 e) :=
    MorphismProperty.of_isPullback (isPullback_changeParam 𝒳 e).flip he
  have : Flat (changeParam 𝒳 e) :=
    MorphismProperty.of_isPullback (isPullback_changeParam 𝒳 e).flip inferInstance
  -- `h⁰(𝒳_K, L_K) = 1`
  have : CompactSpace (Over.mk v).left := inferInstanceAs (CompactSpace (Sp K))
  have : QuasiSeparatedSpace (Over.mk v).left := inferInstanceAs (QuasiSeparatedSpace (Sp K))
  have : CompactSpace (Over.mk u).left := inferInstanceAs (CompactSpace (Sp k))
  have : QuasiSeparatedSpace (Over.mk u).left := inferInstanceAs (QuasiSeparatedSpace (Sp k))
  have : CompactSpace ↥(pullback 𝒳.π (Over.mk v).hom) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd 𝒳.π (Over.mk v).hom)
  have : QuasiSeparatedSpace ↥(pullback 𝒳.π (Over.mk v).hom) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd 𝒳.π (Over.mk v).hom)
  have : CompactSpace ↥(pullback 𝒳.π (Over.mk u).hom) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd 𝒳.π (Over.mk u).hom)
  have : QuasiSeparatedSpace ↥(pullback 𝒳.π (Over.mk u).hom) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd 𝒳.π (Over.mk u).hom)
  let t₀ : (Over.mk v).left := IsLocalRing.closedPoint K
  have h1 := HasFibreH.h_lineMap (M := (changeParam 𝒳 e).lineMap L) (hM ▸ h0 t₀)
  obtain ⟨φt, hφt⟩ : ∃ φt : CommRingCat.of K ⟶ (Over.mk v).left.residueField t₀,
      Spec.map φt = (Over.mk v).left.fromSpecResidueField t₀ :=
    ⟨Spec.preimage _, Spec.map_preimage _⟩
  have sqt : IsPullback ((pullback.snd 𝒳.π (Over.mk v).hom).fiberι t₀)
      ((pullback.snd 𝒳.π (Over.mk v).hom).fiberToSpecResidueField t₀)
      (pullback.snd 𝒳.π (Over.mk v).hom) (Spec.map φt) :=
    (IsPullback.of_hasPullback (pullback.snd 𝒳.π (Over.mk v).hom)
      ((Over.mk v).left.fromSpecResidueField t₀)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (hφt.symm.trans (Category.id_comp _).symm))
  have hK : ModSh.h (k := K) ((changeParam 𝒳 e).lineMap L).toMod
      (pullback.snd 𝒳.π (Over.mk v).hom) 0 = 1 :=
    (ModSh.Map.IsBC.h_eq (((pullback.snd 𝒳.π (Over.mk v).hom).fiberι t₀).map𝒪.isBC_mapLine _)
      sqt (LineBundle.vb _).fp.qc 0).symm.trans h1
  -- `h⁰(𝒳_k, L) = 1`
  obtain ⟨φ, hφ⟩ : ∃ φ : k →+* K, Sp.map φ = e.left := ⟨Sp.pre _, Sp.map_pre _⟩
  have sqe : IsPullback (changeParam 𝒳 e) (pullback.snd 𝒳.π (Over.mk v).hom)
      (pullback.snd 𝒳.π (Over.mk u).hom) (Sp.map φ) := by
    rw [hφ]
    exact isPullback_changeParam 𝒳 e
  have hk : ModSh.h (k := k) L.toMod (pullback.snd 𝒳.π (Over.mk u).hom) 0 = 1 :=
    (ModSh.Map.IsBC.h_eq ((changeParam 𝒳 e).map𝒪.isBC_mapLine L) sqe
      (LineBundle.vb L).fp.qc 0).symm.trans hK
  -- a nonzero section `σ` of `L`
  let := Module.compHom L.toMod.Sections (pullback.snd 𝒳.π (Over.mk u).hom).spSections
  obtain ⟨s, hs, -⟩ := (finrank_eq_one_iff'.mp ((ModSh.finrank_sections _ _).trans hk))
  have hσ := L.reg_sections s
  obtain ⟨x, hx⟩ : ∃ x, s x () ≠ 0 := by
    by_contra! h
    exact hs (by ext x ⟨⟩; exact h x)
  obtain ⟨x', rfl⟩ := (changeParam 𝒳 e).surjective x
  have hx' : (changeParam 𝒳 e).rawMap (fun x ↦ s x ()) x' ≠ 0 := by
    rw [Scheme.Hom.rawMap_apply]
    exact fun h ↦ hx (HypersurfaceRigidity.mapOs_injective _ x' (h.trans (map_zero _).symm))
  -- its pullback spans `H⁰(𝒳_K, L_K)`
  let := Module.compHom ((changeParam 𝒳 e).lineMap L).toMod.Sections
    (pullback.snd 𝒳.π (Over.mk v).hom).spSections
  have hv : ((changeParam 𝒳 e).lineMap L).sectionOfReg _ (hσ.pull (changeParam 𝒳 e)) ≠ 0 :=
    fun h ↦ hx' (congrArg (fun a : ((changeParam 𝒳 e).lineMap L).toMod.Sections ↦ a x' ()) h)
  obtain ⟨c₀, hc₀⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).mp
    ((ModSh.finrank_sections _ _).trans hK) (((changeParam 𝒳 e).lineMap L).sectionOfReg _ hτ')
  have hc (y : ↥(pullback 𝒳.π (Over.mk v).hom)) :
      (pullback.snd 𝒳.π (Over.mk v).hom).spCoord c₀ y *
        (changeParam 𝒳 e).rawMap (fun x ↦ s x ()) y = w' y * hi'.cartier.choose_spec.choose y :=
    congrArg (fun a : ((changeParam 𝒳 e).lineMap L).toMod.Sections ↦ a y ()) hc₀
  -- `c₀ ≠ 0`, as `w τ` does not vanish at `x′`
  have hc0 : c₀ ≠ 0 := by
    rintro rfl
    have h := hc x'
    rw [map_zero, Pi.zero_apply, zero_mul] at h
    exact (hτ x').ne_zero (((Pi.isUnit_iff.mp w.isUnit) x').mul_right_eq_zero.mp h.symm)
  -- so the pullback of `σ` is a unit multiple of `τ`
  have hwu (y : ↥(pullback 𝒳.π (Over.mk v).hom)) : IsUnit (w' y) := Pi.isUnit_iff.mp w.isUnit y
  refine ⟨L, fun x ↦ s x (), rfl, hσ, hi'τ.of_mul_unit
    (u := fun y ↦ Ring.inverse (w' y) * (pullback.snd 𝒳.π (Over.mk v).hom).spCoord c₀ y)
    (fun y ↦ (hwu y).ringInverse.mul (((isUnit_iff_ne_zero.mpr hc0).map
      (pullback.snd 𝒳.π (Over.mk v).hom).spCoord).map (Pi.evalRingHom _ y)))
    (funext fun y ↦ ?_)⟩
  change hi'.cartier.choose_spec.choose y = (changeParam 𝒳 e).rawMap (fun x ↦ s x ()) y *
    (Ring.inverse (w' y) * (pullback.snd 𝒳.π (Over.mk v).hom).spCoord c₀ y)
  rw [mul_left_comm, mul_comm _ ((pullback.snd 𝒳.π (Over.mk v).hom).spCoord c₀ y), hc y,
    ← mul_assoc, Ring.inverse_mul_cancel _ (hwu y), one_mul]

/-- (For `RelPic.exists_locus_of_isUniversalDivisor_finiteType`.) **A relative divisor with
`h⁰ = 1` descends along an extension of fields.** Let `𝒳` be proper over `S`, let
`e : Spec K → Spec k` be a map of `S`-schemes, for fields `k` and `K` (so `e` comes from an
extension `k → K`), and let `M` be a family on `𝒳_k = 𝒳 ×_S Spec k`. Suppose that the pullback of
`M` to `𝒳_K` is `𝒪(D′)` for a relative divisor `D′` of degree `g` over `K` in the smooth locus
`X′`, with `h⁰(𝒪(D′)) = 1`. Then `M = 𝒪(D)` for a relative divisor `D` of degree `g` over `k`
in `X′`.

This is the converse direction of BLR 9.3/5–9.3/6, pp. 256–257: the conditions at `f(t′)` hold
because they hold after the field extension `κ(f(t′)) → κ(t′)`. The only divisor in the linear
system of `M_K` is defined over `k`.

Proof: `h⁰` does not change under an extension of the base field
(`RelPic.hasFibreH_specializeLine_iff`), so `h⁰(𝒳_k, M) = 1`. Let `σ` be a nonzero section of
`M`. Its pullback `σ_K` is nonzero, as `𝒳_K → 𝒳_k` is flat and onto
(`HypersurfaceRigidity.mapOs_injective`), so it spans the line `H⁰(𝒳_K, M_K)`, and the section of
`M_K ≅ 𝒪(D′)` that cuts out `D′` is a nonzero multiple of `σ_K`. Hence the zero scheme `D` of `σ`
(`LineBundle.Reg.exists_isHypersurface`) satisfies `D ×_k K = D′`
(`Scheme.Hom.IsHypersurface.pull`). The conditions of `RelPic.IsRelDivisor` descend along the
faithfully flat and surjective map `𝒳_K → 𝒳_k`:
* `σ` is a non-zero-divisor in every local ring of `𝒳_k`, as the local rings of `𝒳_K` are
  faithfully flat over them (`HypersurfaceRigidity.mapOs_injective`);
* `D` is flat over the field `k`, and finite, being a proper `k`-scheme with finitely many points;
* `D` has length `g`, as `h⁰(𝒪_D)` does not change under base change (`ModSh.h_pb`);
* `D` lies in `X′`, as `D′ → D` is onto and `D′` lies in `X′`.
Finally `𝒪(D) = M` (`SectionConjecture.pic_eq_of_isHypersurface`). This needs further
decomposition. -/
theorem exists_isRelDivisor_of_fieldExtension {S : Scheme.{0}} (𝒳 : SFT S) [IsProper 𝒳.π]
    {g : ℕ} {k K : Type} [Field k] [Field K] {u : Sp k ⟶ S} {v : Sp K ⟶ S}
    (e : Over.mk v ⟶ Over.mk u) (M : Lines 𝒳 (Over.mk u)) {Z' : Scheme.{0}}
    {i' : Z' ⟶ pullback 𝒳.π (Over.mk v).hom} (hi' : IsRelDivisor 𝒳 g i')
    (hM : divLine 𝒳 hi' = specializeLine 𝒳 e M) (h0 : ∀ t, HasFibreH 𝒳 (divLine 𝒳 hi') t 0 1) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ pullback 𝒳.π (Over.mk u).hom) (hi : IsRelDivisor 𝒳 g i),
      divLine 𝒳 hi = M := by
  obtain ⟨L, σ, rfl, hL, hσ'⟩ := exists_reg_isHypersurface_of_fieldExtension 𝒳 e M hi' hM h0
  obtain ⟨Z, i, hσ⟩ := hL.exists_isHypersurface
  obtain ⟨a, sq⟩ := hσ.exists_pullback hσ'
  have hi := IsRelDivisor.of_fieldExtension e sq hi' hL hσ
  obtain ⟨hL', hreg, hi''⟩ := hi.cartier.choose_spec.choose_spec
  exact ⟨Z, i, hi, pic_eq_of_isHypersurface hL' hL hreg hi'' hσ⟩

/-- (For `RelPic.exists_locus_of_isUniversalDivisor_finiteType`.) **A non-special divisor on one
fibre spreads out.** Under the hypotheses of `RelPic.exists_isUniversalDivisor`, let `T` be a
locally noetherian `R`-scheme, `M` a family on `𝒳 ×_R T` and `x` a point of `T`. Suppose that on
the fibre over `x`, `M_x = 𝒪(D_x)` for a relative divisor `D_x` of degree `g` over `κ(x)` in the
smooth locus `X′`, with `h¹(𝒪(D_x)) = 0`. Then over a neighbourhood `V` of `x`, `M = 𝒪(D)` for a
relative divisor `D` of degree `g` over `V` in `X′`.

This is the cohomology and base change step of BLR 9.3/5–9.3/6, pp. 256–257: where `h¹ = 0`, the
direct image of `M` is a line bundle whose formation commutes with base change, and a local
generator of it is a section of `M` whose zero scheme is a relative divisor in `X′`.

Proof: `h¹(M_t) = 0` for `t` near `x` by semicontinuity (`RelPic.isOpen_hasFibreH_one_zero`). On
an affine neighbourhood `Spec B` of `x` where this holds, cohomology and base change over the
noetherian ring `B` (EGA III₂, 7.7.5 (II) and 7.7.10; openai/math's `ModSh.FiberDim.of_one`)
shows that `H⁰(𝒳_B, M) ⊗_B κ(x) = H⁰(X_x, M_x)`. So up to a factor in `κ(x)ˣ` the section of
`M_x ≅ 𝒪(D_x)` that cuts out `D_x` is the restriction of a section `σ` of `M` over `𝒳_B`
(`SectionSpreading.exists_reg_rawMap_eq`). The zero scheme of `σ` meets the fibre over `x` in `D_x`
(`Scheme.Hom.IsHypersurface.exists_pullback`), which is finite and lies in `X′`. So over a
neighbourhood of `x` it lies in `X′` and is finite and flat
(`RelPic.isRegular_flat_finite_of_fibres`), hence of length `g` near `x`, as the degree of a finite
flat family is locally constant. Near `x` it is then a relative divisor of degree `g` whose line
bundle is `M` (`RelPic.divLine_eq_specializeLine`). -/
theorem exists_isRelDivisor_of_residueField [IsProjective 𝒳.π] [Flat 𝒳.π]
    [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π] [Smooth (genericFibre 𝒳).π]
    (hd : topologicalKrullDim (specialFibre 𝒳).X = 1) {g : ℕ} {T : Over (Spec (.of R))}
    [IsLocallyNoetherian T.left] (M : Lines 𝒳 T) (x : T.left) {Z : Scheme.{0}}
    {i : Z ⟶ pullback 𝒳.π (Over.mk (T.left.fromSpecResidueField x ≫ T.hom)).hom}
    (hi : IsRelDivisor 𝒳 g i)
    (hM : divLine 𝒳 hi = specializeLine 𝒳
      (Over.homMk (T.left.fromSpecResidueField x) rfl :
        Over.mk (T.left.fromSpecResidueField x ≫ T.hom) ⟶ T) M)
    (h1 : ∀ t, HasFibreH 𝒳 (divLine 𝒳 hi) t 1 0) :
    ∃ (V : T.left.Opens) (Z' : Scheme.{0}) (i' : Z' ⟶ pullback 𝒳.π (restrictTo T V).hom)
      (hi' : IsRelDivisor 𝒳 g i'), x ∈ V ∧
        divLine 𝒳 hi' = specializeLine 𝒳 (restrictToι T V) M := by
  have : IsProper 𝒳.π := IsProjective.isProper _
  -- an affine neighbourhood `U` of `x` on which `h¹(M_t) = 0`
  let O : T.left.Opens := ⟨{t | HasFibreH 𝒳 M t 1 0}, isOpen_hasFibreH_one_zero 𝒳 M⟩
  have hxO : x ∈ O := by
    have h := h1 (IsLocalRing.closedPoint (T.left.residueField x))
    rw [hM] at h
    have h := (hasFibreH_specializeLine_iff 𝒳 _ M _ 1 0).mp h
    have e : T.left.fromSpecResidueField x (IsLocalRing.closedPoint (T.left.residueField x)) = x :=
      T.left.fromSpecResidueField_apply x _
    exact e ▸ h
  obtain ⟨_, ⟨U : T.left.Opens, hU, rfl⟩, hxU, hUO⟩ :=
    T.left.isBasis_affineOpens.exists_subset_of_mem_open hxO O.isOpen
  have : IsNoetherianRing Γ(T.left, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let j : Sp Γ(T.left, U) ⟶ T.left := hU.fromSpec
  have hj : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  obtain ⟨y, rfl⟩ : x ∈ Set.range j := by
    rw [show Set.range j = U from hU.range_fromSpec]
    exact hxU
  let q : Over.mk (j ≫ T.hom) ⟶ T := Over.homMk j rfl
  -- the divisor at the point `y` of `Spec Γ(T, U)` over `x`, whose residue field is `κ(x)`
  let e : Over.mk ((Sp Γ(T.left, U)).fromSpecResidueField y ≫ j ≫ T.hom) ⟶
      Over.mk (T.left.fromSpecResidueField (j y) ≫ T.hom) :=
    Over.homMk (Spec.map (j.residueFieldMap y))
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc ..)
  have hy := hi.of_isPullback e (IsPullback.of_hasPullback i (changeParam 𝒳 e))
  obtain ⟨V, Z', i', hi', hyV, hd'⟩ := exists_isRelDivisor_of_residueField_affine 𝒳 hd
    (j ≫ T.hom) (specializeLine 𝒳 q M) y hy (by
      have hc := hi.cartier.choose_spec.choose_spec
      rw [divLine_eq_specializeLine 𝒳 hc.1 hc.2.2 e hy (Iso.refl _) (Category.id_comp _)]
      change specializeLine 𝒳 e (divLine 𝒳 hi) = _
      rw [hM, specializeLine_specializeLine, specializeLine_specializeLine]
      congr 2
      exact Over.OverMorphism.ext (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField ..))
    fun t ↦ (hasFibreH_specializeLine_iff 𝒳 q M t 1 0).mpr
      (hUO (hU.range_fromSpec ▸ Set.mem_range_self t))
  -- carry it over to the image of `V` in `T`
  have : IsOpenImmersion q.left := hj
  obtain ⟨Z'', i'', hi'', h⟩ := hi'.exists_of_isOpenImmersion q V M hd'
  exact ⟨j ''ᵁ V, Z'', i'', hi'', ⟨y, hyV, rfl⟩, h⟩

/-- (The finite-type case of `RelPic.exists_locus_of_isUniversalDivisor`.) Under the hypotheses
of `RelPic.exists_locus_of_isUniversalDivisor`, let `A` be a finitely generated `R`-algebra and
`L` any family on `𝒳 ×_R Spec A`. There is an open `U ⊆ Spec A` such that `f : T′ → Spec A`
factors through `U` exactly when `f^* L` is `𝒪(D − D₀)`, up to a class from `T′`, for a family
`D` of divisors in `W` over `T′`. Here `L` need not be neutral, as the families that
`RelPic.exists_descent_finiteType` produces need not be: `U` lies in the locus where `L` is
neutral, which is open as algebraic triviality is multidegree `0` (`ReducedCurve.algTrivial_iff`)
and degrees are locally constant (EGA III₂, 7.9.4).

Proof (BLR 9.3/5 and 9.3/6, pp. 256–257): `U` is the set of points `t` where `L_t` is neutral,
`h¹(L_t(D₀)) = 0`, and the section of `L_t(D₀)`, unique up to a scalar as `h⁰(L_t(D₀)) = 1` by
Riemann–Roch, has a zero scheme that is finite and lies in `X′`. Where `h¹ = 0`, cohomology and
base change over the noetherian base `Spec A` (EGA III₂, 7.7.5 (II) and 7.7.10; openai/math's
`ModSh.FiberDim.baseChange`) makes the direct image of `L(D₀)` a line bundle whose formation
commutes with base change. Locally on `U` a generator of it is a section of `L(D₀)` whose zero
scheme is a relative divisor of degree `g` in `X′` (`RelPic.exists_isRelDivisor_locus`),
classified by a map to `H`; for `f` into `U` these pull back along `f`. Conversely, if `f^* L` is
`𝒪(D − D₀)` up to a class, the conditions hold at `f(t′)` after the field extension
`κ(f(t′)) → κ(t′)`, hence at `f(t′)`. In the proof `U` is the union of the opens over which
the condition holds; the two steps are `RelPic.exists_isRelDivisor_of_fieldExtension` and
`RelPic.exists_isRelDivisor_of_residueField`. -/
theorem exists_locus_of_isUniversalDivisor_finiteType [IsAlgClosed (IsLocalRing.ResidueField R)]
    [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    [Smooth (genericFibre 𝒳).π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    (s : SFT.base _ ⟶ 𝒳)
    {V : Type} [Fintype V] {C : V → SmoothProjCurve (IsLocalRing.ResidueField R)}
    (ν : ∀ v, (C v).toSFT ⟶ specialFibre 𝒳) (hν : ReducedCurve.IsNormalization ν)
    (hh : ReducedCurve.h1 (specialFibre 𝒳) = ∑ v, ReducedCurve.h1 (C v).toSFT)
    {H : SFT (Spec (.of R))} {Z Z₀ : Scheme.{0}} {𝒟 : Z ⟶ pullback 𝒳.π (RelPic.over H).hom}
    (h𝒟 : IsUniversalDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) H 𝒟)
    {i₀ : Z₀ ⟶ pullback 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom}
    (hi₀ : IsRelDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) i₀)
    (A : Type) [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (L : Lines 𝒳 (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))) :
    ∃ U : (Spec (.of A)).Opens, ∀ {T' : Over (Spec (.of R))}
      (f : T' ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))),
      (∃ (a : T' ⟶ RelPic.over H) (N : T'.left.Pic),
        (∀ t, HasFibreH 𝒳 (divLine 𝒳 h𝒟.isRelDivisor) (a.left t) 1 0 ∧
          NeutralAt 𝒳 (diffLine 𝒳 h𝒟.isRelDivisor hi₀) (a.left t)) ∧
        specializeLine 𝒳 a (diffLine 𝒳 h𝒟.isRelDivisor hi₀) =
          specializeLine 𝒳 f L + twist 𝒳 N) ↔
      Set.range f.left.base ⊆ (U : Set (Spec (.of A))) := by
  have : IsProper 𝒳.π := IsProjective.isProper _
  have := Algebra.FiniteType.isNoetherianRing R A
  let T : Over (Spec (.of R)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))
  have : IsLocallyNoetherian T.left := inferInstanceAs (IsLocallyNoetherian (Spec (.of A)))
  set E := diffLine 𝒳 h𝒟.isRelDivisor hi₀ with hE
  have hc := h𝒟.isRelDivisor.cartier.choose_spec.choose_spec
  have hbase {T₁ T₂ : Over (Spec (.of R))} (b : T₁ ⟶ T₂) :
      b ≫ toBaseOver T₂ = toBaseOver T₁ := by
    ext
    simp
  have hE' {T' : Over (Spec (.of R))} (b : T' ⟶ RelPic.over H) :
      specializeLine 𝒳 b E = specializeLine 𝒳 b (divLine 𝒳 h𝒟.isRelDivisor) -
        specializeLine 𝒳 (toBaseOver T') (divLine 𝒳 hi₀) := by
    rw [hE, diffLine, map_sub, specializeLine_specializeLine, hbase]
  -- The open set `W ⊆ H` of divisors `D` with `h¹(𝒪(D)) = 0` and `𝒪(D − D₀)` neutral.
  obtain ⟨N₀, hN₀⟩ := exists_neutralAt_locus 𝒳 hd ν hν hh (T := RelPic.over H)
    h𝒟.isRelDivisor hi₀
  let W : H.X.Opens := ⟨{t | HasFibreH 𝒳 (divLine 𝒳 h𝒟.isRelDivisor) t 1 0},
    isOpen_hasFibreH_one_zero 𝒳 (T := RelPic.over H) _⟩ ⊓ N₀
  have hW (t : H.X) :
      t ∈ W ↔ HasFibreH 𝒳 (divLine 𝒳 h𝒟.isRelDivisor) t 1 0 ∧ NeutralAt 𝒳 E t := by
    rw [← hN₀ t]
    rfl
  -- The family `L(D₀)` on `𝒳 ×_R Spec A`.
  obtain ⟨M, hM⟩ : ∃ M : Lines 𝒳 T, M = L + specializeLine 𝒳 (toBaseOver T) (divLine 𝒳 hi₀) :=
    ⟨_, rfl⟩
  -- If the condition holds for `f^* L`, it holds for `L` near every point `f(t′)`.
  have key {T' : Over (Spec (.of R))} (f : T' ⟶ T)
      (hf : LocusCond 𝒳 h𝒟.isRelDivisor hi₀ (specializeLine 𝒳 f L)) (t' : T'.left) :
      ∃ V : T.left.Opens, f.left t' ∈ V ∧
        LocusCond 𝒳 h𝒟.isRelDivisor hi₀ (specializeLine 𝒳 (restrictToι T V) L) := by
    obtain ⟨a, N, ha, haE⟩ := hf
    -- the points `t′` of `T′` and `f(t′)` of `T`, and `e : Spec κ(t′) → Spec κ(f(t′))`
    let Tt : Over (Spec (.of R)) := Over.mk (T'.left.fromSpecResidueField t' ≫ T'.hom)
    let p : Tt ⟶ T' := Over.homMk (T'.left.fromSpecResidueField t') rfl
    let Tx : Over (Spec (.of R)) := Over.mk (T.left.fromSpecResidueField (f.left t') ≫ T.hom)
    let q : Tx ⟶ T := Over.homMk (T.left.fromSpecResidueField (f.left t')) rfl
    let e : Tt ⟶ Tx := Over.homMk (Spec.map (f.left.residueFieldMap t')) (by
      change Spec.map _ ≫ T.left.fromSpecResidueField (f.left t') ≫ T.hom =
        T'.left.fromSpecResidueField t' ≫ T'.hom
      rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc, Over.w f])
    have heq : e ≫ q = p ≫ f :=
      Over.OverMorphism.ext (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f.left t')
    have hpt (w : Tt.left) : p.left w = t' := T'.left.fromSpecResidueField_apply t' w
    let w₀ : Tt.left := IsLocalRing.closedPoint (T'.left.residueField t')
    -- the divisor `D_y` of `a` at `t′`, over `κ(t′)`
    let ay : Tt ⟶ RelPic.over H := p ≫ a
    have hDy := h𝒟.isRelDivisor.of_isPullback ay (IsPullback.of_hasPullback 𝒟 (changeParam 𝒳 ay))
    have hdy : divLine 𝒳 hDy = specializeLine 𝒳 ay (divLine 𝒳 h𝒟.isRelDivisor) :=
      divLine_eq_specializeLine 𝒳 hc.1 hc.2.2 ay hDy (Iso.refl _) (Category.id_comp _)
    have h1y (w : Tt.left) : HasFibreH 𝒳 (divLine 𝒳 hDy) w 1 0 := by
      rw [hdy, hasFibreH_specializeLine_iff]
      exact (ha (p.left w)).1
    have h0y (w : Tt.left) : HasFibreH 𝒳 (divLine 𝒳 hDy) w 0 1 :=
      IsRelDivisor.hasFibreH_zero_one 𝒳 hd hDy (h1y w)
    have hN : twist 𝒳 (p.left.picMap N) = 0 := by
      rw [(Spec (T'.left.residueField t')).pic_subsingleton.elim (p.left.picMap N) 0, map_zero]
    have hay : specializeLine 𝒳 ay E = specializeLine 𝒳 (p ≫ f) L := by
      rw [← specializeLine_specializeLine, haE, map_add, specialize_twist, hN, add_zero,
        specializeLine_specializeLine]
    -- `𝒪(D_y) = L(D₀)` over `κ(t′)`
    have hMy : divLine 𝒳 hDy = specializeLine 𝒳 e (specializeLine 𝒳 q M) := by
      have h := hE' ay
      rw [hay] at h
      rw [specializeLine_specializeLine, heq, hM, map_add, specializeLine_specializeLine 𝒳 (p ≫ f),
        hbase, h, hdy]
      abel
    -- descend `D_y` to `κ(f(t′))`, and spread it out to a neighbourhood `V` of `f(t′)`
    obtain ⟨Zx, ix, hix, hdx⟩ := exists_isRelDivisor_of_fieldExtension 𝒳
      (k := T.left.residueField (f.left t')) (K := T'.left.residueField t') e
      (specializeLine 𝒳 q M) hDy hMy h0y
    have h1x (w : Tx.left) : HasFibreH 𝒳 (divLine 𝒳 hix) w 1 0 := by
      have h := h1y w₀
      rw [hMy, hasFibreH_specializeLine_iff] at h
      rw [hdx, Subsingleton.elim (α := PrimeSpectrum (T.left.residueField (f.left t'))) w
        (e.left w₀)]
      exact h
    obtain ⟨V, Zv, iv, hiv, hxV, hdv⟩ :=
      exists_isRelDivisor_of_residueField 𝒳 hd M (f.left t') hix hdx h1x
    -- the map `b : V → H` classifying `D`, with `b^* 𝒪(𝒟 − D₀) = L|_V`
    obtain ⟨b, ⟨eb, heb⟩, -⟩ := h𝒟.universal iv hiv
    have hdb : divLine 𝒳 hiv = specializeLine 𝒳 b (divLine 𝒳 h𝒟.isRelDivisor) :=
      divLine_eq_specializeLine 𝒳 hc.1 hc.2.2 b hiv eb heb
    have hbE : specializeLine 𝒳 b E = specializeLine 𝒳 (restrictToι T V) L := by
      rw [hE' b, ← hdb, hdv, hM, map_add, specializeLine_specializeLine, hbase]
      abel
    -- `b` maps `f(t′)` into `W`, as `a` does `t′`: the classifying maps agree at `t′`
    obtain ⟨yh, hyh⟩ := exists_lift_restrictToι V (p ≫ f) (by
      rintro _ ⟨w, rfl⟩
      change f.left (p.left w) ∈ V
      rw [hpt]
      exact hxV)
    have hab : ay = yh ≫ b := eq_of_diffLine_eq_add_twist 𝒳 hd h𝒟 hi₀
      (fun w ↦ (ha (p.left w)).1) (N₀ := 0) (by
        rw [map_zero, add_zero, hay, ← specializeLine_specializeLine, hbE,
          specializeLine_specializeLine, hyh])
    have hbw : b.left (yh.left w₀) ∈ W := by
      have h := congrArg (fun m : Tt ⟶ RelPic.over H ↦ m.left w₀) hab
      change a.left (p.left w₀) = b.left (yh.left w₀) at h
      rw [← h, hpt]
      exact (hW _).mpr (ha t')
    -- the neighbourhood `V′ = b⁻¹(W)` of `f(t′)`
    let V' : T.left.Opens := ⟨V.ι.base '' (b.left ⁻¹ᵁ W : Set (restrictTo T V).left),
      V.ι.isOpenEmbedding.isOpenMap _ (b.left ⁻¹ᵁ W).isOpen⟩
    have hV'V : V' ≤ V := by
      rintro _ ⟨v, -, rfl⟩
      exact v.2
    obtain ⟨j, hj⟩ := exists_lift_restrictToι V (restrictToι T V') (by
      rintro _ ⟨u, rfl⟩
      exact hV'V u.2)
    refine ⟨V', ⟨yh.left w₀, hbw, ?_⟩, j ≫ b, 0, fun u ↦ (hW _).mp ?_, ?_⟩
    · have h := congrArg (fun m : Tt ⟶ T ↦ m.left w₀) hyh
      change V.ι (yh.left w₀) = f.left (p.left w₀) at h
      rw [h, hpt]
    · obtain ⟨v, hv, hvu⟩ := u.2
      have hu : V.ι (j.left u) = V'.ι u := congrArg (fun m : restrictTo T V' ⟶ T ↦ m.left u) hj
      change b.left (j.left u) ∈ W
      rw [V.ι.isOpenEmbedding.injective (hu.trans hvu.symm)]
      exact hv
    · rw [map_zero, add_zero, ← specializeLine_specializeLine, hbE, specializeLine_specializeLine,
        hj]
  -- `U` is the union of the opens of `Spec A` over which the condition holds.
  let P (V : (Spec (.of A)).Opens) : Prop :=
    LocusCond 𝒳 h𝒟.isRelDivisor hi₀ (specializeLine 𝒳 (restrictToι T V) L)
  refine ⟨⨆ V : {V // P V}, V.1, fun {T'} f ↦ ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩⟩
  · rintro _ ⟨t', rfl⟩
    obtain ⟨V, hxV, hV⟩ := key f hf t'
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩
  · have cov (t' : T'.left) : ∃ V : {V // P V}, t' ∈ f.left ⁻¹ᵁ V.1 := by
      obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp (SetLike.mem_coe.mp (hf ⟨t', rfl⟩))
      exact ⟨V, hV⟩
    refine LocusCond.of_cover 𝒳 hd s h𝒟 hi₀ _ (fun V : {V // P V} ↦ f.left ⁻¹ᵁ V.1) cov
      fun V ↦ ?_
    obtain ⟨f', hf'⟩ := exists_lift_restrictToι V.1 (restrictToι T' (f.left ⁻¹ᵁ V.1) ≫ f) (by
      rintro _ ⟨u, rfl⟩
      exact u.2)
    rw [specializeLine_specializeLine, ← hf', ← specializeLine_specializeLine]
    exact LocusCond.specialize 𝒳 V.2 f'

/-- (The locus of the open chart, for `RelPic.exists_isOpenChart_of_isUniversalDivisor`.) Under
the hypotheses of `RelPic.exists_neutralAt_locus`, let `𝒟` be a universal relative divisor of
degree `g = h¹(𝒪_{X_s})` over `H`, `D₀` a relative divisor of degree `g` over `R`, and `W ⊆ H` the
set of divisors `D` with `h¹(𝒪(D)) = 0` and `𝒪(D − D₀)` neutral. For a family `L` on `𝒳 ×_R T`
there is an open `U ⊆ T` such that `f : T′ → T` factors through `U` exactly when `f^* L` is
`𝒪(D − D₀)`, up to a class from `T′`, for a family `D` of divisors in `W` over `T′`. (`L` need not
be neutral: `U` lies in the open locus where it is.)

BLR 9.3/5 and 9.3/6, pp. 256–257. Proof by noetherian approximation (EGA IV₃, 8.5.2 and 8.9.1):
locally on `T`, `L` comes from a finitely generated `R`-algebra
(`RelPic.exists_descent_finiteType`), where `RelPic.exists_locus_of_isUniversalDivisor_finiteType`
gives the locus. The local loci glue,
as the condition on `f` is local on `T′`: the classifying maps to `H` glue by their uniqueness
(`RelPic.eq_of_diffLine_eq_add_twist`), and the classes from `T′` glue as the section `s`
rigidifies them (`RelPic.based_family_ext`). -/
theorem exists_locus_of_isUniversalDivisor [IsAlgClosed (IsLocalRing.ResidueField R)]
    [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    [Smooth (genericFibre 𝒳).π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    (s : SFT.base _ ⟶ 𝒳)
    {V : Type} [Fintype V] {C : V → SmoothProjCurve (IsLocalRing.ResidueField R)}
    (ν : ∀ v, (C v).toSFT ⟶ specialFibre 𝒳) (hν : ReducedCurve.IsNormalization ν)
    (hh : ReducedCurve.h1 (specialFibre 𝒳) = ∑ v, ReducedCurve.h1 (C v).toSFT)
    {H : SFT (Spec (.of R))} {Z Z₀ : Scheme.{0}} {𝒟 : Z ⟶ pullback 𝒳.π (RelPic.over H).hom}
    (h𝒟 : IsUniversalDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) H 𝒟)
    {i₀ : Z₀ ⟶ pullback 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom}
    (hi₀ : IsRelDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) i₀)
    {T : Over (Spec (.of R))} (L : Lines 𝒳 T) :
    ∃ U : T.left.Opens, ∀ {T' : Over (Spec (.of R))} (f : T' ⟶ T),
      (∃ (a : T' ⟶ RelPic.over H) (N : T'.left.Pic),
        (∀ t, HasFibreH 𝒳 (divLine 𝒳 h𝒟.isRelDivisor) (a.left t) 1 0 ∧
          NeutralAt 𝒳 (diffLine 𝒳 h𝒟.isRelDivisor hi₀) (a.left t)) ∧
        specializeLine 𝒳 a (diffLine 𝒳 h𝒟.isRelDivisor hi₀) =
          specializeLine 𝒳 f L + twist 𝒳 N) ↔
      Set.range f.left.base ⊆ (U : Set T.left) := by
  -- Locally on `T`, `L` comes from a finitely generated `R`-algebra, where the locus exists.
  have loc (x : T.left) : ∃ U W : T.left.Opens, x ∈ U ∧ (W : Set T.left) ⊆ U ∧
      ∀ {T' : Over (Spec (.of R))} (f : T' ⟶ T), Set.range f.left.base ⊆ U →
        (LocusCond 𝒳 h𝒟.isRelDivisor hi₀ (specializeLine 𝒳 f L) ↔
          Set.range f.left.base ⊆ W) := by
    obtain ⟨U, hxU, A, _, _, _, g, L₀, hg⟩ := exists_descent_finiteType 𝒳 L x
    obtain ⟨V₀, hV₀⟩ :=
      exists_locus_of_isUniversalDivisor_finiteType 𝒳 hd s ν hν hh h𝒟 hi₀ A L₀
    refine ⟨U, ⟨U.ι.base '' (g.left ⁻¹ᵁ V₀ : Set (restrictTo T U).left),
      U.ι.isOpenEmbedding.isOpenMap _ (g.left ⁻¹ᵁ V₀).isOpen⟩, hxU, ?_, fun {T'} f hf ↦ ?_⟩
    · rintro _ ⟨u, -, rfl⟩
      exact u.2
    obtain ⟨f', rfl⟩ : ∃ f' : T' ⟶ restrictTo T U, f' ≫ restrictToι T U = f :=
      ⟨Over.homMk (IsOpenImmersion.lift U.ι f.left (by rwa [Scheme.Opens.range_ι])) (by
        change _ ≫ U.ι ≫ T.hom = _
        rw [IsOpenImmersion.lift_fac_assoc]
        exact Over.w f), Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
    rw [← specializeLine_specializeLine, ← hg, specializeLine_specializeLine]
    refine (hV₀ (f' ≫ g)).trans ?_
    simp only [Set.range_subset_iff]
    refine forall_congr' fun t' ↦ ?_
    change g.left.base (f'.left.base t') ∈ V₀ ↔
      U.ι.base (f'.left.base t') ∈ U.ι.base '' (g.left ⁻¹ᵁ V₀ : Set (restrictTo T U).left)
    rw [U.ι.isOpenEmbedding.injective.mem_set_image]
    rfl
  choose U W hxU hWU hloc using loc
  refine ⟨⨆ x, W x, fun {T'} f ↦ ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩⟩
  · rintro _ ⟨t', rfl⟩
    have hr : Set.range (restrictToι T' (f.left ⁻¹ᵁ U (f.left t')) ≫ f).left.base ⊆
        U (f.left t') := by
      rintro _ ⟨u, rfl⟩
      exact u.2
    have h := (hloc (f.left t') _ hr).mp (by
      rw [← specializeLine_specializeLine]
      exact LocusCond.specialize 𝒳 hf _)
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨_, h ⟨(⟨t', hxU _⟩ : f.left ⁻¹ᵁ U (f.left t')), rfl⟩⟩
  · have cov (t' : T'.left) : ∃ x, t' ∈ f.left ⁻¹ᵁ W x := by
      obtain ⟨x, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp (SetLike.mem_coe.mp (hf ⟨t', rfl⟩))
      exact ⟨x, hx⟩
    refine LocusCond.of_cover 𝒳 hd s h𝒟 hi₀ _ (fun x ↦ f.left ⁻¹ᵁ W x) cov fun x ↦ ?_
    have hr : Set.range (restrictToι T' (f.left ⁻¹ᵁ W x) ≫ f).left.base ⊆ W x := by
      rintro _ ⟨u, rfl⟩
      exact u.2
    rw [specializeLine_specializeLine]
    exact (hloc x _ (hr.trans (hWU x))).mpr hr

/-- (Piece (b8) of `RelPic.exists_isOpenChart`.) Under the hypotheses of
`RelPic.exists_neutralAt_locus`, let `𝒟` be a universal relative divisor over a smooth
`H = Div^g(X′/R)`, with `g = h¹(𝒪_{X_s})`, and `D₀` a relative divisor of degree `g` over `R` with
`h¹(𝒪(D₀)) = 0` on both fibres. Let `W ⊆ H` be the open set of divisors `D` with `h¹(𝒪(D)) = 0`
and `𝒪(D − D₀)` neutral. With the family `𝒪(D − D₀)` normalized along `s`, `W` is an open chart;
it is smooth over `R` and, as `D₀` is a point of `W`, surjective onto `Spec R`.

BLR 9.3/5 and 9.3/6, pp. 256–257. `W` is open by `RelPic.isOpen_hasFibreH_one_zero` and
`RelPic.exists_neutralAt_locus`. On `W`, `h⁰(𝒪(D_t)) = 1` by Riemann–Roch, so two maps to `W` with
the same pullback of the family agree by `RelPic.IsRelDivisor.exists_iso_of_divLine_eq` and the
universality of `𝒟`. For a neutral based `L` on `𝒳 ×_R T`, the locus is where `L ⊗ 𝒪(D₀)` has
`h¹ = 0`, so that its direct image is a line bundle compatible with base change, and where the
zero scheme of the evaluation section is finite and lies in `X′`
(`RelPic.exists_isRelDivisor_locus`).

Proof: from `RelPic.isOpen_hasFibreH_one_zero`, `RelPic.exists_neutralAt_locus`,
`RelPic.IsRelDivisor.exists_iso_of_divLine_eq`, `RelPic.IsRelDivisor.restrictTo_top`,
`RelPic.IsRelDivisor.hasFibreH_zero_one` and `RelPic.exists_locus_of_isUniversalDivisor`. -/
theorem exists_isOpenChart_of_isUniversalDivisor [IsAlgClosed (IsLocalRing.ResidueField R)]
    [IsProjective 𝒳.π] [Flat 𝒳.π] [GeometricallyConnected 𝒳.π] [GeometricallyReduced 𝒳.π]
    [Smooth (genericFibre 𝒳).π] (hd : topologicalKrullDim (specialFibre 𝒳).X = 1)
    (s : SFT.base _ ⟶ 𝒳)
    {V : Type} [Fintype V] {C : V → SmoothProjCurve (IsLocalRing.ResidueField R)}
    (ν : ∀ v, (C v).toSFT ⟶ specialFibre 𝒳) (hν : ReducedCurve.IsNormalization ν)
    (hh : ReducedCurve.h1 (specialFibre 𝒳) = ∑ v, ReducedCurve.h1 (C v).toSFT)
    {H : SFT (Spec (.of R))} [Smooth H.π] {Z Z₀ : Scheme.{0}}
    {𝒟 : Z ⟶ pullback 𝒳.π (RelPic.over H).hom}
    (h𝒟 : IsUniversalDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) H 𝒟)
    {i₀ : Z₀ ⟶ pullback 𝒳.π (RelPic.over (SFT.base (Spec (.of R)))).hom}
    (hi₀ : IsRelDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) i₀)
    (h1 : ∀ t, HasFibreH 𝒳 (divLine 𝒳 hi₀) t 1 0) :
    ∃ (W : SFT (Spec (.of R))) (j : RelPic.over W ⟶ RelPic.over H), IsOpenImmersion j.left ∧
      Set.range j.left.base = {t | HasFibreH 𝒳 (divLine 𝒳 h𝒟.isRelDivisor) t 1 0 ∧
        NeutralAt 𝒳 (diffLine 𝒳 h𝒟.isRelDivisor hi₀) t} ∧
      IsOpenChart 𝒳 s W (normalize 𝒳 s (specializeLine 𝒳 j (diffLine 𝒳 h𝒟.isRelDivisor hi₀))) ∧
      Smooth W.π ∧ Surjective W.π := by
  have : IsProper 𝒳.π := IsProjective.isProper _
  have := LocallyOfFiniteType.isLocallyNoetherian H.π
  obtain ⟨N, hN⟩ := exists_neutralAt_locus 𝒳 hd ν hν hh (T := RelPic.over H)
    h𝒟.isRelDivisor hi₀
  set E := diffLine 𝒳 h𝒟.isRelDivisor hi₀ with hE
  -- The open `U ⊆ H` of divisors `D` with `h¹(𝒪(D)) = 0` and `𝒪(D − D₀)` neutral.
  let U : H.X.Opens := ⟨{t | HasFibreH 𝒳 (divLine 𝒳 h𝒟.isRelDivisor) t 1 0},
    isOpen_hasFibreH_one_zero 𝒳 (T := RelPic.over H) _⟩ ⊓ N
  have hU (t : H.X) :
      t ∈ U ↔ HasFibreH 𝒳 (divLine 𝒳 h𝒟.isRelDivisor) t 1 0 ∧ NeutralAt 𝒳 E t := by
    rw [← hN t]
    rfl
  have : IsSFT U.ι := {}
  let W : SFT (Spec (.of R)) := ⟨U.toScheme, U.ι ≫ H.π⟩
  let j : RelPic.over W ⟶ RelPic.over H := Over.homMk U.ι rfl
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have hjU (y : W.X) : j.left y ∈ U := y.2
  have hrange : Set.range j.left.base =
      {t | HasFibreH 𝒳 (divLine 𝒳 h𝒟.isRelDivisor) t 1 0 ∧ NeutralAt 𝒳 E t} := by
    rw [show j.left = U.ι from rfl, Scheme.Opens.range_ι]
    ext t
    exact hU t
  -- The class of a pullback of `𝒟` is the pullback of `𝒪(𝒟)`.
  have hc := h𝒟.isRelDivisor.cartier.choose_spec.choose_spec
  have hdiv {T' : Over (Spec (.of R))} (b : T' ⟶ RelPic.over H) {Z' : Scheme.{0}}
      {i' : Z' ⟶ pullback 𝒳.π T'.hom}
      (hi' : IsRelDivisor 𝒳 (ReducedCurve.h1 (specialFibre 𝒳)) i')
      (e : Z' ≅ pullback 𝒟 (changeParam 𝒳 b)) (he : e.hom ≫ pullback.snd _ _ = i') :
      divLine 𝒳 hi' = specializeLine 𝒳 b (divLine 𝒳 h𝒟.isRelDivisor) :=
    divLine_eq_specializeLine 𝒳 hc.1 hc.2.2 b hi' e he
  have hE' {T' : Over (Spec (.of R))} (b : T' ⟶ RelPic.over H) :
      specializeLine 𝒳 b E = specializeLine 𝒳 b (divLine 𝒳 h𝒟.isRelDivisor) -
        specializeLine 𝒳 (toBaseOver T') (divLine 𝒳 hi₀) := by
    rw [hE, diffLine, map_sub, specializeLine_specializeLine,
      show b ≫ toBaseOver (RelPic.over H) = toBaseOver T' by ext; simpa using Over.w b]
  refine ⟨W, j, this, hrange,
    ⟨?_, based_normalize 𝒳 s _, ?_, ?_⟩, (inferInstance : Smooth (U.ι ≫ H.π)), ?_⟩
  · -- neutral
    intro K _ _ i x
    have : Unique (Over.mk i).left := inferInstanceAs (Unique (Sp K))
    rw [specialize_normalize, normalize_eq_self, specializeLine_specializeLine]
    exact ((hU _).mp (hjU (x.left default))).2 i (x ≫ j) ⟨default, rfl⟩
  · -- injective
    intro T g g' hgg
    simp only [specialize_normalize, specializeLine_specializeLine] at hgg
    obtain ⟨N₀, hN₀⟩ := (normalize_eq_normalize_iff 𝒳 s).mp hgg
    have key : g ≫ j = g' ≫ j := eq_of_diffLine_eq_add_twist 𝒳 hd h𝒟 hi₀
      (fun t ↦ ((hU _).mp (hjU (g.left t))).1) hN₀
    apply Over.OverMorphism.ext
    have hl := congrArg CommaMorphism.left key
    simp only [Over.comp_left, j, Over.homMk_left] at hl
    exact (cancel_mono U.ι).mp hl
  · -- locus
    intro T L _ hLs
    obtain ⟨O, hO⟩ := exists_locus_of_isUniversalDivisor 𝒳 hd s ν hν hh h𝒟 hi₀ L
    refine ⟨O, fun {T'} f ↦ ?_⟩
    rw [← hO f]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g ≫ j, atBase 𝒳 s (specializeLine 𝒳 (g ≫ j) E),
        fun t ↦ (hU _).mp (hjU _), ?_⟩
      rw [specialize_normalize, specializeLine_specializeLine, normalize_apply] at hg
      rw [← hg]
      abel
    · rintro ⟨a, N', ha, haE⟩
      have hr : Set.range a.left.base ⊆ Set.range j.left.base := by
        rintro _ ⟨t, rfl⟩
        rw [hrange]
        exact ha t
      let g : T' ⟶ RelPic.over W := Over.homMk (IsOpenImmersion.lift j.left a.left hr) (by
        change IsOpenImmersion.lift j.left a.left hr ≫ j.left ≫ H.π = T'.hom
        rw [← Category.assoc, IsOpenImmersion.lift_fac]
        exact Over.w a)
      have hgj : g ≫ j = a := Over.OverMorphism.ext (IsOpenImmersion.lift_fac j.left a.left hr)
      refine ⟨g, ?_⟩
      rw [specialize_normalize, specializeLine_specializeLine, hgj, haE,
        ← (normalize_eq_normalize_iff 𝒳 s).mpr ⟨N', rfl⟩, normalize_apply,
        show atBase 𝒳 s (specializeLine 𝒳 f L) = 0 from Based.specialize 𝒳 s f hLs, map_zero,
        sub_zero]
  · -- surjective
    obtain ⟨f₀, ⟨e₀, he₀⟩, -⟩ := h𝒟.universal i₀ hi₀
    have hf₀ := hdiv f₀ hi₀ e₀ he₀
    have hsec : f₀.left ≫ H.π = 𝟙 _ := Over.w f₀
    refine ⟨fun p ↦ ?_⟩
    have hp : f₀.left p ∈ U := by
      refine (hU _).mpr ⟨(hasFibreH_specializeLine_iff 𝒳 f₀ _ p 1 0).mp (hf₀ ▸ h1 p), ?_⟩
      intro K _ _ i x hx
      have : Unique (Over.mk i).left := inferInstanceAs (Unique (Sp K))
      have : IsReduced (Over.mk i).left := inferInstanceAs (IsReduced (Sp K))
      -- `x` factors through the section `f₀`, a closed immersion.
      have hxl : x.left = i ≫ f₀.left := by
        have : IsClosedImmersion (f₀.left ≫ H.π) := by rw [hsec]; infer_instance
        have := IsClosedImmersion.of_comp f₀.left H.π
        have : Surjective (pullback.fst x.left f₀.left) := ⟨fun y ↦ by
          obtain ⟨y', hy'⟩ := hx
          obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := x.left)
            (g := f₀.left) y p (by rw [Subsingleton.elim y y']; exact hy')
          exact ⟨z, hz⟩⟩
        have := isIso_of_isClosedImmersion_of_surjective (pullback.fst x.left f₀.left)
        have h₁ : x.left = inv (pullback.fst x.left f₀.left) ≫ pullback.snd x.left f₀.left ≫
            f₀.left := by
          rw [← pullback.condition, IsIso.inv_hom_id_assoc]
        have h₂ : inv (pullback.fst x.left f₀.left) ≫ pullback.snd x.left f₀.left = i := by
          have := congrArg (· ≫ H.π) h₁
          simp only [Category.assoc, hsec, Category.comp_id] at this
          rw [← this]
          exact Over.w x
        rw [h₁, ← Category.assoc, h₂]
      have hxe : x = toBaseOver (Over.mk i) ≫ f₀ := Over.OverMorphism.ext (by simpa using hxl)
      have h0 : specializeLine 𝒳 f₀ E = 0 := by
        rw [hE', ← hf₀, show toBaseOver (RelPic.over (SFT.base (Spec (.of R)))) = 𝟙 _ by
          ext; simp, specializeLine_id, sub_self]
      rw [hxe, ← specializeLine_specializeLine, h0, map_zero]
      exact PicCore.algTrivial_zero
    exact ⟨⟨f₀.left p, hp⟩, congr($hsec p)⟩

end SectionConjecture.RelPic
