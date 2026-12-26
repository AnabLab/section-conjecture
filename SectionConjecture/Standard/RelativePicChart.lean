import SectionConjecture.Standard.NeutralLocus
import SectionConjecture.Standard.RelativePicFunctor
import SectionConjecture.Standard.SpecialFibreDivisor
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

/-- An open subscheme `V ⊆ T` as a parameter scheme. -/
abbrev restrictTo (T : Over S) (V : T.left.Opens) : Over S :=
  Over.mk (V.ι ≫ T.hom)

/-- The inclusion of an open subscheme `V ⊆ T` of parameter schemes. -/
abbrev restrictToι (T : Over S) (V : T.left.Opens) : restrictTo T V ⟶ T :=
  Over.homMk V.ι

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
  have : IsProper (pullback.snd i c ≫ pullback.snd 𝒳.π (restrictTo T V).hom) :=
    MorphismProperty.of_isPullback sq inferInstance
  have hqf : LocallyQuasiFinite (pullback.snd i c ≫ pullback.snd 𝒳.π (restrictTo T V).hom) :=
    locallyQuasiFinite_iff_isFinite_fiber.mpr hfin
  have key := Standard.FibrewiseCartier.isRegular_and_flat_of_locallyQuasiFinite
    (IsPullback.of_hasPullback 𝒳.π (restrictTo T V).hom) (hw.le.map j.continuous)
    (fun e ↦ hw.ne' (hj.isClosedEmbedding.injective e)) (hjπ _) (hjπ _) hσ
  refine ⟨⟨_, _, hM.pull c, key.1, hσ⟩, key.2, .of_isProper_of_locallyQuasiFinite _, fun t ↦ ?_,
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
(`RelPic.exists_isRelDivisor_locus`). -/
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
  sorry

end SectionConjecture.RelPic
