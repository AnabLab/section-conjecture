import SectionConjecture.PartI.LocalCoverQuotient
import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Foundations.AbelianImage
import SectionConjecture.Foundations.DeckAction
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange

/-!
# The objects of §4: two levels of the deck group (#586)

Item L2 of the Theorem 5.1 work list (#557, #586), splitlocal.tex l.13–75. The setting is that of
`GoodModels`: a curve `X/k` with a point `z`, `A = J_k`, good models `𝒢` over `O`, and a geometric
point: `Ω` over `k` with a valuation subring `V` over `O`.

* `tate 𝒥 Ω p = T = T_p A(Ω)` and `connected 𝒢 hV p = L ⊆ T`, the kernel of reduction, so that
  `T/L = U` (l.15–21);
* `levelSubmodule 𝒢 hV p b n = p^b L + p^n T` and `levelQuot = T_{b,n} = T/(p^b L + p^n T)`
  (l.52–55);
* `torsionPoint n : T → A[p^n](Ω)` and `subgroupOf M n`, the image of `M ⊆ T` in `A[p^n](Ω)`;
* `YQuotient n` and `ZQuotient b n`: the quotients `Y_n = C_n / L` and `Z_n = C_n / (p^b L)` of
  the local cover at `N = p^n`, as `CoverQuotient`s (l.24–27, l.52–60). Their existence is a goal;
  later steps take them as parameters. The draft writes `Z_n = C_b ×_{Y_b} Y_n`;
* `deckQuot qZ : T_{b,n} → Aut((Z_n)_Ω)`: the deck action of `T_{b,n}` on `Z_n` (l.58–62);
* `wImage 𝒢 hV p b n W ⊆ T_{b,n}`: the elements `p^{b-1} w` for `w ∈ W`. Here `W` is a parameter,
  a submodule of `T`; the draft's `W ⊆ L/pL` (l.37–50, defined in §3) is `W/pL` for `pL ⊆ W ⊆ L`.
  The hypotheses on `W` are added where they are used;
* `projectorNum qZ 𝒥Z W = |W| E = |W| − Σ_{w ∈ W} [p^{b-1} w]` in `End((J'_n)_Ω)`, for the
  Jacobian `J'_n = J_{Z_n}` given by `𝒥Z` (eq:smallE, l.63–70). For `W` of dimension `f` over
  `𝔽_p` the draft's `p^f` is `|W|`;
* `smallE qZ 𝒥Z W ∈ End(J'_n)`: the endomorphism over `k` whose base change to `Ω` is
  `projectorNum`. It is defined as such an endomorphism if one exists, and `0` otherwise; that it
  exists is a goal. Base change of homomorphisms is injective, so it is unique;
* `imageAV`, `imageProj`, `imageIncl`: `B_n`, `a_n : J'_n → B_n` and `i_n : B_n → J'_n`, the
  image factorization of `smallE` (`AbelianVariety.exists_image_factorization`), so that
  `i_n a_n = smallE` (`imageProj_imageIncl`), `a_n` is surjective and `i_n` is a closed immersion.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pointwise

namespace SectionConjecture.SplitLocal

open LocalCover

variable {k : Type} [Field k] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)
  {O : ValuationSubring k} (𝒢 : GoodModels 𝒥 z O)
  (Ω : Type) [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  (hV : V.comap (algebraMap k Ω) = O) (p : ℕ) [Fact p.Prime]

/-! ### The Tate module, its connected part and the levels -/

/-- `A(Ω) ≅ J(Ω)`: the points of `A = J_k` are those of `J`. -/
def jacPointEquiv : (ofTC (jac 𝒥 k)).Point Ω ≃+ (ofTC 𝒥.J).Point Ω :=
  AV.baseChangePointEquiv (ofTC 𝒥.J) Ω

/-- `T = T_p A(Ω)`, the `p`-adic Tate module of `A(Ω)`. -/
abbrev tate : Type :=
  TauCeti.TateModule p ((ofTC 𝒥.J).Point Ω)

variable {Ω}

/-- `L ⊆ T`: the kernel of the reduction `T → U`, the Tate module of the connected part of
`𝒜[p^∞]` (splitlocal.tex l.15–21). -/
abbrev connected : Submodule ℤ_[p] (tate 𝒥 Ω p) :=
  𝒢.jac.connectedTate hV p

/-- `p^b L + p^n T ⊆ T` (splitlocal.tex l.52–55). -/
def levelSubmodule (b n : ℕ) : Submodule ℤ_[p] (tate 𝒥 Ω p) :=
  ((p : ℤ_[p]) ^ b) • connected 𝒥 z 𝒢 hV p ⊔ ((p : ℤ_[p]) ^ n) • ⊤

/-- `T_{b,n} = T/(p^b L + p^n T)` (splitlocal.tex l.52–55), the geometric deck group of
`Z_n → X`. -/
abbrev levelQuot (b n : ℕ) : Type :=
  tate 𝒥 Ω p ⧸ levelSubmodule 𝒥 z 𝒢 hV p b n

/-! ### Torsion points and the subgroups of translations -/

/-- The image `t mod p^n ∈ A[p^n](Ω)` of `t ∈ T`. -/
def torsionPoint (n : ℕ) : tate 𝒥 Ω p →+ Torsion 𝒥 k Ω (p ^ n) where
  toFun t := ⟨(jacPointEquiv 𝒥 Ω).symm (TauCeti.TateModule.proj n t : (ofTC 𝒥.J).Point Ω),
    AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp (TauCeti.TateModule.proj n t).2,
        map_zero])⟩
  map_zero' := Subtype.ext (by simp)
  map_add' s t := Subtype.ext (by simp)

/-- The image in `A[p^n](Ω)` of a submodule `M ⊆ T`. -/
def subgroupOf (M : Submodule ℤ_[p] (tate 𝒥 Ω p)) (n : ℕ) :
    AddSubgroup (Torsion 𝒥 k Ω (p ^ n)) :=
  M.toAddSubgroup.map (torsionPoint 𝒥 p n)

/-! ### The covers `Y_n` and `Z_n` -/

variable (Ω) in
/-- **`Y_n = C_n / L`** (splitlocal.tex l.24–27): the quotient of the local cover at level `p^n`
by the image of `L`. Its geometric deck group over `X` is `U/p^n U`. -/
abbrev YQuotient (n : ℕ) : Type 1 :=
  CoverQuotient 𝒥 z Ω (p ^ n) (subgroupOf 𝒥 p (connected 𝒥 z 𝒢 hV p) n)

variable (Ω) in
/-- **`Z_n = C_n / (p^b L)`** (splitlocal.tex l.52–60): the quotient of the local cover at level
`p^n` by the image of `p^b L + p^n T`, with quotient map `π_n = q.π : C_n → Z_n`. Its geometric deck
group over `X` is `T_{b,n}`, and the draft writes it as `C_b ×_{Y_b} Y_n`. -/
abbrev ZQuotient (b n : ℕ) : Type 1 :=
  CoverQuotient 𝒥 z Ω (p ^ n) (subgroupOf 𝒥 p (levelSubmodule 𝒥 z 𝒢 hV p b n) n)

variable {𝒥 z 𝒢 hV p}

/-- The deck action of `T` on `(Z_n)_Ω`, through `A[p^n](Ω)`. -/
def deckTate {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) :
    tate 𝒥 Ω p →+ Additive (Aut (qZ.curve.baseChange Ω)) :=
  (MonoidHom.toAdditiveRight qZ.deck).comp (torsionPoint 𝒥 p n)

theorem deckTate_of_mem {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) {t : tate 𝒥 Ω p}
    (ht : t ∈ levelSubmodule 𝒥 z 𝒢 hV p b n) : deckTate qZ t = 0 :=
  congrArg Additive.ofMul (qZ.deck_eq_one_of_mem (t := torsionPoint 𝒥 p n t) ⟨t, ht, rfl⟩)

/-- **The deck action of `T_{b,n}` on `(Z_n)_Ω`** (splitlocal.tex l.58–62). -/
def deckQuot {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) :
    levelQuot 𝒥 z 𝒢 hV p b n →+ Additive (Aut (qZ.curve.baseChange Ω)) :=
  QuotientAddGroup.lift (levelSubmodule 𝒥 z 𝒢 hV p b n).toAddSubgroup (deckTate qZ)
    fun _ ht ↦ deckTate_of_mem qZ ht

@[simp]
theorem deckQuot_mk {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (t : tate 𝒥 Ω p) :
    deckQuot qZ (Submodule.Quotient.mk t) = deckTate qZ t :=
  rfl

/-! ### The projector `E` and the image `B_n` -/

variable (𝒢 hV p) in
/-- The elements `p^{b-1} w ∈ T_{b,n}` for `w ∈ W` (splitlocal.tex l.58–62): the brackets of
eq:smallE are the deck action of these elements of `L/p^b L ⊆ T_{b,n}`. -/
def wImage (b n : ℕ) (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) :
    Submodule ℤ_[p] (levelQuot 𝒥 z 𝒢 hV p b n) :=
  (((p : ℤ_[p]) ^ (b - 1)) • W).map (levelSubmodule 𝒥 z 𝒢 hV p b n).mkQ

/-- **`|W| E = |W| − Σ_{w ∈ W} [p^{b-1} w]`** on `(J'_n)_Ω` (eq:smallE, splitlocal.tex l.63–70),
where `J'_n` is the Jacobian of `Z_n` given by `𝒥Z` and `[·]` is the action of the deck
translations of `Z_n` on its Jacobian. For `W` of dimension `f` the factor `|W|` is the draft's
`p^f`. -/
def projectorNum {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) : AbelianVariety.End (𝒥Z.J.baseChange Ω) :=
  (Nat.card (wImage 𝒢 hV p b n W) : ℤ) • 1 -
    ∑ᶠ x ∈ (wImage 𝒢 hV p b n W : Set (levelQuot 𝒥 z 𝒢 hV p b n)),
      𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ x))

open Classical in
/-- **The projector over `k`**: the endomorphism `p^f E` of `J'_n` (eq:smallE; "the rational
projector `E` is defined over `k`", splitlocal.tex l.72–74), i.e. an endomorphism whose base change
to `Ω` is `projectorNum`. It is defined as such an endomorphism if one exists, and `0` otherwise;
base change is injective, so it is unique. That it exists, for `W` stable under `Aut(Ω/k)`, is a
goal. -/
def smallE {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) : AbelianVariety.End 𝒥Z.J :=
  if h : ∃ e : AbelianVariety.End 𝒥Z.J,
      AbelianVariety.End.baseChange 𝒥Z.J Ω e = projectorNum qZ 𝒥Z W then h.choose else 0

/-- `smallE` has base change `projectorNum` when such an endomorphism over `k` exists. -/
theorem baseChange_smallE {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p))
    (h : ∃ e : AbelianVariety.End 𝒥Z.J,
      AbelianVariety.End.baseChange 𝒥Z.J Ω e = projectorNum qZ 𝒥Z W) :
    AbelianVariety.End.baseChange 𝒥Z.J Ω (smallE qZ 𝒥Z W) = projectorNum qZ 𝒥Z W := by
  rw [smallE, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- **`B_n`** (eq:smallE): the image of `smallE` in `J'_n`. -/
def imageAV {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) : AbelianVariety k :=
  (AbelianVariety.exists_image_factorization
    (AbelianVariety.End.toHom (smallE qZ 𝒥Z W))).choose

/-- **`a_n : J'_n → B_n`** (eq:smallE): the corestriction of `smallE` to its image. -/
def imageProj {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) : 𝒥Z.J ⟶ imageAV qZ 𝒥Z W :=
  (AbelianVariety.exists_image_factorization
    (AbelianVariety.End.toHom (smallE qZ 𝒥Z W))).choose_spec.choose

/-- **`i_n : B_n → J'_n`** (eq:smallE): the inclusion of the image of `smallE`. -/
def imageIncl {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) : imageAV qZ 𝒥Z W ⟶ 𝒥Z.J :=
  (AbelianVariety.exists_image_factorization
    (AbelianVariety.End.toHom (smallE qZ 𝒥Z W))).choose_spec.choose_spec.choose

/-- **`i_n a_n = p^f E`** (eq:smallE), by construction. -/
theorem imageProj_imageIncl {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) :
    imageProj qZ 𝒥Z W ≫ imageIncl qZ 𝒥Z W = AbelianVariety.End.toHom (smallE qZ 𝒥Z W) :=
  (AbelianVariety.exists_image_factorization
    (AbelianVariety.End.toHom (smallE qZ 𝒥Z W))).choose_spec.choose_spec.choose_spec.1

/-- `a_n` is surjective. -/
theorem surjective_imageProj {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) :
    Surjective (AbelianVariety.Hom.toOverHom (imageProj qZ 𝒥Z W)).left :=
  (AbelianVariety.exists_image_factorization
    (AbelianVariety.End.toHom (smallE qZ 𝒥Z W))).choose_spec.choose_spec.choose_spec.2.1

/-- `i_n` is a closed immersion: `B_n` is the actual image. -/
theorem isClosedImmersion_imageIncl {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) :
    IsClosedImmersion (AbelianVariety.Hom.toOverHom (imageIncl qZ 𝒥Z W)).left :=
  (AbelianVariety.exists_image_factorization
    (AbelianVariety.End.toHom (smallE qZ 𝒥Z W))).choose_spec.choose_spec.choose_spec.2.2

end SectionConjecture.SplitLocal
