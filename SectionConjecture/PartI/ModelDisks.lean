import SectionConjecture.PartI.GenericValuation
import SectionConjecture.PartI.ChartDisk

/-!
# The residue disks of a good model (step D3.8 of #869, the geometric part)

Let `F/ℂ_p` be the function field of a curve `X` with a good model `𝒳` over `𝒪_{ℂ_p}`, and `O_Y`
the valuation of the generic point `ξ` of the special fibre `𝒳_s`
(`GoodModel.IsSpecialFibreValuation`, `GenericValuation.lean`). Its residue field `F_0` is the
function field of `𝒳_s` over `κ = 𝔽̄_p`, so the places `P` of `F_0` are the closed points `x` of
`𝒳_s`.

`exists_modelDisks` gives, for each such `x`, the residue disk `]x[` of D3.8 as a `ResidueDisk`
(`MetroResidueDisk.lean`): the subring `R = 𝒪_{𝒳,x}` of `F`, a coordinate `t ∈ R` and the
expansion `R → 𝒪_{ℂ_p}[[T]]` in `t`. It also records what the proof of D3.8
(`exists_residueDisks_kummer`, `MetroDisks.lean`) needs about them:

* the residue `t̄` of `t` is a uniformizer at `P`;
* the expansion reduces to the `t̄`-adic expansion at `P`: for `g ∈ R` with expansion
  `Σ g_i T^i`, `ḡ − Σ_{i<m} ḡ_i t̄^i` vanishes to order `m` at `P`;
* for `f ∈ F^×` with `|f|_Y = 1` and `div f ∈ p^N Div(F)`, there is a local frame
  `a = f h^{p^N} ∈ R` with `|h|_Y = 1`, whose residue `ā` is a unit at `P`;
* the disks are disjoint: a valuation subring over `𝒪_{ℂ_p}` that contains the rings of two
  different disks is `O_Y`.

The count of the zeros of `df̄/f̄` (`LogDifferential.lean`) and these properties together prove
D3.8.

`exists_modelDisks` is proved here from five parts, stated with the local rings `𝒪_{𝒳,x} ⊂ F`
(`GoodModel.localSubring`, built from the map `φ : Spec O_Y → 𝒳` of `IsSpecialFibreValuation`)
and the relation "`P` is centred at `x`" (`GoodModel.IsCentre`):
* (a) `exists_isCentre`: every place of `F_0` is centred at a closed point of `𝒳_s`;
* (a′) `eq_of_isCentre`: a point is the centre of at most one place;
* (b) `exists_residueDisk_eq_localSubring`: the residue disk with `R = 𝒪_{𝒳,x}` at a closed
  point `x`. It is proved from a standard étale chart at `x` (`exists_standardEtaleChart`, the
  geometry) and `exists_residueDisk_of_standardEtale` (`ChartDisk.lean`, the algebra: Hensel
  lifting and reduction modulo `𝔪`);
* (c) `exists_isUnit_localSubring`: the frame `f h^{p^N}`, a unit of `𝒪_{𝒳,x}`;
* (d) `eq_of_le_localSubring`: a valuation ring over `𝒪_{ℂ_p}` that contains the local rings at
  two different points of `𝒳_s` is `O_Y`.
-/

noncomputable section

open IsLocalRing AlgebraicGeometry CategoryTheory

namespace SectionConjecture

variable (p : ℕ) [Fact p.Prime]

namespace SmoothProjCurve.GoodModel

variable {p} {F : Type} [Field F] [Algebra ℂ_[p] F] {X : SmoothProjCurve ℂ_[p]}

/-- **The map `φ : Spec O_Y → 𝒳` of `IsSpecialFibreValuation`.** `IsSpecialFibreValuation 𝒳 η O_Y`
says that some `φ` has these three properties (`isSpecialFibreValuation_iff`):
* it extends the generic point `Spec F → 𝒳`;
* it maps the closed point of `Spec O_Y` to a point `ξ` that specializes to every point of the
  special fibre, the generic point of `𝒳_s`;
* its map of stalks `𝒪_{𝒳,ξ} → O_Y` is an isomorphism. -/
def IsSpecialFibreMap (𝒳 : X.GoodModel (PadicComplexInt p)) (η : SAV.spec ℂ_[p] F ⟶ X.toOver)
    (OY : OverInt p F) (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) : Prop :=
  Spec.map (CommRingCat.ofHom (algebraMap OY.1 F)) ≫ φ = 𝒳.genericPoint η ∧
    (∀ x : 𝒳.sch.left, 𝒳.sch.hom.base x = IsLocalRing.closedPoint (PadicComplexInt p) →
      φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) ∧
    IsIso (φ.stalkMap (IsLocalRing.closedPoint OY.1))

theorem isSpecialFibreValuation_iff (𝒳 : X.GoodModel (PadicComplexInt p))
    (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (OY : OverInt p F) :
    𝒳.IsSpecialFibreValuation η OY ↔ ∃ φ, 𝒳.IsSpecialFibreMap η OY φ :=
  Iff.rfl

open Classical in
/-- **The local ring `𝒪_{𝒳,x}` as a subring of `F`.** Let `φ : Spec O_Y → 𝒳` map the closed
point to `ξ`. For a point `x` with `ξ ⤳ x`, that is, a point of the special fibre, this is the
image of `𝒪_{𝒳,x} → 𝒪_{𝒳,ξ} → O_Y ⊂ F`: generization, then the map of stalks of `φ`. For other
`x`, where it is not used, it is `⊥`. -/
def localSubring {𝒳 : X.GoodModel (PadicComplexInt p)} {OY : OverInt p F}
    (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) (x : 𝒳.sch.left) : Subring F :=
  if h : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x then
    ((𝒳.sch.left.presheaf.stalkSpecializes h ≫ φ.stalkMap (IsLocalRing.closedPoint OY.1) ≫
      (stalkClosedPointIso (.of OY.1)).hom).hom.range).map OY.1.subtype
  else ⊥

theorem localSubring_le {𝒳 : X.GoodModel (PadicComplexInt p)} {OY : OverInt p F}
    (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) (x : 𝒳.sch.left) :
    localSubring φ x ≤ OY.1.toSubring := by
  unfold localSubring
  split_ifs
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · exact bot_le

/-- **The place `P` of `F_0` is centred at `x`**: the residues in `F_0` of the elements of
`𝒪_{𝒳,x}` (`localSubring`) are integral at `P`. For a closed point `x` of the special fibre these
residues form `𝒪_{𝒳_s,x}`, so this says that `P` is the place of `F_0` at `x`. -/
def IsCentre {𝒳 : X.GoodModel (PadicComplexInt p)} {OY : OverInt p F}
    (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) (x : 𝒳.sch.left)
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) : Prop :=
  ∀ (g : F) (hg : g ∈ localSubring φ x), 0 ≤ P.ord (residue OY.1 ⟨g, localSubring_le φ x hg⟩)

end SmoothProjCurve.GoodModel

open SmoothProjCurve.GoodModel

/-! ### The parts of `exists_modelDisks`

Throughout, `φ : Spec O_Y → 𝒳` is the map of `IsSpecialFibreValuation` (`IsSpecialFibreMap`), and
`ξ` is the image of the closed point, the generic point of the special fibre `𝒳_s`. The points `x`
with `ξ ⤳ x` are the points of `𝒳_s`. -/

section Parts

variable {F : Type} [Field F] [Algebra ℂ_[p] F] (OY : OverInt p F)
  (X : SmoothProjCurve ℂ_[p]) (𝒳 : X.GoodModel (PadicComplexInt p))
  (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
  (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) (hφ : 𝒳.IsSpecialFibreMap η OY φ)

include hη hφ

/-- **(a) Every place of `F_0` has a centre on the special fibre** (part of `exists_modelDisks`;
draft §3, `metrodisks.tex` l.62–80). For every place `P` of `F_0`, there is a closed point `x` of
`𝒳_s` at which `P` is centred (`IsCentre`).

Proof. By `hφ`, the special fibre `𝒳_s` is integral with generic point `ξ`, and its function field
`κ(ξ)` is the residue field `F_0` of `O_Y = 𝒪_{𝒳,ξ}`. `𝒳_s` is proper over `κ`, so the valuation
ring `𝒪_P ⊂ F_0` has a centre `x` on `𝒳_s` (valuative criterion of properness: Hartshorne,
*Algebraic Geometry*, II.4.7; Stacks 0BX5): `Spec 𝒪_P → 𝒳_s` extends the generic point, maps the
closed point to `x`, and `𝒪_{𝒳_s,x} → 𝒪_P` is local. As `𝒪_P ≠ F_0`, `x ≠ ξ`, so `x` is closed,
since `𝒳_s` is a curve. The residue in `F_0` of `g ∈ 𝒪_{𝒳,x}` is the image of `g` under
`𝒪_{𝒳,x} → 𝒪_{𝒳_s,x} ⊂ 𝒪_P`. -/
theorem exists_isCentre (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1))
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) :
    ∃ x : 𝒳.sch.left, φ.base (IsLocalRing.closedPoint OY.1) ⤳ x ∧
      IsClosed ({x} : Set 𝒳.sch.left) ∧ IsCentre φ x P := by
  sorry

/-- **(a′) A point of the special fibre is the centre of at most one place** (part of
`exists_modelDisks`; draft §3, `metrodisks.tex` l.62–80).

Proof. The residues in `F_0` of the elements of `𝒪_{𝒳,x}` form the local ring `𝒪_{𝒳_s,x}`, the
image of `𝒪_{𝒳,x} → 𝒪_{𝒳_s,x} → κ(ξ) = F_0` (the first map is onto, as `𝒳_s → 𝒳` is a closed
immersion). For `x = ξ` this is `F_0`, and no place is centred at `ξ`. Otherwise `x` is a closed
point of the smooth curve `𝒳_s` over `κ`, so `𝒪_{𝒳_s,x}` is a discrete valuation ring with
fraction field `F_0`. A valuation ring of `F_0` other than `F_0` that contains it is equal to it.
So `𝒪_P = 𝒪_Q`, and the normalized valuations of `P` and `Q` agree. -/
theorem eq_of_isCentre (x : 𝒳.sch.left) (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x)
    (P Q : TauCeti.Place (κ p) (ResidueField OY.1)) (hP : IsCentre φ x P)
    (hQ : IsCentre φ x Q) : P = Q := by
  sorry

/-- **(b1) A standard étale chart at a closed point of the special fibre** (part of
`exists_residueDisk_eq_localSubring`; draft §3, `metrodisks.tex` l.62–80). Let `x` be a closed
point of `𝒳_s`. There are an `𝒪_{ℂ_p}`-algebra `S`, standard étale over `𝒪_{ℂ_p}[t]`, an
injective map `ι : S → F` over `𝒪_{ℂ_p}` and a point `ψ : S → κ` over `𝒪_{ℂ_p}` such that:
* `𝒪_{𝒳,x}` (`localSubring`) is the localization of `S` at `ker ψ`: the `g ∈ F` with
  `g ι(s) = ι(a)` for some `a, s ∈ S` with `ψ(s) ≠ 0`;
* `O_Y = 𝒪_{𝒳,ξ}` is the localization of `S` at `𝔪S`, where `𝔪` is the maximal ideal of
  `𝒪_{ℂ_p}`.

Geometrically, `Spec S` is an affine neighbourhood of `x`, `ι` is the inclusion of its ring of
functions into the function field, `ψ` is the point `x`, and `𝔪S` is the generic point `ξ` of
the special fibre. `exists_residueDisk_of_standardEtale` (`ChartDisk.lean`) builds the residue
disk at `x` from these data.

Proof.
* `𝒳` is integral: it is flat over `𝒪_{ℂ_p}`, so its generic fibre `X` is dense, and it is
  reduced, being smooth.
* Take an affine open `Spec A ∋ x`. `A` is of finite presentation over `𝒪_{ℂ_p}` and smooth at
  `x`, so for some `f ∉ 𝔭_x` and some `n`, `S = A_f` is standard étale over
  `𝒪_{ℂ_p}[t_1, …, t_n]` (`Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial`). Then
  `Ω_{S/𝒪_{ℂ_p}}` is free of rank `n`, and its rank at the generic point of `𝒳` is
  `trdeg(F/ℂ_p) = 1`; so `n = 1`.
* `ξ ∈ Spec S`, as `ξ ⤳ x`. `ι` is the composite `S → 𝒪_{𝒳,ξ} ≅ O_Y ⊂ F` (`hφ`), injective
  since `𝒳` is integral.
* `x` is a closed point of `𝒳_s`, which is of finite type over `κ = 𝔽̄_p`, so `κ(x) = κ`
  (Nullstellensatz). `ψ` is `S → κ(x)`.
* The stalks at points of `Spec S` are localizations of `S`. The special fibre `Spec(S/𝔪S)` is
  open in `𝒳_s`, hence irreducible (`ξ` specializes to every point of `𝒳_s`, `hφ`), and it is
  reduced, being smooth over `κ`. So `𝔪S` is prime, and it is the point `ξ`.

Needs further decomposition. -/
theorem exists_standardEtaleChart (x : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) (hxc : IsClosed ({x} : Set 𝒳.sch.left)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra (PadicComplexInt p) S)
      (_ : Algebra (MvPolynomial (Fin 1) (PadicComplexInt p)) S)
      (_ : IsScalarTower (PadicComplexInt p) (MvPolynomial (Fin 1) (PadicComplexInt p)) S)
      (_ : Algebra.IsStandardEtale (MvPolynomial (Fin 1) (PadicComplexInt p)) S)
      (ι : S →+* F) (ψ : S →ₐ[PadicComplexInt p] κ p),
      Function.Injective ι ∧
      (∀ a : PadicComplexInt p, ι (algebraMap _ S a) = algebraMap ℂ_[p] F a) ∧
      (localSubring φ x : Set F) = {g | ∃ a s : S, ψ s ≠ 0 ∧ g * ι s = ι a} ∧
      (OY.1 : Set F) = {g | ∃ a s : S,
        s ∉ (maximalIdeal (PadicComplexInt p)).map (algebraMap _ S) ∧ g * ι s = ι a} := by
  sorry

/-- **(b) The residue disk at a closed point of the special fibre** (part of `exists_modelDisks`;
draft §3, `metrodisks.tex` l.62–80 and l.95–102). Let `x` be a closed point of `𝒳_s` and `P` the
place of `F_0` centred at `x`. There is a residue disk `D` of `O_Y` (`ResidueDisk`) with
`R = 𝒪_{𝒳,x}`, whose coordinate `t` has a residue of order `1` at `P`, and whose expansion
reduces to the `t̄`-adic expansion at `P`: for `g ∈ R` with expansion `Σ g_i T^i` and every `m`,
`ḡ − Σ_{i<m} ḡ_i t̄^i` is `0` or has order at least `m` at `P`.

Proof. (b1) `exists_standardEtaleChart` gives a standard étale chart `S` at `x` over
`𝒪_{ℂ_p}[t]`, in which `𝒪_{𝒳,x}` and `O_Y` are localizations of `S`. From it,
`exists_residueDisk_of_standardEtale` (`ChartDisk.lean`) builds the disk: Hensel lifting
gives the expansion, and its reduction modulo `𝔪` is the `t̄`-adic expansion in
`𝒪_{𝒳_s,x}`. -/
theorem exists_residueDisk_eq_localSubring (x : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) (hxc : IsClosed ({x} : Set 𝒳.sch.left))
    (P : TauCeti.Place (κ p) (ResidueField OY.1)) (hP : IsCentre φ x P) :
    ∃ D : ResidueDisk OY, D.R = localSubring φ x ∧
      P.ord (residue OY.1 ⟨D.t, D.le_OY D.t.2⟩) = 1 ∧
      ∀ (g : D.R) (m : ℕ),
        residue OY.1 ⟨g, D.le_OY g.2⟩ -
            ∑ i ∈ Finset.range m, algebraMap (κ p) (ResidueField OY.1)
              (residue (PadicComplexInt p) (PowerSeries.coeff i (D.expand g))) *
              residue OY.1 ⟨D.t, D.le_OY D.t.2⟩ ^ i = 0 ∨
          (m : ℤ) ≤ P.ord (residue OY.1 ⟨g, D.le_OY g.2⟩ -
            ∑ i ∈ Finset.range m, algebraMap (κ p) (ResidueField OY.1)
              (residue (PadicComplexInt p) (PowerSeries.coeff i (D.expand g))) *
              residue OY.1 ⟨D.t, D.le_OY D.t.2⟩ ^ i) := by
  obtain ⟨S, _, _, _, _, _, ι, ψ, hι, hι𝒪, hR, hOY⟩ :=
    exists_standardEtaleChart p OY X 𝒳 η hη φ hφ x hx hxc
  exact exists_residueDisk_of_standardEtale OY (localSubring φ x) ι ψ hι hι𝒪 hR hOY P
    fun g hg => hP g hg

/-- **(c) A local frame for `f` at a point of the special fibre** (part of `exists_modelDisks`;
draft §3, `metrodisks.tex` l.62–80). Let `f ∈ F^×` have `|f|_Y = 1` and `div f = p^N D`. At every
point `x` of `𝒳_s` there is `h ∈ F^×` with `|h|_Y = 1` such that `a = f h^{p^N}` is a unit of
`𝒪_{𝒳,x}`.

Proof. For `x = ξ`, take `h = 1`, as `𝒪_{𝒳,ξ} = O_Y`. For a closed point `x`, the closure in `𝒳`
of each point `Q_j` of `D` that specializes to `x` is a section of `𝒳 → Spec 𝒪_{ℂ_p}` through
`x`, cut out near `x` by one equation `π_j ∈ 𝒪_{𝒳,x}` (a section of a smooth curve is an
effective Cartier divisor), and `π_j` is a unit at `ξ`. With `h = Π π_j^{−n_j}`, where
`D = Σ n_j Q_j` near `x`, `a = f h^{p^N}` has neither zeros nor poles on the generic fibre of a
neighbourhood `U = Spec A` of `x`, and `|a|_Y = 1`. So `a, a⁻¹ ∈ A[1/p]`, and their sup norms on
the generic fibre of `U` equal their Gauss norms at `ξ`, as `U_s` is reduced and irreducible. So
`a, a⁻¹ ∈ A`. -/
theorem exists_isUnit_localSubring (hF : TauCeti.IsFunctionField ℂ_[p] F) (x : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) {N : ℕ} (f : Fˣ)
    (hfY : OY.1.valuation f = 1)
    (hdiv : ∃ D : TauCeti.Divisor ℂ_[p] F, TauCeti.Divisor.principal hF f = ((p ^ N : ℕ) : ℤ) • D) :
    ∃ h : Fˣ, OY.1.valuation h = 1 ∧ (f : F) * (h : F) ^ (p ^ N) ∈ localSubring φ x ∧
      ((f : F) * (h : F) ^ (p ^ N))⁻¹ ∈ localSubring φ x := by
  sorry

/-- **(d) The local rings at two points of the special fibre lie together only in `O_Y`** (part of
`exists_modelDisks`; draft §3, `metrodisks.tex` l.95–102). Let `x ≠ x'` be points of `𝒳_s`. A
valuation subring `W` of `F` over `𝒪_{ℂ_p}` that contains `𝒪_{𝒳,x}` and `𝒪_{𝒳,x'}` is `O_Y`.

Proof. `𝒳` is proper over `𝒪_{ℂ_p}`, so `W` has a centre `z` on `𝒳` (valuative criterion of
properness: Hartshorne II.4.7; Stacks 0BX5), and `z` lies in `𝒳_s` as `W` lies over
`𝒪_{ℂ_p}`. Since `W ⊇ 𝒪_{𝒳,x}`, the map `Spec W → 𝒳` factors through `Spec 𝒪_{𝒳,x}` (valuative
criterion of separatedness), so `z ⤳ x`; likewise `z ⤳ x'`. In the curve `𝒳_s`, a point that
generizes two different points is `ξ`. So `W` dominates `𝒪_{𝒳,ξ} = O_Y`, a valuation ring of `F`,
and `W = O_Y`. -/
theorem eq_of_le_localSubring (x x' : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x)
    (hx' : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x') (hne : x ≠ x') (W : OverInt p F)
    (hW : localSubring φ x ≤ W.1.toSubring) (hW' : localSubring φ x' ≤ W.1.toSubring) :
    W = OY := by
  sorry

end Parts

/-- **The residue disks of a good model** (draft §3, `metrodisks.tex` l.62–80 and l.95–102; the
geometric part of D3.8, #869).

Setting: `F/ℂ_p` is the function field of a curve `X` (through the flat monomorphism
`η : Spec F → X`), `𝒳` is a good model of `X` over `𝒪_{ℂ_p}`, and `O_Y` is the valuation of the
generic point `ξ` of its special fibre (`GoodModel.IsSpecialFibreValuation`). Its residue field
`F_0` is a function field over `κ = 𝔽̄_p`. Let `f ∈ F^×` have `|f|_Y = 1` and
`div f ∈ p^N Div(F)`.

Claim: to every place `P` of `F_0` belong a residue disk `D_P` of `O_Y` (`ResidueDisk`) and
`h_P ∈ F^×` such that:
* the residue `t̄` of the coordinate `t` of `D_P` has order `1` at `P`;
* for every `g` in the ring `R` of `D_P`, with expansion `Σ g_i T^i`, and every `m`, the element
  `ḡ − Σ_{i<m} ḡ_i t̄^i` of `F_0` is `0` or has order at least `m` at `P`. Here `ḡ_i ∈ κ` is the
  residue of `g_i ∈ 𝒪_{ℂ_p}`;
* `|h_P|_Y = 1`, the frame `a = f h_P^{p^N}` lies in `R`, and `ā` has order `0` at `P`;
* for `P ≠ Q`, a valuation subring over `𝒪_{ℂ_p}` that contains the rings of `D_P` and `D_Q` is
  `O_Y`.

Proof. `O_Y = 𝒪_{𝒳,ξ}` by `hY`, and `F_0` is the function field of the smooth proper connected
curve `𝒳_s` over the algebraically closed `κ`. So the places of `F_0` are the closed points `x` of
`𝒳_s`, with `𝒪_P = 𝒪_{𝒳_s,x}`.
* Disk. Take `R = 𝒪_{𝒳,x}`. A standard-smooth chart makes `𝒪_{ℂ_p}[t] → 𝒪_{𝒳,x}` étale at `x`
  for some `t` whose residue is a uniformizer at `x`. The section `x` of
  `𝒪_{𝒳,x} ⊗ κ → κ` lifts along the étale map to `𝒪_{𝒳,x} → 𝒪_{ℂ_p}[[T]]`, `t ↦ T`, since
  `𝒪_{ℂ_p}[[T]]` is Henselian (`T`-adically complete over the Henselian `𝒪_{ℂ_p}`). Modulo `𝔪`
  this is the completion `𝒪_{𝒳_s,x} → κ[[t̄]]`, which gives the second property and the field
  `mem_nonunits_iff` of `ResidueDisk`. The expansion is injective: an element in its kernel
  vanishes on the residue disk `]x[` of the generic fibre, which is infinite.
* Frame. Write `div f = p^N D` on `X`. The closure in `𝒳` of each point of `D` is a section of
  `𝒳 → Spec 𝒪_{ℂ_p}`, cut out near `x` by one equation `π_j ∈ 𝒪_{𝒳,x}` that is a unit at `ξ`.
  With `h_P = Π π_j^{−n_j}`, `f h_P^{p^N}` is a unit on the generic fibre near `x` and at `ξ`,
  hence a unit of `𝒪_{𝒳,x}`: the model is normal, and the sup norm on an affinoid of the generic
  fibre is the Gauss norm at `ξ`.
* Disjointness. A valuation subring `W` over `𝒪_{ℂ_p}` has a centre `z` on the proper `𝒳`, in
  `𝒳_s`. If `W` contains `𝒪_{𝒳,x}` and `𝒪_{𝒳,x'}`, then `z` generizes both `x` and `x'`. For
  `x ≠ x'` this forces `z = ξ`, so `W` dominates the valuation ring `𝒪_{𝒳,ξ} = O_Y`, and
  `W = O_Y`.

The proof below assembles the claim from the parts (a), (a′), (b), (c) and (d) above. -/
theorem exists_modelDisks {F : Type} [Field F] [Algebra ℂ_[p] F]
    (hF : TauCeti.IsFunctionField ℂ_[p] F) (OY : OverInt p F)
    (X : SmoothProjCurve ℂ_[p]) (𝒳 : X.GoodModel (PadicComplexInt p))
    (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hY : 𝒳.IsSpecialFibreValuation η OY)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) {N : ℕ} (f : Fˣ)
    (hfY : OY.1.valuation f = 1)
    (hdiv : ∃ D : TauCeti.Divisor ℂ_[p] F, TauCeti.Divisor.principal hF f = ((p ^ N : ℕ) : ℤ) • D) :
    ∃ (D : TauCeti.Place (κ p) (ResidueField OY.1) → ResidueDisk OY)
      (h : TauCeti.Place (κ p) (ResidueField OY.1) → Fˣ),
      (∀ P : TauCeti.Place (κ p) (ResidueField OY.1),
        P.ord (residue OY.1 ⟨(D P).t, (D P).le_OY (D P).t.2⟩) = 1) ∧
      (∀ (P : TauCeti.Place (κ p) (ResidueField OY.1)) (g : (D P).R) (m : ℕ),
        residue OY.1 ⟨g, (D P).le_OY g.2⟩ -
            ∑ i ∈ Finset.range m, algebraMap (κ p) (ResidueField OY.1)
              (residue (PadicComplexInt p) (PowerSeries.coeff i ((D P).expand g))) *
              residue OY.1 ⟨(D P).t, (D P).le_OY (D P).t.2⟩ ^ i = 0 ∨
          (m : ℤ) ≤ P.ord (residue OY.1 ⟨g, (D P).le_OY g.2⟩ -
            ∑ i ∈ Finset.range m, algebraMap (κ p) (ResidueField OY.1)
              (residue (PadicComplexInt p) (PowerSeries.coeff i ((D P).expand g))) *
              residue OY.1 ⟨(D P).t, (D P).le_OY (D P).t.2⟩ ^ i)) ∧
      (∀ P : TauCeti.Place (κ p) (ResidueField OY.1), OY.1.valuation (h P) = 1) ∧
      (∀ P : TauCeti.Place (κ p) (ResidueField OY.1),
        ∃ ha : (f : F) * (h P : F) ^ (p ^ N) ∈ (D P).R,
          P.ord (residue OY.1 ⟨_, (D P).le_OY ha⟩) = 0) ∧
      (∀ P Q : TauCeti.Place (κ p) (ResidueField OY.1), P ≠ Q → ∀ W : OverInt p F,
        (D P).R ≤ W.1.toSubring → (D Q).R ≤ W.1.toSubring → W = OY) := by
  classical
  obtain ⟨φ, hφ⟩ := hY
  -- the centre `x_P` of each place, the disk at it and a frame there
  choose x hx hxc hC using fun P => exists_isCentre p OY X 𝒳 η hη φ hφ hF0 P
  choose D hDR ht hexp using fun P =>
    exists_residueDisk_eq_localSubring p OY X 𝒳 η hη φ hφ (x P) (hx P) (hxc P) P (hC P)
  choose h hhY hmem hinv using fun P =>
    exists_isUnit_localSubring p OY X 𝒳 η hη φ hφ hF (x P) (hx P) f hfY hdiv
  refine ⟨D, h, ht, hexp, hhY, fun P => ?_, fun P Q hPQ W hP hQ => ?_⟩
  · -- the frame `a` is a unit of `𝒪_{𝒳,x_P}`, so `ā` has order `0` at `P`
    have ha : (f : F) * (h P : F) ^ (p ^ N) ∈ (D P).R := by
      rw [hDR P]
      exact hmem P
    refine ⟨ha, ?_⟩
    set a := (f : F) * (h P : F) ^ (p ^ N) with ha_def
    have ha0 : a ≠ 0 := mul_ne_zero f.ne_zero (pow_ne_zero _ (h P).ne_zero)
    have h1 := hC P a (hmem P)
    have h2 := hC P a⁻¹ (hinv P)
    have hres : residue OY.1 ⟨a⁻¹, localSubring_le φ (x P) (hinv P)⟩ =
        (residue OY.1 ⟨a, localSubring_le φ (x P) (hmem P)⟩)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, ← map_one (residue OY.1)]
      congr 1
      exact Subtype.ext (inv_mul_cancel₀ ha0)
    rw [hres, TauCeti.Place.ord_inv] at h2
    have h3 : P.ord (residue OY.1 ⟨a, (D P).le_OY ha⟩) =
        P.ord (residue OY.1 ⟨a, localSubring_le φ (x P) (hmem P)⟩) := rfl
    show P.ord (residue OY.1 ⟨a, (D P).le_OY ha⟩) = 0
    omega
  · -- different places have different centres
    have hne : x P ≠ x Q := by
      intro heq
      apply hPQ
      refine eq_of_isCentre p OY X 𝒳 η hη φ hφ (x Q) (hx Q) P Q ?_ (hC Q)
      rw [← heq]
      exact hC P
    exact eq_of_le_localSubring p OY X 𝒳 η hη φ hφ (x P) (x Q) (hx P) (hx Q) hne W
      (hDR P ▸ hP) (hDR Q ▸ hQ)

end SectionConjecture
