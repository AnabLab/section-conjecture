import SectionConjecture.PartI.GenericValuation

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
  point `x`, from a standard étale chart and Hensel lifting (`HenselLift.lean`);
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

/-! ### The four parts of `exists_modelDisks`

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

/-- **(b) The residue disk at a closed point of the special fibre** (part of `exists_modelDisks`;
draft §3, `metrodisks.tex` l.62–80 and l.95–102). Let `x` be a closed point of `𝒳_s` and `P` the
place of `F_0` centred at `x`. There is a residue disk `D` of `O_Y` (`ResidueDisk`) with
`R = 𝒪_{𝒳,x}`, whose coordinate `t` has a residue of order `1` at `P`, and whose expansion
reduces to the `t̄`-adic expansion at `P`: for `g ∈ R` with expansion `Σ g_i T^i` and every `m`,
`ḡ − Σ_{i<m} ḡ_i t̄^i` is `0` or has order at least `m` at `P`.

Proof.
* Chart. `𝒳 → Spec 𝒪_{ℂ_p}` is smooth of relative dimension `1` at `x`, so near `x` it is
  standard étale over `𝒪_{ℂ_p}[t]` (`Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial`).
  Then `t̄ − t̄(x)` is a uniformizer of `𝒪_{𝒳_s,x}`.
* Disk. `x` is a `κ`-point of the chart. It lifts to an `𝒪_{ℂ_p}`-point, since `𝒪_{ℂ_p}` is
  Henselian (`HenselLift.lean`). Recentre `t` so that `t = 0` at this point. The point is then a
  map of the chart to `𝒪_{ℂ_p}[[T]]/(T)` over `t ↦ T`, and it lifts to `𝒪_{ℂ_p}[[T]]`, since
  `(𝒪_{ℂ_p}[[T]], (T))` is a Henselian pair (`exists_lift_standardEtale`,
  `IsAdicComplete.henselianRing`). Elements outside the prime of `x` have expansions with unit
  constant term, so the map extends to `expand : 𝒪_{𝒳,x} → 𝒪_{ℂ_p}[[T]]`.
* Reduction. Modulo `𝔪`, `expand` is the completion `𝒪_{𝒳_s,x} → κ[[t̄]]`, which is injective.
  This gives the expansion property at `P`, and the field `mem_nonunits_iff` of `ResidueDisk`:
  `|g|_Y < 1` exactly when `g` maps to `0` in `𝒪_{𝒳_s,x}`.
* Injectivity. Evaluating at `T = c` for `c ∈ 𝔪` gives infinitely many `ℂ_p`-points of the generic
  fibre, at which an element of the kernel of `expand` vanishes; a nonzero element of `F` has only
  finitely many zeros.

Needs further decomposition. -/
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
  sorry

/-- **(c1) Membership in `𝒪_{𝒳,x}` from the orders on the tube of `x`** (part of
`exists_isUnit_localSubring`; draft §3, `metrodisks.tex` l.62–80). Let `x` be a point of `𝒳_s`.
The tube `]x[` consists of the places `Q` of `F/ℂ_p` whose centre on `𝒳` specializes to `x`; here
this is said as: some valuation subring `W ⊂ 𝒪_Q` over `𝒪_{ℂ_p}` contains `𝒪_{𝒳,x}`. (Such a `W`
is the composite of `𝒪_Q` with `𝒪_{ℂ_p}` on the residue field `ℂ_p` of `Q`.) If `g ∈ O_Y` has
`ord_Q g ≥ 0` at every `Q` in `]x[`, then `g ∈ 𝒪_{𝒳,x}`.

Proof. For `x = ξ`, `𝒪_{𝒳,ξ} = O_Y` by `hφ`. Otherwise take an affine open `U = Spec A ∋ x` of
the integral scheme `𝒳`, so `A ⊂ F` and `𝒪_{𝒳,x} = A_𝔮`, `𝔮` the prime of `x`.
* `A[1/p]`, the ring of the smooth affine curve `U_η` over `ℂ_p`, is a Dedekind domain. Its maximal
  ideals are the places `Q` of `F` with `A ⊂ 𝒪_Q`, and `A[1/p] = ⋂ 𝒪_Q` over them.
* A pole `Q` of `g` on `U_η` is not in `]x[`. If the `𝒪_{ℂ_p}`-algebra `ev_Q(A) ⊂ ℂ_p` is not in
  `𝒪_{ℂ_p}`, it contains the inverse of an element of `𝔪`, so the closure of `Q` in `U` misses
  `U_s`. Otherwise `ev_Q(A) = 𝒪_{ℂ_p}`, and the closure meets `U_s` in one point. It is not `x`:
  else `𝒪_{𝒳,x}` lies in the composite of `𝒪_Q` and `𝒪_{ℂ_p}`, and `Q ∈ ]x[`. Either way some
  `s_Q ∈ A` vanishes at `Q` and not at `x`. For `s` a product of powers of the `s_Q`,
  `s ∉ 𝔮` and `s g ∈ A[1/p]`.
* `A[1/p] ∩ O_Y = A`. `U_s` is open in the irreducible `𝒳_s` and reduced, so `𝔪A` is the prime
  of `ξ`, and `O_Y = A_{𝔪A}`. If `b ∈ A` and `b / c ∈ O_Y` for some `c ∈ 𝒪_{ℂ_p}`, then
  `u b ∈ cA` for some `u ∉ 𝔪A`. `u` is a nonzerodivisor on `A/𝔪A`, a domain, so it is one on
  `A/cA` (Stacks Project, Tag 046Z, applied at the maximal ideals of `A` over `𝔪`; `A` is flat
  and of finite presentation over `𝒪_{ℂ_p}`). So `b ∈ cA`.

Hence `s g ∈ A` and `g ∈ A_𝔮`. -/
theorem mem_localSubring_of_forall_ord_nonneg (x : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) (g : F) (hg : g ∈ OY.1)
    (hQ : ∀ Q : TauCeti.Place ℂ_[p] F,
      (∃ W : OverInt p F, W.1 ≤ Q.integers ∧ localSubring φ x ≤ W.1.toSubring) →
        0 ≤ Q.ord g) :
    g ∈ localSubring φ x := by
  sorry

/-- **(c2) The equation of a section through `x`** (part of `exists_isUnit_localSubring`; draft
§3, `metrodisks.tex` l.62–80). Let `x` be a point of `𝒳_s` and `Q` a place of `F/ℂ_p` in the tube
`]x[`: some valuation subring `W ⊂ 𝒪_Q` over `𝒪_{ℂ_p}` contains `𝒪_{𝒳,x}` (as in
`mem_localSubring_of_forall_ord_nonneg`). There is `π ∈ F^×` with `|π|_Y = 1` and `ord_Q π = 1`,
and with `ord_{Q'} π = 0` at every other place `Q'` of `]x[`.

Proof. For `x = ξ` the tube is empty: `W ⊇ O_Y`, so `W = O_Y` as `O_Y` has rank one, and
`O_Y ⊄ 𝒪_Q`, as `1/p ∈ 𝒪_Q`. Otherwise `x` is a closed point. The point `Q` of the generic fibre
extends to a section `σ` of `𝒳 → Spec 𝒪_{ℂ_p}` (valuative criterion of properness), with
`σ(𝔪) = x` as `𝒪_{𝒳,x} ⊂ W`. A section of a smooth morphism is a regular immersion (Stacks
Project, Tag 067R), of codimension `1` here, so its ideal in `𝒪_{𝒳,x}` is generated by one
`π`. Near `x`, the zero locus of `π` is the image of `σ`, whose points are `Q` and `x`.
* `ord_Q π = 1`: the local ring of `𝒳` at `Q` is `𝒪_Q`, and `π` generates its maximal ideal.
* `ord_{Q'} π = 0` for `Q' ≠ Q` in `]x[`: `Q'` is a generization of `x`, not in the image of `σ`.
* `|π|_Y = 1`: `π ∈ 𝒪_{𝒳,x} ⊂ O_Y`, and `ξ` is not in the image of `σ`. -/
theorem exists_ord_eq_one_of_le_localSubring (x : 𝒳.sch.left)
    (hx : φ.base (IsLocalRing.closedPoint OY.1) ⤳ x) (Q : TauCeti.Place ℂ_[p] F)
    (hQ : ∃ W : OverInt p F, W.1 ≤ Q.integers ∧ localSubring φ x ≤ W.1.toSubring) :
    ∃ π : Fˣ, OY.1.valuation (π : F) = 1 ∧ Q.ord (π : F) = 1 ∧
      ∀ Q' : TauCeti.Place ℂ_[p] F,
        (∃ W : OverInt p F, W.1 ≤ Q'.integers ∧ localSubring φ x ≤ W.1.toSubring) →
          Q' ≠ Q → Q'.ord (π : F) = 0 := by
  sorry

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
  classical
  obtain ⟨D, hD⟩ := hdiv
  -- `T Q`: the place `Q` lies in the tube `]x[`
  let T : TauCeti.Place ℂ_[p] F → Prop := fun Q =>
    ∃ W : OverInt p F, W.1 ≤ Q.integers ∧ localSubring φ x ≤ W.1.toSubring
  have hord : ∀ Q : TauCeti.Place ℂ_[p] F, Q.ord (f : F) = ((p ^ N : ℕ) : ℤ) * D Q := by
    intro Q
    have := TauCeti.Divisor.coeff_principal hF f Q
    rw [hD] at this
    rw [← this]
    rfl
  -- an equation `π Q` of the section through `x` of each place `Q` of the tube
  choose π hπY hπQ hπQ' using fun Q (hQ : T Q) =>
    exists_ord_eq_one_of_le_localSubring p OY X 𝒳 η hη φ hφ x hx Q hQ
  let π' : TauCeti.Place ℂ_[p] F → Fˣ := fun Q => if hQ : T Q then π Q hQ else 1
  have hπ'Y : ∀ Q, OY.1.valuation (π' Q : F) = 1 := by
    intro Q
    by_cases hQ : T Q
    · simp only [π', hQ, dite_true, hπY]
    · simp only [π', hQ, dite_false, Units.val_one, map_one]
  have hπ'ord : ∀ Q Q', T Q → T Q' → Q'.ord (π' Q : F) = if Q' = Q then 1 else 0 := by
    intro Q Q' hQ hQ'
    simp only [π', hQ, dite_true]
    split_ifs with h
    · rw [h]
      exact hπQ Q hQ
    · exact hπQ' Q hQ Q' hQ' h
  let S : Finset (TauCeti.Place ℂ_[p] F) := D.support.filter T
  let h : Fˣ := ∏ Q ∈ S, π' Q ^ (-D Q)
  let a : Fˣ := f * h ^ (p ^ N)
  have ha : (a : F) = (f : F) * (h : F) ^ (p ^ N) := by
    simp only [a, Units.val_mul, Units.val_pow_eq_pow_val]
  have hhY : OY.1.valuation (h : F) = 1 := by
    simp only [h, Units.coe_prod, map_prod, Units.val_zpow_eq_zpow_val, map_zpow₀, hπ'Y,
      one_zpow, Finset.prod_const_one]
  have haY : OY.1.valuation (a : F) = 1 := by
    rw [ha, map_mul, map_pow, hfY, hhY, one_pow, one_mul]
  -- `a` has order `0` at every place of the tube
  have haord : ∀ Q', T Q' → Q'.ord (a : F) = 0 := by
    intro Q' hQ'
    rw [← TauCeti.Place.ordAddMonoidHom_apply]
    simp only [a, h, ofMul_mul, ofMul_pow, ofMul_prod, ofMul_zpow, map_add, map_nsmul,
      map_sum, map_zsmul, TauCeti.Place.ordAddMonoidHom_apply, smul_eq_mul, nsmul_eq_mul]
    have hsum : ∑ Q ∈ S, -D Q * Q'.ord (π' Q : F) = ∑ Q ∈ S, if Q' = Q then -D Q else 0 := by
      refine Finset.sum_congr rfl fun Q hQS => ?_
      rw [hπ'ord Q Q' (Finset.mem_filter.1 hQS).2 hQ']
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq, hord]
    split_ifs with hQ'S
    · push_cast
      ring
    · have : D Q' = 0 := by
        by_contra hne
        exact hQ'S (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, hQ'⟩)
      rw [this]
      simp
  refine ⟨h, hhY, ?_, ?_⟩
  · rw [← ha]
    refine mem_localSubring_of_forall_ord_nonneg p OY X 𝒳 η hη φ hφ x hx _ ?_ ?_
    · rw [← ValuationSubring.valuation_le_one_iff, haY]
    · intro Q' hQ'
      rw [haord Q' hQ']
  · rw [← ha]
    refine mem_localSubring_of_forall_ord_nonneg p OY X 𝒳 η hη φ hφ x hx _ ?_ ?_
    · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, haY, inv_one]
    · intro Q' hQ'
      rw [TauCeti.Place.ord_inv, haord Q' hQ', neg_zero]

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
