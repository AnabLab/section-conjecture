import SectionConjecture.Standard.GoodReductionValuations
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import Mathlib.RingTheory.PowerSeries.Basic
import SectionConjecture.PartI.DiskValuation

/-!
# Residue disks, their Gauss points and the Artin–Schreier valuations (§3, D3.5 and D3.7)

Steps D3.5 and D3.7 of the split of #869: the per-disk part of draft §3 (`metrodisks.tex`
l.95–212), in valuation language.

**Residue disks** (`ResidueDisk`). Let `F/ℂ_p` be a function field with a valuation subring
`O_Y` over `𝒪_{ℂ_p}` of good reduction. A residue disk `]x[` of a closed point `x` of the special
fibre is recorded by:
* a subring `R ⊆ F` (for a smooth model `𝒳`, the local ring `𝒪_{𝒳,x}`), which lies in `O_Y`
  and has `F` as its fraction field;
* a coordinate `t ∈ R` whose reduction is a uniformizer at `x`;
* the expansion `R → 𝒪_{ℂ_p}[[T]]`, `t ↦ T`, injective, compatible with the Gauss norm of `O_Y`:
  `g ∈ 𝔪_Y` exactly when all coefficients of its expansion lie in `𝔪_{ℂ_p}`.

**D3.5** (`ResidueDisk.exists_gaussPoint`, proved). For `c ∈ 𝔪_{ℂ_p}` and `0 < |ρ| < 1`, the
closed disk `|t − c| ≤ |ρ|` in `]x[` has a Gauss point. This is a valuation subring `V` of `F`
over `𝒪_{ℂ_p}` containing `R`, in which `s = (t − c)/ρ` has transcendental residue `s̄`, and
`κ(V) = κ(s̄)`. On `R` it is the Gauss norm at radius `|ρ|` of the expansion recentred at `c`
(TauCeti's `PowerSeries.gaussValuation`). This is recorded by an approximation property: for
`g ∈ R`, the difference between `g` and the truncation `Σ_{m<M} g_m t^m` of its expansion has
norm at most `max(|c|, |ρ|)^M` in `V`.

Without the approximation property, `V` would not be unique: the other properties also hold for
`R = 𝒪_{𝒳,x} ∩ 𝒪_{𝒳,x'}` when `t` is a uniformizer at both points, and then the Gauss point of
the same disk in `]x'[` also contains `R`. With it, `V` is unique: since `s̄` is transcendental,
`V` is the Gauss norm in `s` on `ℂ_p[s]`, so `|g|_V = lim_M |Σ_{m<M} g_m (c + ρS)^m|_{Gauss}` on
`R`, which determines `V` on `F = Frac R`. The approximation property is also what the computations
of D3.7 use.

The proof of D3.5 (`ResidueDisk.gaussPoint`) takes, on `R`, the disk valuation of
`DiskValuation.lean`: the limit of the Gauss norms of `Σ_{m<M} g_m (c + ρS)^m`. It is
multiplicative with trivial support (`DiskValuation.diskValuation`), so it extends to
`F = Frac R`. Its valuation subring is `V`.

**D3.7** (`ResidueDisk.exists_artinSchreier`, proved from the goals below). Let `a ∈ R` be a unit on
the disk whose expansion `Σ a_m T^m` has `a_1, …, a_{b−1} ∈ 𝔪_{ℂ_p}` and `a_b` a unit, with
`2 ≤ b < p`. That is, `dā/ā` has a zero of order `b − 1` at `x`. Let `F_D = F(a^{1/p^N})`. Then
there are valuation subrings of `F_D` over `𝒪_{ℂ_p}`, lying over Gauss points of `]x[`, whose
residue fields have `p`-rank `0` and genera adding up to `(b − 1)(p^N − 1)/2`. In the draft these
are the extensions of the Gauss points of the disks of D3.1 (#894) at the radii `q_c(r) = q_j` of
D3.2 (#895), one for each coset of `μ_{p^j}` in `μ_{p^N}`, with residue fields
`(V^p − V)^{p^{j−1}} = P(S)`, `deg P = d` (eq:asredmetro). These are Frobenius twists of
Artin–Schreier curves of genus `(p − 1)(d − 1)/2` and `p`-rank `0` (S4, #872; D3.3, #896). At each
level the `d − 1` add up to `b − 1` (eq:ctmetro), and `Σ_j p^{N−j} (p − 1)/2 = (p^N − 1)/2`.

The goals D3.7 is proved from:
* `exists_levelScalars`: the scalars `λ_j` of the levels, a corollary of D3.2 (#895);
* `ResidueDisk.exists_levelDisks`: the disks at the levels and the residues of `a` in their Gauss
  points, from D3.1 (#894) and the approximation property;
* `exists_artinSchreier_extensions`: the `p^{N−j}` valuations over one Gauss point and their
  residue fields, from `MonogenicValuation` (#918), S4 (#872) and D3.3 (#896);
* `adjoin_eq_top_of_topLevel`: `F_D = F(u)`, from the residue degree over the Gauss point of a disk
  of the top level `N`.

`ResidueDisk.IsGaussPoint.ne` (a Gauss point is not `O_Y`) and `ResidueDisk.IsGaussPoint.eq_disk`
(a Gauss point determines its disk) are proved here.

Also here: `κ p = 𝔽̄_p`, the residue field of `𝒪_{ℂ_p}`, and `OverInt p F`, the type of
valuation subrings of `F` over `𝒪_{ℂ_p}`, so that finite sets of them are `Finset`s. Residue fields
are `κ`-algebras by S1's `Standard.residueAlgebra` (#921), `IsAlgClosed κ` is S1's instance, and
`p`-ranks are S1's `Standard.funFieldPRank`, so that the output of D3 feeds into S1 without
bridges.

The assembly into `exists_residueCurves_kummer` (`MetroDisks.lean`) also needs residue disks at
the zeros of `df̄/f̄`, which come from a smooth model, and the fact that the disks of distinct
points are disjoint.
-/

noncomputable section

open IsLocalRing Filter Topology
open scoped NNReal

namespace SectionConjecture

/-! ### Valuation subrings over `𝒪_{ℂ_p}` -/

section OverIntSection

variable (p : ℕ) [Fact p.Prime]

/-- `κ = 𝔽̄_p`, the residue field of `𝒪_{ℂ_p}`; it is algebraically closed by
`Standard.isAlgClosed_residueField_padicComplexInt`. -/
abbrev κ : Type := ResidueField (PadicComplexInt p)

/-- **The valuation subrings of `F` over `𝒪_{ℂ_p}`**: for `F` a function field over `ℂ_p`, these
include the points of type II of the Berkovich curve, whose residue fields are function fields
over `𝔽̄_p`. -/
def OverInt (F : Type) [Field F] [Algebra ℂ_[p] F] : Type :=
  {w : ValuationSubring F // w.comap (algebraMap ℂ_[p] F) = PadicComplexInt p}

namespace OverInt

variable {p} {F : Type} [Field F] [Algebra ℂ_[p] F] (w : OverInt p F)

/-- **The residue field of `w` is a `κ`-algebra**: S1's `Standard.residueAlgebra`. -/
instance residueAlgebra : Algebra (κ p) (ResidueField w.1) :=
  Standard.residueAlgebra w.2

end OverInt

end OverIntSection

/-! ### Residue disks -/

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra ℂ_[p] F]

/-- **A residue disk** of the Gauss point `O_Y` (draft §3 l.95–102): a subring `R` of `F` (the
local ring of a smooth model at a closed point), with a coordinate `t` and the expansion
`R → 𝒪_{ℂ_p}[[T]]` in `t`. -/
structure ResidueDisk (OY : OverInt p F) where
  /-- For a smooth model `𝒳`, the local ring `𝒪_{𝒳,x}`. -/
  R : Subring F
  le_OY : R ≤ OY.1.toSubring
  algebraMap_mem : ∀ a : PadicComplexInt p, algebraMap ℂ_[p] F a ∈ R
  /-- `F` is the fraction field of `R`. -/
  exists_mul_eq : ∀ g : F, ∃ a b : R, (b : F) ≠ 0 ∧ g * b = a
  /-- The coordinate `t`. -/
  t : R
  /-- The expansion in `t`. -/
  expand : R →+* PowerSeries (PadicComplexInt p)
  expand_injective : Function.Injective expand
  expand_algebraMap : ∀ a : PadicComplexInt p, expand ⟨_, algebraMap_mem a⟩ = PowerSeries.C a
  expand_t : expand t = PowerSeries.X
  /-- The Gauss norm of `O_Y` is the sup of the coefficients. -/
  mem_nonunits_iff : ∀ g : R, (g : F) ∈ OY.1.nonunits ↔
    ∀ m, PowerSeries.coeff m (expand g) ∈ maximalIdeal (PadicComplexInt p)

/-! ### The levels and the Artin–Schreier extensions (D3.2 and the heart of D3.7) -/

/-- **The scalars of the levels, from D3.2** (draft §3, `metrodisks.tex` l.124–131 and l.152–158;
#895). Let `ζ` be a primitive `p^N`-th root of unity in `ℂ_p`, and for `1 ≤ j ≤ N` put
`ε_j = ζ^{p^{N−j}} − 1`, so that `ζ^{p^{N−j}}` is a primitive `p^j`-th root of unity. There are
scalars `λ_j ∈ ℂ_p` with `0 < |λ_j| < 1`, strictly increasing in `j`, such that
`(1 + ε_j X)^{p^N} − 1 = λ_j Q_j(X)` with `Q_j ∈ 𝒪_{ℂ_p}[X]` whose reduction is
`e (X^p − X)^{p^{j−1}}` for a unit `e ∈ κ`. So `|λ_j| = q_j = ‖(1 + ε_j X)^{p^N} − 1‖_Gauss`.

This is the form D3.7 uses. It follows from D3.2 as stated on #895 (`PartI/MetroLevels.lean`):
take `λ_j = p^{N−j+1}(ζ_p − 1)`, of norm `q_j` by the closed form of `q_j` there. The reduction
statement there holds for every primitive `p^j`-th root of unity, such as `ζ^{p^{N−j}}`, and for
every scalar of norm `q_j`. The `q_j` increase strictly in `j`.

Proof of D3.2 in the draft: `(1 + ε_j X)^{p^N} − 1 = Π_{ζ'} (ε_j X − (ζ' − 1))` over
`ζ' ∈ μ_{p^N}`. For `ζ' ∈ μ_{p^j}`,
`(ζ' − 1)/ε_j` is integral and reduces to an element of `𝔽_p`, each element `p^{j−1}` times, by
`(ζ_{p^j}^i − 1)/(ζ_{p^j} − 1) ≡ i`. For the other `ζ'`, `|ζ' − 1| > |ε_j|`, and the factor is
`−(ζ' − 1)` times a polynomial reducing to `1`. Take `λ_j = ε_j^{p^j} Π_{ζ' ∉ μ_{p^j}} (1 − ζ')`.
Then `q_j = Π_{ζ'} max(|ε_j|, |ζ' − 1|)` increases strictly with `|ε_j|`. -/
theorem exists_levelScalars {N : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ N)) :
    ∃ lam : ℕ → ℂ_[p], (∀ j, 1 ≤ j → j ≤ N → lam j ≠ 0 ∧ ‖lam j‖ < 1 ∧
        ∃ Q : Polynomial (PadicComplexInt p),
          Q.map (algebraMap (PadicComplexInt p) ℂ_[p]) * Polynomial.C (lam j) =
            (1 + Polynomial.C (ζ ^ (p ^ (N - j)) - 1) * Polynomial.X) ^ (p ^ N) - 1 ∧
          ∃ e : κ p, e ≠ 0 ∧ Q.map (residue (PadicComplexInt p)) =
            Polynomial.C e * (Polynomial.X ^ p - Polynomial.X) ^ (p ^ (j - 1))) ∧
      ∀ j j', 1 ≤ j → j < j' → j' ≤ N → ‖lam j‖ < ‖lam j'‖ := by
  sorry

/-- **The Artin–Schreier extensions over one Gauss point** (draft §3, `metrodisks.tex`
l.145–200, eq:asredmetro; the heart of D3.7).

Setting: `V` is a valuation subring of a field `F ⊇ ℂ_p` over `𝒪_{ℂ_p}` whose residue field is
`κ(s̄)` for some `s ∈ V` with `s̄` transcendental over `κ = 𝔽̄_p` (the Gauss point of a disk,
D3.5). Let `1 ≤ j ≤ N`, `ζ` a primitive `p^N`-th root of unity, `ε = ζ^{p^{N−j}} − 1`, and `λ`, `Q`
as in D3.2 (`exists_levelScalars`): `(1 + εX)^{p^N} − 1 = λ Q(X)`, `Q̄ = e (X^p − X)^{p^{j−1}}`. Let
`g ∈ V` have residue `P(s̄)` with `1 ≤ deg P = d < p`. Let `F_D = F(y)` have degree `p^N` over
`F`, with `y^{p^N} = 1 + λ g`. (That `y` generates `F_D` matters: if `1 + λg` is a `p`-th power in
`F` and `F_D ⊋ F(y)`, the count below fails.)

Claim: `V` has `p^{N−j}` distinct extensions `w` to `F_D` whose residue fields are function fields
over `κ` of genus `(p − 1)(d − 1)/2` and `p`-rank `0`.

Proof in the draft: for `ζ' ∈ μ_{p^N}`, `θ = (y/ζ' − 1)/ε` is a root of `Q(X) − g ∈ V[X]`, whose
reduction `e (X^p − X)^{p^{j−1}} − P(s̄)` is irreducible of degree `p^j` over `κ(s̄)`. So there is
an extension `w` with `θ ∈ w` and residue field `κ(s̄)(θ̄)`, `(θ̄^p − θ̄)^{p^{j−1}} = P(s̄)/e`:
compare `MonogenicValuation`, #918, for monic polynomials. The roots `ζ'` in one coset of
`μ_{p^j}` give the same `w`, and different cosets give different ones, since then `θ` and `θ'`
differ by more than `1`. So the `p^{N−j}` residue degrees `p^j` exhaust `[F_D : F] = p^N`, since
`F_D = F(y)`; these are all the extensions, with residue fields `κ(s̄)(θ̄)`. The residue
field is a Frobenius twist of the Artin–Schreier curve `Y^p − Y = P(S)/e`, of genus
`(p − 1)(d − 1)/2` and `p`-rank `0` (S4, #872, and D3.3, #896). Needs further decomposition. -/
theorem exists_artinSchreier_extensions (hp2 : p ≠ 2) {V : OverInt p F} {s : F} (hs : s ∈ V.1)
    (htr : Transcendental (κ p) (residue V.1 ⟨s, hs⟩))
    (hgen : IntermediateField.adjoin (κ p) {residue V.1 ⟨s, hs⟩} = ⊤)
    {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ N))
    {lam : ℂ_[p]} (Q : Polynomial (PadicComplexInt p))
    (hQ : Q.map (algebraMap (PadicComplexInt p) ℂ_[p]) * Polynomial.C lam =
      (1 + Polynomial.C (ζ ^ (p ^ (N - j)) - 1) * Polynomial.X) ^ (p ^ N) - 1)
    (hQred : ∃ e : κ p, e ≠ 0 ∧ Q.map (residue (PadicComplexInt p)) =
      Polynomial.C e * (Polynomial.X ^ p - Polynomial.X) ^ (p ^ (j - 1)))
    {g : F} (hg : g ∈ V.1) (P : Polynomial (κ p)) (hd1 : 1 ≤ P.natDegree) (hdp : P.natDegree < p)
    (hgP : residue V.1 ⟨g, hg⟩ = Polynomial.aeval (residue V.1 ⟨s, hs⟩) P)
    {FD : Type} [Field FD] [Algebra F FD] [Algebra ℂ_[p] FD] [IsScalarTower ℂ_[p] F FD]
    (hdeg : Module.finrank F FD = p ^ N) (y : FD)
    (hy : y ^ (p ^ N) = algebraMap F FD (1 + algebraMap ℂ_[p] F lam * g))
    (hgen_y : IntermediateField.adjoin F {y} = ⊤) :
    ∃ W : Finset (OverInt p FD), W.card = p ^ (N - j) ∧ ∀ w ∈ W,
      w.1.comap (algebraMap F FD) = V.1 ∧ TauCeti.IsFunctionField (κ p) (ResidueField w.1) ∧
      2 * TauCeti.genus (κ p) (ResidueField w.1) = (p - 1) * (P.natDegree - 1) ∧
      ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1), Standard.funFieldPRank p hw = 0 := by
  sorry

/-- **At the top level, `y` generates `F_D`** (draft §3, `metrodisks.tex` l.145–200; the step
`F_D = F(u)` of D3.7).

Setting: that of `exists_artinSchreier_extensions` at the top level `j = N`, without assuming that
`y` generates `F_D`. So `V` is a valuation subring of `F ⊇ ℂ_p` over `𝒪_{ℂ_p}` with residue field
`κ(s̄)`, `s̄` transcendental over `κ`. `ζ` is a primitive `p^N`-th root of unity, `ε = ζ − 1`,
and `(1 + εX)^{p^N} − 1 = λ Q(X)` with `Q̄ = e (X^p − X)^{p^{N−1}}`, `e ≠ 0`. `g ∈ V` has residue
`P(s̄)` with `1 ≤ deg P < p`. Finally `[F_D : F] = p^N` and `y^{p^N} = 1 + λ g`.

Claim: `F(y) = F_D`.

Proof: `θ = (y − 1)/ε` is a root of `Q(X) − g`. At the top level `deg Q̄ = p^N = deg Q`, so the
leading coefficient of `Q` is a unit and `θ` is integral over `V`. Let `w` be an extension of `V`
to `F(y)`. Then `θ ∈ w`, and `θ̄` is a root of `e (X^p − X)^{p^{N−1}} − P(s̄)`. This polynomial is
irreducible of degree `p^N` over `κ(s̄)`: it is `e (Z^p − Z) − P(s̄)` in `Z = X^{p^{N−1}}`, an
Artin–Schreier polynomial since `p ∤ deg P`, and `X^{p^{N−1}} − Z` is irreducible because
`dZ = −P'(s̄) ds̄/e ≠ 0`. So the residue degree of `w` is at least `p^N`, and
`[F(y) : F] ≥ p^N = [F_D : F]` by the fundamental inequality. -/
theorem adjoin_eq_top_of_topLevel {V : OverInt p F} {s : F} (hs : s ∈ V.1)
    (htr : Transcendental (κ p) (residue V.1 ⟨s, hs⟩))
    (hgen : IntermediateField.adjoin (κ p) {residue V.1 ⟨s, hs⟩} = ⊤)
    {N j : ℕ} (hj : 1 ≤ j) (hjN : j = N) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ N))
    {lam : ℂ_[p]} (Q : Polynomial (PadicComplexInt p))
    (hQ : Q.map (algebraMap (PadicComplexInt p) ℂ_[p]) * Polynomial.C lam =
      (1 + Polynomial.C (ζ ^ (p ^ (N - j)) - 1) * Polynomial.X) ^ (p ^ N) - 1)
    (hQred : ∃ e : κ p, e ≠ 0 ∧ Q.map (residue (PadicComplexInt p)) =
      Polynomial.C e * (Polynomial.X ^ p - Polynomial.X) ^ (p ^ (j - 1)))
    {g : F} (hg : g ∈ V.1) (P : Polynomial (κ p)) (hd1 : 1 ≤ P.natDegree) (hdp : P.natDegree < p)
    (hgP : residue V.1 ⟨g, hg⟩ = Polynomial.aeval (residue V.1 ⟨s, hs⟩) P)
    {FD : Type} [Field FD] [Algebra F FD] [Algebra ℂ_[p] FD] [IsScalarTower ℂ_[p] F FD]
    (hdeg : Module.finrank F FD = p ^ N) (y : FD)
    (hy : y ^ (p ^ N) = algebraMap F FD (1 + algebraMap ℂ_[p] F lam * g)) :
    IntermediateField.adjoin F {y} = ⊤ := by
  sorry

/-- `𝒪_{ℂ_p}` is the closed unit ball. (The same as openai/math's `Model.mem_iff_norm`, which
lies in a transcendence file.) -/
private lemma mem_padicComplexInt_iff (x : ℂ_[p]) : x ∈ PadicComplexInt p ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (x := x)).symm

private lemma mem_maximalIdeal_of_norm_lt_one {a : PadicComplexInt p} (ha : ‖(a : ℂ_[p])‖ < 1) :
    a ∈ IsLocalRing.maximalIdeal (PadicComplexInt p) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h2 := (mem_padicComplexInt_iff _).mp (↑u⁻¹ : PadicComplexInt p).2
  have h3 : ((u : PadicComplexInt p) : ℂ_[p]) * ((↑u⁻¹ : PadicComplexInt p) : ℂ_[p]) = 1 := by
    rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  nlinarith [norm_nonneg ((u : PadicComplexInt p) : ℂ_[p])]

/-- `(p − 1) Σ_{j=1}^N p^{N−j} = p^N − 1`: the count of the genera in D3.7. -/
private lemma sub_one_mul_sum_pow_fin (q N : ℕ) (hq : 1 ≤ q) :
    (q - 1) * ∑ l : Fin N, q ^ (N - ((l : ℕ) + 1)) = q ^ N - 1 := by
  rw [show ∑ l : Fin N, q ^ (N - ((l : ℕ) + 1)) = ∑ l ∈ Finset.range N, q ^ (N - (l + 1)) from
    Fin.sum_univ_eq_sum_range (fun l ↦ q ^ (N - (l + 1))) N]
  have h : ∑ l ∈ Finset.range N, q ^ (N - (l + 1)) = ∑ l ∈ Finset.range N, q ^ l := by
    rw [← Finset.sum_range_reflect (fun l ↦ q ^ l) N]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    congr 1
    omega
  rw [h]
  zify [hq, Nat.one_le_pow N q hq]
  rw [mul_comm]
  exact geom_sum_mul _ _

/-- `F(y/c) = F(y)` for a nonzero constant `c ∈ ℂ_p`. -/
private lemma adjoin_div_algebraMap {FD : Type} [Field FD] [Algebra F FD] [Algebra ℂ_[p] FD]
    [IsScalarTower ℂ_[p] F FD] (y : FD) {c : ℂ_[p]} (hc : c ≠ 0) :
    IntermediateField.adjoin F {y / algebraMap ℂ_[p] FD c} = IntermediateField.adjoin F {y} := by
  have hc' : algebraMap ℂ_[p] FD c = algebraMap F FD (algebraMap ℂ_[p] F c) :=
    IsScalarTower.algebraMap_apply ℂ_[p] F FD c
  have hc0 : algebraMap ℂ_[p] FD c ≠ 0 := (map_ne_zero _).mpr hc
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_simple_le_iff, hc']
    exact div_mem (IntermediateField.mem_adjoin_simple_self F y)
      (IntermediateField.algebraMap_mem _ _)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := mul_mem (IntermediateField.mem_adjoin_simple_self F (y / algebraMap ℂ_[p] FD c))
      (IntermediateField.algebraMap_mem (IntermediateField.adjoin F {y / algebraMap ℂ_[p] FD c})
        (algebraMap ℂ_[p] F c))
    rwa [← hc', div_mul_cancel₀ _ hc0] at h

private lemma exists_integral_scale (L : Polynomial ℂ_[p]) :
    ∃ a : ℂ_[p], a ≠ 0 ∧ ∀ n, ‖a * L.coeff n‖ ≤ 1 := by
  rcases eq_or_ne L 0 with rfl | hL
  · exact ⟨1, one_ne_zero, fun n ↦ by simp⟩
  obtain ⟨n₀, hn₀, hmax⟩ := L.support.exists_max_image (fun n ↦ ‖L.coeff n‖)
    (Polynomial.support_nonempty.mpr hL)
  have h0 : L.coeff n₀ ≠ 0 := Polynomial.mem_support_iff.mp hn₀
  refine ⟨(L.coeff n₀)⁻¹, inv_ne_zero h0, fun n ↦ ?_⟩
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr h0), mul_one]
  by_cases hn : n ∈ L.support
  · exact hmax n hn
  · rw [Polynomial.notMem_support_iff.mp hn, norm_zero]
    exact norm_nonneg _

/-- A polynomial over `ℂ_p` with coefficients of norm `≤ 1` comes from `𝒪_{ℂ_p}[X]`. -/
private lemma exists_map_eq_of_norm_coeff_le (H : Polynomial ℂ_[p]) (hH : ∀ n, ‖H.coeff n‖ ≤ 1) :
    ∃ P : Polynomial (PadicComplexInt p), P.map (algebraMap (PadicComplexInt p) ℂ_[p]) = H := by
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  exact fun n ↦ ⟨⟨_, (mem_padicComplexInt_iff _).mpr (hH n)⟩, rfl⟩

/-- The Gauss norm at radius `1` of a polynomial over `ℂ_p`: the largest norm of a coefficient. -/
abbrev gauss1 (H : Polynomial ℂ_[p]) : ℝ := (H : PowerSeries ℂ_[p]).gaussNorm norm 1

private lemma norm_coeff_le_gauss1 (H : Polynomial ℂ_[p]) (n : ℕ) : ‖H.coeff n‖ ≤ gauss1 H := by
  have h := PowerSeries.le_gaussNorm norm 1 (H : PowerSeries ℂ_[p])
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted
      (TauCeti.PowerSeries.isRestricted_polynomial (c := 1) H)) n
  rwa [Polynomial.coeff_coe, one_pow, mul_one] at h

private lemma exists_norm_coeff_eq_gauss1 {H : Polynomial ℂ_[p]} (hH : H ≠ 0) :
    ∃ n, ‖H.coeff n‖ = gauss1 H := by
  obtain ⟨n, hn⟩ := TauCeti.PowerSeries.exists_isDistinguished one_pos
    (TauCeti.PowerSeries.isRestricted_polynomial (c := 1) H)
    (by rwa [Ne, Polynomial.coe_eq_zero_iff])
  refine ⟨n, ?_⟩
  have h := hn.norm_coeff_mul_pow_eq
  rwa [Polynomial.coeff_coe, one_pow, mul_one] at h

variable (p) in
/-- **A closed subdisk** `|t − c| ≤ |ρ|` of the open unit disk: `|c| < 1` and `0 < |ρ| < 1`. -/
structure Subdisk where
  /-- The centre. -/
  c : ℂ_[p]
  /-- The radius, as an element of `ℂ_p`. -/
  ρ : ℂ_[p]
  norm_c_lt_one : ‖c‖ < 1
  ρ_ne_zero : ρ ≠ 0
  norm_ρ_lt_one : ‖ρ‖ < 1

namespace Subdisk

variable (B : Subdisk p)

/-- `r = max(|c|, |ρ|) < 1`: the subdisk lies in `|t| ≤ r`. -/
def r : ℝ := max ‖B.c‖ ‖B.ρ‖

theorem r_pos : 0 < B.r := lt_max_of_lt_right (norm_pos_iff.mpr B.ρ_ne_zero)

theorem r_lt_one : B.r < 1 := max_lt B.norm_c_lt_one B.norm_ρ_lt_one

theorem norm_c_le : ‖B.c‖ ≤ B.r := le_max_left _ _

theorem norm_ρ_le : ‖B.ρ‖ ≤ B.r := le_max_right _ _

/-- The Gauss norm of the subdisk on series restricted at radius `r` (`DiskValuation`). -/
abbrev val : Valuation (DiskValuation.Rst ℂ_[p] B.r) ℝ≥0 :=
  DiskValuation.diskValuation B.c B.ρ B.r_pos B.norm_c_le B.norm_ρ_le

/-- `t = c + ρ s` inverted: `s = ρ⁻¹ (t − c)`. -/
def linInv : Polynomial ℂ_[p] := Polynomial.C B.ρ⁻¹ * (Polynomial.X - Polynomial.C B.c)

theorem linInv_comp_lin : B.linInv.comp (DiskValuation.lin B.c B.ρ) = Polynomial.X := by
  simp only [linInv, DiskValuation.lin, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.sub_comp, Polynomial.X_comp, add_sub_cancel_left, ← mul_assoc, ← Polynomial.C_mul,
    inv_mul_cancel₀ B.ρ_ne_zero, Polynomial.C_1, one_mul]

end Subdisk

namespace ResidueDisk

variable {OY : OverInt p F} (D : ResidueDisk OY)

/-! ### The Gauss point of a subdisk (the proof of D3.5) -/

section GaussPoint

open TauCeti.PowerSeries (gaussValuation polynomialToRestricted coe_polynomialToRestricted
  coe_gaussValuation)

variable (B : Subdisk p)

/-- `𝒪_{ℂ_p} → R`. -/
def intMap : PadicComplexInt p →+* D.R :=
  ((algebraMap ℂ_[p] F).comp (PadicComplexInt p).subtype).codRestrict D.R D.algebraMap_mem

/-- **The expansion of `R`, as series over `ℂ_p` restricted at the radius `r < 1` of `B`.** -/
def toRst : D.R →+* DiskValuation.Rst ℂ_[p] B.r :=
  ((PowerSeries.map (algebraMap (PadicComplexInt p) ℂ_[p])).comp D.expand).codRestrict _
    fun g ↦ by
      change PowerSeries.IsRestricted B.r _
      rw [PowerSeries.isRestricted_iff']
      refine squeeze_zero (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg B.r_pos.le m))
        (fun m ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one B.r_pos.le B.r_lt_one)
      rw [RingHom.comp_apply, PowerSeries.coeff_map]
      exact mul_le_of_le_one_left (pow_nonneg B.r_pos.le m)
        ((mem_padicComplexInt_iff _).mp (PowerSeries.coeff m (D.expand g)).2)

theorem coe_toRst (g : D.R) : (D.toRst B g : PowerSeries ℂ_[p]) =
    PowerSeries.map (algebraMap (PadicComplexInt p) ℂ_[p]) (D.expand g) := rfl

theorem toRst_intMap (a : PadicComplexInt p) :
    D.toRst B (D.intMap a) = polynomialToRestricted B.r (Polynomial.C (a : ℂ_[p])) := by
  apply Subtype.ext
  rw [coe_toRst, coe_polynomialToRestricted, Polynomial.coe_C]
  change PowerSeries.map _ (D.expand ⟨_, D.algebraMap_mem a⟩) = _
  rw [D.expand_algebraMap, PowerSeries.map_C]
  rfl

theorem toRst_t : D.toRst B D.t = polynomialToRestricted B.r Polynomial.X := by
  apply Subtype.ext
  rw [coe_toRst, coe_polynomialToRestricted, Polynomial.coe_X, D.expand_t, PowerSeries.map_X]

theorem toRst_eval₂ (L : Polynomial (PadicComplexInt p)) :
    D.toRst B (L.eval₂ D.intMap D.t) =
      polynomialToRestricted B.r (L.map (algebraMap (PadicComplexInt p) ℂ_[p])) := by
  have h := Polynomial.ringHom_ext
    (f := (D.toRst B).comp (Polynomial.eval₂RingHom D.intMap D.t))
    (g := (polynomialToRestricted B.r).toRingHom.comp
      (Polynomial.mapRingHom (algebraMap (PadicComplexInt p) ℂ_[p])))
    (fun a ↦ by
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        toRst_intMap, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rfl)
    (by
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, toRst_t,
        Polynomial.coe_mapRingHom, Polynomial.map_X]
      rfl)
  exact RingHom.congr_fun h L

theorem coe_eval₂ (L : Polynomial (PadicComplexInt p)) :
    ((L.eval₂ D.intMap D.t : D.R) : F) =
      Polynomial.aeval (D.t : F) (L.map (algebraMap (PadicComplexInt p) ℂ_[p])) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact Polynomial.hom_eval₂ L D.intMap D.R.subtype D.t

/-- The Gauss norm of the subdisk on `R`. -/
def gaussValR : Valuation D.R ℝ≥0 := B.val.comap (D.toRst B)

theorem gaussValR_eq_zero_iff {g : D.R} : D.gaussValR B g = 0 ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h1 := (DiskValuation.diskValuation_eq_zero_iff B.r_pos B.norm_c_le B.norm_ρ_le
    B.ρ_ne_zero).mp h
  apply D.expand_injective
  rw [map_zero]
  apply PowerSeries.map_injective (algebraMap (PadicComplexInt p) ℂ_[p]) Subtype.val_injective
  rw [map_zero, ← coe_toRst, h1]
  rfl

/-- `F` is the fraction field of `R`. -/
theorem isFractionRing : IsFractionRing D.R F := by
  have : FaithfulSMul D.R F :=
    (faithfulSMul_iff_algebraMap_injective D.R F).mpr Subtype.val_injective
  refine IsFractionRing.of_field D.R F fun z ↦ ?_
  obtain ⟨a, b, hb, h⟩ := D.exists_mul_eq z
  exact ⟨a, b, (eq_div_iff hb).mpr h⟩

/-- **The Gauss norm of the subdisk on `F`.** -/
def gaussValF : Valuation F ℝ≥0 :=
  letI := D.isFractionRing
  (D.gaussValR B).extendToLocalization (S := nonZeroDivisors D.R) (fun _ hx ↦
    Ideal.mem_primeCompl_iff.mpr fun h ↦ nonZeroDivisors.ne_zero hx
      ((D.gaussValR_eq_zero_iff B).mp ((Valuation.mem_supp_iff _ _).mp h))) F

theorem gaussValF_coe (g : D.R) : D.gaussValF B (g : F) = D.gaussValR B g := by
  have := D.isFractionRing
  exact Valuation.extendToLocalization_apply_map_apply _ _ F g

theorem gaussValF_algebraMap (x : ℂ_[p]) : D.gaussValF B (algebraMap ℂ_[p] F x) = ‖x‖₊ := by
  have hint : ∀ a : PadicComplexInt p, D.gaussValF B (algebraMap ℂ_[p] F a) = ‖(a : ℂ_[p])‖₊ := by
    intro a
    rw [show algebraMap ℂ_[p] F a = ((D.intMap a : D.R) : F) from rfl, gaussValF_coe, gaussValR,
      Valuation.comap_apply, toRst_intMap, DiskValuation.diskValuation_polynomial,
      DiskValuation.polyVal_C]
  by_cases hx : ‖x‖ ≤ 1
  · exact hint ⟨x, (mem_padicComplexInt_iff x).mpr hx⟩
  · have hinv : ‖x⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hx)
    have h := hint ⟨x⁻¹, (mem_padicComplexInt_iff _).mpr hinv⟩
    simp only [map_inv₀, nnnorm_inv] at h
    exact inv_injective h

theorem gaussValF_eval₂ (L : Polynomial (PadicComplexInt p)) :
    D.gaussValF B ((L.eval₂ D.intMap D.t : D.R) : F) =
      DiskValuation.polyVal B.c B.ρ (L.map (algebraMap (PadicComplexInt p) ℂ_[p])) := by
  rw [gaussValF_coe, gaussValR, Valuation.comap_apply, toRst_eval₂,
    DiskValuation.diskValuation_polynomial]

/-- On polynomials in `t`, the Gauss norm of the subdisk is `L ↦ ‖L(c + ρS)‖`. -/
theorem gaussValF_aeval_t (L : Polynomial ℂ_[p]) :
    D.gaussValF B (Polynomial.aeval (D.t : F) L) = DiskValuation.polyVal B.c B.ρ L := by
  obtain ⟨a, ha0, ha⟩ := exists_integral_scale L
  obtain ⟨L', hL'⟩ := exists_map_eq_of_norm_coeff_le (Polynomial.C a * L)
    (fun n ↦ by rw [Polynomial.coeff_C_mul]; exact ha n)
  have h := D.gaussValF_eval₂ B L'
  rw [coe_eval₂, hL'] at h
  simp only [map_mul, Polynomial.aeval_C, gaussValF_algebraMap, DiskValuation.polyVal_C] at h
  exact mul_left_cancel₀ (by simpa using ha0) h

/-- `s = (t − c)/ρ`. -/
def s : F := ((D.t : F) - algebraMap ℂ_[p] F B.c) / algebraMap ℂ_[p] F B.ρ

theorem aeval_linInv : Polynomial.aeval (D.t : F) B.linInv = D.s B := by
  simp [Subdisk.linInv, s, div_eq_inv_mul, map_inv₀]

/-- On polynomials in `s`, the Gauss norm of the subdisk is the Gauss norm at radius `1`. -/
theorem gaussValF_aeval_s (H : Polynomial ℂ_[p]) :
    (D.gaussValF B (Polynomial.aeval (D.s B) H) : ℝ) = gauss1 H := by
  rw [← D.aeval_linInv B, ← Polynomial.aeval_comp, gaussValF_aeval_t, DiskValuation.coe_polyVal,
    Polynomial.comp_assoc, B.linInv_comp_lin, Polynomial.comp_X]

theorem aeval_lin : Polynomial.aeval (D.s B) (DiskValuation.lin B.c B.ρ) = D.t := by
  have hρF : algebraMap ℂ_[p] F B.ρ ≠ 0 := (map_ne_zero _).mpr B.ρ_ne_zero
  rw [DiskValuation.lin, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C,
    Polynomial.aeval_X, s, mul_div_cancel₀ _ hρF, add_sub_cancel]

theorem aeval_t_eq_aeval_s (L : Polynomial ℂ_[p]) :
    Polynomial.aeval (D.t : F) L =
      Polynomial.aeval (D.s B) (L.comp (DiskValuation.lin B.c B.ρ)) := by
  rw [Polynomial.aeval_comp, aeval_lin]

theorem comap_gaussPoint :
    (D.gaussValF B).valuationSubring.comap (algebraMap ℂ_[p] F) = PadicComplexInt p := by
  ext x
  rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, gaussValF_algebraMap,
    mem_padicComplexInt_iff, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

/-- **The Gauss point of the subdisk `B` of `D`**: the valuation subring of the Gauss norm of the
subdisk. -/
def gaussPoint : OverInt p F := ⟨(D.gaussValF B).valuationSubring, D.comap_gaussPoint B⟩

theorem mem_gaussPoint_iff (x : F) : x ∈ (D.gaussPoint B).1 ↔ D.gaussValF B x ≤ 1 := Iff.rfl

/-- The tail of the expansion of an element of `R` at radius `r` is at most `r^M`. -/
theorem gaussValuation_toRst_sub_trunc_le (g : D.R) (M : ℕ) :
    (gaussValuation B.r_pos (D.toRst B g - polynomialToRestricted B.r
      (PowerSeries.trunc M (D.toRst B g : PowerSeries ℂ_[p]))) : ℝ) ≤ B.r ^ M := by
  rw [coe_gaussValuation, PowerSeries.gaussNorm_eq]
  refine ciSup_le fun m ↦ ?_
  rw [DiskValuation.coe_tail_sub, DiskValuation.coeff_sub_trunc]
  split_ifs with hm
  · rw [norm_zero, zero_mul]
    exact pow_nonneg B.r_pos.le M
  · rw [coe_toRst, PowerSeries.coeff_map]
    exact (mul_le_of_le_one_left (pow_nonneg B.r_pos.le m)
      ((mem_padicComplexInt_iff _).mp (PowerSeries.coeff m (D.expand g)).2)).trans
      (pow_le_pow_of_le_one B.r_pos.le B.r_lt_one.le (not_lt.mp hm))

theorem gaussValR_le_one (g : D.R) : D.gaussValR B g ≤ 1 := by
  rw [gaussValR, Valuation.comap_apply]
  refine (DiskValuation.diskValuation_le_gaussValuation B.r_pos B.norm_c_le B.norm_ρ_le _).trans ?_
  have h := D.gaussValuation_toRst_sub_trunc_le B g 0
  rw [PowerSeries.trunc_zero', map_zero, sub_zero, pow_zero] at h
  exact_mod_cast h

/-- The truncation `Σ_{m<M} g_m t^m` of `g ∈ R`, as an element of `R`. -/
def truncR (g : D.R) (M : ℕ) : D.R := (PowerSeries.trunc M (D.expand g)).eval₂ D.intMap D.t

theorem coe_truncR (g : D.R) (M : ℕ) : ((D.truncR g M : D.R) : F) =
    ∑ m ∈ Finset.range M,
      algebraMap ℂ_[p] F ↑(PowerSeries.coeff m (D.expand g)) * (D.t : F) ^ m := by
  have hn : (PowerSeries.trunc M (D.expand g)).natDegree < M + 1 := by
    rcases eq_or_ne (PowerSeries.trunc M (D.expand g)) 0 with h0 | h0
    · rw [h0, Polynomial.natDegree_zero]
      omega
    · exact ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr
        (PowerSeries.degree_trunc_lt _ _)).trans (Nat.lt_succ_self M)
  rw [truncR, Polynomial.eval₂_eq_sum_range' D.intMap hn D.t, Finset.sum_range_succ]
  simp only [PowerSeries.coeff_trunc, lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero]
  push_cast
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Finset.mem_range.mp hm, ↓reduceIte]
  rfl

theorem toRst_truncR (g : D.R) (M : ℕ) : D.toRst B (D.truncR g M) =
    polynomialToRestricted B.r (PowerSeries.trunc M (D.toRst B g : PowerSeries ℂ_[p])) := by
  rw [truncR, toRst_eval₂, coe_toRst, PowerSeries.trunc_map]

/-- **The approximation property**: `g − Σ_{m<M} g_m t^m` has norm at most `r^M`. -/
theorem gaussValF_sub_truncR_le (g : D.R) (M : ℕ) :
    (D.gaussValF B ((g : F) - (D.truncR g M : F)) : ℝ) ≤ B.r ^ M := by
  rw [show (g : F) - (D.truncR g M : F) = ((g - D.truncR g M : D.R) : F) from rfl, gaussValF_coe,
    gaussValR, Valuation.comap_apply, map_sub, toRst_truncR]
  exact (NNReal.coe_le_coe.mpr (DiskValuation.diskValuation_le_gaussValuation B.r_pos
    B.norm_c_le B.norm_ρ_le _)).trans (D.gaussValuation_toRst_sub_trunc_le B g M)

private lemma gauss1_le_one {H : Polynomial ℂ_[p]} (hH : ∀ n, ‖H.coeff n‖ ≤ 1) : gauss1 H ≤ 1 := by
  rw [gauss1, PowerSeries.gaussNorm_eq]
  exact ciSup_le fun n ↦ by rw [Polynomial.coeff_coe, one_pow, mul_one]; exact hH n

theorem gaussValF_s : D.gaussValF B (D.s B) = 1 := by
  have h := D.gaussValF_aeval_s B Polynomial.X
  rw [Polynomial.aeval_X] at h
  have h1 : gauss1 (Polynomial.X : Polynomial ℂ_[p]) = 1 := by
    refine le_antisymm (gauss1_le_one fun n ↦ ?_) ?_
    · rw [Polynomial.coeff_X]
      split_ifs <;> simp
    · simpa using norm_coeff_le_gauss1 (Polynomial.X : Polynomial ℂ_[p]) 1
  exact NNReal.coe_eq_one.mp (h.trans h1)

theorem s_mem : D.s B ∈ (D.gaussPoint B).1 := (D.gaussValF_s B).le

theorem coe_eval₂_gaussPoint (P : Polynomial (PadicComplexInt p)) {x : F}
    (hx : x ∈ (D.gaussPoint B).1) :
    ((P.eval₂ (integralMap (D.gaussPoint B).2) ⟨x, hx⟩ : (D.gaussPoint B).1) : F) =
      Polynomial.aeval x (P.map (algebraMap (PadicComplexInt p) ℂ_[p])) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact Polynomial.hom_eval₂ P (integralMap (D.gaussPoint B).2) (D.gaussPoint B).1.subtype ⟨x, hx⟩

theorem residue_eval₂ (P : Polynomial (PadicComplexInt p)) {x : F} (hx : x ∈ (D.gaussPoint B).1) :
    residue (D.gaussPoint B).1 (P.eval₂ (integralMap (D.gaussPoint B).2) ⟨x, hx⟩) =
      Polynomial.aeval (residue (D.gaussPoint B).1 ⟨x, hx⟩)
        (P.map (residue (PadicComplexInt p))) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
  rfl

theorem residue_eq_zero_iff (y : (D.gaussPoint B).1) :
    residue (D.gaussPoint B).1 y = 0 ↔ D.gaussValF B y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (D.gaussValF B).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.symm

/-- **The residue of `s` is transcendental over `κ`.** -/
theorem transcendental_residue_s :
    Transcendental (κ p) (residue (D.gaussPoint B).1 ⟨D.s B, D.s_mem B⟩) := by
  rintro ⟨Qb, hQb0, hQb⟩
  obtain ⟨P, rfl⟩ :=
    Polynomial.map_surjective (residue (PadicComplexInt p)) IsLocalRing.residue_surjective Qb
  rw [← D.residue_eval₂ B P (D.s_mem B), residue_eq_zero_iff, coe_eval₂_gaussPoint] at hQb
  have h1 := D.gaussValF_aeval_s B (P.map (algebraMap (PadicComplexInt p) ℂ_[p]))
  obtain ⟨n, hn⟩ : ∃ n, (P.map (residue (PadicComplexInt p))).coeff n ≠ 0 := by
    by_contra h
    exact hQb0 (Polynomial.ext fun n ↦ by
      rw [Polynomial.coeff_zero]
      exact not_not.mp (not_exists.mp h n))
  rw [Polynomial.coeff_map] at hn
  have hn1 : 1 ≤ ‖algebraMap (PadicComplexInt p) ℂ_[p] (P.coeff n)‖ := by
    by_contra hlt
    exact hn ((IsLocalRing.residue_eq_zero_iff _).mpr
      (mem_maximalIdeal_of_norm_lt_one (not_le.mp hlt)))
  have h2 := norm_coeff_le_gauss1 (P.map (algebraMap (PadicComplexInt p) ℂ_[p])) n
  rw [Polynomial.coeff_map] at h2
  have h3 : (D.gaussValF B (Polynomial.aeval (D.s B)
      (P.map (algebraMap (PadicComplexInt p) ℂ_[p]))) : ℝ) < 1 := by exact_mod_cast hQb
  linarith

/-- **The residue field of the Gauss point is generated by the residue of `s`.** -/
theorem adjoin_residue_s :
    IntermediateField.adjoin (κ p) {residue (D.gaussPoint B).1 ⟨D.s B, D.s_mem B⟩} = ⊤ := by
  set V := D.gaussPoint B
  set v := D.gaussValF B
  set φ := algebraMap (PadicComplexInt p) ℂ_[p]
  set sbar := residue V.1 ⟨D.s B, D.s_mem B⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, b, hb, hab⟩ := D.exists_mul_eq (x : F)
  have hvb : 0 < (v b : ℝ) := by
    have : v (b : F) ≠ 0 := by
      rw [gaussValF_coe, Ne, gaussValR_eq_zero_iff]
      exact fun h ↦ hb (by rw [h]; rfl)
    exact_mod_cast pos_iff_ne_zero.mpr this
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hvb B.r_lt_one
  have hA := D.gaussValF_sub_truncR_le B a M
  have hB := D.gaussValF_sub_truncR_le B b M
  set At := ((D.truncR a M : D.R) : F)
  set Bt := ((D.truncR b M : D.R) : F)
  have hx1 : (v x : ℝ) ≤ 1 := by exact_mod_cast x.2
  have hvab : (v a : ℝ) ≤ v b := by
    have h := congrArg v hab
    rw [map_mul] at h
    have h' : (v a : ℝ) = v x * v b := by exact_mod_cast h.symm
    nlinarith
  -- the values of the truncations
  have hvBt : (v Bt : ℝ) = v b := by
    have h1 : v (Bt - b) < v b := by
      rw [Valuation.map_sub_swap]
      exact_mod_cast hB.trans_lt hM
    have h2 : v ((b : F) + (Bt - b)) = v b := Valuation.map_add_eq_of_lt_left _ h1
    rw [add_sub_cancel] at h2
    rw [h2]
  have hvAt : (v At : ℝ) ≤ v b := by
    have h1 := Valuation.map_add v (a : F) (At - a)
    rw [add_sub_cancel] at h1
    have h2 : (v (At - a) : ℝ) ≤ v b := by
      rw [Valuation.map_sub_swap]
      exact hA.trans hM.le
    calc (v At : ℝ) ≤ max (v (a : F) : ℝ) (v (At - a)) := by exact_mod_cast h1
      _ ≤ v b := max_le hvab h2
  -- `At` and `Bt` as polynomials in `s`
  set HA := ((PowerSeries.trunc M (D.expand a)).map φ).comp (DiskValuation.lin B.c B.ρ)
  set HB := ((PowerSeries.trunc M (D.expand b)).map φ).comp (DiskValuation.lin B.c B.ρ)
  have hAt : At = Polynomial.aeval (D.s B) HA := by
    rw [← D.aeval_t_eq_aeval_s B, ← coe_eval₂]
    rfl
  have hBt : Bt = Polynomial.aeval (D.s B) HB := by
    rw [← D.aeval_t_eq_aeval_s B, ← coe_eval₂]
    rfl
  have hgA : gauss1 HA = v At := by rw [hAt, D.gaussValF_aeval_s B]
  have hgB : gauss1 HB = v b := by rw [← hvBt, hBt, D.gaussValF_aeval_s B]
  have hHB : HB ≠ 0 := by
    rintro h
    rw [h] at hgB
    simp only [gauss1, Polynomial.coe_zero] at hgB
    rw [PowerSeries.gaussNorm_zero norm 1 norm_zero] at hgB
    exact hvb.ne hgB
  obtain ⟨n, hn⟩ := exists_norm_coeff_eq_gauss1 hHB
  set lam := HB.coeff n
  have hlam : ‖lam‖ = v b := hn.trans hgB
  have hlam0 : lam ≠ 0 := by
    rw [← norm_pos_iff, hlam]
    exact hvb
  have hcoeff : ∀ H : Polynomial ℂ_[p], gauss1 H ≤ v b →
      ∀ k, ‖(Polynomial.C lam⁻¹ * H).coeff k‖ ≤ 1 := fun H hH k ↦ by
    rw [Polynomial.coeff_C_mul, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hlam0),
      mul_one, hlam]
    exact (norm_coeff_le_gauss1 H k).trans hH
  obtain ⟨PA, hPA⟩ := exists_map_eq_of_norm_coeff_le _ (hcoeff HA (hgA ▸ hvAt))
  obtain ⟨PB, hPB⟩ := exists_map_eq_of_norm_coeff_le _ (hcoeff HB hgB.le)
  set w := PA.eval₂ (integralMap V.2) ⟨D.s B, D.s_mem B⟩
  set u := PB.eval₂ (integralMap V.2) ⟨D.s B, D.s_mem B⟩
  have hw : (w : F) = algebraMap ℂ_[p] F lam⁻¹ * At := by
    rw [coe_eval₂_gaussPoint, hPA, map_mul, Polynomial.aeval_C, hAt]
  have hu : (u : F) = algebraMap ℂ_[p] F lam⁻¹ * Bt := by
    rw [coe_eval₂_gaussPoint, hPB, map_mul, Polynomial.aeval_C, hBt]
  -- `x u − w` lies in the maximal ideal, and `u` is a unit
  have hkey : (x : F) * u - w =
      algebraMap ℂ_[p] F lam⁻¹ * ((x : F) * (Bt - b) + ((a : F) - At)) := by
    rw [hu, hw, ← hab]
    ring
  have hlt : (v ((x : F) * u - w) : ℝ) < 1 := by
    rw [hkey, map_mul, gaussValF_algebraMap, NNReal.coe_mul, coe_nnnorm, norm_inv, hlam]
    have h1 : (v ((x : F) * (Bt - b) + ((a : F) - At)) : ℝ) ≤ B.r ^ M := by
      have h2 : (v ((x : F) * (Bt - b)) : ℝ) ≤ B.r ^ M := by
        rw [map_mul, NNReal.coe_mul]
        have h3 : (v (Bt - b) : ℝ) ≤ B.r ^ M := by
          rw [Valuation.map_sub_swap]
          exact hB
        nlinarith [NNReal.coe_nonneg (v (Bt - b)), NNReal.coe_nonneg (v (x : F))]
      have h4 := Valuation.map_add v ((x : F) * (Bt - b)) ((a : F) - At)
      calc (v ((x : F) * (Bt - b) + ((a : F) - At)) : ℝ)
          ≤ max (v ((x : F) * (Bt - b)) : ℝ) (v ((a : F) - At)) := by exact_mod_cast h4
        _ ≤ B.r ^ M := max_le h2 hA
    calc (v b : ℝ)⁻¹ * v ((x : F) * (Bt - b) + ((a : F) - At)) ≤ (v b : ℝ)⁻¹ * B.r ^ M := by
          gcongr
      _ < (v b : ℝ)⁻¹ * v b := by gcongr
      _ = 1 := inv_mul_cancel₀ hvb.ne'
  have hres : residue V.1 x * residue V.1 u = residue V.1 w := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact_mod_cast hlt
  have hu0 : residue V.1 u ≠ 0 := by
    rw [Ne, residue_eq_zero_iff, not_lt, hu, map_mul, gaussValF_algebraMap, ← NNReal.coe_le_coe,
      NNReal.coe_mul, coe_nnnorm, norm_inv, hlam, hvBt, NNReal.coe_one, inv_mul_cancel₀ hvb.ne']
  have hx : residue V.1 x = residue V.1 w / residue V.1 u := by
    rw [← hres, mul_div_cancel_right₀ _ hu0]
  rw [hx, D.residue_eval₂ B PA, D.residue_eval₂ B PB]
  exact div_mem
    (IntermediateField.algebra_adjoin_le_adjoin (κ p) _
      (Polynomial.aeval_mem_adjoin_singleton (κ p) _))
    (IntermediateField.algebra_adjoin_le_adjoin (κ p) _
      (Polynomial.aeval_mem_adjoin_singleton (κ p) _))

end GaussPoint

/-- **D3.5: the Gauss point of a closed subdisk** (draft §3 l.104–117, l.145). For
`c ∈ 𝔪_{ℂ_p}` and `0 < |ρ| < 1`, there is a valuation subring `V` of `F` over `𝒪_{ℂ_p}` such
that:
* `V` contains `R`;
* `s = (t − c)/ρ` lies in `V` and its residue `s̄` is transcendental over `κ = 𝔽̄_p`;
* the residue field of `V` is `κ(s̄)`;
* for every `μ ∈ ℂ_p` with `|c|, |ρ| ≤ |μ|`, every `g ∈ R` with expansion `Σ g_m T^m` and every
  `M`, `(g − Σ_{m<M} g_m t^m)/μ^M ∈ V`.

Proof: `V` is `gaussPoint`, the valuation subring of the extension to `F = Frac R` of the disk
valuation `v(g) = lim_M |Σ_{m<M} g_m (c + ρS)^m|_{Gauss}` of `DiskValuation.lean`. It contains
`R` since the expansion is integral (`gaussValR_le_one`); `v(s) = 1` (`gaussValF_s`). The residue
of `s` is transcendental since `v(P(s)) = |P|_{Gauss}` for polynomials `P`
(`transcendental_residue_s`), and it generates `κ(V)` since every `x` with `v(x) = 1` is, up to
`𝔪_V`, a quotient of polynomials in `s` (`adjoin_residue_s`, by truncating expansions). The
approximation property is `v(g − Σ_{m<M} g_m t^m) ≤ max(|c|, |ρ|)^M` (`gaussValF_sub_truncR_le`).
-/
theorem exists_gaussPoint {c ρ : ℂ_[p]} (hc : ‖c‖ < 1) (hρ0 : ρ ≠ 0) (hρ : ‖ρ‖ < 1) :
    ∃ V : OverInt p F, D.R ≤ V.1.toSubring ∧
      (∃ hs : ((D.t : F) - algebraMap ℂ_[p] F c) / algebraMap ℂ_[p] F ρ ∈ V.1,
        Transcendental (κ p) (residue V.1 ⟨_, hs⟩) ∧
          IntermediateField.adjoin (κ p) {residue V.1 ⟨_, hs⟩} = ⊤) ∧
      ∀ μ : ℂ_[p], ‖c‖ ≤ ‖μ‖ → ‖ρ‖ ≤ ‖μ‖ → ∀ (g : D.R) (M : ℕ),
        ((g : F) - ∑ m ∈ Finset.range M,
          algebraMap ℂ_[p] F ↑(PowerSeries.coeff m (D.expand g)) * (D.t : F) ^ m) /
            algebraMap ℂ_[p] F (μ ^ M) ∈ V.1 := by
  let B : Subdisk p := ⟨c, ρ, hc, hρ0, hρ⟩
  refine ⟨D.gaussPoint B, fun g hg ↦ ?_, ⟨D.s_mem B, D.transcendental_residue_s B,
    D.adjoin_residue_s B⟩, fun μ hcμ hρμ g M ↦ ?_⟩
  · change D.gaussValF B ((⟨g, hg⟩ : D.R) : F) ≤ 1
    rw [gaussValF_coe]
    exact D.gaussValR_le_one B _
  · have hμ : B.r ≤ ‖μ‖ := max_le hcμ hρμ
    have hμ0 : 0 < ‖μ‖ := B.r_pos.trans_le hμ
    rw [← D.coe_truncR g M, mem_gaussPoint_iff, map_div₀, gaussValF_algebraMap,
      ← NNReal.coe_le_coe, NNReal.coe_div, coe_nnnorm, NNReal.coe_one, norm_pow,
      div_le_one (pow_pos hμ0 M)]
    exact (D.gaussValF_sub_truncR_le B g M).trans (pow_le_pow_left₀ B.r_pos.le hμ M)

/-- `V` is a Gauss point of the closed disk `|t − c| ≤ |ρ|` of `D`: the properties of D3.5. -/
def IsGaussPoint (c ρ : ℂ_[p]) (V : OverInt p F) : Prop :=
  D.R ≤ V.1.toSubring ∧
    (∃ hs : ((D.t : F) - algebraMap ℂ_[p] F c) / algebraMap ℂ_[p] F ρ ∈ V.1,
      Transcendental (κ p) (residue V.1 ⟨_, hs⟩) ∧
        IntermediateField.adjoin (κ p) {residue V.1 ⟨_, hs⟩} = ⊤) ∧
    ∀ μ : ℂ_[p], ‖c‖ ≤ ‖μ‖ → ‖ρ‖ ≤ ‖μ‖ → ∀ (g : D.R) (M : ℕ),
      ((g : F) - ∑ m ∈ Finset.range M,
        algebraMap ℂ_[p] F ↑(PowerSeries.coeff m (D.expand g)) * (D.t : F) ^ m) /
          algebraMap ℂ_[p] F (μ ^ M) ∈ V.1

theorem exists_isGaussPoint {c ρ : ℂ_[p]} (hc : ‖c‖ < 1) (hρ0 : ρ ≠ 0) (hρ : ‖ρ‖ < 1) :
    ∃ V, D.IsGaussPoint c ρ V :=
  D.exists_gaussPoint hc hρ0 hρ

/-- The radius of a disk with a Gauss point is nonzero: otherwise `s = 0`. -/
theorem IsGaussPoint.ne_zero {c ρ : ℂ_[p]} {V : OverInt p F} (h : D.IsGaussPoint c ρ V) :
    ρ ≠ 0 := by
  rintro rfl
  obtain ⟨hs, htr, -⟩ := h.2.1
  refine htr ?_
  have h0 : (⟨_, hs⟩ : V.1) = 0 := Subtype.ext (by simp)
  rw [h0, map_zero]
  exact isAlgebraic_zero

/-- If `V` is the Gauss point of `|t − c| ≤ |ρ|` and of `|t − c'| ≤ |ρ'|`, then `|ρ'| ≤ |ρ|`.
Otherwise `s' = (ρ/ρ') s + (c − c')/ρ'` with `|ρ/ρ'| < 1`, so `(c − c')/ρ' ∈ 𝒪_{ℂ_p}` and the
residue of `s'` is a constant, not transcendental. -/
theorem IsGaussPoint.norm_le {c ρ c' ρ' : ℂ_[p]} {V : OverInt p F} (h : D.IsGaussPoint c ρ V)
    (h' : D.IsGaussPoint c' ρ' V) : ‖ρ'‖ ≤ ‖ρ‖ := by
  have hρ0 := IsGaussPoint.ne_zero D h
  have hρ0' := IsGaussPoint.ne_zero D h'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hs, -, -⟩ := h.2.1
  obtain ⟨hs', htr', -⟩ := h'.2.1
  have hρF : algebraMap ℂ_[p] F ρ ≠ 0 := (map_ne_zero _).mpr hρ0
  have hρF' : algebraMap ℂ_[p] F ρ' ≠ 0 := (map_ne_zero _).mpr hρ0'
  have ha : ‖ρ / ρ'‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hρ0')]
    exact hlt
  have haO : ρ / ρ' ∈ PadicComplexInt p := (mem_padicComplexInt_iff _).mpr ha.le
  have hid : ((D.t : F) - algebraMap ℂ_[p] F c') / algebraMap ℂ_[p] F ρ' =
      algebraMap ℂ_[p] F (ρ / ρ') * (((D.t : F) - algebraMap ℂ_[p] F c) / algebraMap ℂ_[p] F ρ) +
        algebraMap ℂ_[p] F ((c - c') / ρ') := by
    simp only [map_div₀, map_sub]
    field_simp
    ring
  have hbO : (c - c') / ρ' ∈ PadicComplexInt p := by
    rw [← V.2, ValuationSubring.mem_comap]
    have hb : algebraMap ℂ_[p] F ((c - c') / ρ') =
        ((D.t : F) - algebraMap ℂ_[p] F c') / algebraMap ℂ_[p] F ρ' -
          algebraMap ℂ_[p] F (ρ / ρ') *
            (((D.t : F) - algebraMap ℂ_[p] F c) / algebraMap ℂ_[p] F ρ) := by
      rw [hid]
      ring
    rw [hb]
    exact sub_mem hs' (mul_mem (integralMap V.2 ⟨_, haO⟩).2 hs)
  have hres : (⟨_, hs'⟩ : V.1) =
      integralMap V.2 ⟨_, haO⟩ * ⟨_, hs⟩ + integralMap V.2 ⟨_, hbO⟩ := Subtype.ext hid
  apply htr'
  rw [hres, map_add, map_mul]
  have hra : residue V.1 (integralMap V.2 ⟨_, haO⟩) = 0 := by
    change algebraMap (κ p) (ResidueField V.1) (residue _ ⟨_, haO⟩) = 0
    rw [(IsLocalRing.residue_eq_zero_iff _).mpr (mem_maximalIdeal_of_norm_lt_one ha), map_zero]
  rw [hra, zero_mul, zero_add]
  change IsAlgebraic (κ p) (algebraMap (κ p) (ResidueField V.1) (residue _ ⟨_, hbO⟩))
  exact isAlgebraic_algebraMap _

/-- **A valuation is the Gauss point of at most one disk.** If `V` is the Gauss point of
`|t − c| ≤ |ρ|` and of `|t − c'| ≤ |ρ'|`, the two disks are equal: `|ρ| = |ρ'|` and
`|c − c'| ≤ |ρ|`.

Proof: `|ρ| = |ρ'|` by `IsGaussPoint.norm_le` both ways. Then
`(c' − c)/ρ = s − (ρ'/ρ) s'` lies in `V` with `|ρ'/ρ| = 1`, so `(c' − c)/ρ ∈ 𝒪_{ℂ_p}`, since `V`
lies over `𝒪_{ℂ_p}`. -/
theorem IsGaussPoint.eq_disk {c ρ c' ρ' : ℂ_[p]} {V : OverInt p F} (h : D.IsGaussPoint c ρ V)
    (h' : D.IsGaussPoint c' ρ' V) : ‖ρ‖ = ‖ρ'‖ ∧ ‖c - c'‖ ≤ ‖ρ‖ := by
  have heq : ‖ρ‖ = ‖ρ'‖ := le_antisymm (IsGaussPoint.norm_le D h' h) (IsGaussPoint.norm_le D h h')
  refine ⟨heq, ?_⟩
  obtain ⟨hs, -, -⟩ := h.2.1
  obtain ⟨hs', -, -⟩ := h'.2.1
  have hρ0 := IsGaussPoint.ne_zero D h
  have hρ0' := IsGaussPoint.ne_zero D h'
  have hρF : algebraMap ℂ_[p] F ρ ≠ 0 := (map_ne_zero _).mpr hρ0
  have hρF' : algebraMap ℂ_[p] F ρ' ≠ 0 := (map_ne_zero _).mpr hρ0'
  have haO : ρ' / ρ ∈ PadicComplexInt p := (mem_padicComplexInt_iff _).mpr (by
    rw [norm_div, heq, div_self (norm_ne_zero_iff.mpr hρ0')])
  have hid : algebraMap ℂ_[p] F ((c' - c) / ρ) =
      ((D.t : F) - algebraMap ℂ_[p] F c) / algebraMap ℂ_[p] F ρ -
        algebraMap ℂ_[p] F (ρ' / ρ) *
          (((D.t : F) - algebraMap ℂ_[p] F c') / algebraMap ℂ_[p] F ρ') := by
    simp only [map_div₀, map_sub]
    field_simp
    ring
  have hmem : (c' - c) / ρ ∈ PadicComplexInt p := by
    rw [← V.2, ValuationSubring.mem_comap, hid]
    exact sub_mem hs (mul_mem (integralMap V.2 ⟨_, haO⟩).2 hs')
  rwa [mem_padicComplexInt_iff, norm_div, div_le_one (norm_pos_iff.mpr hρ0), norm_sub_rev] at hmem

/-- **The Gauss point of a disk of radius `< 1` is not `O_Y`.** In `O_Y`, `t − c` is a unit,
since the coefficient of `T` in its expansion is `1`; in `V`, `t − c = ρ s` with `s ∈ V` and
`|ρ| < 1`. (`ρ ≠ 0`, since `s̄` is transcendental.) -/
theorem IsGaussPoint.ne {c ρ : ℂ_[p]} {V : OverInt p F} (h : D.IsGaussPoint c ρ V)
    (hc : ‖c‖ < 1) (hρ : ‖ρ‖ < 1) : V ≠ OY := by
  intro hVO
  obtain ⟨hs, htr, -⟩ := h.2.1
  -- `ρ ≠ 0`, since otherwise `s = 0` has algebraic residue
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · refine htr ?_
    have h0 : (⟨_, hs⟩ : V.1) = 0 := Subtype.ext (by simp)
    rw [h0, map_zero]
    exact isAlgebraic_zero
  rw [hVO] at hs
  -- `t − c` is a unit of `O_Y`: the coefficient of `T` in its expansion is `1`
  have hc' := D.algebraMap_mem ⟨c, (mem_padicComplexInt_iff c).mpr hc.le⟩
  have h1 : (D.t : F) - algebraMap ℂ_[p] F c ∉ OY.1.nonunits := fun hmem ↦ by
    have h := (D.mem_nonunits_iff (D.t - ⟨_, hc'⟩)).mp hmem 1
    rw [map_sub, D.expand_t, D.expand_algebraMap, map_sub, PowerSeries.coeff_one_X,
      PowerSeries.coeff_C] at h
    simp only [one_ne_zero, ↓reduceIte, sub_zero] at h
    exact (IsLocalRing.mem_maximalIdeal _).mp h isUnit_one
  -- `ρ` lies in `𝔪_Y`, since `O_Y` lies over `𝒪_{ℂ_p}` and `|ρ| < 1`
  have hρY : algebraMap ℂ_[p] F ρ ∈ OY.1.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or]
    refine Or.inr fun hinv ↦ ?_
    have hmem : ρ⁻¹ ∈ PadicComplexInt p := by
      rw [← OY.2, ValuationSubring.mem_comap, map_inv₀]
      exact hinv
    rw [mem_padicComplexInt_iff, norm_inv] at hmem
    exact absurd hmem (not_le.mpr ((one_lt_inv₀ (norm_pos_iff.mpr hρ0)).mpr hρ))
  -- but `t − c = ρ s` with `s ∈ O_Y`
  refine h1 ?_
  have hρF : algebraMap ℂ_[p] F ρ ≠ 0 := (map_ne_zero _).mpr hρ0
  rw [← mul_div_cancel₀ ((D.t : F) - algebraMap ℂ_[p] F c) hρF,
    ValuationSubring.mem_nonunits_iff, map_mul]
  exact (mul_le_of_le_one_right' ((OY.1.valuation_le_one_iff _).mpr hs)).trans_lt hρY

/-- **The disks at the levels and the residues there, from D3.1** (draft §3, `metrodisks.tex`
l.95–140, eq:ctmetro; #894).

Setting: `a ∈ R` has expansion `Σ a_m T^m` with `a_0` a unit, `a_1, …, a_{b−1} ∈ 𝔪`, `a_b` a unit,
and `2 ≤ b < p`. Let `λ_l` (`l ∈ L`, finite) be scalars with `0 < |λ_l| < 1` and pairwise distinct
norms (the levels `q_j` of D3.2).

Claim: there is a finite family of closed disks `|t − c_x| ≤ |ρ_x|` with `|c_x| < 1`,
`0 < |ρ_x| < 1`, each attached to a level `lev x`, pairwise distinct, with nonzero `α_x ∈ ℂ_p`
(the value `a(c_x)`) and polynomials `P_x ∈ κ[S]` of degree `d_x`, `1 ≤ d_x < p`, such that:
* at each level, `Σ (d_x − 1) = b − 1` (eq:ctmetro);
* in every Gauss point `V` of the disk `x` (`IsGaussPoint`), `(a/α_x − 1)/λ_{lev x}` lies in `V`
  and its residue is `P_x(s̄)`, `s = (t − c_x)/ρ_x`.

Proof: from D3.1 as stated on #894 (`PartI/MetroCritical.lean`), applied to the expansion of
`a` at each level `|λ_l|`: the disks at a level are disjoint, their `d − 1` add up to `b − 1`, and
their radii are norms of elements of `ℂ_p`. The residues come from the approximation property of
`IsGaussPoint` with `μ^M` small compared with `λ_l`, which reduces them to the polynomial
`Σ_{m<M} a_m t^m` in `t = c_x + ρ_x s`.

The analysis in the draft: by Weierstrass preparation, `a'` has `b − 1` zeros in the open disk, the
critical points. For a critical point `c`, `q_c(r) = max_{i ≥ 1} |a_i(c)| r^i` is a continuous
strictly increasing bijection `(0, 1) → (0, 1)` and depends only on the disk `D(c, r)`. Take the
disks with `q_c(r) = |λ_l|`; they are equal or disjoint. If `d` is the largest index attaining
the maximum, the reduction of `(a − a(c))/(a(c) λ_l)` on the disk is a polynomial of degree `d`,
and `a'` has `d − 1` zeros there. The residue in `V` is computed from the expansion by the
approximation property of `IsGaussPoint`. Disks of different levels differ, since `q_c(r)`
depends only on the disk. -/
theorem exists_levelDisks {b : ℕ} (hb2 : 2 ≤ b) (hbp : b < p) (a : D.R)
    (ha : PowerSeries.constantCoeff (D.expand a) ∉ maximalIdeal (PadicComplexInt p))
    (hlow : ∀ m, 1 ≤ m → m < b →
      PowerSeries.coeff m (D.expand a) ∈ maximalIdeal (PadicComplexInt p))
    (hb : PowerSeries.coeff b (D.expand a) ∉ maximalIdeal (PadicComplexInt p))
    {L : Type} [Fintype L] [DecidableEq L] (lam : L → ℂ_[p]) (hlam0 : ∀ l, lam l ≠ 0)
    (hlam1 : ∀ l, ‖lam l‖ < 1)
    (hlaminj : ∀ l l', ‖lam l‖ = ‖lam l'‖ → l = l') :
    ∃ (K : Type) (_ : Fintype K) (lev : K → L) (c ρ α : K → ℂ_[p]) (P : K → Polynomial (κ p)),
      (∀ x, ‖c x‖ < 1 ∧ ρ x ≠ 0 ∧ ‖ρ x‖ < 1 ∧ α x ≠ 0) ∧
      (∀ x y, x ≠ y → ‖ρ x‖ < ‖c x - c y‖ ∨ ‖ρ x‖ ≠ ‖ρ y‖) ∧
      (∀ x, 1 ≤ (P x).natDegree ∧ (P x).natDegree < p) ∧
      (∀ l, ∑ x with lev x = l, ((P x).natDegree - 1) = b - 1) ∧
      ∀ x V, D.IsGaussPoint (c x) (ρ x) V →
        ∃ (hs : ((D.t : F) - algebraMap ℂ_[p] F (c x)) / algebraMap ℂ_[p] F (ρ x) ∈ V.1)
          (hg : ((a : F) / algebraMap ℂ_[p] F (α x) - 1) / algebraMap ℂ_[p] F (lam (lev x)) ∈ V.1),
          residue V.1 ⟨_, hg⟩ = Polynomial.aeval (residue V.1 ⟨_, hs⟩) (P x) := by
  sorry

/-- **D3.7: the Artin–Schreier valuations over a zero of the special differential** (draft §3
l.95–212, (eq:ctmetro) and (eq:asredmetro)). Let `a ∈ R` be a unit on the disk whose expansion has
`a_1, …, a_{b−1} ∈ 𝔪_{ℂ_p}` and `a_b ∉ 𝔪_{ℂ_p}`, with `2 ≤ b < p`. Let `F_D ⊇ F` have degree
`p^N` and contain `u` with `u^{p^N} = a`. Then `F_D = F(u)`: at a disk of the top level `j = N`
below, the residue degree of an extension of its Gauss point to `F(u)` is already `p^N`. Then
there is a finite set `S` of valuation subrings of `F_D` over `𝒪_{ℂ_p}` such that:
* each lies over a valuation subring of `F` that contains `R` and is not `O_Y`;
* their residue fields are function fields over `κ` of `p`-rank `0`;
* twice the sum of their genera is `(b − 1)(p^N − 1)`.

Proof in the draft:
* By Weierstrass preparation (D3.1, #894), `a'` has `b − 1` zeros in the disk.
* For each level `1 ≤ j ≤ N` and `q_j = ‖(1 + ε_j V)^{p^N} − 1‖` (D3.2, #895), the disks
  `|t − c| ≤ r_c(q_j)` around the zeros are equal or disjoint, and their multiplicities `d − 1`
  add up to `b − 1`.
* Over the Gauss point of each such disk (D3.5), `F_D` has `p^{N−j}` extensions, one for each coset
  of `μ_{p^j}` in `μ_{p^N}`, with residue field `(V^p − V)^{p^{j−1}} = P(S)`, where
  `deg P = d < p`. The residue polynomials are computed with `MonogenicValuation`.
* This residue field is a Frobenius twist of an Artin–Schreier curve, of genus `(p − 1)(d − 1)/2`
  and `p`-rank `0` (S4, #872; D3.3, #896).
* So twice the genera add up to `Σ_j p^{N−j} (p − 1)(b − 1) = (b − 1)(p^N − 1)`.

In Lean: the scalars from `exists_levelScalars`, the disks from `exists_levelDisks`, their Gauss
points from `exists_isGaussPoint`, which are distinct by `IsGaussPoint.eq_disk` and differ from
`O_Y` by `IsGaussPoint.ne`, and the valuations over each from `exists_artinSchreier_extensions`,
with `y = u/α̃`, `α̃^{p^N} = a(c)`. That `y` generates `F_D` comes from
`adjoin_eq_top_of_topLevel` at a disk of level `N`. -/
theorem exists_artinSchreier (hp2 : p ≠ 2) {N b : ℕ} (hb2 : 2 ≤ b) (hbp : b < p) (a : D.R)
    (ha : PowerSeries.constantCoeff (D.expand a) ∉ maximalIdeal (PadicComplexInt p))
    (hlow : ∀ m, 1 ≤ m → m < b →
      PowerSeries.coeff m (D.expand a) ∈ maximalIdeal (PadicComplexInt p))
    (hb : PowerSeries.coeff b (D.expand a) ∉ maximalIdeal (PadicComplexInt p))
    {FD : Type} [Field FD] [Algebra F FD] [Algebra ℂ_[p] FD] [IsScalarTower ℂ_[p] F FD]
    (hdeg : Module.finrank F FD = p ^ N) (u : FD) (hu : u ^ (p ^ N) = algebraMap F FD a) :
    ∃ S : Finset (OverInt p FD),
      (∀ w ∈ S, D.R ≤ (w.1.comap (algebraMap F FD)).toSubring ∧
        w.1.comap (algebraMap F FD) ≠ OY.1) ∧
      (∀ w ∈ S, TauCeti.IsFunctionField (κ p) (ResidueField w.1)) ∧
      (∀ w ∈ S, ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
        Standard.funFieldPRank p hw = 0) ∧
      2 * ∑ w ∈ S, TauCeti.genus (κ p) (ResidueField w.1) = (b - 1) * (p ^ N - 1) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr hp.ne'⟩
  -- the levels `j = l + 1`, `l : Fin N`, and their scalars (D3.2)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ N)
  obtain ⟨lamj, hlamj, hmono⟩ := exists_levelScalars hζ
  have hl : ∀ l : Fin N, 1 ≤ (l : ℕ) + 1 ∧ (l : ℕ) + 1 ≤ N := fun l ↦ ⟨by omega, by omega⟩
  -- the disks at the levels (D3.1)
  obtain ⟨K, _, lev, c, ρ, α, P, hK, hdisj, hP, hsum, hres⟩ :=
    D.exists_levelDisks hb2 hbp a ha hlow hb (fun l : Fin N ↦ lamj ((l : ℕ) + 1))
      (fun l ↦ (hlamj _ (hl l).1 (hl l).2).1) (fun l ↦ (hlamj _ (hl l).1 (hl l).2).2.1)
      (fun l l' h ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h' ↦ hne (Fin.ext h')) with h' | h'
        · exact (hmono _ _ (by omega) (by omega) (hl l').2).ne h
        · exact (hmono _ _ (by omega) (by omega) (hl l).2).ne' h)
  -- their Gauss points (D3.5) and the `p^N`-th roots of the values `α x`
  choose V hV using fun x ↦ D.exists_isGaussPoint (hK x).1 (hK x).2.1 (hK x).2.2.1
  choose αt hαt using fun x ↦ IsAlgClosed.exists_pow_nat_eq (α x) (pow_pos hp N)
  -- `y = u/α̃` satisfies `y^{p^N} = 1 + λ g` with `g = (a/α − 1)/λ`
  have hy : ∀ x, (u / algebraMap ℂ_[p] FD (αt x)) ^ (p ^ N) = algebraMap F FD
      (1 + algebraMap ℂ_[p] F (lamj ((lev x : ℕ) + 1)) * (((a : F) / algebraMap ℂ_[p] F (α x) - 1) /
        algebraMap ℂ_[p] F (lamj ((lev x : ℕ) + 1)))) := by
    intro x
    have hl0' : algebraMap ℂ_[p] F (lamj ((lev x : ℕ) + 1)) ≠ 0 :=
      (map_ne_zero _).mpr (hlamj _ (hl (lev x)).1 (hl (lev x)).2).1
    rw [mul_div_cancel₀ _ hl0', add_sub_cancel, div_pow, hu, ← map_pow, hαt x,
      IsScalarTower.algebraMap_apply ℂ_[p] F FD, ← map_div₀]
  have hαt0 : ∀ x, αt x ≠ 0 := fun x h ↦ (hK x).2.2.2 (by
    rw [← hαt x, h, zero_pow (pow_pos hp N).ne'])
  -- `F_D = F(u)`, from a disk of the top level `N`, which exists since there `Σ (d − 1) = b − 1`
  have hgenu : ∀ x, IntermediateField.adjoin F {u / algebraMap ℂ_[p] FD (αt x)} = ⊤ := by
    intro x
    have hN : 0 < N := Nat.zero_lt_of_lt (lev x).2
    have hne : ∑ x with lev x = ⟨N - 1, by omega⟩, ((P x).natDegree - 1) ≠ 0 := by
      rw [hsum]
      omega
    obtain ⟨x0, hx0, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hlev : (lev x0 : ℕ) + 1 = N := by
      rw [(Finset.mem_filter.mp hx0).2, Fin.val_mk]
      omega
    obtain ⟨hs, hg, hgP⟩ := hres x0 (V x0) (hV x0)
    obtain ⟨hs', htr, hgen⟩ := (hV x0).2.1
    obtain ⟨-, -, Q, hQ, hQred⟩ := hlamj _ (hl (lev x0)).1 (hl (lev x0)).2
    have htop := adjoin_eq_top_of_topLevel hs' htr hgen (hl (lev x0)).1 hlev hζ Q hQ hQred hg
      (P x0) (hP x0).1 (hP x0).2 hgP hdeg _ (hy x0)
    rw [adjoin_div_algebraMap u (hαt0 x), ← adjoin_div_algebraMap u (hαt0 x0)]
    exact htop
  -- the extensions over each Gauss point
  have key : ∀ x, ∃ W : Finset (OverInt p FD), W.card = p ^ (N - ((lev x : ℕ) + 1)) ∧ ∀ w ∈ W,
      w.1.comap (algebraMap F FD) = (V x).1 ∧ TauCeti.IsFunctionField (κ p) (ResidueField w.1) ∧
      2 * TauCeti.genus (κ p) (ResidueField w.1) = (p - 1) * ((P x).natDegree - 1) ∧
      ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
        Standard.funFieldPRank p hw = 0 := by
    intro x
    obtain ⟨hs, hg, hgP⟩ := hres x (V x) (hV x)
    obtain ⟨hs', htr, hgen⟩ := (hV x).2.1
    obtain ⟨-, -, Q, hQ, hQred⟩ := hlamj _ (hl (lev x)).1 (hl (lev x)).2
    exact exists_artinSchreier_extensions hp2 hs' htr hgen (hl (lev x)).1 (hl (lev x)).2 hζ Q hQ
      hQred hg (P x) (hP x).1 (hP x).2 hgP hdeg _ (hy x) (hgenu x)
  choose W hWcard hW using key
  -- the Gauss points of distinct disks are distinct, so the sets `W x` are disjoint
  have hdisj' : Set.PairwiseDisjoint (↑(Finset.univ : Finset K)) W := by
    intro x _ y _ hxy
    change Disjoint (W x) (W y)
    refine Finset.disjoint_left.mpr fun w hwx hwy ↦ ?_
    have hVxy : V x = V y := Subtype.ext ((hW x w hwx).1.symm.trans (hW y w hwy).1)
    have h := IsGaussPoint.eq_disk D (hV x) (by rw [hVxy]; exact hV y)
    rcases hdisj x y hxy with h' | h'
    · exact absurd h.2 (not_le.mpr h')
    · exact h' h.1
  refine ⟨Finset.univ.biUnion W, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_, ?_⟩
  · obtain ⟨x, -, hwx⟩ := Finset.mem_biUnion.mp hw
    rw [(hW x w hwx).1]
    exact ⟨(hV x).1, fun h ↦ IsGaussPoint.ne D (hV x) (hK x).1 (hK x).2.2.1 (Subtype.ext h)⟩
  · obtain ⟨x, -, hwx⟩ := Finset.mem_biUnion.mp hw
    exact (hW x w hwx).2.1
  · obtain ⟨x, -, hwx⟩ := Finset.mem_biUnion.mp hw
    exact (hW x w hwx).2.2.2
  -- the count: `Σ_j p^{N−j} (p − 1)(b − 1) = (b − 1)(p^N − 1)`
  have h1 : ∀ x, 2 * ∑ w ∈ W x, TauCeti.genus (κ p) (ResidueField w.1) =
      p ^ (N - ((lev x : ℕ) + 1)) * ((p - 1) * ((P x).natDegree - 1)) := by
    intro x
    rw [Finset.mul_sum, Finset.sum_congr rfl fun w hw ↦ (hW x w hw).2.2.1, Finset.sum_const,
      hWcard, smul_eq_mul]
  have h2 : ∀ l : Fin N, ∑ x with lev x = l,
      p ^ (N - ((lev x : ℕ) + 1)) * ((p - 1) * ((P x).natDegree - 1)) =
        p ^ (N - ((l : ℕ) + 1)) * (p - 1) * (b - 1) := by
    intro l
    rw [← hsum l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
    ring
  rw [Finset.sum_biUnion hdisj', Finset.mul_sum, Finset.sum_congr rfl fun x _ ↦ h1 x,
    ← Finset.sum_fiberwise Finset.univ lev, Finset.sum_congr rfl fun l _ ↦ h2 l,
    ← Finset.sum_mul, ← Finset.sum_mul, ← sub_one_mul_sum_pow_fin p N hp]
  ring

end ResidueDisk

end SectionConjecture
