import SectionConjecture.Standard.GoodReductionValuations
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import Mathlib.RingTheory.PowerSeries.Basic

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

**D3.5** (`ResidueDisk.exists_gaussPoint`, goal). For `c ∈ 𝔪_{ℂ_p}` and `0 < |ρ| < 1`, the
closed disk `|t − c| ≤ |ρ|` in `]x[` has a Gauss point. This is a valuation subring `V` of `F`
over `𝒪_{ℂ_p}` containing `R`, in which `s = (t − c)/ρ` has transcendental residue `s̄`, and
`κ(V) = κ(s̄)`. On `R` it is the Gauss norm at radius `|ρ|` of the expansion recentred at `c`
(TauCeti's `PowerSeries.gaussValuation`). This is recorded by an approximation property: for
`g ∈ R`, the difference between `g` and the truncation `Σ_{m<M} g_m t^m` of its expansion has
norm at most `max(|c|, |ρ|)^M` in `V`.

The axioms of `ResidueDisk` don't make `V` unique: they also hold for `R = 𝒪_{𝒳,x} ∩ 𝒪_{𝒳,x'}`
when `t` is a uniformizer at both points, and then the Gauss point of the same disk in `]x'[` also
contains `R`. The approximation property is what the computations of D3.7 use.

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
* `ResidueDisk.IsGaussPoint.eq_disk`: a Gauss point determines its disk;
* `exists_artinSchreier_extensions`: the `p^{N−j}` valuations over one Gauss point and their
  residue fields, from `MonogenicValuation` (#918), S4 (#872) and D3.3 (#896).

`ResidueDisk.IsGaussPoint.ne` (a Gauss point is not `O_Y`) is proved here.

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

open IsLocalRing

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
`g ∈ V` have residue `P(s̄)` with `1 ≤ deg P = d < p`. Let `F_D ⊇ F` have degree `p^N` and
contain `y` with `y^{p^N} = 1 + λ g`.

Claim: `V` has `p^{N−j}` distinct extensions `w` to `F_D` whose residue fields are function fields
over `κ` of genus `(p − 1)(d − 1)/2` and `p`-rank `0`.

Proof in the draft: for `ζ' ∈ μ_{p^N}`, `θ = (y/ζ' − 1)/ε` is a root of `Q(X) − g ∈ V[X]`, whose
reduction `e (X^p − X)^{p^{j−1}} − P(s̄)` is irreducible of degree `p^j` over `κ(s̄)`. So there is
an extension `w` with `θ ∈ w` and residue field `κ(s̄)(θ̄)`, `(θ̄^p − θ̄)^{p^{j−1}} = P(s̄)/e`:
compare `MonogenicValuation`, #918, for monic polynomials. The roots `ζ'` in one coset of
`μ_{p^j}` give the same `w`, and different cosets give different ones, since then `θ` and `θ'`
differ by more than `1`. So the `p^{N−j}` residue degrees `p^j` exhaust `[F_D : F]`. The residue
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
    (hy : y ^ (p ^ N) = algebraMap F FD (1 + algebraMap ℂ_[p] F lam * g)) :
    ∃ W : Finset (OverInt p FD), W.card = p ^ (N - j) ∧ ∀ w ∈ W,
      w.1.comap (algebraMap F FD) = V.1 ∧ TauCeti.IsFunctionField (κ p) (ResidueField w.1) ∧
      2 * TauCeti.genus (κ p) (ResidueField w.1) = (p - 1) * (P.natDegree - 1) ∧
      ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1), Standard.funFieldPRank p hw = 0 := by
  sorry

/-- `𝒪_{ℂ_p}` is the closed unit ball. (The same as openai/math's `Model.mem_iff_norm`, which
lies in a transcendence file.) -/
private lemma mem_padicComplexInt_iff (x : ℂ_[p]) : x ∈ PadicComplexInt p ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (x := x)).symm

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

namespace ResidueDisk

variable {OY : OverInt p F} (D : ResidueDisk OY)

/-- **D3.5: the Gauss point of a closed subdisk** (draft §3 l.104–117, l.145). For
`c ∈ 𝔪_{ℂ_p}` and `0 < |ρ| < 1`, there is a valuation subring `V` of `F` over `𝒪_{ℂ_p}` such
that:
* `V` contains `R`;
* `s = (t − c)/ρ` lies in `V` and its residue `s̄` is transcendental over `κ = 𝔽̄_p`;
* the residue field of `V` is `κ(s̄)`;
* for every `μ ∈ ℂ_p` with `|c|, |ρ| ≤ |μ|`, every `g ∈ R` with expansion `Σ g_m T^m` and every
  `M`, `(g − Σ_{m<M} g_m t^m)/μ^M ∈ V`.

Proof: on `R`, take the Gauss norm at radius `|ρ|` of the expansion recentred at `c`, that is,
of the image of the expansion under `T ↦ c + ρS`. The recentred series has coefficients in
`𝒪_{ℂ_p}` tending to zero, since `|c|, |ρ| < 1`. Recentring is injective, since a nonzero series
in `𝒪_{ℂ_p}[[T]]` has finitely many zeros on `|T − c| ≤ |ρ|`. The Gauss norm is multiplicative
(`TauCeti.PowerSeries.gaussValuation`), so it extends to `F = Frac R`. The residue of a
normalized `g ∈ R` is the reduction of its recentred series, a polynomial in `s̄`, so
`κ(V) = κ(s̄)`. The expansion of `g − Σ_{m<M} g_m t^m` is `T^M h` with `h` integral, and
`|c + ρS|^M ≤ |μ|^M`. Needs further decomposition. -/
theorem exists_gaussPoint {c ρ : ℂ_[p]} (hc : ‖c‖ < 1) (hρ0 : ρ ≠ 0) (hρ : ‖ρ‖ < 1) :
    ∃ V : OverInt p F, D.R ≤ V.1.toSubring ∧
      (∃ hs : ((D.t : F) - algebraMap ℂ_[p] F c) / algebraMap ℂ_[p] F ρ ∈ V.1,
        Transcendental (κ p) (residue V.1 ⟨_, hs⟩) ∧
          IntermediateField.adjoin (κ p) {residue V.1 ⟨_, hs⟩} = ⊤) ∧
      ∀ μ : ℂ_[p], ‖c‖ ≤ ‖μ‖ → ‖ρ‖ ≤ ‖μ‖ → ∀ (g : D.R) (M : ℕ),
        ((g : F) - ∑ m ∈ Finset.range M,
          algebraMap ℂ_[p] F ↑(PowerSeries.coeff m (D.expand g)) * (D.t : F) ^ m) /
            algebraMap ℂ_[p] F (μ ^ M) ∈ V.1 := by
  sorry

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

/-- **A valuation is the Gauss point of at most one disk.** If `V` is the Gauss point of
`|t − c| ≤ |ρ|` and of `|t − c'| ≤ |ρ'|`, the two disks are equal: `|ρ| = |ρ'|` and
`|c − c'| ≤ |ρ|`.

Proof: `s = (t − c)/ρ` is a unit of `V`, since `s̄` is transcendental, so `|t − c|_V = |ρ|`. And
`t − c = ρ' s' + (c' − c)` with `s'` a unit whose residue is transcendental, so
`|t − c|_V = max(|ρ'|, |c' − c|)`. By symmetry, `|ρ| = |ρ'| ≥ |c − c'|`. -/
theorem IsGaussPoint.eq_disk {c ρ c' ρ' : ℂ_[p]} {V : OverInt p F} (h : D.IsGaussPoint c ρ V)
    (h' : D.IsGaussPoint c' ρ' V) : ‖ρ‖ = ‖ρ'‖ ∧ ‖c - c'‖ ≤ ‖ρ‖ := by
  sorry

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
`p^N` and contain `u` with `u^{p^N} = a`. Then `F_D = F(u)`: `a` is not a `p`-th power in `F`,
since otherwise the reduction of its expansion would be a `p`-th power in `κ((T))` (the Gauss norm
on `𝒪_{ℂ_p}[[T]]` is multiplicative), while its derivative is nonzero in degree `b − 1`. Then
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
with `y = u/α̃`, `α̃^{p^N} = a(c)`. -/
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
  -- the extensions over each Gauss point
  have key : ∀ x, ∃ W : Finset (OverInt p FD), W.card = p ^ (N - ((lev x : ℕ) + 1)) ∧ ∀ w ∈ W,
      w.1.comap (algebraMap F FD) = (V x).1 ∧ TauCeti.IsFunctionField (κ p) (ResidueField w.1) ∧
      2 * TauCeti.genus (κ p) (ResidueField w.1) = (p - 1) * ((P x).natDegree - 1) ∧
      ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
        Standard.funFieldPRank p hw = 0 := by
    intro x
    obtain ⟨hs, hg, hgP⟩ := hres x (V x) (hV x)
    obtain ⟨hs', htr, hgen⟩ := (hV x).2.1
    obtain ⟨hl0, -, Q, hQ, hQred⟩ := hlamj _ (hl (lev x)).1 (hl (lev x)).2
    refine exists_artinSchreier_extensions hp2 hs' htr hgen (hl (lev x)).1 (hl (lev x)).2 hζ Q hQ
      hQred hg (P x) (hP x).1 (hP x).2 hgP hdeg (u / algebraMap ℂ_[p] FD (αt x)) ?_
    have hl0' : algebraMap ℂ_[p] F (lamj ((lev x : ℕ) + 1)) ≠ 0 := (map_ne_zero _).mpr hl0
    rw [mul_div_cancel₀ _ hl0', add_sub_cancel, div_pow, hu, ← map_pow, hαt x,
      IsScalarTower.algebraMap_apply ℂ_[p] F FD, ← map_div₀]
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
