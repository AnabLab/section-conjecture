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

**D3.7** (`ResidueDisk.exists_artinSchreier`, goal). Let `a ∈ R` be a unit on the disk whose
expansion `Σ a_m T^m` has `a_1, …, a_{b−1} ∈ 𝔪_{ℂ_p}` and `a_b` a unit, with `2 ≤ b < p`. That is,
`dā/ā` has a zero of order `b − 1` at `x`. Let `F_D = F(a^{1/p^N})`. Then there are valuation
subrings of `F_D` over `𝒪_{ℂ_p}`, lying over Gauss points of `]x[`, whose residue fields have
`p`-rank `0` and genera adding up to `(b − 1)(p^N − 1)/2`. In the draft these are the extensions
of the Gauss points of the disks of D3.1 (#894) at the radii `q_c(r) = q_j` of D3.2 (#895), one
for each coset of `μ_{p^j}` in `μ_{p^N}`, with residue fields `(V^p − V)^{p^{j−1}} = P(S)`,
`deg P = d` (eq:asredmetro). These are Frobenius twists of Artin–Schreier curves of genus
`(p − 1)(d − 1)/2` and `p`-rank `0` (S4, #872; D3.3, #896). At each level the `d − 1` add up to
`b − 1` (eq:ctmetro), and `Σ_j p^{N−j} (p − 1)/2 = (p^N − 1)/2`.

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

Needs further decomposition. -/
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
  sorry

end ResidueDisk

end SectionConjecture
