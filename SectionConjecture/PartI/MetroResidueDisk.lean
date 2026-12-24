import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.PartI.MetroArtinSchreier
import SectionConjecture.PartI.MetroLevels
import SectionConjecture.PartI.ArtinSchreierExtensions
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

Without the approximation property, `V` would not be unique: the other properties also hold for
`R = 𝒪_{𝒳,x} ∩ 𝒪_{𝒳,x'}` when `t` is a uniformizer at both points, and then the Gauss point of
the same disk in `]x'[` also contains `R`. With it, `V` is unique: since `s̄` is transcendental,
`V` is the Gauss norm in `s` on `ℂ_p[s]`, so `|g|_V = lim_M |Σ_{m<M} g_m (c + ρS)^m|_{Gauss}` on
`R`, which determines `V` on `F = Frac R`. The approximation property is also what the computations
of D3.7 use.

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
  have hnorm : ∀ j, 1 ≤ j → j ≤ N →
      ‖(p : ℂ_[p]) ^ (N - j + 1) * MetroLevels.eps p 1‖ = MetroLevels.level p N j :=
    fun j hj hjN ↦ (MetroLevels.level_eq hj hjN).symm
  refine ⟨fun j ↦ (p : ℂ_[p]) ^ (N - j + 1) * MetroLevels.eps p 1, fun j hj hjN ↦ ?_,
    fun j j' hj hjj' hj'N ↦ ?_⟩
  · have hpos := MetroLevels.level_pos (p := p) hj hjN
    have hlam0 : (p : ℂ_[p]) ^ (N - j + 1) * MetroLevels.eps p 1 ≠ 0 :=
      norm_pos_iff.1 (hnorm j hj hjN ▸ hpos)
    have hζj : IsPrimitiveRoot (ζ ^ (p ^ (N - j))) (p ^ j) := by
      have := hζ.pow_of_dvd (pow_ne_zero (N - j) (Fact.out : p.Prime).ne_zero)
        (pow_dvd_pow p (Nat.sub_le N j))
      rwa [Nat.pow_div (Nat.sub_le N j) (Fact.out : p.Prime).pos,
        Nat.sub_sub_self hjN] at this
    obtain ⟨Q, hQ, e, he, hQe⟩ := MetroLevels.exists_reduction hζj hj hjN _ (hnorm j hj hjN)
    refine ⟨hlam0, hnorm j hj hjN ▸ MetroLevels.level_lt_one hj hjN, Q, ?_, e, he, hQe⟩
    rw [hQ, mul_comm, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlam0, Polynomial.C_1,
      one_mul, MetroLevels.kummerPoly]
  · rw [hnorm j hj (by omega), hnorm j' (by omega) hj'N]
    exact MetroLevels.strictMonoOn_level N ⟨hj, by omega⟩ ⟨by omega, hj'N⟩ hjj'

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
`(p − 1)(d − 1)/2` and `p`-rank `0` (S4, #872, and D3.3, #896). The proof is
`ArtinSchreierExtensions.exists_artinSchreier_valuations` (`ArtinSchreierExtensions.lean`). -/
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
  -- `p ≠ 2` is not needed: `irreducible_artinSchreier_twist` holds for every `p`.
  have _ := hp2
  classical
  obtain ⟨w, hinj, hw⟩ := ArtinSchreierExtensions.exists_artinSchreier_valuations V.2 hs htr hgen
    hj hjN hζ Q hQ hQred hg P hd1 hdp hgP hdeg y hy hgen_y
  let W : Fin (p ^ (N - j)) → OverInt p FD := fun i ↦
    ⟨w i, ArtinSchreierExtensions.comap_eq V.2 (hw i).1⟩
  have hWinj : Function.Injective W := fun i i' h ↦ hinj (congrArg Subtype.val h)
  refine ⟨Finset.univ.image W, ?_, fun w' hw' ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hWinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw'
  obtain ⟨hF, hgenus, hrank⟩ := (hw i).2 (W i).2
  exact ⟨(hw i).1, hF, hgenus, fun _ ↦ hrank⟩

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
  open Polynomial in
  subst hjN
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨e, he, hQe⟩ := hQred
  rw [Nat.sub_self, pow_zero, pow_one] at hQ
  set ε := ζ - 1 with hε
  have hε0 : ε ≠ 0 := sub_ne_zero.2 (hζ.ne_one (Nat.one_lt_pow (by omega) hp.one_lt))
  have hK := MetroLevels.coeff_kummerPoly (p := p) j ε
  rw [MetroLevels.kummerPoly, ← hQ] at hK
  -- `λ ≠ 0`, and `Q` has degree at most `p^j`
  have hlam : lam ≠ 0 := by
    rintro rfl
    have := hK (p ^ j)
    simp only [map_zero, mul_zero, coeff_zero, Nat.choose_self, Nat.cast_one, mul_one] at this
    split_ifs at this with h
    · exact pow_ne_zero j hp.ne_zero h
    · exact pow_ne_zero _ hε0 this.symm
  have hQdeg : Q.natDegree ≤ p ^ j := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by omega
    have := hK k
    simp only [hk0, ↓reduceIte] at this
    rw [coeff_mul_C, coeff_map, Nat.choose_eq_zero_of_lt (by exact_mod_cast hk),
      Nat.cast_zero, mul_zero] at this
    exact Subtype.ext ((mul_eq_zero.1 this).resolve_right hlam)
  -- `θ = (y − 1)/ε` is a root of `Q − g`
  have hε' : algebraMap ℂ_[p] FD ε ≠ 0 := (_root_.map_ne_zero _).2 hε0
  have hlam' : algebraMap ℂ_[p] FD lam ≠ 0 := (_root_.map_ne_zero _).2 hlam
  set θ := (y - 1) * (algebraMap ℂ_[p] FD ε)⁻¹ with hθ
  have hy1 : 1 + algebraMap ℂ_[p] FD ε * θ = y := by
    rw [hθ, mul_comm (y - 1), ← mul_assoc, mul_inv_cancel₀ hε', one_mul, add_sub_cancel]
  have hQθ : aeval θ (Q.map (algebraMap (PadicComplexInt p) ℂ_[p])) = algebraMap F FD g := by
    have h := congrArg (aeval θ) hQ
    simp only [map_mul, aeval_C, map_sub, map_pow, map_add, map_one, aeval_X, hy1, hy,
      map_mul, ← IsScalarTower.algebraMap_apply, add_sub_cancel_left] at h
    exact mul_right_cancel₀ hlam' (h.trans (mul_comm _ _))
  let _ : Algebra V.1 FD := ((algebraMap F FD).comp (algebraMap V.1 F)).toAlgebra
  have : IsScalarTower V.1 F FD := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.IsTorsionFree V.1 FD := Module.isTorsionFree_iff_algebraMap_injective.2
    ((algebraMap F FD).injective.comp (IsFractionRing.injective V.1 F))
  have : IsLocalHom (integralMap V.2) := Standard.isLocalHom_integralMap V.2
  set QV : V.1[X] := Q.map (integralMap V.2) - C ⟨g, hg⟩ with hQV
  have hcomp : (algebraMap V.1 FD).comp (integralMap V.2) =
      (algebraMap ℂ_[p] FD).comp (algebraMap (PadicComplexInt p) ℂ_[p]) := by
    ext a
    exact (IsScalarTower.algebraMap_apply ℂ_[p] F FD _).symm
  have hQVθ : aeval θ QV = 0 := by
    rw [hQV, map_sub, aeval_C, aeval_def, eval₂_map, hcomp, ← eval₂_map, ← aeval_def, hQθ]
    exact sub_self _
  -- the reduction of `Q − g` is the twisted Artin–Schreier polynomial
  have := MetroLevels.charP_residueField (p := p)
  set R : (ResidueField V.1)[X] := C (algebraMap (κ p) (ResidueField V.1) e) *
    (X ^ p - X) ^ (p ^ (j - 1)) - C (aeval (residue V.1 ⟨s, hs⟩) P) with hR
  have hirr : Irreducible R :=
    irreducible_artinSchreier_twist p htr hgen he P hd1 hdp (j - 1)
  have hQVred : QV.map (residue V.1) = R := by
    have hres : (residue V.1).comp (integralMap V.2) =
        (algebraMap (κ p) (ResidueField V.1)).comp (residue (PadicComplexInt p)) := by
      ext a
      exact (ResidueField.map_residue _ a).symm
    rw [hQV, Polynomial.map_sub, map_map, hres, ← map_map, hQe, map_C, hgP, hR]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_sub, map_X]
  have hmon : (X ^ p - X : (ResidueField V.1)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.one_lt)
  have hdegX : (X ^ p - X : (ResidueField V.1)[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp.one_lt]
  have he' : algebraMap (κ p) (ResidueField V.1) e ≠ 0 := (_root_.map_ne_zero _).2 he
  have hRdeg : R.natDegree = p ^ j := by
    rw [hR, natDegree_sub_C, natDegree_C_mul he', natDegree_pow, hdegX, ← pow_succ,
      Nat.sub_add_cancel hj]
  have hMdeg : ((X ^ p - X : (ResidueField V.1)[X]) ^ (p ^ (j - 1))).natDegree = p ^ j := by
    rw [natDegree_pow, hdegX, ← pow_succ, Nat.sub_add_cancel hj]
  have hRlead : R.coeff (p ^ j) = algebraMap (κ p) (ResidueField V.1) e := by
    rw [hR, coeff_sub, coeff_C_of_ne_zero (pow_ne_zero j hp.ne_zero), sub_zero, coeff_C_mul,
      ← hMdeg, (hmon.pow _).coeff_natDegree, mul_one]
  -- so the leading coefficient of `Q − g` is a unit, and `θ` is integral over `V`
  have hunit : IsUnit (QV.coeff (p ^ j)) := by
    rw [← residue_ne_zero_iff_isUnit, ← coeff_map, hQVred, hRlead]
    exact he'
  have hQVdeg : QV.natDegree = p ^ j := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hunit.ne_zero)
    rw [hQV]
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_C, max_eq_left (Nat.zero_le _)]
    exact (natDegree_map_le).trans hQdeg
  obtain ⟨u, hu⟩ := hunit
  set M := C (↑u⁻¹ : V.1) * QV with hM
  have hMmon : M.Monic := by
    refine monic_C_mul_of_mul_leadingCoeff_eq_one ?_
    rw [leadingCoeff, hQVdeg, ← hu, Units.inv_mul]
  have hMθ : aeval θ M = 0 := by rw [hM, map_mul, hQVθ, mul_zero]
  have hint : IsIntegral V.1 θ := ⟨M, hMmon, by rwa [← aeval_def]⟩
  -- the minimal polynomial of `θ` reduces to a divisor of the irreducible `R`
  have hdvd := minpoly.isIntegrallyClosed_dvd hint hMθ
  have hμmon := minpoly.monic hint
  have hμ : (minpoly V.1 θ).natDegree = p ^ j := by
    obtain ⟨r, hr⟩ := Polynomial.map_dvd (residue V.1) hdvd
    have hMred : M.map (residue V.1) = C (residue V.1 ↑u⁻¹) * R := by
      rw [hM, Polynomial.map_mul, map_C, hQVred]
    have hc : residue V.1 ↑u⁻¹ ≠ 0 := (residue_ne_zero_iff_isUnit _).2 (Units.isUnit _)
    rw [hMred] at hr
    have hr' : R = (minpoly V.1 θ).map (residue V.1) * (C (residue V.1 ↑u⁻¹)⁻¹ * r) := by
      rw [mul_left_comm, ← hr, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
    rcases hirr.isUnit_or_isUnit hr' with h | h
    · rw [(hμmon.map _).isUnit_iff] at h
      have := congrArg natDegree h
      rw [hμmon.natDegree_map, natDegree_one] at this
      exact absurd this (minpoly.natDegree_pos hint).ne'
    · rw [← hRdeg, hr', natDegree_mul (hμmon.map _).ne_zero h.ne_zero,
        natDegree_eq_zero_of_isUnit h, add_zero, hμmon.natDegree_map]
  -- so `[F(θ) : F] = p^N`, and `F(θ) ⊆ F(y)`
  have hfin : FiniteDimensional F FD := Module.finite_of_finrank_pos (hdeg ▸ pow_pos hp.pos _)
  have hintF : IsIntegral F θ := hint.tower_top
  have hθdeg : Module.finrank F (IntermediateField.adjoin F {θ}) = p ^ j := by
    rw [IntermediateField.adjoin.finrank hintF,
      minpoly.isIntegrallyClosed_eq_field_fractions' F hint, hμmon.natDegree_map, hμ]
  have htop : IntermediateField.adjoin F {θ} = ⊤ :=
    IntermediateField.eq_of_le_of_finrank_eq le_top
      (by rw [hθdeg, IntermediateField.finrank_top', hdeg])
  rw [eq_top_iff, ← htop, IntermediateField.adjoin_simple_le_iff, hθ]
  refine mul_mem (sub_mem (IntermediateField.mem_adjoin_simple_self F y) (one_mem _))
    (inv_mem ?_)
  rw [IsScalarTower.algebraMap_apply ℂ_[p] F FD]
  exact IntermediateField.algebraMap_mem _ _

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
