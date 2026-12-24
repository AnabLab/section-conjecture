import SectionConjecture.PartI.MetroResidueDisk

/-!
# The residue curves of a Kummer cover (§3, step D3)

Step D3 of the plan for Lemma 4.1 (#868, #869): the computation of draft §3 (`metrodisks.tex`)
in the language of valuations. Its output is what the criterion S1 (#870) turns into good
reduction of the Jacobian. The form is agreed on #870.

Let `F/ℂ_p` be a function field with a valuation subring `O_Y` over `𝒪_{ℂ_p}` whose residue field
`F_0` is a function field over `κ = 𝔽̄_p` of the same genus (good reduction). Let `f ∈ F^×` be a
unit at `O_Y` with `div f ∈ p^N Div(F)` and `f̄` not a `p`-th power, and `F_D = F(f^{1/p^N})`.
Then `exists_residueCurves_kummer` gives finitely many valuation subrings `w` of `F_D` over
`𝒪_{ℂ_p}`:

* their residue fields are function fields over `κ`, and their genera add up to `g(F_D)`;
* one of them, `w_0`, lies over `O_Y`, and `κ(w_0)` has the `p`-rank of `F_0`;
* the others have `p`-rank `0`.

Here the `p`-rank of a function field `K/κ` is `Standard.funFieldPRank`, the `ℤ_p`-rank of
`T_p Pic⁰(K)`, as in S1 (`Standard/GoodReductionValuations.lean`, #921). The `κ`-algebra structure
on residue fields is S1's `Standard.residueAlgebra`, and `IsAlgClosed κ` is S1's instance, so the
output of D3 feeds into `Standard.exists_goodModel_pRank_eq_sum` without bridges.

`OverInt p F` (`MetroResidueDisk.lean`) is the type of valuation subrings of `F` over `𝒪_{ℂ_p}`,
so that finite sets of them are `Finset`s.

The proof of `exists_residueCurves_kummer` splits as on #869:

* D3.6, the valuation `w_0` (`MonogenicValuation.Data.kummer`, #918, proved): `O_Y` has a unique
  extension to `F_D`, with residue field `F_0(f̄^{1/p^N})`, purely inseparable of degree `p^N`;
  its `p`-rank is that of `F_0` by D3.3 (#896);
* D3.5 and D3.7, the Artin–Schreier valuations: over each zero of `df̄/f̄` of order `b − 1`, the
  Gauss points of the disks of D3.1 (#894) at the radii of D3.2 (#895) have extensions with
  residue fields `(V^p − V)^{p^{j−1}} = P(S)` (eq:asredmetro), of genus `(p − 1)(d − 1)/2` and
  `p`-rank `0` (S4, #872, and D3.3);
* D3.4 (#897), the count: `g + (2g − 2)(p^N − 1)/2 = 1 + p^N (g − 1) = g(F_D)`.

Since `2g < p`, every zero of `df̄/f̄` has order at most `2g − 2 ≤ p − 3`, as D3.1 requires.
-/

noncomputable section

open IsLocalRing

namespace SectionConjecture

/-! ### The output of D3 -/

variable (p : ℕ) [Fact p.Prime]

/-- **Step D3: the residue curves of a Kummer cover** (draft §3, `metrodisks.tex` l.80–215; plan
#868, item #869; the form agreed with S1 on #870).

Let `F/ℂ_p` be a function field and `O_Y` a valuation subring over `𝒪_{ℂ_p}` whose residue field
`F_0` is a function field over `κ = 𝔽̄_p` of the genus `g` of `F`, with `2g < p`. Let `f ∈ F^×` be
a unit at `O_Y` with `div f ∈ p^N Div(F)` and `f̄` not a `p`-th power, and let `F_D = F(u)` with
`u^{p^N} = f` and `[F_D : F] = p^N`. Then there is a finite set `ws` of valuation subrings of `F_D`
over `𝒪_{ℂ_p}` whose residue fields are function fields over `κ`, with `Σ_{w ∈ ws} g(κ(w)) =
g(F_D)`, containing a `w_0` over `O_Y` such that `κ(w_0)` has the `p`-rank of `F_0`, while the
other residue fields have `p`-rank `0`.

Proof in the draft: `w_0` is the unique extension of `O_Y` (D3.6, proved in
`MonogenicValuation.Data.kummer`, #918). Its residue field `F_0(f̄^{1/p^N})` is purely
inseparable over `F_0`, so it has the same genus and `p`-rank (D3.3). The others are the
Artin–Schreier valuations over the zeros of `df̄/f̄` (D3.5, D3.7), whose residue fields are
Frobenius twists of `Y'^p − Y' = P(S)` with `deg P = d < p`, of genus `(p − 1)(d − 1)/2` and
`p`-rank `0` (S4). Their genera add up to `(g − 1)(p^N − 1)`, and `g(F_D) = 1 + p^N (g − 1)` by
Riemann–Hurwitz for the unramified extension `F_D/F` (D3.4). Needs further decomposition. -/
theorem exists_residueCurves_kummer {F : Type} [Field F] [Algebra ℂ_[p] F]
    (hF : TauCeti.IsFunctionField ℂ_[p] F) (OY : OverInt p F)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1))
    (hgenus : TauCeti.genus (κ p) (ResidueField OY.1) = TauCeti.genus ℂ_[p] F)
    (hp : 2 * TauCeti.genus ℂ_[p] F < p) {N : ℕ} (f : Fˣ) (hfY : OY.1.valuation f = 1)
    (hdiv : ∃ D : TauCeti.Divisor ℂ_[p] F, TauCeti.Divisor.principal hF f = ((p ^ N : ℕ) : ℤ) • D)
    (hnp : ∀ b : ResidueField OY.1,
      b ^ p ≠ residue OY.1 ⟨f, (OY.1.valuation_le_one_iff _).mp hfY.le⟩)
    {FD : Type} [Field FD] [Algebra F FD] [Algebra ℂ_[p] FD] [IsScalarTower ℂ_[p] F FD]
    (pb : PowerBasis F FD) (hu : pb.gen ^ (p ^ N) = algebraMap F FD f) (hdim : pb.dim = p ^ N) :
    ∃ ws : Finset (OverInt p FD),
      (∀ w ∈ ws, TauCeti.IsFunctionField (κ p) (ResidueField w.1)) ∧
      ∑ w ∈ ws, TauCeti.genus (κ p) (ResidueField w.1) = TauCeti.genus ℂ_[p] FD ∧
      ∃ w₀ ∈ ws, w₀.1.comap (algebraMap F FD) = OY.1 ∧
        (∀ h₀ : TauCeti.IsFunctionField (κ p) (ResidueField w₀.1),
          Standard.funFieldPRank p h₀ = Standard.funFieldPRank p hF0) ∧
        ∀ w ∈ ws, w ≠ w₀ → ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
          Standard.funFieldPRank p hw = 0 := by
  sorry

end SectionConjecture
