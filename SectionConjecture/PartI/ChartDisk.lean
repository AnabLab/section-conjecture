import SectionConjecture.PartI.MetroResidueDisk
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# The residue disk of a standard étale chart (part (b) of `exists_modelDisks`, the algebra)

Step D3.8 of #869 (`exists_residueDisks_kummer`, `MetroDisks.lean`) uses, at each closed point `x`
of the special fibre of a good model `𝒳` of `F/ℂ_p`, the residue disk `]x[` as a `ResidueDisk`
(`MetroResidueDisk.lean`): the local ring `𝒪_{𝒳,x}` inside `F`, a coordinate `t` and the
expansion `𝒪_{𝒳,x} → 𝒪_{ℂ_p}[[T]]` in `t`. `ModelDisks.lean` reduces its construction to a
standard étale chart at `x` (`exists_standardEtaleChart`, the geometry) and the lemma here,
which builds the disk from such a chart by commutative algebra alone.

The chart is an `𝒪_{ℂ_p}`-algebra `S`, standard étale over `𝒪_{ℂ_p}[t]`, embedded in `F` by `ι`,
with a point `ψ : S → κ = 𝔽̄_p`; the local ring at `x` is the localization of `S` at `ker ψ`, and
the Gauss valuation ring `O_Y` is its localization at `𝔪S`.
-/

noncomputable section

open IsLocalRing

namespace SectionConjecture

variable {p : ℕ} [Fact p.Prime]

/-- **The residue disk of a standard étale chart** (part (b) of `exists_modelDisks`; draft §3,
`metrodisks.tex` l.62–80 and l.95–102). Let `S` be an `𝒪_{ℂ_p}`-algebra, standard étale over
`B₀ = 𝒪_{ℂ_p}[t₀]`, with an injective map `ι : S → F` over `𝒪_{ℂ_p}` and a point
`ψ : S → κ`. Suppose that `R ⊂ F` is the localization of `S` at `ker ψ`, that `O_Y` is the
localization of `S` at `𝔪S` (`𝔪` the maximal ideal of `𝒪_{ℂ_p}`), and that the place `P` of the
residue field `F_0` of `O_Y` is `≥ 0` on the residues of `R`. Then there is a residue disk `D` of
`O_Y` (`ResidueDisk`) with ring `R`, whose coordinate `t` has residue `t̄` of order `1` at `P`,
and whose expansion reduces to the `t̄`-adic expansion at `P`: for `g ∈ R` with expansion
`Σ g_i T^i` and every `m`, `ḡ − Σ_{i<m} ḡ_i t̄^i` is `0` or has order at least `m` at `P`.

In `exists_modelDisks`, `S = 𝒪(U)` for an affine neighbourhood `U` of a closed point `x` of the
special fibre, `ψ` is the point `x`, `R = 𝒪_{𝒳,x}` and `𝔪S` is the generic point of the special
fibre.

Proof.
* Expansion. Let `c ∈ 𝒪_{ℂ_p}` lift `ψ(t₀)`, and `t = t₀ − c`. As `𝒪_{ℂ_p}` is Henselian, Hensel
  lifting (`exists_expansion_of_isStandardEtale`, `HenselLift.lean`) gives `e : S → 𝒪_{ℂ_p}[[T]]`
  over `𝒪_{ℂ_p}` with `e(t₀) = c + T`, whose constant terms reduce to `ψ`. So `e(s)` is a unit
  when `ψ(s) ≠ 0`, and `e` extends to `expand : R → 𝒪_{ℂ_p}[[T]]` (`ι` is injective), with
  `expand(t) = T`.
* Injectivity. Every element of `S`, times a power of a unit, is integral over `B₀`, as `S` is
  standard étale. `e` is injective on `B₀`, and a nonzero element of `ker e`, integral over `B₀`
  in the domain `S`, would give a nonzero element of `ker e ∩ B₀`
  (`Ideal.comap_ne_bot_of_integral_mem`). The same argument shows that
  `ē : S/𝔪S → κ[[T]]` is injective: `S/𝔪S` is a domain, by the hypothesis on `O_Y`, and `ē` is
  `t₀ ↦ c̄ + T` on `κ[t₀]`.
* `mem_nonunits_iff`. By the hypothesis on `O_Y`, `a/s ∈ R` is a nonunit of `O_Y` iff `a ∈ 𝔪S`,
  that is, iff `ē(ā) = 0`.
* Order. With `S = B₀[X, 1/g]/(f)`, `f` monic and `f'(X)` a unit, the Taylor expansion of `f` at
  a lift of `ψ(X)` gives `ker ψ ⊂ t S_{ker ψ} + 𝔪 S_{ker ψ}`. By induction on the order `n` of
  `ē(ā)`, every `a ∉ 𝔪S` then has `ā = ū t̄ⁿ` with `ū, ū⁻¹` residues of elements of `R`. As
  `F_0` is the fraction field of `S/𝔪S` and `P` is normalized and `≥ 0` on residues of `R`,
  `ord_P(t̄) = 1` and `ord_P(ā) = n`, which gives the expansion property. -/
theorem exists_residueDisk_of_standardEtale {F : Type} [Field F] [Algebra ℂ_[p] F]
    (OY : OverInt p F) (R : Subring F) {S : Type} [CommRing S] [Algebra (PadicComplexInt p) S]
    [Algebra (MvPolynomial (Fin 1) (PadicComplexInt p)) S]
    [IsScalarTower (PadicComplexInt p) (MvPolynomial (Fin 1) (PadicComplexInt p)) S]
    [Algebra.IsStandardEtale (MvPolynomial (Fin 1) (PadicComplexInt p)) S]
    (ι : S →+* F) (ψ : S →ₐ[PadicComplexInt p] κ p) (hι : Function.Injective ι)
    (hι𝒪 : ∀ a : PadicComplexInt p, ι (algebraMap _ S a) = algebraMap ℂ_[p] F a)
    (hR : (R : Set F) = {g | ∃ a s : S, ψ s ≠ 0 ∧ g * ι s = ι a})
    (hOY : (OY.1 : Set F) = {g | ∃ a s : S,
      s ∉ (maximalIdeal (PadicComplexInt p)).map (algebraMap _ S) ∧ g * ι s = ι a})
    (P : TauCeti.Place (κ p) (ResidueField OY.1))
    (hP : ∀ g : OY.1, (g : F) ∈ R → 0 ≤ P.ord (residue OY.1 g)) :
    ∃ D : ResidueDisk OY, D.R = R ∧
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

end SectionConjecture
