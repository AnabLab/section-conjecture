import SectionConjecture.PartI.MetroResidueDisk
import SectionConjecture.PartI.KummerGenus
import SectionConjecture.PartI.GenericValuation

/-!
# The residue curves of a Kummer cover (§3, step D3)

Step D3 of the plan for Lemma 4.1 (#868, #869): the computation of draft §3 (`metrodisks.tex`)
in the language of valuations. Its output is what the criterion S1 (#870) turns into good
reduction of the Jacobian. The form is agreed on #870.

Let `F/ℂ_p` be the function field of a curve `X` with a good model `𝒳` over `𝒪_{ℂ_p}`, and `O_Y`
the valuation of the generic point of the special fibre (`GoodModel.IsSpecialFibreValuation`,
`GenericValuation.lean`). Its residue field `F_0` is a function field over `κ = 𝔽̄_p` of the same
genus. D3 takes the model as input (decision on #869, issuecomment-8028466433), because Lemma 4.1
has it and the proof of D3.8 needs it. Let `f ∈ F^×` be a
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

`exists_residueCurves_kummer` is proved here from these statements:

* D3.8 `exists_residueDisks_kummer` (goal, for `N ≥ 1`): the residue disks at the zeros of
  `df̄/f̄`, from a smooth model, with local frames `a_i = f g_i^{p^N}`, pairwise disjoint, with
  `Σ (b_i − 1) = 2g − 2`;
* `exists_centralResidueCurve` (goal): the valuation `w_0` over `O_Y`. Its proof is D3.6
  (`MonogenicValuation.Data.kummer`, #918, proved): `O_Y` has a unique extension to `F_D`, with
  residue field `F_0(f̄^{1/p^N})`, purely inseparable of degree `p^N`; its genus and `p`-rank are
  those of `F_0` by D3.3 (#896);
* D3.7 `ResidueDisk.exists_artinSchreier` (goal, `MetroResidueDisk.lean`), for each disk: the
  Gauss points of the disks of D3.1 (#894) at the radii of D3.2 (#895) (D3.5) have extensions
  with residue fields `(V^p − V)^{p^{j−1}} = P(S)` (eq:asredmetro), of genus `(p − 1)(d − 1)/2`
  and `p`-rank `0` (S4, #872, and D3.3);
* D3.4 `KummerGenus.genus_add_pow_eq_kummer` (#897, proved in `KummerGenus.lean`):
  `g(F_D) = 1 + p^N (g − 1)`, so that the genera add up: `g + (2g − 2)(p^N − 1)/2 = g(F_D)`.

For `N = 0`, `F_D = F` and `ws = {w_0}`.

Separately, D3.9 `exists_isDefinedOver` (goal) is requirement (d) of S1: finitely many points of
type II, such as the output of D3, are defined over every finite extension of some finite `E'`.
So S1 gives good reduction of the Jacobian of one cover over `𝒪_{E'}`. This `E'` depends on the
curve. One `E'` for all the covers `D_{χ,n}` of Lemma 4.1 (i) needs step D4 (#1012): the pullback
along the finite étale `𝒴_n → 𝒳`.

Since `2g < p`, every zero of `df̄/f̄` has order at most `2g − 2 ≤ p − 3`, as D3.1 requires.
-/

noncomputable section

open IsLocalRing AlgebraicGeometry CategoryTheory

namespace SectionConjecture

variable (p : ℕ) [Fact p.Prime]

/-! ### The inputs of the assembly -/

/-- **D3.8: residue disks at the zeros of the special differential** (draft §3, `metrodisks.tex`
l.62–80 and l.95–102).

Setting: `F/ℂ_p` is the function field of a curve `X` of genus `g` with `2g < p` (through the flat
monomorphism `η : Spec F → X`), `𝒳` is a good model of `X` over `𝒪_{ℂ_p}`, and `O_Y` (an
`OverInt p F`) is the valuation of the generic point of its special fibre
(`GoodModel.IsSpecialFibreValuation`). Its residue field `F_0` is a function field over
`κ = 𝔽̄_p` of the same genus `g`. The element `f ∈ F^×` has `|f|_Y = 1`
and `div f ∈ p^N Div(F)` with `N ≥ 1`, and its residue `f̄ ∈ F_0` is not a `p`-th power. So
`df̄/f̄` is a nonzero regular differential on the special fibre `Y_0`, the curve with function
field `F_0`. (For `N = 0` it isn't: `df̄/f̄` has poles at the zeros and poles of `f̄`, and the
claim fails, e.g. for `F = ℂ_p(x)`, `O_Y` its Gauss point and `f = x`.)

Claim: there are finitely many residue disks `D_i` of `O_Y` (`ResidueDisk`, in
`MetroResidueDisk.lean`), one at each zero `x_i` of `df̄/f̄`, with:
* local frames `a_i = f g_i^{p^N}` (`g_i ∈ F^×`) that are units on `D_i`, whose expansion has
  `a_1, …, a_{b_i − 1} ∈ 𝔪` and `a_{b_i}` a unit, `2 ≤ b_i < p`: `dā_i/ā_i = df̄/f̄` has a zero of
  order `b_i − 1` at `x_i`;
* disjointness: a valuation subring over `𝒪_{ℂ_p}` that contains the rings `R` of two of the disks
  is `O_Y`;
* `Σ_i (b_i − 1) = 2g − 2`.

Proof. `O_Y = 𝒪_{𝒳,ξ}` for the generic point `ξ` of the special fibre. For a closed
point `x` of the special fibre, take `R = 𝒪_{𝒳,x}`, `t` a lift of a uniformizer at `x`, and the
expansion on the residue disk `]x[`, which `t` identifies with the open unit disk: a
standard-smooth chart makes `𝒪[t] → 𝒪_{𝒳,x}` étale, and `x` lifts to `𝒪_{𝒳,x} → 𝒪[[T]]` over the
Henselian `𝒪[[T]]`. As `O_Y` is the only valuation with centre `ξ`, a valuation subring containing
`𝒪_{𝒳,x}` and `𝒪_{𝒳,x'}` for `x ≠ x'` has centre `ξ`, so it is `O_Y`. Since `div f = p^N D` and
`f` is a unit at `ξ`, near `x` we have
`f = (unit) h^{p^N}`, and `a = f h^{−p^N}`. Then `dā/ā = df̄/f̄` is regular and nonzero, since
`f̄` is not a `p`-th power, and its zeros have total order `2g − 2`. Each order is at most
`2g − 2 < p − 2`. Needs further decomposition. -/
theorem exists_residueDisks_kummer {F : Type} [Field F] [Algebra ℂ_[p] F]
    (hF : TauCeti.IsFunctionField ℂ_[p] F) (OY : OverInt p F)
    (X : SmoothProjCurve ℂ_[p]) (𝒳 : X.GoodModel (PadicComplexInt p))
    (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hY : 𝒳.IsSpecialFibreValuation η OY)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1))
    (hgenus : TauCeti.genus (κ p) (ResidueField OY.1) = TauCeti.genus ℂ_[p] F)
    (hp : 2 * TauCeti.genus ℂ_[p] F < p) {N : ℕ} (hN : N ≠ 0) (f : Fˣ)
    (hfY : OY.1.valuation f = 1)
    (hdiv : ∃ D : TauCeti.Divisor ℂ_[p] F, TauCeti.Divisor.principal hF f = ((p ^ N : ℕ) : ℤ) • D)
    (hnp : ∀ b : ResidueField OY.1,
      b ^ p ≠ residue OY.1 ⟨f, (OY.1.valuation_le_one_iff _).mp hfY.le⟩) :
    ∃ (ι : Type) (_ : Fintype ι) (D : ι → ResidueDisk OY) (a : ∀ i, (D i).R) (b : ι → ℕ)
      (g : ι → Fˣ),
      (∀ i, 2 ≤ b i ∧ b i < p) ∧
      (∀ i, PowerSeries.constantCoeff ((D i).expand (a i)) ∉
        maximalIdeal (PadicComplexInt p)) ∧
      (∀ i m, 1 ≤ m → m < b i →
        PowerSeries.coeff m ((D i).expand (a i)) ∈ maximalIdeal (PadicComplexInt p)) ∧
      (∀ i, PowerSeries.coeff (b i) ((D i).expand (a i)) ∉ maximalIdeal (PadicComplexInt p)) ∧
      (∀ i, ((a i : F)) = f * (g i : F) ^ (p ^ N)) ∧
      (∀ i j, i ≠ j → ∀ W : OverInt p F,
        (D i).R ≤ W.1.toSubring → (D j).R ≤ W.1.toSubring → W = OY) ∧
      ∑ i, (b i - 1) + 2 = 2 * TauCeti.genus ℂ_[p] F := by
  sorry

/-- **The central residue curve** (D3.6 and D3.3; draft §3, `metrodisks.tex` l.112–121). Let
`F/ℂ_p` be a field and `O_Y` a valuation subring over `𝒪_{ℂ_p}` whose residue field `F_0` is a
function field over `κ = 𝔽̄_p`. Let `f ∈ F^×` have `|f|_Y = 1`, with `f̄ ∈ F_0` not a `p`-th power,
and let `F_D/F` have a power basis whose generator `u` satisfies `u^{p^N} = f`, of dimension
`p^N`. Then `O_Y` has an extension `w_0` to `F_D` whose residue field is a function field over `κ`
with the genus and the `p`-rank (`Standard.funFieldPRank`) of `F_0`.

Proof: `MonogenicValuation.Data.kummer` (D3.6, #918) gives the unique extension `w_0`, with
residue field `F_0[X]/(X^{p^N} − f̄)`. Since `f̄` is not a `p`-th power and `[F_0 : F_0^p] = p`,
this is `F_0^{1/p^N}`, a Frobenius twist of `F_0`, which has the same genus and `p`-rank (D3.3,
#896). For `N = 0`, `F_D = F` and `w_0` corresponds to `O_Y`.

The hypothesis `p ≠ 2 ∨ N = 0` is what `MonogenicValuation.Data.kummer` needs: its irreducibility
of `X^{p^N} − f` comes from Mathlib's, for odd `p`. (The claim also holds for `p = 2`.) The D3
assembly uses it for `N = 0` with any `p`, and for `N ≥ 1` with `p ≠ 2`. -/
theorem exists_centralResidueCurve {F : Type} [Field F] [Algebra ℂ_[p] F]
    (OY : OverInt p F) (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) {N : ℕ}
    (hp2 : p ≠ 2 ∨ N = 0) (f : Fˣ)
    (hfY : OY.1.valuation f = 1)
    (hnp : ∀ b : ResidueField OY.1,
      b ^ p ≠ residue OY.1 ⟨f, (OY.1.valuation_le_one_iff _).mp hfY.le⟩)
    {FD : Type} [Field FD] [Algebra F FD] [Algebra ℂ_[p] FD] [IsScalarTower ℂ_[p] F FD]
    (pb : PowerBasis F FD) (hu : pb.gen ^ (p ^ N) = algebraMap F FD f) (hdim : pb.dim = p ^ N) :
    ∃ w₀ : OverInt p FD, w₀.1.comap (algebraMap F FD) = OY.1 ∧
      TauCeti.IsFunctionField (κ p) (ResidueField w₀.1) ∧
      TauCeti.genus (κ p) (ResidueField w₀.1) = TauCeti.genus (κ p) (ResidueField OY.1) ∧
      ∀ h₀ : TauCeti.IsFunctionField (κ p) (ResidueField w₀.1),
        Standard.funFieldPRank p h₀ = Standard.funFieldPRank p hF0 := by
  sorry

/-- **D3.9: the valuations are defined over a finite extension** (requirement (d) of S1 on #870;
draft §3 l.62–66, "over a finite extension"). This is what lets S1
(`Standard.exists_goodModel_of_valuations`, #921) give good reduction of one curve over the ring of
integers of a finite `E'`, rather than only potentially. One `E'` for all `n`, as Lemma 4.1 (i)
needs, is step D4 (#1012).

Setting: `k ⊆ ℂ_p` with values in `p^ℤ`, `E ⊆ ℂ_p` finite over `k`, `F_E` the function field of a
curve over `E`, and `F` its function field over `ℂ_p`, generated by `F_E` and `ℂ_p`. Let `s` be a
finite set of valuation subrings of `F` over `𝒪_{ℂ_p}` whose residue fields are function fields
over `κ = 𝔽̄_p` (points of type II).

Claim: there is a finite `E' ⊇ E` in `ℂ_p` such that every `w ∈ s` is defined over every finite
`E'' ⊇ E'` (`Standard.IsDefinedOver`). Here the function field `F_E''` over `E''` is given with its
algebra structures, and its image in `F` is the subfield generated by `F_E` and `E''`.

Proof: by semistable reduction there is a finite `E' ⊇ E` and a semistable model `𝒳'` of the curve
over `𝒪_{E'}` with every `w ∈ s` among the valuations at the generic points of the components of
its special fibre. See Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford 2002, §10.4, and
blow up closed points to add the points of `s`. Also M. Baker, S. Payne, J. Rabinoff, *On the
structure of non-archimedean analytic curves*, Contemp. Math. 605 (2013), §§4–5. The special fibre
is reduced, so the local ring at such a generic point is a discrete valuation ring with
uniformizer `π_{E'}`. This gives `e = 1`, and its residue field generates `κ(w)` over `κ`. For
finite `E'' ⊇ E'`, base change keeps both properties: an Eisenstein extension of a discrete
valuation ring with uniformizer `π_{E'}` is a discrete valuation ring with uniformizer `π_{E''}`.
Needs further decomposition. -/
theorem exists_isDefinedOver {k : Type} [Field k] [Algebra k ℂ_[p]]
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E]
    {FE : Type} [Field FE] [Algebra E FE] (hFE : IsCurveFunctionField E FE)
    {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FE F] [Algebra E F]
    [IsScalarTower E FE F] [IsScalarTower E ℂ_[p] F]
    (hF : IsCurveFunctionField ℂ_[p] F)
    (hgen : IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FE F)) = ⊤)
    (s : Finset (OverInt p F))
    (hs : ∀ w ∈ s, TauCeti.IsFunctionField (κ p) (ResidueField w.1)) :
    ∃ E' : IntermediateField k ℂ_[p], FiniteDimensional k E' ∧ E ≤ E' ∧
      ∀ E'' : IntermediateField k ℂ_[p], FiniteDimensional k E'' → E' ≤ E'' →
        ∀ (FE'' : Type) [Field FE''] [Algebra E'' FE''] [Algebra FE'' F] [Algebra E'' F]
          [IsScalarTower E'' FE'' F] [IsScalarTower E'' ℂ_[p] F],
          Set.range (algebraMap FE'' F) =
            (Subfield.closure (Set.range (algebraMap FE F) ∪ Set.range (algebraMap E'' F)) :
              Set F) →
          ∀ w ∈ s, Standard.IsDefinedOver E'' FE'' w.1 w.2 := by
  sorry

/-- The restriction to `F` of a valuation subring of `F_D` over `𝒪_{ℂ_p}`. -/
def OverInt.restrict {F FD : Type} [Field F] [Algebra ℂ_[p] F] [Field FD] [Algebra F FD]
    [Algebra ℂ_[p] FD] [IsScalarTower ℂ_[p] F FD] (w : OverInt p FD) : OverInt p F :=
  ⟨w.1.comap (algebraMap F FD), by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact w.2⟩

/-! ### The output of D3 -/

/-- **Step D3: the residue curves of a Kummer cover** (draft §3, `metrodisks.tex` l.80–215; plan
#868, item #869; the form agreed with S1 on #870).

Let `F/ℂ_p` be the function field of a curve `X` (through the flat monomorphism `η : Spec F → X`)
with a good model `𝒳` over `𝒪_{ℂ_p}`, and `O_Y` the valuation of the generic point of the special
fibre (`GoodModel.IsSpecialFibreValuation`). Its residue field `F_0` is a function field over
`κ = 𝔽̄_p` of the genus `g` of `F`, with `2g < p`. Let `f ∈ F^×` be
a unit at `O_Y` with `div f ∈ p^N Div(F)` and `f̄` not a `p`-th power, and let `F_D = F(u)` with
`u^{p^N} = f` and `[F_D : F] = p^N`. Then there is a finite set `ws` of valuation subrings of `F_D`
over `𝒪_{ℂ_p}` whose residue fields are function fields over `κ`, with `Σ_{w ∈ ws} g(κ(w)) =
g(F_D)`, containing a `w_0` over `O_Y` such that `κ(w_0)` has the `p`-rank of `F_0`, while the
other residue fields have `p`-rank `0`.

Proof: `ws` consists of
* the central valuation `w_0` over `O_Y` (`exists_centralResidueCurve`, from D3.6 and D3.3), of
  genus `g`;
* for each residue disk `D_i` of `exists_residueDisks_kummer`, the Artin–Schreier valuations of
  `ResidueDisk.exists_artinSchreier` (D3.7) for `a_i = f g_i^{p^N}` and `u_i = u g_i`. Their genera
  add up to `(b_i − 1)(p^N − 1)/2`, and they have `p`-rank `0`.

These sets are disjoint: the valuations of D3.7 lie over valuations other than `O_Y` that contain
the ring of their disk, and the disks are disjoint. So the genera add up to
`g + (2g − 2)(p^N − 1)/2 = 1 + p^N (g − 1)`, which is `g(F_D)` by D3.4
(`KummerGenus.genus_add_pow_eq_kummer`). For `N = 0`, `ws = {w_0}` and `g(F_D) = g`. -/
theorem exists_residueCurves_kummer {F : Type} [Field F] [Algebra ℂ_[p] F]
    (hF : TauCeti.IsFunctionField ℂ_[p] F) (OY : OverInt p F)
    (X : SmoothProjCurve ℂ_[p]) (𝒳 : X.GoodModel (PadicComplexInt p))
    (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hY : 𝒳.IsSpecialFibreValuation η OY)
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
  classical
  have hgD := KummerGenus.genus_add_pow_eq_kummer p hF f hdiv pb hu hdim
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- `N = 0`: `F_D = F`, and `ws = {w₀}`
    obtain ⟨w₀, hw₀Y, hw₀F, hw₀g, hw₀p⟩ :=
      exists_centralResidueCurve p OY hF0 (Or.inr rfl) f hfY hnp pb hu hdim
    refine ⟨{w₀}, fun w hw ↦ ?_, ?_, w₀, Finset.mem_singleton_self _, hw₀Y, hw₀p, ?_⟩
    · rw [Finset.mem_singleton.mp hw]
      exact hw₀F
    · rw [Finset.sum_singleton, hw₀g, hgenus]
      simp only [pow_zero, one_mul] at hgD
      omega
    · intro w hw hne
      exact absurd (Finset.mem_singleton.mp hw) hne
  obtain ⟨ι, _, D, a, b, g, hb, ha, hlow, hbm, hag, hdisj, hsum⟩ :=
    exists_residueDisks_kummer p hF OY X 𝒳 η hη hY hF0 hgenus hp hN.ne' f hfY hdiv hnp
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  obtain ⟨w₀, hw₀Y, hw₀F, hw₀g, hw₀p⟩ :=
    exists_centralResidueCurve p OY hF0 (Or.inl hp2) f hfY hnp pb hu hdim
  have hdeg : Module.finrank F FD = p ^ N := by rw [pb.finrank, hdim]
  have hS : ∀ i, ∃ S : Finset (OverInt p FD),
      (∀ w ∈ S, (D i).R ≤ (w.1.comap (algebraMap F FD)).toSubring ∧
        w.1.comap (algebraMap F FD) ≠ OY.1) ∧
      (∀ w ∈ S, TauCeti.IsFunctionField (κ p) (ResidueField w.1)) ∧
      (∀ w ∈ S, ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
        Standard.funFieldPRank p hw = 0) ∧
      2 * ∑ w ∈ S, TauCeti.genus (κ p) (ResidueField w.1) = (b i - 1) * (p ^ N - 1) :=
    fun i ↦ (D i).exists_artinSchreier hp2 (hb i).1 (hb i).2 (a i) (ha i) (hlow i) (hbm i) hdeg
      (pb.gen * algebraMap F FD (g i)) (by rw [mul_pow, hu, ← map_pow, ← map_mul, hag i])
  choose S hSR hSF hSp hSg using hS
  have hdisjS : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro w hwi hwj
    exact (hSR i w hwi).2 (congrArg Subtype.val
      (hdisj i j hij (OverInt.restrict p w) (hSR i w hwi).1 (hSR j w hwj).1))
  have hw₀S : w₀ ∉ Finset.univ.biUnion S := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact fun i h ↦ (hSR i w₀ h).2 hw₀Y
  refine ⟨insert w₀ (Finset.univ.biUnion S), ?_, ?_, w₀, Finset.mem_insert_self _ _, hw₀Y,
    hw₀p, ?_⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hw₀F
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hw
      exact hSF i w hi
  · rw [Finset.sum_insert hw₀S,
      Finset.sum_biUnion fun i _ j _ hij ↦ hdisjS i j hij, hw₀g, hgenus]
    have h2 : 2 * ∑ i, ∑ w ∈ S i, TauCeti.genus (κ p) (ResidueField w.1) =
        (∑ i, (b i - 1)) * (p ^ N - 1) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ hSg i
    have hpN : 1 ≤ p ^ N := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    generalize ∑ i, ∑ w ∈ S i, TauCeti.genus (κ p) (ResidueField w.1) = X at h2 ⊢
    generalize ∑ i, (b i - 1) = s at h2 hsum
    generalize TauCeti.genus ℂ_[p] F = G at hsum hgD ⊢
    generalize TauCeti.genus ℂ_[p] FD = GD at hgD ⊢
    generalize p ^ N = P at h2 hgD hpN
    zify [hpN] at h2 hsum hgD ⊢
    have h : 2 * ((G : ℤ) + X) = 2 * GD := by
      linear_combination h2 + ((P : ℤ) - 1) * hsum - 2 * hgD
    omega
  · intro w hw hne
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact absurd rfl hne
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hw
      exact hSp i w hi

end SectionConjecture
