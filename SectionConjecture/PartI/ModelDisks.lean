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
-/

noncomputable section

open IsLocalRing AlgebraicGeometry CategoryTheory

namespace SectionConjecture

variable (p : ℕ) [Fact p.Prime]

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

Needs further decomposition. -/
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
  sorry

end SectionConjecture
