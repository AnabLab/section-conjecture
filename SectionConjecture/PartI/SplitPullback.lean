import SectionConjecture.PartI.MetroDisks
import SectionConjecture.Standard.EtaleValuationRing

/-!
# The residue curves of `D_{χ,n} = D_χ ×_X Y_n` (step D4 of Lemma 4.1)

Step D4 of the plan for Lemma 4.1 (`lem:splitgood`, plan #716; item #1012). The draft pulls the
semistable model of `D_χ` back along the finite étale `𝒴_n → 𝒳` over one finite `E'/k`
(`splitlocal.tex` l.136–150). That is where Lemma 4.1 (i) gets one `E'` for all `n ≥ b`. Here the
step is in the language of valuations: it goes from the output of D3 for `D_χ`
(`exists_residueCurves_kummer`, with the descent D3.9 `exists_isDefinedOver`) to the input of S1
(`Standard.exists_goodModel_of_valuations`) for `D_{χ,n}`, over the same `E`.

Notation: `F`, `F_Y`, `F_D`, `F_{D,n}` are the function fields over `ℂ_p` of `X`, `Y_n`, `D_χ`,
`D_{χ,n}`, and `m = [F_Y : F] = [F_{D,n} : F_D]`. `F_{D,E}` and `F_{D,n,E}` are fields over `E`
inside `F_D` and `F_{D,n}`, the function fields of `D_χ` and `D_{χ,n}` over `E`. As in D3
(`GenericValuation.lean`), `X` and `Y_n` come with good models `𝒳` and `𝒴_n` over `𝒪_{ℂ_p}`, and
`O_X`, `O_{Y_n}` are the valuations of the generic points of their special fibres
(`GoodModel.IsSpecialFibreValuation`). The cover is a finite étale `π : 𝒴_n → 𝒳` that extends
`Y_n → X`.

* `restrict_specialFibreValuation_of_etale` (D4.0): `O_{Y_n}` lies over `O_X`, and an element of
  `κ(O_X)` that is not a `p`-th power stays so in `κ(O_{Y_n})`, which is separable over `κ(O_X)`.
* `exists_split_extensions_of_etale` (D4.2): a valuation of `F_D` whose restriction to `F` is not
  `O_X` has `m` extensions to `F_{D,n}`, each with the same residue field.
* `isDefinedOver_of_etaleGenerator` (D4.1): if `w` is defined over `E` and `F_{D,n,E}/F_{D,E}`
  is étale at `w` (`EtaleGenerator`), every extension of `w` to `F_{D,n}` is defined over `E`.
* `exists_residueCurves_pullback` (D4): the input of S1 for `D_{χ,n}`, over the same `E` as for
  `D_χ`.

D4.1 and D4.2 rest on the Stacks Project, Tag 0ASJ (`Standard.valuationRing_localization_of_etale`):
the localization of an étale algebra over a valuation ring at a prime over the maximal ideal is a
valuation ring with the same value group.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial

namespace SectionConjecture

/-! ### Étale generators -/

/-- **An étale generator** of a finite extension `L/K` at a valuation subring `A` of `K`: a power
basis `1, θ, …, θ^{m−1}` of `L/K` whose generator `θ` is a root of a monic `P ∈ A[X]` of degree
`m` with separable reduction `P̄ ∈ κ(A)[X]`. Then `A[θ] = A[X]/(P)` is standard étale over `A`,
so `L/K` is unramified at `A`. Compare `MonogenicValuation.Data`, where `P̄` is irreducible
instead. -/
structure EtaleGenerator {K : Type*} [Field K] (A : ValuationSubring K) (L : Type*) [Field L]
    [Algebra K L] where
  /-- The power basis `1, θ, …, θ^{m−1}`. -/
  pb : PowerBasis K L
  /-- The polynomial `P ∈ A[X]`. -/
  P : A[X]
  monic : P.Monic
  aeval_gen : aeval pb.gen (P.map (algebraMap A K)) = 0
  natDegree_eq : P.natDegree = pb.dim
  separable : (P.map (residue A)).Separable

variable {p : ℕ} [Fact p.Prime]

/-! ### D4.0 and D4.2: the finite étale cover of the model -/

section Model

variable {F : Type} [Field F] [Algebra ℂ_[p] F]
  {FY : Type} [Field FY] [Algebra ℂ_[p] FY] [Algebra F FY] [IsScalarTower ℂ_[p] F FY]
  {X : SmoothProjCurve ℂ_[p]} {𝒳 : X.GoodModel (PadicComplexInt p)}
  {η : SAV.spec ℂ_[p] F ⟶ X.toOver}
  {Y : SmoothProjCurve ℂ_[p]} {𝒴 : Y.GoodModel (PadicComplexInt p)}
  {ηY : SAV.spec ℂ_[p] FY ⟶ Y.toOver}

/-- **D4.0: the central valuation of `Y_n`** (draft §4, `splitlocal.tex` l.136–141: the central
component "pulls back to one smooth connected curve, since […] the pullback is étale over the
smooth component").

Let `π : 𝒴_n → 𝒳` be a finite étale map of good models over `𝒪_{ℂ_p}` that extends the map of
generic points `Spec F_Y → Spec F`, and `O_X`, `O_{Y_n}` the valuations of the generic points of
the special fibres. Then `O_{Y_n} ∩ F = O_X`. Moreover, if the residue of `a ∈ O_X` is not a
`p`-th power in `κ(O_X)`, it is not one in `κ(O_{Y_n})` either.

Proof. `π` maps the special fibre `𝒴_{n,s}` onto `𝒳_s`, since it is finite étale and `𝒳_s` is
connected. So it maps the generic point of `𝒴_{n,s}` to that of `𝒳_s`. By the valuative
criterion, `O_{Y_n} ∩ F` has its centre there, so it dominates `𝒪_{𝒳,ξ} = O_X` and equals it.
The residue fields are the function fields of the special fibres. The étale map `𝒴_{n,s} → 𝒳_s`
makes `κ(O_{Y_n})/κ(O_X)` separable. A `p`-th root in `κ(O_{Y_n})` of an element of `κ(O_X)` is
both separable and purely inseparable over `κ(O_X)`, so it lies in `κ(O_X)`. -/
theorem restrict_specialFibreValuation_of_etale (hη : Flat η.left ∧ Mono η.left)
    (hηY : Flat ηY.left ∧ Mono ηY.left) (π : 𝒴.sch ⟶ 𝒳.sch) [IsFinite π.left] [Etale π.left]
    (hπ : 𝒴.genericPoint ηY ≫ π.left =
      Spec.map (CommRingCat.ofHom (algebraMap F FY)) ≫ 𝒳.genericPoint η)
    (OX : OverInt p F) (hX : 𝒳.IsSpecialFibreValuation η OX)
    (OY : OverInt p FY) (hY : 𝒴.IsSpecialFibreValuation ηY OY) :
    OverInt.restrict p OY = OX ∧
      ∀ (a : F) (ha : a ∈ OX.1) (ha' : algebraMap F FY a ∈ OY.1),
        (∀ b : ResidueField OX.1, b ^ p ≠ residue OX.1 ⟨a, ha⟩) →
          ∀ b : ResidueField OY.1, b ^ p ≠ residue OY.1 ⟨algebraMap F FY a, ha'⟩ := by
  sorry

/-- **D4.2: the valuations off the centre split completely** (draft §4, `splitlocal.tex`
l.141–144: "Each tree attached to the central component is copied at every lift of its
attachment point").

Let `π : 𝒴_n → 𝒳` be as in D4.0, and let `F_{D,n}` be generated by `F_D` and `F_Y` over `F`,
with `[F_{D,n} : F_D] = [F_Y : F] = m`, so that `F_{D,n} = F_D ⊗_F F_Y`. Let `w` be a valuation
subring of `F_D` over `𝒪_{ℂ_p}` whose restriction to `F` is not `O_X`. Then `w` has `m` distinct
extensions to `F_{D,n}`, each with residue field `κ(w)` (as a `κ`-algebra, `κ = 𝔽̄_p`).

Proof. The centre of `w ∩ F` on `𝒳` is not the generic point `ξ` of `𝒳_s`, since `O_X` is the
only valuation with centre `ξ`. So it is a closed point `x`, with residue field `𝔽̄_p`. The fibre
of `π` over `x` is `m` points with residue field `𝔽̄_p`. Hence `B = O_w ⊗_{𝒪_{𝒳,x}} (π_* 𝒪)_x`
is a finite étale `O_w`-algebra inside `F_{D,n}` with `B ⊗ κ(w) = κ(w)^m`. Its localizations at
its `m` maximal ideals are distinct valuation rings over `w` with residue field `κ(w)`, by Stacks,
Tag 0ASJ (`Standard.valuationRing_localization_of_etale`). -/
theorem exists_split_extensions_of_etale (hη : Flat η.left ∧ Mono η.left)
    (hηY : Flat ηY.left ∧ Mono ηY.left) (π : 𝒴.sch ⟶ 𝒳.sch) [IsFinite π.left] [Etale π.left]
    (hπ : 𝒴.genericPoint ηY ≫ π.left =
      Spec.map (CommRingCat.ofHom (algebraMap F FY)) ≫ 𝒳.genericPoint η)
    (OX : OverInt p F) (hX : 𝒳.IsSpecialFibreValuation η OX)
    {FD : Type} [Field FD] [Algebra ℂ_[p] FD] [Algebra F FD] [IsScalarTower ℂ_[p] F FD]
    {FDn : Type} [Field FDn] [Algebra ℂ_[p] FDn] [Algebra FD FDn] [Algebra FY FDn]
    [Algebra F FDn] [IsScalarTower ℂ_[p] FD FDn] [IsScalarTower F FD FDn] [IsScalarTower F FY FDn]
    (hFDn : IntermediateField.adjoin FD (Set.range (algebraMap FY FDn)) = ⊤)
    (hdeg : Module.finrank FD FDn = Module.finrank F FY)
    (w : OverInt p FD) (hw : OverInt.restrict p w ≠ OX) :
    ∃ S : Finset (OverInt p FDn), S.card = Module.finrank FD FDn ∧
      ∀ w' ∈ S, OverInt.restrict p w' = w ∧
        Nonempty (ResidueField w.1 ≃ₐ[κ p] ResidueField w'.1) := by
  sorry

end Model

/-! ### D4.1: descent of the valuations to `E` -/

/-- **D4.1: valuations defined over `E` stay so along an étale extension** (draft §4,
`splitlocal.tex` l.136–137: "Pull back the regular model along the finite étale map
`𝒴_n → 𝒳` over `E'`"; plan #716 on one `E'` for all `n`).

Setting: `F_D/ℂ_p` with a field `F_{D,E}` over `E` inside it, and `F_{D,n}/F_D` with a field
`F_{D,n,E}` over `F_{D,E}` inside it. Let `w` be a valuation subring of `F_D` over `𝒪_{ℂ_p}` that
is defined over `E` (`Standard.IsDefinedOver`), and let `F_{D,n,E}/F_{D,E}` have an étale
generator `θ` at `w ∩ F_{D,E}` (`EtaleGenerator`) that also generates `F_{D,n}` over `F_D`, with
`[F_{D,n} : F_D] = [F_{D,n,E} : F_{D,E}]`. Then every extension `w'` of `w` to `F_{D,n}` is
defined over `E`.

Proof. By Stacks, Tag 0ASJ (`Standard.valuationRing_localization_of_etale`), the localization of
the étale `(w ∩ F_{D,E})[θ]` at the centre of `w'` is a valuation ring of `F_{D,n,E}` with the
value group of `w ∩ F_{D,E}`. It is dominated by `w' ∩ F_{D,n,E}`, so the two are equal
(`ValuationSubring.isMax_toLocalSubring`). Hence every element of `F_{D,n,E}^×` is a unit of `w'`
times an element of `F_{D,E}`, whose value is that of an element of `E^×`, as `w` is defined over
`E`. Likewise `O_{w'}` is the localization of the étale `O_w[θ]` at its centre, so `κ(w')` is
generated by `κ(w)` and `θ̄`. Since `κ(w)` is generated over `κ = 𝔽̄_p` by residues of `F_{D,E}`,
and `θ` lies in `F_{D,n,E}`, `κ(w')` is generated over `κ` by residues of `F_{D,n,E}`. -/
theorem isDefinedOver_of_etaleGenerator {k : Type} [Field k] [Algebra k ℂ_[p]]
    {E : IntermediateField k ℂ_[p]}
    {FD : Type} [Field FD] [Algebra ℂ_[p] FD]
    {FDn : Type} [Field FDn] [Algebra ℂ_[p] FDn] [Algebra FD FDn] [IsScalarTower ℂ_[p] FD FDn]
    {FDE : Type} [Field FDE] [Algebra E FDE] [Algebra FDE FD] [Algebra E FD]
    [IsScalarTower E FDE FD] [IsScalarTower E ℂ_[p] FD]
    {FDnE : Type} [Field FDnE] [Algebra E FDnE] [Algebra FDnE FDn] [Algebra E FDn]
    [IsScalarTower E FDnE FDn] [IsScalarTower E ℂ_[p] FDn]
    [Algebra FDE FDnE] [Algebra FDE FDn] [IsScalarTower FDE FDnE FDn] [IsScalarTower FDE FD FDn]
    (w : OverInt p FD) (hw : Standard.IsDefinedOver E FDE w.1 w.2)
    (d : EtaleGenerator (w.1.comap (algebraMap FDE FD)) FDnE)
    (hgen : IntermediateField.adjoin FD {algebraMap FDnE FDn d.pb.gen} = ⊤)
    (hdeg : Module.finrank FD FDn = d.pb.dim) (w' : OverInt p FDn)
    (hw' : OverInt.restrict p w' = w) :
    Standard.IsDefinedOver E FDnE w'.1 w'.2 := by
  sorry

/-! ### D4 -/

/-- **Step D4: the residue curves of `D_{χ,n} = D_χ ×_X Y_n`** (draft §4, `splitlocal.tex`
l.136–150; plan #716, item #1012). The input of S1 (`Standard.exists_goodModel_of_valuations`)
for `D_{χ,n}`, over the same `E` for every `n`.

Setting. `F`, `F_Y`, `F_D`, `F_{D,n}` are the function fields over `ℂ_p` of `X`, `Y_n`, `D_χ`,
`D_{χ,n}`, with `F_{D,n}` generated by `F_D` and `F_Y` and `m = [F_{D,n} : F_D] = [F_Y : F]`
finite. `F_{D,E}` and `F_{D,n,E}` are fields over `E` inside `F_D` and `F_{D,n}`.
* `X` and `Y_n` have good models `𝒳` and `𝒴_n` over `𝒪_{ℂ_p}` with special fibre valuations `O_X`
  and `O_{Y_n}`, as in D3 (`GoodModel.IsSpecialFibreValuation`), and a finite étale
  `π : 𝒴_n → 𝒳` extends `Y_n → X`. The residue fields of `O_X` and `O_{Y_n}` are function fields
  over `κ = 𝔽̄_p` of the genera of `F` and `F_Y` (#1031).
* `F_D = F(u)` with `u^{p^N} = f`, as in D3.
* The output of D3 for `D_χ` (`exists_residueCurves_kummer`): a finite set `ws` of valuation
  subrings of `F_D` over `𝒪_{ℂ_p}`, with function fields as residue fields and genera adding up
  to `g(F_D)`, containing a `w₀` over `O_X`, the others of `p`-rank `0`. By D3.9
  (`exists_isDefinedOver`) all of them are defined over `E`.
* At each `w ∈ ws`, the cover is étale over `E`: `F_{D,n,E}/F_{D,E}` has an étale generator at
  `w ∩ F_{D,E}` that generates `F_{D,n}` over `F_D`. It comes from `π` over `𝒪_E`, at the centre
  of `w ∩ F` on `𝒳`.
* Riemann–Hurwitz for the étale `Y_n → X` and `D_{χ,n} → D_χ`.

Claim: there is a finite set `ws'` of valuation subrings of `F_{D,n}` over `𝒪_{ℂ_p}` whose
residue fields are function fields over `κ`, with `Σ g(κ(w)) = g(F_{D,n})`, all defined over `E`,
containing a `w₀'` over `O_{Y_n}` with the `p`-rank of `κ(O_{Y_n})`, the others of `p`-rank `0`.

Proof. `w₀` is the only extension of `O_X` to `F_D` (`MonogenicValuation.Data.kummer`), so it is
the one of D3.6 (`exists_centralResidueCurve`), of genus `g(F)`. By D4.0, `O_{Y_n}` lies over `O_X`
and `f̄` is not a `p`-th power in `κ(O_{Y_n})`. Since `F_{D,n} = F_Y(u)` with `[F_{D,n} : F_Y] =
p^N`, D3.6 gives `w₀'` over `O_{Y_n}` with the genus and `p`-rank of `κ(O_{Y_n})`; it lies over
`w₀`. Each `w ∈ ws` other than `w₀` has `m` extensions with residue field `κ(w)` (D4.2), and
these sets are disjoint. All are defined over `E` by D4.1. The genera add up to
`g(F_Y) + m (g(F_D) − g(F)) = 1 + m (g(F_D) − 1) = g(F_{D,n})`, by Riemann–Hurwitz twice. -/
theorem exists_residueCurves_pullback {k : Type} [Field k] [Algebra k ℂ_[p]]
    (E : IntermediateField k ℂ_[p])
    {F : Type} [Field F] [Algebra ℂ_[p] F]
    {FY : Type} [Field FY] [Algebra ℂ_[p] FY] [Algebra F FY] [IsScalarTower ℂ_[p] F FY]
    {FD : Type} [Field FD] [Algebra ℂ_[p] FD] [Algebra F FD] [IsScalarTower ℂ_[p] F FD]
    {FDn : Type} [Field FDn] [Algebra ℂ_[p] FDn] [Algebra FD FDn] [Algebra FY FDn] [Algebra F FDn]
    [IsScalarTower ℂ_[p] FD FDn] [IsScalarTower ℂ_[p] FY FDn] [IsScalarTower F FD FDn]
    [IsScalarTower F FY FDn]
    {FDE : Type} [Field FDE] [Algebra E FDE] [Algebra FDE FD] [Algebra E FD]
    [IsScalarTower E FDE FD] [IsScalarTower E ℂ_[p] FD]
    {FDnE : Type} [Field FDnE] [Algebra E FDnE] [Algebra FDnE FDn] [Algebra E FDn]
    [IsScalarTower E FDnE FDn] [IsScalarTower E ℂ_[p] FDn]
    [Algebra FDE FDnE] [Algebra FDE FDn] [IsScalarTower FDE FDnE FDn] [IsScalarTower FDE FD FDn]
    -- `X`, its good model and `O_X`, as in D3
    (X : SmoothProjCurve ℂ_[p]) (𝒳 : X.GoodModel (PadicComplexInt p))
    (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (OX : OverInt p F) (hX : 𝒳.IsSpecialFibreValuation η OX)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OX.1))
    (hgenus : TauCeti.genus (κ p) (ResidueField OX.1) = TauCeti.genus ℂ_[p] F)
    -- `Y_n`, its good model, `O_{Y_n}` and the finite étale `𝒴_n → 𝒳`
    (Y : SmoothProjCurve ℂ_[p]) (𝒴 : Y.GoodModel (PadicComplexInt p))
    (ηY : SAV.spec ℂ_[p] FY ⟶ Y.toOver) (hηY : Flat ηY.left ∧ Mono ηY.left)
    (OY : OverInt p FY) (hY : 𝒴.IsSpecialFibreValuation ηY OY)
    (hFY0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1))
    (hgenusY : TauCeti.genus (κ p) (ResidueField OY.1) = TauCeti.genus ℂ_[p] FY)
    (π : 𝒴.sch ⟶ 𝒳.sch) [IsFinite π.left] [Etale π.left]
    (hπ : 𝒴.genericPoint ηY ≫ π.left =
      Spec.map (CommRingCat.ofHom (algebraMap F FY)) ≫ 𝒳.genericPoint η)
    -- `F_D = F(f^{1/p^N})`, and `F_{D,n}` generated by `F_D` and `F_Y`
    {N : ℕ} (hp2 : p ≠ 2 ∨ N = 0) (f : Fˣ) (hfX : OX.1.valuation f = 1)
    (hnp : ∀ b : ResidueField OX.1,
      b ^ p ≠ residue OX.1 ⟨f, (OX.1.valuation_le_one_iff _).mp hfX.le⟩)
    (pb : PowerBasis F FD) (hu : pb.gen ^ (p ^ N) = algebraMap F FD f) (hdim : pb.dim = p ^ N)
    [FiniteDimensional F FY]
    (hFDn : IntermediateField.adjoin FD (Set.range (algebraMap FY FDn)) = ⊤)
    (hdeg : Module.finrank FD FDn = Module.finrank F FY)
    -- the output of D3 for `D_χ`, and D3.9 at `E`
    (ws : Finset (OverInt p FD))
    (hκ : ∀ w ∈ ws, TauCeti.IsFunctionField (κ p) (ResidueField w.1))
    (hsum : ∑ w ∈ ws, TauCeti.genus (κ p) (ResidueField w.1) = TauCeti.genus ℂ_[p] FD)
    (w₀ : OverInt p FD) (hw₀ : w₀ ∈ ws) (hw₀X : w₀.1.comap (algebraMap F FD) = OX.1)
    (hp₀ : ∀ w ∈ ws, w ≠ w₀ → ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
      Standard.funFieldPRank p hw = 0)
    (hdef : ∀ w ∈ ws, Standard.IsDefinedOver E FDE w.1 w.2)
    -- the cover is étale over `E` at the valuations of `ws`
    (het : ∀ w ∈ ws, ∃ d : EtaleGenerator (w.1.comap (algebraMap FDE FD)) FDnE,
      IntermediateField.adjoin FD {algebraMap FDnE FDn d.pb.gen} = ⊤ ∧
      Module.finrank FD FDn = d.pb.dim)
    -- Riemann–Hurwitz for the étale `Y_n → X` and `D_{χ,n} → D_χ`
    (hRHY : (TauCeti.genus ℂ_[p] FY : ℤ) - 1 =
      Module.finrank F FY * ((TauCeti.genus ℂ_[p] F : ℤ) - 1))
    (hRHD : (TauCeti.genus ℂ_[p] FDn : ℤ) - 1 =
      Module.finrank FD FDn * ((TauCeti.genus ℂ_[p] FD : ℤ) - 1)) :
    ∃ ws' : Finset (OverInt p FDn),
      (∀ w ∈ ws', TauCeti.IsFunctionField (κ p) (ResidueField w.1)) ∧
      ∑ w ∈ ws', TauCeti.genus (κ p) (ResidueField w.1) = TauCeti.genus ℂ_[p] FDn ∧
      (∀ w ∈ ws', Standard.IsDefinedOver E FDnE w.1 w.2) ∧
      ∃ w₀' ∈ ws', OverInt.restrict p w₀' = OY ∧
        (∀ h₀ : TauCeti.IsFunctionField (κ p) (ResidueField w₀'.1),
          Standard.funFieldPRank p h₀ = Standard.funFieldPRank p hFY0) ∧
        ∀ w ∈ ws', w ≠ w₀' → ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
          Standard.funFieldPRank p hw = 0 := by
  sorry

end SectionConjecture
