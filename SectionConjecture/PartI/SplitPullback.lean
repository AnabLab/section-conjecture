import SectionConjecture.Curves.FrobeniusTwist
import SectionConjecture.Foundations.MonogenicValuation
import SectionConjecture.PartI.EtaleCoverCentre
import SectionConjecture.PartI.EtaleExtension
import SectionConjecture.PartI.MetroDisks
import SectionConjecture.PartI.SpecialFibreStalk
import SectionConjecture.Standard.EtaleSplitGenerator
import SectionConjecture.Standard.EtaleValuationRing

/-!
# The residue curves of `D_{χ,n} = D_χ ×_X Y_n` (step D4 of Lemma 4.1)

Step D4 of the plan for Lemma 4.1 (`lem:splitgood`, plan #716; item #1012). The draft pulls the
semistable model of `D_χ` back along the finite étale `𝒴_n → 𝒳` over one finite `E'/k`
(`splitlocal.tex` l.136–150). That is where Lemma 4.1 (i) gets one `E'` for all `n ≥ b`. Here the
step is in the language of valuations: it goes from the output of D3 for `D_χ`
(`exists_residueCurves_kummer`, with the descent D3.9 `exists_isDefinedOver`) to the input of S1
(`Standard.exists_goodModel_specialFibre_splitting`) for `D_{χ,n}`, over the same `E`.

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
  `O_X` has `m` extensions to `F_{D,n}`, each with the same residue field. It is proved from
  `exists_etaleGenerator_splits_of_etale`: at a valuation `u ≠ O_X` of `F`, `F_Y/F` has an étale
  generator whose reduction splits over `κ(u)`.
* `isDefinedOver_of_etaleGenerator` (D4.1): if `w` is defined over `E` and `F_{D,n,E}/F_{D,E}`
  is étale at `w` (`EtaleGenerator`), every extension of `w` to `F_{D,n}` is defined over `E`.
* `exists_residueCurves_pullback` (D4): the input of S1 for `D_{χ,n}`, over the same `E` as for
  `D_χ`. It is proved here from D4.0–D4.2 and D3.6 (`exists_centralResidueCurve`).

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
both separable and purely inseparable over `κ(O_X)`, so it lies in `κ(O_X)`.

Proof: from `Flat.generalizingMap`, `Scheme.stalkTo_comp_eq_of_comp_eq`, Mathlib's separability of
the residue field extensions of an étale map and `EtaleExtension.mem_range_of_pow_mem`. -/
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
  obtain ⟨φX, hφX⟩ := (𝒳.isSpecialFibreValuation_iff η OX).mp hX
  obtain ⟨φY, hφY⟩ := (𝒴.isSpecialFibreValuation_iff ηY OY).mp hY
  -- `π` maps the generic point `ξ_Y` of `𝒴_{n,s}` to the generic point `ξ_X` of `𝒳_s`
  have hπs : ∀ y, 𝒳.sch.hom (π.left y) = 𝒴.sch.hom y := fun y ↦ by
    rw [← Scheme.Hom.comp_apply, Over.w π]
  have hπξ : π.left (φY (closedPoint OY.1)) = φX (closedPoint OX.1) := by
    have h1 : φX (closedPoint OX.1) ⤳ π.left (φY (closedPoint OY.1)) :=
      hφX.2.1 _ (by rw [hπs, SmoothProjCurve.GoodModel.apply_closedPoint_of_extends hφY.1])
    obtain ⟨y, hy, hyξ⟩ := Flat.generalizingMap π.left h1
    have h2 : φY (closedPoint OY.1) ⤳ y :=
      hφY.2.1 _ (by rw [← hπs, hyξ, SmoothProjCurve.GoodModel.apply_closedPoint_of_extends hφX.1])
    rw [← (hy.antisymm h2).eq, hyξ]
  -- `𝒪_{𝒳,ξ_X} → O_X` and `𝒪_{𝒳,ξ_X} → 𝒪_{𝒴,ξ_Y} → O_Y` agree in `F_Y`
  have e : Spec.map (CommRingCat.ofHom (algebraMap OY.1 FY)) ≫ φY ≫ π.left =
      Spec.map (CommRingCat.ofHom ((algebraMap F FY).comp (algebraMap OX.1 F))) ≫ φX := by
    rw [← Category.assoc, hφY.1, hπ, ← hφX.1, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hXx : φX (closedPoint OX.1) ⤳ π.left (φY (closedPoint OY.1)) := specializes_of_eq hπξ.symm
  let σ := Scheme.stalkTo φX hXx
  have hσ : Function.Bijective σ.hom := by
    have (z) (hz : φX (closedPoint OX.1) = z) (h : φX (closedPoint OX.1) ⤳ z) :
        Function.Bijective (Scheme.stalkTo φX h).hom := by
      subst hz
      rw [Scheme.stalkTo_rfl]
      exact hφX.bijective_stalkClosedPointTo
    exact this _ hπξ.symm hXx
  have : IsLocalHom σ.hom := Scheme.isLocalHom_stalkTo φX hπξ.symm
  let s := π.left.stalkMap (φY (closedPoint OY.1))
  let aY := Scheme.stalkClosedPointTo φY
  have haY : Function.Bijective aY.hom := hφY.bijective_stalkClosedPointTo
  have key : ∀ t, ((aY.hom (s.hom t) : OY.1) : FY) = algebraMap F FY (σ.hom t : F) := by
    have h0 : Scheme.stalkTo (φY ≫ π.left) (y := π.left (φY (closedPoint OY.1)))
        specializes_rfl = Scheme.stalkClosedPointTo (φY ≫ π.left) :=
      Scheme.stalkTo_rfl _ _
    have he : Scheme.stalkClosedPointTo (φY ≫ π.left) ≫ CommRingCat.ofHom (algebraMap OY.1 FY) =
        σ ≫ CommRingCat.ofHom ((algebraMap F FY).comp (algebraMap OX.1 F)) := by
      rw [← h0]
      exact Scheme.stalkTo_comp_eq_of_comp_eq e specializes_rfl hXx
    rw [Scheme.stalkClosedPointTo_comp] at he
    exact fun t ↦ congrArg (fun g ↦ g.hom t) he
  -- hence `O_X ⊆ O_Y`, by a local map
  have hle : ∀ g ∈ OX.1, algebraMap F FY g ∈ OY.1 := fun g hg ↦ by
    obtain ⟨t, ht⟩ := hσ.2 ⟨g, hg⟩
    have h1 := key t
    rw [ht] at h1
    exact h1 ▸ (aY.hom (s.hom t)).2
  let ι : OX.1 →+* OY.1 :=
    ((algebraMap F FY).comp OX.1.subtype).codRestrict OY.1.toSubring fun g ↦ hle g g.2
  have hιs : ∀ t, ι (σ.hom t) = aY.hom (s.hom t) := fun t ↦ Subtype.ext (key t).symm
  have hι : IsLocalHom ι := by
    refine ⟨fun g hg ↦ ?_⟩
    obtain ⟨t, rfl⟩ := hσ.2 g
    rw [hιs] at hg
    exact (isUnit_of_map_unit s.hom t (isUnit_of_map_unit aY.hom _ hg)).map σ.hom
  have hcomap : OY.1.comap (algebraMap F FY) = OX.1 :=
    (OAI.NumberTheory.Transcendence.RZ.local_iff (algebraMap F FY) ι fun _ ↦ rfl).mp hι
  refine ⟨Subtype.ext hcomap, fun a ha ha' hna b hb ↦ ?_⟩
  -- the residue fields: `κ(ξ_Y)/κ(ξ_X)` is separable, as `π` is étale
  let sb := π.left.residueFieldMap (φY (closedPoint OY.1))
  let := sb.hom.toAlgebra
  let aYb : 𝒴.sch.left.residueField (φY (closedPoint OY.1)) →+* ResidueField OY.1 :=
    ResidueField.map aY.hom
  let σb : 𝒳.sch.left.residueField (π.left (φY (closedPoint OY.1))) →+* ResidueField OX.1 :=
    ResidueField.map σ.hom
  let ιb : ResidueField OX.1 →+* ResidueField OY.1 := ResidueField.map ι
  have hsq : ∀ z, aYb (sb.hom z) = ιb (σb z) := by
    intro z
    obtain ⟨t, rfl⟩ := residue_surjective z
    change ResidueField.map aY.hom (ResidueField.map s.hom (residue _ t)) =
      ResidueField.map ι (ResidueField.map σ.hom (residue _ t))
    rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue,
      ResidueField.map_residue, hιs]
  have haYb : Function.Surjective aYb := fun y ↦ by
    obtain ⟨y, rfl⟩ := residue_surjective y
    obtain ⟨t, rfl⟩ := haY.2 y
    exact ⟨residue _ t, ResidueField.map_residue _ _⟩
  have hσb : Function.Surjective σb := fun y ↦ by
    obtain ⟨y, rfl⟩ := residue_surjective y
    obtain ⟨t, rfl⟩ := hσ.2 y
    exact ⟨residue _ t, ResidueField.map_residue _ _⟩
  have hιa : ιb (residue OX.1 ⟨a, ha⟩) = residue OY.1 ⟨algebraMap F FY a, ha'⟩ :=
    ResidueField.map_residue ι ⟨a, ha⟩
  obtain ⟨c, hc⟩ := haYb b
  obtain ⟨d, hd⟩ := hσb (residue OX.1 ⟨a, ha⟩)
  have hcp : c ^ p = algebraMap _ _ d := aYb.injective (by
    change aYb (c ^ p) = aYb (sb.hom d)
    rw [map_pow, hc, hb, hsq, hd, hιa])
  have := charP_κ p
  have : CharP (ResidueField OX.1) p :=
    charP_of_injective_algebraMap (algebraMap (κ p) _).injective p
  have : CharP (𝒳.sch.left.residueField (π.left (φY (closedPoint OY.1)))) p :=
    charP_of_injective_ringHom (f := (RingEquiv.ofBijective σb ⟨σb.injective, hσb⟩).symm.toRingHom)
      (RingEquiv.injective _) p
  obtain ⟨d', hd'⟩ := EtaleExtension.mem_range_of_pow_mem p
    (Algebra.IsSeparable.isSeparable (𝒳.sch.left.residueField (π.left (φY (closedPoint OY.1)))) c)
    ⟨d, hcp.symm⟩
  refine hna (σb d') (ιb.injective ?_)
  rw [map_pow, ← hsq, hιa, ← hb, ← hc]
  exact congrArg (fun z ↦ aYb z ^ p) hd'

-- The statement keeps the section's `[IsScalarTower ℂ_[p] F FY]`, although the proof does not
-- use it.
set_option linter.unusedSectionVars false in
/-- **The cover splits at the centre of a valuation off `O_X`** (draft §4, `splitlocal.tex`
l.141–143: "Each tree attached to the central component is copied at every lift of its
attachment point").

Let `π : 𝒴_n → 𝒳` be as in D4.0, and let `u` be a valuation subring of `F` over `𝒪_{ℂ_p}` other
than `O_X`. Then `F_Y/F` has an étale generator at `u` (`EtaleGenerator`) whose reduction splits
over `κ(u)`.

Proof. The centre of `u` on `𝒳` is a closed point `x` of `𝒳_s`, since `O_X` is the only
valuation with centre the generic point of `𝒳_s`; so `κ(x) = 𝔽̄_p`. The stalk
`B = (π_* 𝒪_{𝒴_n})_x` is finite étale over `𝒪_{𝒳,x}`, hence free of rank `m = [F_Y : F]`, with
`B ⊗ κ(x) = κ(x)^m`. Pick `θ ∈ B` whose images in the `m` factors are distinct. By Nakayama,
`1, θ, …, θ^{m−1}` is a basis of `B`, so the characteristic polynomial `P` of `θ` is monic of
degree `m`, with `P̄ = ∏ (X − θ̄_i)` split with distinct roots, and `θ` generates `F_Y = B ⊗ F`
over `F`. As `u` dominates `𝒪_{𝒳,x}`, `P` has coefficients in `u`.

Proof: from `GoodModel.exists_extends_isClosed_of_ne`,
`GoodModel.isAlgClosed_residueField_of_isClosed`, `exists_finite_etale_stalk` and
`Standard.exists_powerBasis_splits_of_etale`. -/
theorem exists_etaleGenerator_splits_of_etale (hη : Flat η.left ∧ Mono η.left)
    (hηY : Flat ηY.left ∧ Mono ηY.left) (π : 𝒴.sch ⟶ 𝒳.sch) [IsFinite π.left] [Etale π.left]
    (hπ : 𝒴.genericPoint ηY ≫ π.left =
      Spec.map (CommRingCat.ofHom (algebraMap F FY)) ≫ 𝒳.genericPoint η)
    (OX : OverInt p F) (hX : 𝒳.IsSpecialFibreValuation η OX) (u : OverInt p F) (hu : u ≠ OX) :
    ∃ d : EtaleGenerator u.1 FY, (d.P.map (residue u.1)).Splits := by
  classical
  -- the centre `x` of `u` on `𝒳`, a closed point with `κ(x) = 𝔽̄_p`
  obtain ⟨l, hl, hcl⟩ := SmoothProjCurve.GoodModel.exists_extends_isClosed_of_ne hη hX hu
  have := SmoothProjCurve.GoodModel.isAlgClosed_residueField_of_isClosed 𝒳 hcl
  have hx : 𝒳.genericPoint η (closedPoint F) ⤳ l (closedPoint u.1) := by
    rw [← hl]
    exact (specializes_closedPoint _).map l.continuous
  -- the stalk `B` of `π_* 𝒪_𝒴` at `x`, and its power basis `1, θ, …, θ^{m−1}`
  obtain ⟨B, _, _, _, _, ι, hι, hspan, hrank⟩ := exists_finite_etale_stalk hη hηY π hπ _ hx
  obtain ⟨pb, P, hmon, hdeg, hroot, hsep, hspl⟩ :=
    Standard.exists_powerBasis_splits_of_etale
      (A := 𝒳.sch.left.presheaf.stalk (l (closedPoint u.1))) (B := B)
  -- the local map `a : 𝒪_{𝒳,x} → u` over `F`
  let a := (Scheme.stalkClosedPointTo l).hom
  have ha : ∀ t, ((a t : u.1) : F) = (Scheme.stalkTo (𝒳.genericPoint η) hx).hom t := by
    have e := Scheme.stalkTo_comp_eq_of_comp_eq (g := algebraMap u.1 F) (g' := RingHom.id F)
      (by rw [hl, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]) specializes_rfl hx
    rw [Scheme.stalkTo_rfl] at e
    exact fun t ↦ congrArg (fun g ↦ g.hom t) e
  -- `θ` generates `F_Y` over `F`
  let θ : FY := ι pb.gen
  have hle : ⊤ ≤ Submodule.span F (Set.range fun i : Fin pb.dim ↦ θ ^ (i : ℕ)) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [← pb.basis.sum_repr b, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [pb.basis_eq_pow, Algebra.smul_def, map_mul, map_pow, hι, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcard : Fintype.card (Fin pb.dim) = Module.finrank F FY := by
    rw [Fintype.card_fin, hrank, pb.finrank]
  let pbF : PowerBasis F FY :=
    { gen := θ
      dim := pb.dim
      basis := basisOfTopLeSpanOfCardEqFinrank _ hle hcard
      basis_eq_pow := fun i ↦ by rw [coe_basisOfTopLeSpanOfCardEqFinrank] }
  -- the reduction of `P` to `κ(u)` factors through `κ(x)`
  have hres : (P.map a).map (residue u.1) = (P.map (residue _)).map (ResidueField.map a) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (P.map ·) (RingHom.ext fun t ↦ (ResidueField.map_residue a t).symm)
  have hθ : aeval θ ((P.map a).map (algebraMap u.1 F)) = 0 := by
    have h : (algebraMap F FY).comp ((algebraMap u.1 F).comp a) = ι.comp (algebraMap _ B) :=
      RingHom.ext fun t ↦ by simp [ha, hι]
    rw [Polynomial.map_map, aeval_def, eval₂_map, h, ← hom_eval₂, ← aeval_def, hroot, map_zero]
  refine ⟨⟨pbF, P.map a, hmon.map a, hθ, (hmon.natDegree_map a).trans hdeg, ?_⟩, ?_⟩
  · rw [hres]
    exact hsep.map
  · rw [hres]
    exact hspl.map _

/-- **D4.2: the valuations off the centre split completely** (draft §4, `splitlocal.tex`
l.141–144: "Each tree attached to the central component is copied at every lift of its
attachment point").

Let `π : 𝒴_n → 𝒳` be as in D4.0, and let `F_{D,n}` be generated by `F_D` and `F_Y` over `F`,
with `[F_{D,n} : F_D] = [F_Y : F] = m`, so that `F_{D,n} = F_D ⊗_F F_Y`. Here `F_Y/F` is finite,
since `π` is finite and maps the generic point of `𝒴_n` to that of `𝒳` (`hπ`). Let `w` be a
valuation subring of `F_D` over `𝒪_{ℂ_p}` whose restriction to `F` is not `O_X`. Then `w` has
`m` distinct extensions to `F_{D,n}`, each with residue field `κ(w)` (as a `κ`-algebra,
`κ = 𝔽̄_p`).

Proof. The centre of `w ∩ F` on `𝒳` is not the generic point `ξ` of `𝒳_s`, since `O_X` is the
only valuation with centre `ξ`. So it is a closed point `x`, with residue field `𝔽̄_p`. The fibre
of `π` over `x` is `m` points with residue field `𝔽̄_p`. Hence `B = O_w ⊗_{𝒪_{𝒳,x}} (π_* 𝒪)_x`
is a finite étale `O_w`-algebra inside `F_{D,n}` with `B ⊗ κ(w) = κ(w)^m`. Its localizations at
its `m` maximal ideals are distinct valuation rings over `w` with residue field `κ(w)`, by Stacks,
Tag 0ASJ (`Standard.valuationRing_localization_of_etale`).

Proof: from `exists_etaleGenerator_splits_of_etale` and `EtaleExtension.exists_finset_of_splits`.
-/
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
  classical
  obtain ⟨d, hspl⟩ := exists_etaleGenerator_splits_of_etale hη hηY π hπ OX hX _ hw
  -- the étale generator `θ` of `F_{D,n}/F_D` at `w`
  have hwu : w.1.comap (algebraMap F FD) = (OverInt.restrict p w).1 := rfl
  let φ := integralMap hwu
  have : IsLocalHom φ := EtaleExtension.isLocalHom_integralMap hwu
  have hθ : aeval (algebraMap FY FDn d.pb.gen) ((d.P.map φ).map (algebraMap w.1 FD)) = 0 := by
    rw [Polynomial.map_map, algebraMap_comp_integralMap, ← Polynomial.map_map,
      aeval_map_algebraMap, aeval_algebraMap_apply, d.aeval_gen, map_zero]
  have hres : (d.P.map φ).map (residue w.1) = (d.P.map (residue _)).map (ResidueField.map φ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (d.P.map ·) (RingHom.ext fun x ↦ (ResidueField.map_residue φ x).symm)
  have hgen : IntermediateField.adjoin FD {algebraMap FY FDn d.pb.gen} = ⊤ := by
    rw [eq_top_iff, ← hFDn, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ Algebra.adjoin F {d.pb.gen} := d.pb.adjoin_gen_eq_top ▸ Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨Q, rfl⟩ := hy
    change algebraMap FY FDn (aeval d.pb.gen Q) ∈ _
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap FD]
    exact IntermediateField.algebra_adjoin_le_adjoin FD _
      (aeval_mem_adjoin_singleton FD (algebraMap FY FDn d.pb.gen))
  let pb := PowerBasis.ofAdjoinSimpleEqTop ⟨_, (d.monic.map φ).map (algebraMap w.1 FD), hθ⟩ hgen
  have hpb : pb.gen = algebraMap FY FDn d.pb.gen := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hdim : (d.P.map φ).natDegree = pb.dim := by
    rw [d.monic.natDegree_map, d.natDegree_eq, ← d.pb.finrank, ← hdeg, pb.finrank]
  obtain ⟨S, hcard, hS⟩ := EtaleExtension.exists_finset_of_splits pb (d.monic.map φ)
    (by rw [hpb]; exact hθ) hdim
    (by rw [hres]; exact d.separable.map) (by rw [hres]; exact hspl.map _)
  -- the extensions lie over `𝒪_{ℂ_p}`
  have hO : ∀ V ∈ S, V.comap (algebraMap ℂ_[p] FDn) = PadicComplexInt p := fun V hV ↦ by
    rw [IsScalarTower.algebraMap_eq ℂ_[p] FD FDn, ← ValuationSubring.comap_comap, (hS V hV).1,
      w.2]
  let S' : Finset (OverInt p FDn) :=
    S.subtype fun V : ValuationSubring FDn ↦ V.comap (algebraMap ℂ_[p] FDn) = PadicComplexInt p
  refine ⟨S', ?_, fun w' hw' ↦ ?_⟩
  · change (S.subtype _).card = _
    rw [Finset.card_subtype, Finset.filter_true_of_mem hO, hcard, pb.finrank]
  · have hw'S : w'.1 ∈ S := Finset.mem_subtype.mp hw'
    obtain ⟨hc, hsurj⟩ := hS _ hw'S
    let ι := OverInt.residueAlgHom w w' hc
    refine ⟨Subtype.ext hc, ⟨AlgEquiv.ofBijective ι ⟨ι.toRingHom.injective, fun y ↦ ?_⟩⟩⟩
    obtain ⟨a, ha, rfl⟩ := hsurj y
    have ha' : a ∈ w.1 := hc ▸ ha
    exact ⟨residue w.1 ⟨a, ha'⟩, OverInt.residueAlgHom_residue w w' hc a ha' ha⟩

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
and `θ` lies in `F_{D,n,E}`, `κ(w')` is generated over `κ` by residues of `F_{D,n,E}`.

`E` acts on `F_D` and `F_{D,n}` through `ℂ_p` (Mathlib's instance for an intermediate field),
and `[IsScalarTower E F_{D,E} F_D]`, `[IsScalarTower E F_{D,n,E} F_{D,n}]` make the fields
over `E` compatible with it (#1324).

Proof: from `EtaleExtension.valuation_and_residue`. -/
theorem isDefinedOver_of_etaleGenerator {k : Type} [Field k] [Algebra k ℂ_[p]]
    {E : IntermediateField k ℂ_[p]}
    {FD : Type} [Field FD] [Algebra ℂ_[p] FD]
    {FDn : Type} [Field FDn] [Algebra ℂ_[p] FDn] [Algebra FD FDn] [IsScalarTower ℂ_[p] FD FDn]
    {FDE : Type} [Field FDE] [Algebra E FDE] [Algebra FDE FD] [IsScalarTower E FDE FD]
    {FDnE : Type} [Field FDnE] [Algebra E FDnE] [Algebra FDnE FDn] [IsScalarTower E FDnE FDn]
    [Algebra FDE FDnE] [Algebra FDE FDn] [IsScalarTower FDE FDnE FDn] [IsScalarTower FDE FD FDn]
    (w : OverInt p FD) (hw : Standard.IsDefinedOver E FDE w.1 w.2)
    (d : EtaleGenerator (w.1.comap (algebraMap FDE FD)) FDnE)
    (hgen : IntermediateField.adjoin FD {algebraMap FDnE FDn d.pb.gen} = ⊤)
    (hdeg : Module.finrank FD FDn = d.pb.dim) (w' : OverInt p FDn)
    (hw' : OverInt.restrict p w' = w) :
    Standard.IsDefinedOver E FDnE w'.1 w'.2 := by
  have hw'D : w'.1.comap (algebraMap FD FDn) = w.1 := congrArg Subtype.val hw'
  -- `w' ∩ F_{D,n,E}` lies over `A = w ∩ F_{D,E}`
  have hV : (w'.1.comap (algebraMap FDnE FDn)).comap (algebraMap FDE FDnE) =
      w.1.comap (algebraMap FDE FD) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq FDE FD FDn, ← ValuationSubring.comap_comap, hw'D]
  obtain ⟨hval, -⟩ := EtaleExtension.valuation_and_residue d.monic d.aeval_gen d.separable
    d.pb.adjoin_gen_eq_top hV
  -- the étale generator `θ` of `F_{D,n}/F_D` at `w`
  have hφ : w.1.comap (algebraMap FDE FD) = w.1.comap (algebraMap FDE FD) := rfl
  let φ := integralMap hφ
  have hθ : aeval (algebraMap FDnE FDn d.pb.gen) ((d.P.map φ).map (algebraMap w.1 FD)) = 0 := by
    rw [Polynomial.map_map, algebraMap_comp_integralMap, ← Polynomial.map_map,
      aeval_map_algebraMap, aeval_algebraMap_apply, d.aeval_gen, map_zero]
  have hsep : ((d.P.map φ).map (residue w.1)).Separable := by
    have : IsLocalHom φ := EtaleExtension.isLocalHom_integralMap hφ
    rw [Polynomial.map_map, show (residue w.1).comp φ =
      (ResidueField.map φ).comp (residue _) from RingHom.ext fun x ↦
        (ResidueField.map_residue φ x).symm, ← Polynomial.map_map]
    exact d.separable.map
  have hgen' : Algebra.adjoin FD {algebraMap FDnE FDn d.pb.gen} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      ⟨_, ((d.monic.map φ).map (algebraMap w.1 FD)).ne_zero, hθ⟩, hgen,
      IntermediateField.top_toSubalgebra]
  obtain ⟨-, hres⟩ := EtaleExtension.valuation_and_residue (d.monic.map φ) hθ hsep hgen' hw'D
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · -- the values
    obtain ⟨a, ha⟩ := hval x hx
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_eq_zero] at ha
      exact hx ha
    obtain ⟨c, hc⟩ := hw.1 a ha0
    refine ⟨c, ?_⟩
    rw [EtaleExtension.valuation_apply_eq_of_comap _ _ ha, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply FDE FD FDn,
      EtaleExtension.valuation_apply_eq_of_comap w'.1 (algebraMap FD FDn) (hw'D ▸ hc),
      ← IsScalarTower.algebraMap_apply]
  · -- the residues: `κ(w)` maps into the field generated by the residues of `F_{D,n,E}`
    let ι := OverInt.residueAlgHom w w' hw'D
    set S := {y : ResidueField w'.1 | ∃ x : FDnE, ∃ hx : algebraMap FDnE FDn x ∈ w'.1,
      residue w'.1 ⟨algebraMap FDnE FDn x, hx⟩ = y}
    have hι : ∀ y : ResidueField w.1, ι y ∈ IntermediateField.adjoin (κ p) S := by
      intro y
      have hy : y ∈ IntermediateField.adjoin (κ p)
          {y : ResidueField w.1 | ∃ x : FDE, ∃ hx : algebraMap FDE FD x ∈ w.1,
            residue w.1 ⟨algebraMap FDE FD x, hx⟩ = y} := hw.2 ▸ IntermediateField.mem_top
      refine (IntermediateField.adjoin_le_iff.mpr ?_ : IntermediateField.adjoin _ _ ≤
        (IntermediateField.adjoin (κ p) S).comap ι) hy
      rintro _ ⟨x, hx, rfl⟩
      have hx' : algebraMap FD FDn (algebraMap FDE FD x) ∈ w'.1 := by
        have hx' : algebraMap FDE FD x ∈ w'.1.comap (algebraMap FD FDn) := hw'D.symm ▸ hx
        exact hx'
      refine IntermediateField.subset_adjoin _ _ ⟨algebraMap FDE FDnE x, ?_, ?_⟩
      · rwa [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply FDE FD FDn]
      · change _ = ι _
        rw [OverInt.residueAlgHom_residue w w' hw'D _ hx hx']
        congr 1
        exact Subtype.ext ((IsScalarTower.algebraMap_apply FDE FDnE FDn x).symm.trans
          (IsScalarTower.algebraMap_apply FDE FD FDn x))
    have hM := hres (IntermediateField.adjoin (κ p) S).toSubfield
      (fun a ha ↦ by
        have ha' : a ∈ w.1 := hw'D ▸ ha
        rw [← OverInt.residueAlgHom_residue w w' hw'D a ha' ha]
        exact hι _)
      (IntermediateField.subset_adjoin _ _ ⟨d.pb.gen, _, rfl⟩)
    rw [eq_top_iff]
    intro y _
    exact (hM ▸ Subfield.mem_top y : y ∈ (IntermediateField.adjoin (κ p) S).toSubfield)

/-! ### Helpers for D4 -/

section Helpers

/-- **The extension of a valuation to a Kummer cover is unique.** Let `A` be a valuation subring
of `F`, let `f ∈ A` have a residue that is not a `p`-th power in `κ(A)`, and let `L/F` have a
power basis of dimension `p^N` whose generator `u` satisfies `u^{p^N} = f`. If `p ≠ 2` or
`N = 0`, then `A` has exactly one extension to `L`. For `p ≠ 2` this is
`MonogenicValuation.Data.kummer` (D3.6). For `N = 0`, `X − f` has the irreducible reduction
`X − f̄`. -/
theorem existsUnique_comap_eq_of_kummer {F L : Type*} [Field F] [Field L] [Algebra F L]
    {A : ValuationSubring F} {N : ℕ} (hp2 : p ≠ 2 ∨ N = 0) (f : A)
    (hf : ∀ b : ResidueField A, b ^ p ≠ residue A f) (pb : PowerBasis F L)
    (hu : pb.gen ^ (p ^ N) = algebraMap F L f) (hdim : pb.dim = p ^ N) :
    ∃! B : ValuationSubring L, B.comap (algebraMap F L) = A := by
  rcases hp2 with hp2 | rfl
  · exact MonogenicValuation.Data.existsUnique_comap_eq
      (.kummer Fact.out hp2 N f hf pb hu hdim)
  · rw [pow_zero, pow_one] at hu
    exact MonogenicValuation.Data.existsUnique_comap_eq
      { pb := pb
        P := X - C f
        monic := monic_X_sub_C f
        aeval_gen := by
          rw [Polynomial.map_sub, map_X, map_C, map_sub, aeval_X, aeval_C, hu]
          exact sub_self _
        natDegree_eq := by rw [natDegree_X_sub_C, hdim, pow_zero]
        irreducible := by
          rw [Polynomial.map_sub, map_X, map_C]
          exact irreducible_X_sub_C _ }

/-- **A unit of `B ∩ K` stays a unit of `B`**: if `x ∈ K` has value `1` for the restriction of
a valuation subring `B` of `L` along `φ : K → L`, then `φ x` has value `1` for `B`. -/
theorem valuation_apply_eq_one_of_comap {K L : Type*} [Field K] [Field L]
    (B : ValuationSubring L) (φ : K →+* L) {x : K} (hx : (B.comap φ).valuation x = 1) :
    B.valuation (φ x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hx
    exact zero_ne_one hx
  have h1 : φ x ∈ B := ((B.comap φ).valuation_le_one_iff x).mp hx.le
  have h2 : (φ x)⁻¹ ∈ B := by
    rw [← map_inv₀]
    exact ((B.comap φ).valuation_le_one_iff x⁻¹).mp (by rw [map_inv₀, hx, inv_one])
  exact (B.valuation_eq_one_iff ⟨φ x, h1⟩).mp
    (.of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (mul_inv_cancel₀ ((map_ne_zero φ).mpr hx0))))

/-- **Isomorphic function fields have the same genus**: `Curves.genus_eq_of_ringEquiv` with
`σ = id`. -/
theorem genus_eq_of_algEquiv {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K]
    [Algebra k K'] (e : K ≃ₐ[k] K') : TauCeti.genus k K = TauCeti.genus k K' :=
  Curves.genus_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv fun c ↦ e.commutes c

variable (p) in
/-- **Isomorphic function fields have the same `p`-rank**: `Pic⁰` is preserved
(`Curves.nonempty_pic0_addEquiv` with `σ = id`), hence so is its Tate module. -/
theorem funFieldPRank_eq_of_algEquiv {k K K' : Type} [Field k] [IsAlgClosed k] [Field K]
    [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K') (hK : TauCeti.IsFunctionField k K)
    (hK' : TauCeti.IsFunctionField k K') :
    Standard.funFieldPRank p hK = Standard.funFieldPRank p hK' := by
  obtain ⟨φ⟩ := Curves.nonempty_pic0_addEquiv hK' hK (RingEquiv.refl k) e.toRingEquiv
    fun c ↦ e.commutes c
  exact (Standard.tateCongr p φ).finrank_eq

end Helpers

/-! ### D4 -/

/-- **Step D4: the residue curves of `D_{χ,n} = D_χ ×_X Y_n`** (draft §4, `splitlocal.tex`
l.136–150; plan #716, item #1012). The input of S1
(`Standard.exists_goodModel_specialFibre_splitting`) for `D_{χ,n}`, over the same `E` for every `n`.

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
Moreover (for the assembly on #1977):
* `w₀'` lies over `w₀`, it is the only valuation subring of `F_{D,n}` over `O_{Y_n}`, and
  `κ(w₀')` is purely inseparable over `κ(O_{Y_n})`;
* every other `w' ∈ ws'` lies over some `w ∈ ws` other than `w₀`, with `κ(w') ≅ κ(w)`.

Proof. `w₀` is the only extension of `O_X` to `F_D` (`MonogenicValuation.Data.kummer`), so it is
the one of D3.6 (`exists_centralResidueCurve`), of genus `g(F)`. By D4.0, `O_{Y_n}` lies over `O_X`
and `f̄` is not a `p`-th power in `κ(O_{Y_n})`. Since `F_{D,n} = F_Y(u)` with `[F_{D,n} : F_Y] =
p^N`, D3.6 gives `w₀'` over `O_{Y_n}` with the genus and `p`-rank of `κ(O_{Y_n})`; it lies over
`w₀`. Each `w ∈ ws` other than `w₀` has `m` extensions with residue field `κ(w)` (D4.2), and
these sets are disjoint. All are defined over `E` by D4.1. The genera add up to
`g(F_Y) + m (g(F_D) − g(F)) = 1 + m (g(F_D) − 1) = g(F_{D,n})`, by Riemann–Hurwitz twice.

`E` acts on `F_D` and `F_{D,n}` through `ℂ_p` (Mathlib's instance for an intermediate field),
and `[IsScalarTower E F_{D,E} F_D]`, `[IsScalarTower E F_{D,n,E} F_{D,n}]` make the fields
over `E` compatible with it (#1324). -/
theorem exists_residueCurves_pullback {k : Type} [Field k] [Algebra k ℂ_[p]]
    (E : IntermediateField k ℂ_[p])
    {F : Type} [Field F] [Algebra ℂ_[p] F]
    {FY : Type} [Field FY] [Algebra ℂ_[p] FY] [Algebra F FY] [IsScalarTower ℂ_[p] F FY]
    {FD : Type} [Field FD] [Algebra ℂ_[p] FD] [Algebra F FD] [IsScalarTower ℂ_[p] F FD]
    {FDn : Type} [Field FDn] [Algebra ℂ_[p] FDn] [Algebra FD FDn] [Algebra FY FDn] [Algebra F FDn]
    [IsScalarTower ℂ_[p] FD FDn] [IsScalarTower ℂ_[p] FY FDn] [IsScalarTower F FD FDn]
    [IsScalarTower F FY FDn]
    {FDE : Type} [Field FDE] [Algebra E FDE] [Algebra FDE FD] [IsScalarTower E FDE FD]
    {FDnE : Type} [Field FDnE] [Algebra E FDnE] [Algebra FDnE FDn] [IsScalarTower E FDnE FDn]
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
        (∀ w ∈ ws', w ≠ w₀' → ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
          Standard.funFieldPRank p hw = 0) ∧
        -- how `ws'` lies over `ws`, and the centre
        OverInt.restrict p w₀' = w₀ ∧
        (∀ w' ∈ ws', w' ≠ w₀' → ∃ w ∈ ws, w ≠ w₀ ∧ OverInt.restrict p w' = w ∧
          Nonempty (ResidueField w.1 ≃ₐ[κ p] ResidueField w'.1)) ∧
        (∀ w' : OverInt p FDn, w'.1.comap (algebraMap FY FDn) = OY.1 → w' = w₀') ∧
        ∀ y : ResidueField w₀'.1, ∃ a ∈ OY.1, ∃ h : algebraMap FY FDn a ∈ w₀'.1,
          y ^ p ^ N = residue w₀'.1 ⟨algebraMap FY FDn a, h⟩ := by
  classical
  have hm : 0 < Module.finrank F FY := Module.finrank_pos
  have hfXmem : (f : F) ∈ OX.1 := (OX.1.valuation_le_one_iff _).mp hfX.le
  -- `w₀` is the only valuation subring of `F_D` over `O_X`
  have huniq : ∀ w : OverInt p FD, w.1.comap (algebraMap F FD) = OX.1 → w = w₀ := by
    obtain ⟨B, -, hB⟩ :=
      existsUnique_comap_eq_of_kummer hp2 (⟨f, hfXmem⟩ : OX.1) hnp pb hu hdim
    exact fun w hw ↦ Subtype.ext ((hB w.1 hw).trans (hB w₀.1 hw₀X).symm)
  -- so it is the valuation of D3.6, and `κ(w₀)` has the genus of `F`
  have hgw₀ : TauCeti.genus (κ p) (ResidueField w₀.1) = TauCeti.genus ℂ_[p] F := by
    obtain ⟨w₁, hw₁X, -, hw₁g, -⟩ :=
      exists_centralResidueCurve p OX hF0 hp2 f hfX hnp pb hu hdim
    rw [← huniq w₁ hw₁X, hw₁g, hgenus]
  -- D4.0: `O_{Y_n}` lies over `O_X`, and `f̄` is not a `p`-th power in `κ(O_{Y_n})`
  obtain ⟨hOY, hres⟩ := restrict_specialFibreValuation_of_etale hη hηY π hπ OX hX OY hY
  have hOYX : OY.1.comap (algebraMap F FY) = OX.1 := congrArg Subtype.val hOY
  have hfY : OY.1.valuation (Units.map (algebraMap F FY : F →* FY) f : FY) = 1 :=
    valuation_apply_eq_one_of_comap OY.1 (algebraMap F FY) (by rw [hOYX]; exact hfX)
  have hnpY : ∀ b : ResidueField OY.1, b ^ p ≠ residue OY.1
      ⟨Units.map (algebraMap F FY : F →* FY) f, (OY.1.valuation_le_one_iff _).mp hfY.le⟩ :=
    hres f hfXmem _ hnp
  -- the degrees: `[F_{D,n} : F_Y] = p^N`
  have : FiniteDimensional F FD := pb.finite
  have : FiniteDimensional FD FDn := Module.finite_of_finrank_pos (hdeg ▸ hm)
  have : FiniteDimensional F FDn := Module.Finite.trans FD FDn
  have : FiniteDimensional FY FDn := Module.Finite.of_restrictScalars_finite F FY FDn
  have hdegY : Module.finrank FY FDn = p ^ N := by
    refine Nat.eq_of_mul_eq_mul_left hm ?_
    rw [Module.finrank_mul_finrank F FY FDn, ← Module.finrank_mul_finrank F FD FDn, hdeg,
      pb.finrank, hdim, mul_comm]
  -- `F_{D,n} = F_Y(u)` with `u^{p^N} = f`
  have hu' : (algebraMap FD FDn pb.gen) ^ (p ^ N) =
      algebraMap FY FDn (Units.map (algebraMap F FY : F →* FY) f : FY) := by
    rw [← map_pow, hu, ← IsScalarTower.algebraMap_apply F FD FDn,
      IsScalarTower.algebraMap_apply F FY FDn]
    rfl
  have hgenY : IntermediateField.adjoin FY {algebraMap FD FDn pb.gen} = ⊤ := by
    have hFD : ∀ y : FD,
        algebraMap FD FDn y ∈ IntermediateField.adjoin FY {algebraMap FD FDn pb.gen} := by
      intro y
      obtain ⟨g, rfl⟩ := pb.exists_eq_aeval' y
      rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap FY]
      exact IntermediateField.algebra_adjoin_le_adjoin FY _
        (Polynomial.aeval_mem_adjoin_singleton FY _)
    have hle : Subfield.closure (Set.range (algebraMap FD FDn) ∪ Set.range (algebraMap FY FDn)) ≤
        (IntermediateField.adjoin FY {algebraMap FD FDn pb.gen}).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact hFD y
      · exact IntermediateField.algebraMap_mem _ y
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ (IntermediateField.adjoin FD (Set.range (algebraMap FY FDn))).toSubfield := by
      rw [hFDn]
      trivial
    exact hle hx
  have hint : IsIntegral FY (algebraMap FD FDn pb.gen) := .of_finite FY _
  let pbY : PowerBasis FY FDn := .ofAdjoinEqTop hint
    (Algebra.adjoin_eq_top_of_primitive_element hint.isAlgebraic hgenY)
  have hdimY : pbY.dim = p ^ N := by rw [← pbY.finrank, hdegY]
  -- D3.6 for `F_{D,n}/F_Y` gives `w₀'` over `O_{Y_n}`; it lies over `w₀`
  obtain ⟨w₀', hw₀'Y, hw₀'F, hw₀'g, hw₀'p, hw₀'i⟩ := exists_centralResidueCurve p OY hFY0 hp2
    (Units.map (algebraMap F FY : F →* FY) f) hfY hnpY pbY hu' hdimY
  -- `w₀'` is the only valuation subring of `F_{D,n}` over `O_{Y_n}`
  have huniqY : ∀ w' : OverInt p FDn, w'.1.comap (algebraMap FY FDn) = OY.1 → w' = w₀' := by
    obtain ⟨B, -, hB⟩ := existsUnique_comap_eq_of_kummer hp2
      (⟨Units.map (algebraMap F FY : F →* FY) f, (OY.1.valuation_le_one_iff _).mp hfY.le⟩ :
        OY.1) hnpY pbY hu' hdimY
    exact fun w' hw' ↦ Subtype.ext ((hB w'.1 hw').trans (hB w₀'.1 hw₀'Y).symm)
  have hw₀'D : OverInt.restrict p w₀' = w₀ := by
    refine huniq _ ?_
    change (w₀'.1.comap (algebraMap FD FDn)).comap (algebraMap F FD) = OX.1
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq F FY FDn, ← ValuationSubring.comap_comap, hw₀'Y, hOYX]
  -- D4.2 at each `w ≠ w₀`
  have hsplit : ∀ w : OverInt p FD, ∃ S : Finset (OverInt p FDn), w ≠ w₀ →
      S.card = Module.finrank FD FDn ∧ ∀ w' ∈ S, OverInt.restrict p w' = w ∧
        Nonempty (ResidueField w.1 ≃ₐ[κ p] ResidueField w'.1) := by
    intro w
    by_cases hw : w = w₀
    · exact ⟨∅, fun h ↦ absurd hw h⟩
    · obtain ⟨S, hS⟩ := exists_split_extensions_of_etale hη hηY π hπ OX hX hFDn hdeg w
        fun h ↦ hw (huniq w (congrArg Subtype.val h))
      exact ⟨S, fun _ ↦ hS⟩
  choose S hS using hsplit
  have hSw : ∀ w ∈ ws.erase w₀, ∀ w' ∈ S w, OverInt.restrict p w' = w ∧
      TauCeti.IsFunctionField (κ p) (ResidueField w'.1) ∧
      TauCeti.genus (κ p) (ResidueField w'.1) = TauCeti.genus (κ p) (ResidueField w.1) ∧
      ∀ hw' : TauCeti.IsFunctionField (κ p) (ResidueField w'.1),
        Standard.funFieldPRank p hw' = 0 := by
    intro w hw w' hw'
    obtain ⟨hw'w, ⟨e⟩⟩ := (hS w (Finset.ne_of_mem_erase hw)).2 w' hw'
    have hwF := hκ w (Finset.mem_of_mem_erase hw)
    refine ⟨hw'w, SpecialFibreStalk.isFunctionField_of_algEquiv e hwF,
      (genus_eq_of_algEquiv e).symm, fun hw'F ↦ ?_⟩
    rw [← funFieldPRank_eq_of_algEquiv p e hwF hw'F]
    exact hp₀ w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw) hwF
  have hw₀'T : w₀' ∉ (ws.erase w₀).biUnion S := by
    intro h
    obtain ⟨w, hw, hw'⟩ := Finset.mem_biUnion.mp h
    exact Finset.ne_of_mem_erase hw ((hSw w hw w₀' hw').1.symm.trans hw₀'D)
  have hdisj : (ws.erase w₀ : Set (OverInt p FD)).PairwiseDisjoint S := by
    intro w₁ hw₁ w₂ hw₂ h12
    rw [Function.onFun, Finset.disjoint_left]
    intro w' h1 h2
    exact h12 ((hSw w₁ hw₁ w' h1).1.symm.trans (hSw w₂ hw₂ w' h2).1)
  have hsumT : ∑ w' ∈ (ws.erase w₀).biUnion S, TauCeti.genus (κ p) (ResidueField w'.1) =
      Module.finrank F FY * ∑ w ∈ ws.erase w₀, TauCeti.genus (κ p) (ResidueField w.1) := by
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.sum_congr rfl fun w' hw' ↦ (hSw w hw w' hw').2.2.1, Finset.sum_const,
      smul_eq_mul, (hS w (Finset.ne_of_mem_erase hw)).1, hdeg]
  have hsum₀ :
      TauCeti.genus ℂ_[p] F + ∑ w ∈ ws.erase w₀, TauCeti.genus (κ p) (ResidueField w.1) =
        TauCeti.genus ℂ_[p] FD := by
    rw [← hsum, ← hgw₀]
    exact Finset.add_sum_erase ws (fun w ↦ TauCeti.genus (κ p) (ResidueField w.1)) hw₀
  refine ⟨insert w₀' ((ws.erase w₀).biUnion S), ?_, ?_, ?_, w₀', Finset.mem_insert_self _ _,
    Subtype.ext hw₀'Y, hw₀'p, ?_, hw₀'D, ?_, huniqY, hw₀'i⟩
  · intro w' hw'
    rcases Finset.mem_insert.mp hw' with rfl | hw'
    · exact hw₀'F
    · obtain ⟨w, hw, hw'⟩ := Finset.mem_biUnion.mp hw'
      exact (hSw w hw w' hw').2.1
  · rw [Finset.sum_insert hw₀'T, hsumT, hw₀'g, hgenusY]
    rw [hdeg] at hRHD
    generalize ∑ w ∈ ws.erase w₀, TauCeti.genus (κ p) (ResidueField w.1) = s at hsum₀ ⊢
    zify at hsum₀ ⊢
    linear_combination hRHY - hRHD + (Module.finrank F FY : ℤ) * hsum₀
  · intro w' hw'
    obtain ⟨w, hw, hw'w⟩ : ∃ w ∈ ws, OverInt.restrict p w' = w := by
      rcases Finset.mem_insert.mp hw' with rfl | hw'
      · exact ⟨w₀, hw₀, hw₀'D⟩
      · obtain ⟨w, hw, hw'⟩ := Finset.mem_biUnion.mp hw'
        exact ⟨w, Finset.mem_of_mem_erase hw, (hSw w hw w' hw').1⟩
    obtain ⟨d, hgen, hdeg'⟩ := het w hw
    exact isDefinedOver_of_etaleGenerator w (hdef w hw) d hgen hdeg' w' hw'w
  · intro w' hw' hne hw'F
    rcases Finset.mem_insert.mp hw' with rfl | hw'
    · exact absurd rfl hne
    · obtain ⟨w, hw, hw'⟩ := Finset.mem_biUnion.mp hw'
      exact (hSw w hw w' hw').2.2.2 hw'F
  · intro w' hw' hne
    rcases Finset.mem_insert.mp hw' with rfl | hw'
    · exact absurd rfl hne
    · obtain ⟨w, hw, hw'⟩ := Finset.mem_biUnion.mp hw'
      obtain ⟨hw'w, he⟩ := (hS w (Finset.ne_of_mem_erase hw)).2 w' hw'
      exact ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw, hw'w, he⟩

end SectionConjecture
