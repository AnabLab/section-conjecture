import SectionConjecture.AbelianVarieties.GoodReductionGalois
import SectionConjecture.Foundations.MvFormalGroup
import Mathlib.RingTheory.Henselian
import SectionConjecture.PartI.UnramifiedArc.Integers

/-!
# Formal coordinates on a good model

The proof of Lemma 2.2 (`lem:large`, `intnorms.tex`, lines 103–111) works in "integral formal
coordinates of the good model": `g` functions vanishing at the origin identify the points of a
good model `𝒜` over `O` that reduce to zero with tuples in the maximal ideal, and the group law
becomes a formal group law over `O`.

* `GoodModel.formalKernel f`: for a local `O`-algebra `R` with structure map `f`, the points of
  `𝒜` over `R` that reduce to zero over the residue field of `R`.
* `GoodModel.HenselCoordinates`: coordinates on these points over every Henselian local
  `O`-algebra, natural in local maps.
* `GoodModel.FormalCoordinates`: such coordinates together with the formal group law `law` that
  computes the sum.
* `GoodModel.nonempty_henselCoordinates`: a good model has coordinates (the geometric part).
* `GoodModel.HenselCoordinates.nonempty_formalCoordinates`: over a Henselian `O`, coordinates
  come with a formal group law (the formal part).
* `nonempty_formalCoordinates`: a good model over `O_E` has formal coordinates.

The coordinates are defined over Henselian local rings, not only over complete Noetherian ones as
openai/math's `Palette` (`PeriodRelations/PadicHeights/FormalParameters.lean`), since Lemma 2.2
uses them over `O_{ℂ_p}`, over `O_{ℂ_p}/p^n` and over algebras over the geometric residue field.
-/

noncomputable section

open IsLocalRing

namespace SectionConjecture

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)

/-- **The formal group of `𝒜` over a local `O`-algebra** `R` with structure map `f`: the points of
`𝒜` over `R` that reduce to zero over the residue field of `R`. -/
def _root_.SAV.AbVar.GoodModel.formalKernel {R : Type} [CommRing R] [IsLocalRing R]
    (f : O →+* R) : AddSubgroup (𝒜.PointOf f) :=
  (𝒜.pointMap (residue R) (f' := (residue R).comp f) rfl).ker

/-- A local map of local `O`-algebras preserves the points that reduce to zero. -/
theorem _root_.SAV.AbVar.GoodModel.pointMap_mem_formalKernel {R R' : Type} [CommRing R]
    [IsLocalRing R] [CommRing R'] [IsLocalRing R'] {f : O →+* R} {f' : O →+* R'}
    (φ : R →+* R') [IsLocalHom φ] (h : φ.comp f = f') {x : 𝒜.PointOf f}
    (hx : x ∈ 𝒜.formalKernel f) : 𝒜.pointMap φ h x ∈ 𝒜.formalKernel f' := by
  simp only [SAV.AbVar.GoodModel.formalKernel, AddMonoidHom.mem_ker] at hx ⊢
  have e : (residue R').comp φ = (ResidueField.map φ).comp (residue R) := by
    ext r
    exact (ResidueField.map_residue φ r).symm
  have key : ∀ (u v : R →+* ResidueField R') (hu : u.comp f = (residue R').comp f')
      (hv : v.comp f = (residue R').comp f'), u = v → 𝒜.pointMap u hu x = 𝒜.pointMap v hv x := by
    rintro u _ hu hv rfl
    rfl
  rw [pointMap_pointMap, key _ ((ResidueField.map φ).comp (residue R)) _
    (by rw [← e, RingHom.comp_assoc, h]) e,
    ← pointMap_pointMap 𝒜 (residue R) (ResidueField.map φ) rfl
      (by rw [← RingHom.comp_assoc, ← e, RingHom.comp_assoc, h]), hx, map_zero]

/-- The map of formal groups induced by a local map of local `O`-algebras. -/
def _root_.SAV.AbVar.GoodModel.formalKernelMap {R R' : Type} [CommRing R] [IsLocalRing R]
    [CommRing R'] [IsLocalRing R'] {f : O →+* R} {f' : O →+* R'} (φ : R →+* R') [IsLocalHom φ]
    (h : φ.comp f = f') : 𝒜.formalKernel f →+ 𝒜.formalKernel f' :=
  ((𝒜.pointMap φ h).comp (𝒜.formalKernel f).subtype).codRestrict _
    fun x => 𝒜.pointMap_mem_formalKernel φ h x.2

/-- **Coordinates on the points of `𝒜` that reduce to zero** (Lemma 2.2, `intnorms.tex`,
lines 104–111). For every Henselian local `O`-algebra `R` with local structure map `f`,
`coord f` identifies the points of `𝒜` over `R` that reduce to zero with `𝔪_R^g`, naturally in
local maps and with `0 ↦ 0`. These are the data of `FormalCoordinates` without the formal group
law. -/
structure _root_.SAV.AbVar.GoodModel.HenselCoordinates where
  /-- The relative dimension `g`. -/
  dim : ℕ
  /-- The coordinates of the points that reduce to zero. -/
  coord {R : Type} [CommRing R] [HenselianLocalRing R] (f : O →+* R) [IsLocalHom f] :
    𝒜.formalKernel f ≃ (Fin dim → maximalIdeal R)
  coord_zero {R : Type} [CommRing R] [HenselianLocalRing R] (f : O →+* R) [IsLocalHom f] :
    coord f 0 = 0
  coord_map {R R' : Type} [CommRing R] [HenselianLocalRing R] [CommRing R']
    [HenselianLocalRing R'] (f : O →+* R) [IsLocalHom f] (f' : O →+* R') [IsLocalHom f']
    (φ : R →+* R') [IsLocalHom φ] (h : φ.comp f = f') (x : 𝒜.formalKernel f) (i : Fin dim) :
    (coord f' (𝒜.formalKernelMap φ h x) i : R') = φ (coord f x i)

/-- **A good model has coordinates near the origin** (Lemma 2.2, `intnorms.tex`,
lines 104–111): "integral formal coordinates of the good model". This holds over any valuation
subring `O`.

Proof sketch. The origin `x₀` of the special fibre is a smooth point of `𝒜 → Spec O`, so it has
an étale chart: functions `z_1, …, z_g` regular at `x₀` with `Chart` (openai/math's
`Scheme.Hom.SmoothAt.exists_chart_raw`). A point `x` over a local `R` that reduces to zero sends
the closed point of `Spec R` to `x₀`, so it can be evaluated at the `z_i`. Put
`coord x = (x(z_i) - 0(z_i))_i`; it lies in `𝔪_R` since `x` and `0` have the same reduction, it
is natural in local maps, and `coord 0 = 0`. Injectivity is openai/math's `Chart.ext_local`.
Surjectivity over a Henselian `R`: on a neighbourhood `U` of `x₀` there is an étale map
`a : U → 𝔸^g_O` with coordinates `z` (openai/math's `Chart.exists_affineSpace_raw`), and
`SmoothAt.exists_lift_henselian` for `a` lifts `x₀` to a point with prescribed coordinates.

This needs further decomposition. -/
theorem _root_.SAV.AbVar.GoodModel.nonempty_henselCoordinates :
    Nonempty 𝒜.HenselCoordinates := by
  sorry

/-- **Formal coordinates on the good model `𝒜`** (Lemma 2.2, `intnorms.tex`, lines 104–111).
For every Henselian local `O`-algebra `R` with local structure map `f`, `coord f` identifies the
points of `𝒜` over `R` that reduce to zero with `𝔪_R^g`, naturally in local maps and with
`0 ↦ 0`. The formal group law `law` over `O` computes the sum: if `φ : O[[X, Y]] → R` is an
`O`-algebra map sending `X` and `Y` to the coordinates of `x` and `y`, then `φ(law)` gives the
coordinates of `x + y`. The law is commutative, since `𝒜` is. -/
structure _root_.SAV.AbVar.GoodModel.FormalCoordinates where
  /-- The relative dimension `g`. -/
  dim : ℕ
  /-- The coordinates of the points that reduce to zero. -/
  coord {R : Type} [CommRing R] [HenselianLocalRing R] (f : O →+* R) [IsLocalHom f] :
    𝒜.formalKernel f ≃ (Fin dim → maximalIdeal R)
  coord_zero {R : Type} [CommRing R] [HenselianLocalRing R] (f : O →+* R) [IsLocalHom f] :
    coord f 0 = 0
  coord_map {R R' : Type} [CommRing R] [HenselianLocalRing R] [CommRing R']
    [HenselianLocalRing R'] (f : O →+* R) [IsLocalHom f] (f' : O →+* R') [IsLocalHom f']
    (φ : R →+* R') [IsLocalHom φ] (h : φ.comp f = f') (x : 𝒜.formalKernel f) (i : Fin dim) :
    (coord f' (𝒜.formalKernelMap φ h x) i : R') = φ (coord f x i)
  /-- The formal group law of `𝒜` in these coordinates. -/
  law : MvFormalGroup O dim
  law_comm : law.IsComm
  coord_add {R : Type} [CommRing R] [HenselianLocalRing R] (f : O →+* R) [IsLocalHom f]
    (x y : 𝒜.formalKernel f) (φ : MvPowerSeries (Fin 2 × Fin dim) O →+* R)
    (hC : φ.comp MvPowerSeries.C = f) (hX : ∀ i, φ (MvPowerSeries.X (0, i)) = coord f x i)
    (hY : ∀ i, φ (MvPowerSeries.X (1, i)) = coord f y i) (j : Fin dim) :
    (coord f (x + y) j : R) = φ (law.law j)

/-- **The formal group law in given coordinates** (Lemma 2.2, `intnorms.tex`, lines 104–111).
If `O` is Henselian, coordinates `χ` on the good model come with a formal group law: there are
formal coordinates.

Proof sketch. `O[[X, Y]]` in `2g` variables is Henselian (openai/math's `PowerSeries.henselian`
and Mathlib's `MvPowerSeries.finSuccEquiv`), and its structure map is local. Let `x` and `y` be
the points with coordinates `X` and `Y` over it, and let the law be the coordinates of `x + y`.
A map `φ : O[[X, Y]] → R` as in `coord_add` is local, since every non-unit of `O[[X, Y]]` is
`c + ∑ X_i u_i + ∑ Y_i v_i` with `c ∈ 𝔪_O`. By `coord_map` and injectivity of `coord`, `φ` maps
`x` and `y` to the given points, and so `x + y` to their sum: this is `coord_add`. The axioms of
the law follow from `coord_add` along substitution maps out of `O[[X, Y]]`: `x + 0 = x` and
`0 + y = y` give the zero constant term and the linear terms, and associativity and
commutativity of `𝒜`, over `O[[X, Y, Z]]`, give `assoc` and `law_comm`. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.nonempty_formalCoordinates
    [HenselianLocalRing O] (χ : 𝒜.HenselCoordinates) : Nonempty 𝒜.FormalCoordinates := by
  sorry

/-- A ring isomorphic to a Henselian local ring is Henselian local. -/
theorem henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [HenselianLocalRing R] (e : R ≃+* S) : HenselianLocalRing S := by
  have : Nontrivial S := e.injective.nontrivial
  have : IsLocalRing S := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have hmem : ∀ x : S, x ∈ maximalIdeal S ↔ e.symm x ∈ maximalIdeal R := fun x => by
    simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  have hev : ∀ (g : Polynomial S) (a : S),
      (g.map e.symm.toRingHom).eval (e.symm a) = e.symm (g.eval a) := fun g a => by
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (f := e.symm.toRingHom) a
  refine ⟨fun f hf a₀ h₁ h₂ => ?_⟩
  obtain ⟨a, ha, ha₀⟩ := HenselianLocalRing.is_henselian (f.map e.symm.toRingHom)
    (hf.map _) (e.symm a₀) (by rw [hev]; exact (hmem _).1 h₁)
    (by rw [Polynomial.derivative_map, hev]; exact h₂.map _)
  refine ⟨e a, ?_, ?_⟩
  · have := hev f (e a)
    rw [e.symm_apply_apply] at this
    rw [Polynomial.IsRoot.def, this, map_eq_zero_iff _ e.symm.injective] at ha
    exact ha
  · rw [hmem, map_sub, e.symm_apply_apply]
    exact ha₀

/-- The valuation ring `O_E` of a finite extension `E` of `ℚ_p` in `ℂ_p` is Henselian
(`CpExt.henselianLocalRing_intSubring`, applied to the image of `E`). -/
theorem henselianLocalRing_placeSubring (p : ℕ) [Fact p.Prime] (E : Type) [Field E]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Algebra E ℂ_[p]]
    [IsScalarTower ℚ_[p] E ℂ_[p]] : HenselianLocalRing (placeSubring p (algebraMap E ℂ_[p])) := by
  let σ := IsScalarTower.toAlgHom ℚ_[p] E ℂ_[p]
  let L : IntermediateField ℚ_[p] ℂ_[p] := (⊤ : IntermediateField ℚ_[p] E).map σ
  let e : E ≃ₐ[ℚ_[p]] L := IntermediateField.topEquiv.symm.trans (IntermediateField.equivMap ⊤ σ)
  have he : ∀ y, ((e y : L) : ℂ_[p]) = algebraMap E ℂ_[p] y := fun y => rfl
  have hL : FiniteDimensional ℚ_[p] L := e.toLinearEquiv.finiteDimensional
  have := CpExt.henselianLocalRing_intSubring p L hL
  refine henselianLocalRing_of_ringEquiv
    (RingEquiv.trans
      (e.toRingEquiv.subringMap (s := (placeSubring p (algebraMap E ℂ_[p])).toSubring))
      (RingEquiv.subringCongr (t := (CpExt.intSubring p L).toSubring) ?_)).symm
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change ((e y : L) : ℂ_[p]) ∈ PadicComplexInt p
    rw [he]
    exact hy
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    change algebraMap E ℂ_[p] (e.symm x) ∈ PadicComplexInt p
    rw [← he, e.apply_symm_apply]
    exact hx

/-- **A good model over `O_E` has formal coordinates** (Lemma 2.2, `intnorms.tex`, lines 104–111).
Here `E` is a finite extension of `ℚ_p` inside `ℂ_p` and `O_E` its valuation ring.

Proof: the good model has coordinates (`GoodModel.nonempty_henselCoordinates`), and since `O_E` is
Henselian (`henselianLocalRing_placeSubring`) they come with a formal group law
(`GoodModel.HenselCoordinates.nonempty_formalCoordinates`). -/
theorem nonempty_formalCoordinates (p : ℕ) [Fact p.Prime] {E : Type} [Field E]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]]
    {A : SAV.AbVar E} (𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))) :
    Nonempty 𝒜.FormalCoordinates := by
  have := henselianLocalRing_placeSubring p E
  obtain ⟨χ⟩ := 𝒜.nonempty_henselCoordinates
  exact χ.nonempty_formalCoordinates

end SectionConjecture
