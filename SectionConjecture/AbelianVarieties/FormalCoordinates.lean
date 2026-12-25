import SectionConjecture.AbelianVarieties.GoodReductionGalois
import SectionConjecture.Foundations.MvFormalGroup
import Mathlib.RingTheory.Henselian

/-!
# Formal coordinates on a good model

The proof of Lemma 2.2 (`lem:large`, `intnorms.tex`, lines 103–111) works in "integral formal
coordinates of the good model": `g` functions vanishing at the origin identify the points of a
good model `𝒜` over `O` that reduce to zero with tuples in the maximal ideal, and the group law
becomes a formal group law over `O`.

* `GoodModel.formalKernel f`: for a local `O`-algebra `R` with structure map `f`, the points of
  `𝒜` over `R` that reduce to zero over the residue field of `R`.
* `GoodModel.FormalCoordinates`: such coordinates over every Henselian local `O`-algebra, natural
  in local maps, with the formal group law `law` that computes the sum.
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

/-- **A good model over `O_E` has formal coordinates** (Lemma 2.2, `intnorms.tex`, lines 104–111).
Here `E` is a finite extension of `ℚ_p` inside `ℂ_p` and `O_E` its valuation ring.

Proof sketch. Smoothness at the origin of the special fibre gives an affine open `U ∋ 0` with an
étale map `t : U → 𝔸^g_O` (openai/math's `Scheme.Hom.SmoothAt.exists_affineSpace`). A point over
a local `R` whose closed point lands in `U` factors through `U`; its coordinates are
`t_i(x) - t_i(0)`. Over a Henselian `R`, every tuple in `𝔪_R^g` comes from a unique point
reducing to zero: existence by Hensel lifting (`GoodModel.exists_pointMap_residue_eq`,
openai/math's `SmoothAt.exists_lift_henselian`), uniqueness since `t` is étale (openai/math's
`EtaleAt.ext_local`). The law is given by the coordinates of the sum of the two universal points
over `O_E[[X, Y]]`, which is Henselian since `O_E` is complete
(`CpExt.henselianLocalRing_intSubring`). Its axioms follow from naturality along substitutions
of power series. Only the Henselian property of `O_E` is used.

This needs further decomposition. -/
theorem nonempty_formalCoordinates (p : ℕ) [Fact p.Prime] {E : Type} [Field E]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]]
    {A : SAV.AbVar E} (𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))) :
    Nonempty 𝒜.FormalCoordinates := by
  sorry

end SectionConjecture
