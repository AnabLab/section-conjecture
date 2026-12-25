import SectionConjecture.AbelianVarieties.GoodReductionGalois
import SectionConjecture.AbelianVarieties.ReductionKernel
import SectionConjecture.Foundations.ChartHenselLift
import SectionConjecture.Foundations.MvFormalGroup
import SectionConjecture.Foundations.MvPowerSeriesLocal
import SectionConjecture.PartI.UnramifiedArc.Integers
import Mathlib.RingTheory.Henselian
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
import OAI.NumberTheory.Transcendence.Modularity.LLC.BBranch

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
* `GoodModel.chartCoord`: the coordinates `x ↦ (x(z_i) - 0(z_i))_i` for functions `z_i` of an
  étale chart of `𝒜 → Spec O` at the origin of the special fibre.
* `GoodModel.nonempty_henselCoordinates`: a good model has coordinates (the geometric part), the
  chart coordinates.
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

/-! ### Coordinates from an étale chart at the origin -/

section Chart

open AlgebraicGeometry CategoryTheory

/-- The `R`-point of the scheme underlying `𝒜` given by a point of `𝒜` over `R`. -/
def _root_.SAV.AbVar.GoodModel.toPt {R : Type} [CommRing R] {f : O →+* R} (P : 𝒜.PointOf f) :
    𝒜.sch.left.pt R :=
  ⟨(Additive.toMul P).left⟩

theorem _root_.SAV.AbVar.GoodModel.toPt_pointMap {R R' : Type} [CommRing R] [CommRing R']
    {f : O →+* R} {f' : O →+* R'} (φ : R →+* R') (h : φ.comp f = f') (P : 𝒜.PointOf f) :
    𝒜.toPt (𝒜.pointMap φ h P) = (𝒜.toPt P).map φ :=
  rfl

theorem _root_.SAV.AbVar.GoodModel.toPt_injective {R : Type} [CommRing R] (f : O →+* R) :
    Function.Injective (𝒜.toPt (f := f)) := fun _ _ h =>
  Additive.toMul.injective (Over.OverMorphism.ext (congrArg Scheme.pt.hom h))

/-- A point of `𝒜` over `R` lies over the point `f` of `Spec O`. -/
theorem _root_.SAV.AbVar.GoodModel.pt_toPt {R : Type} [CommRing R] {f : O →+* R}
    (P : 𝒜.PointOf f) : 𝒜.sch.hom.pt (𝒜.toPt P) = Sp.pt f :=
  Scheme.pt.ext (Over.w (Additive.toMul P))

/-- The point of `𝒜` over `R` given by an `R`-point of the scheme underlying `𝒜` that lies over
the point `f` of `Spec O`. -/
def _root_.SAV.AbVar.GoodModel.ofPt {R : Type} [CommRing R] {f : O →+* R}
    (b : 𝒜.sch.left.pt R) (hb : 𝒜.sch.hom.pt b = Sp.pt f) : 𝒜.PointOf f :=
  Additive.ofMul (Over.homMk b.hom (congrArg Scheme.pt.hom hb))

/-- The `O`-point of the scheme underlying `𝒜` given by the unit section. -/
def _root_.SAV.AbVar.GoodModel.unitPt : 𝒜.sch.left.pt O :=
  ⟨ReductionKernel.unitSection 𝒜⟩

theorem _root_.SAV.AbVar.GoodModel.toPt_zero {R : Type} [CommRing R] (f : O →+* R) :
    𝒜.toPt (0 : 𝒜.PointOf f) = 𝒜.unitPt.map f :=
  Scheme.pt.ext (ReductionKernel.zero_left 𝒜 f)

/-- A point that reduces to zero has the reduction of the zero point. -/
theorem _root_.SAV.AbVar.GoodModel.toPt_map_residue {R : Type} [CommRing R] [IsLocalRing R]
    {f : O →+* R} {P : 𝒜.PointOf f} (hP : P ∈ 𝒜.formalKernel f) :
    (𝒜.toPt P).map (residue R) = 𝒜.toPt (0 : 𝒜.PointOf ((residue R).comp f)) := by
  have hP' : 𝒜.pointMap (residue R) rfl P = 0 := hP
  rw [← 𝒜.toPt_pointMap (residue R) rfl, hP']

/-- A point that reduces to zero is supported at the origin of the special fibre. -/
theorem _root_.SAV.AbVar.GoodModel.support_toPt {R : Type} [CommRing R] [IsLocalRing R]
    {f : O →+* R} [IsLocalHom f] {P : 𝒜.PointOf f} (hP : P ∈ 𝒜.formalKernel f) :
    (𝒜.toPt P).support = 𝒜.unitPt.support := by
  rw [← Scheme.pt.support_map _ (residue R), 𝒜.toPt_map_residue hP, 𝒜.toPt_zero,
    Scheme.pt.support_map]

theorem _root_.SAV.AbVar.GoodModel.residue_eval_toPt {R : Type} [CommRing R] [IsLocalRing R]
    {f : O →+* R} {P : 𝒜.PointOf f} (hP : P ∈ 𝒜.formalKernel f) (s : 𝒜.sch.left.Raw) :
    residue R ((𝒜.toPt P).eval s) =
      (𝒜.toPt (0 : 𝒜.PointOf ((residue R).comp f))).eval s := by
  rw [← Scheme.pt.eval_map, 𝒜.toPt_map_residue hP]

/-- **Chart coordinates**: for functions `z_1, …, z_n` on `𝒜`, the coordinates
`x ↦ (x(z_i) - 0(z_i))_i` of the points `x` of `𝒜` over a local `O`-algebra `R` that reduce to
zero. They lie in `𝔪_R`, since `x` and `0` have the same reduction (Lemma 2.2, `intnorms.tex`,
lines 104–111). -/
def _root_.SAV.AbVar.GoodModel.chartCoord {n : ℕ} (z : Fin n → 𝒜.sch.left.Raw) {R : Type}
    [CommRing R] [IsLocalRing R] (f : O →+* R) (P : 𝒜.formalKernel f) :
    Fin n → maximalIdeal R := fun i =>
  ⟨(𝒜.toPt (P : 𝒜.PointOf f)).eval (z i) - (𝒜.toPt (0 : 𝒜.PointOf f)).eval (z i), by
    rw [← residue_eq_zero_iff, map_sub, 𝒜.residue_eval_toPt P.2,
      𝒜.residue_eval_toPt (zero_mem _), sub_self]⟩

theorem _root_.SAV.AbVar.GoodModel.chartCoord_zero {n : ℕ} (z : Fin n → 𝒜.sch.left.Raw)
    {R : Type} [CommRing R] [IsLocalRing R] (f : O →+* R) : 𝒜.chartCoord z f 0 = 0 := by
  funext i
  exact Subtype.ext (sub_self _)

/-- Chart coordinates are natural in local maps. -/
theorem _root_.SAV.AbVar.GoodModel.chartCoord_map {n : ℕ} (z : Fin n → 𝒜.sch.left.Raw)
    {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (f : O →+* R)
    (f' : O →+* R') (φ : R →+* R') [IsLocalHom φ] (h : φ.comp f = f') (P : 𝒜.formalKernel f)
    (i : Fin n) :
    (𝒜.chartCoord z f' (𝒜.formalKernelMap φ h P) i : R') = φ (𝒜.chartCoord z f P i) := by
  change (𝒜.toPt (𝒜.pointMap φ h P)).eval (z i) - (𝒜.toPt (0 : 𝒜.PointOf f')).eval (z i) =
    φ ((𝒜.toPt (P : 𝒜.PointOf f)).eval (z i) - (𝒜.toPt (0 : 𝒜.PointOf f)).eval (z i))
  rw [← map_zero (𝒜.pointMap φ h), 𝒜.toPt_pointMap, 𝒜.toPt_pointMap, Scheme.pt.eval_map,
    Scheme.pt.eval_map, map_sub]

/-- Chart coordinates of an étale chart at the origin are injective: openai/math's
`Chart.ext_local`. -/
theorem _root_.SAV.AbVar.GoodModel.chartCoord_injective {n : ℕ} {z : Fin n → 𝒜.sch.left.Raw}
    (hc : 𝒜.sch.hom.Chart 𝒜.unitPt.support (fun i => z i 𝒜.unitPt.support)) {R : Type}
    [CommRing R] [IsLocalRing R] (f : O →+* R) [IsLocalHom f] :
    Function.Injective (𝒜.chartCoord z f) := by
  intro P Q hPQ
  apply Subtype.ext
  apply 𝒜.toPt_injective f
  refine Scheme.Hom.Chart.ext_local z hc (p := residue R) (𝒜.support_toPt P.2) ?_ ?_ ?_
  · rw [𝒜.toPt_map_residue P.2, 𝒜.toPt_map_residue Q.2]
  · rw [𝒜.pt_toPt, 𝒜.pt_toPt]
  · intro i
    exact sub_left_injective (congrArg Subtype.val (congrFun hPQ i))

/-- Chart coordinates of an étale chart at the origin are surjective over a Henselian local
`O`-algebra: the zero point over the residue field lifts with prescribed coordinates
(`chart_exists_lift_henselian`). -/
theorem _root_.SAV.AbVar.GoodModel.chartCoord_surjective {n : ℕ}
    {z : Fin n → 𝒜.sch.left.Raw} (hz : ∀ i, 𝒜.sch.left.RegAt 𝒜.unitPt.support (z i))
    (hc : 𝒜.sch.hom.Chart 𝒜.unitPt.support (fun i => z i 𝒜.unitPt.support)) {R : Type}
    [CommRing R] [HenselianLocalRing R] (f : O →+* R) [IsLocalHom f] :
    Function.Surjective (𝒜.chartCoord z f) := by
  intro t
  have ha : (𝒜.toPt (0 : 𝒜.PointOf ((residue R).comp f))).support = 𝒜.unitPt.support := by
    rw [𝒜.toPt_zero, Scheme.pt.support_map]
  have hr : 𝒜.sch.hom.pt (𝒜.toPt (0 : 𝒜.PointOf ((residue R).comp f))) =
      (Sp.pt f).map (residue R) := by
    rw [𝒜.pt_toPt, Sp.pt_map]
  obtain ⟨b, hb, hbf, hbz⟩ := chart_exists_lift_henselian z hz hc residue_surjective ha hr
    (fun i => (t i : R) + (𝒜.toPt (0 : 𝒜.PointOf f)).eval (z i)) (fun i => by
      rw [map_add, (residue_eq_zero_iff _).mpr (t i).2, zero_add,
        𝒜.residue_eval_toPt (zero_mem _)])
  have hP : 𝒜.ofPt b hbf ∈ 𝒜.formalKernel f := by
    change 𝒜.pointMap (residue R) rfl (𝒜.ofPt b hbf) = 0
    apply 𝒜.toPt_injective
    rw [𝒜.toPt_pointMap]
    exact hb
  refine ⟨⟨_, hP⟩, funext fun i => Subtype.ext ?_⟩
  change b.eval (z i) - _ = _
  rw [hbz, add_sub_cancel_right]

/-- **A good model has coordinates near the origin** (Lemma 2.2, `intnorms.tex`,
lines 104–111): "integral formal coordinates of the good model". This holds over any valuation
subring `O`.

The origin `x₀` of the special fibre is a smooth point of `𝒜 → Spec O`, so it has an étale
chart: functions `z_1, …, z_g` regular at `x₀` with `Chart` (openai/math's
`Scheme.Hom.SmoothAt.exists_chart_raw`). A point `x` over a local `R` that reduces to zero is
supported at `x₀`, so it can be evaluated at the `z_i`, and the coordinates are
`(x(z_i) - 0(z_i))_i` (`chartCoord`). Injectivity is openai/math's `Chart.ext_local`, and
surjectivity over a Henselian `R` is `chart_exists_lift_henselian`. -/
theorem _root_.SAV.AbVar.GoodModel.nonempty_henselCoordinates :
    Nonempty 𝒜.HenselCoordinates := by
  obtain ⟨z, hz, hc⟩ := (Scheme.Hom.smoothAt 𝒜.sch.hom 𝒜.unitPt.support).exists_chart_raw
  exact ⟨{
    dim := 𝒜.sch.hom.rdim 𝒜.unitPt.support
    coord := fun f => Equiv.ofBijective (𝒜.chartCoord z f)
      ⟨𝒜.chartCoord_injective hc f, 𝒜.chartCoord_surjective hz hc f⟩
    coord_zero := fun f => 𝒜.chartCoord_zero z f
    coord_map := fun f _ f' _ φ _ h x i => 𝒜.chartCoord_map z f f' φ h x i }⟩

end Chart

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

/-! ### The formal group law of given coordinates -/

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

/-- A power series ring in finitely many variables over a Henselian local ring is Henselian:
openai/math's `PowerSeries.henselian`, one variable at a time through Mathlib's
`MvPowerSeries.finSuccEquiv`. -/
instance henselianLocalRing_mvPowerSeries {σ R : Type*} [Finite σ] [CommRing R]
    [HenselianLocalRing R] : HenselianLocalRing (MvPowerSeries σ R) := by
  have hfin : ∀ n, HenselianLocalRing (MvPowerSeries (Fin n) R) := by
    intro n
    induction n with
    | zero =>
      exact henselianLocalRing_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).symm.toRingEquiv
    | succ n ih =>
      have : HenselianLocalRing (PowerSeries (MvPowerSeries (Fin n) R)) := PowerSeries.henselian
      exact henselianLocalRing_of_ringEquiv (MvPowerSeries.finSuccEquiv R n).symm.toRingEquiv
  have := Fintype.ofFinite σ
  have := hfin (Fintype.card σ)
  exact henselianLocalRing_of_ringEquiv
    (MvPowerSeries.renameEquiv R (Fintype.equivFin σ)).symm.toRingEquiv

section FormalLaw

variable {𝒜} [HenselianLocalRing O] (χ : 𝒜.HenselCoordinates)

/-- The point over `O[[Y]]` that reduces to zero and has coordinates `Y_{v i}`. -/
def _root_.SAV.AbVar.GoodModel.HenselCoordinates.univPoint {σ : Type} [Finite σ]
    (v : Fin χ.dim → σ) : 𝒜.formalKernel (MvPowerSeries.C (σ := σ) (R := O)) :=
  (χ.coord MvPowerSeries.C).symm fun i =>
    ⟨MvPowerSeries.X (v i), OAI.NumberTheory.Transcendence.Modularity.CNL.X_mem _⟩

/-- The coordinates of `univPoint v` are the variables `Y_{v i}`. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.coord_univPoint {σ : Type} [Finite σ]
    (v : Fin χ.dim → σ) (i : Fin χ.dim) :
    (χ.coord MvPowerSeries.C (χ.univPoint v) i : MvPowerSeries σ O) = MvPowerSeries.X (v i) := by
  simp [SAV.AbVar.GoodModel.HenselCoordinates.univPoint]

/-- **The formal group law of `χ`** (Lemma 2.2, `intnorms.tex`, lines 104–111): the coordinates
of the sum of the points with coordinates `X` and `Y` over `O[[X, Y]]`. -/
def _root_.SAV.AbVar.GoodModel.HenselCoordinates.lawSeries (j : Fin χ.dim) :
    MvPowerSeries (Fin 2 × Fin χ.dim) O :=
  χ.coord MvPowerSeries.C (χ.univPoint (fun i => ((0 : Fin 2), i)) +
    χ.univPoint (fun i => ((1 : Fin 2), i))) j

/-- A local map `φ : O[[Y]] → R` sends the point with coordinates `Y_{v i}` to the point whose
coordinates are the images of the `Y_{v i}`. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.formalKernelMap_univPoint {σ : Type}
    [Finite σ] (v : Fin χ.dim → σ) {R : Type} [CommRing R] [HenselianLocalRing R]
    (f : O →+* R) [IsLocalHom f] (φ : MvPowerSeries σ O →+* R) [IsLocalHom φ]
    (h : φ.comp MvPowerSeries.C = f) (x : 𝒜.formalKernel f)
    (hx : ∀ i, φ (MvPowerSeries.X (v i)) = χ.coord f x i) :
    𝒜.formalKernelMap φ h (χ.univPoint v) = x := by
  apply (χ.coord f).injective
  funext i
  apply Subtype.ext
  rw [χ.coord_map MvPowerSeries.C f φ h, χ.coord_univPoint, hx]

/-- **The law computes the sum** (`FormalCoordinates.coord_add` for `χ.lawSeries`). A map
`φ : O[[X, Y]] → R` sending `X` and `Y` to the coordinates of `x` and `y` is local
(`isLocalHom_of_map_X`); it maps the two universal points to `x` and `y`, so their sum to
`x + y`. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.coord_add_eq {R : Type} [CommRing R]
    [HenselianLocalRing R] (f : O →+* R) [IsLocalHom f] (x y : 𝒜.formalKernel f)
    (φ : MvPowerSeries (Fin 2 × Fin χ.dim) O →+* R) (hC : φ.comp MvPowerSeries.C = f)
    (hX : ∀ i, φ (MvPowerSeries.X (0, i)) = χ.coord f x i)
    (hY : ∀ i, φ (MvPowerSeries.X (1, i)) = χ.coord f y i) (j : Fin χ.dim) :
    (χ.coord f (x + y) j : R) = φ (χ.lawSeries j) := by
  have : IsLocalHom φ := isLocalHom_of_map_X φ (by rw [hC]; infer_instance) (by
    rintro ⟨a, i⟩
    fin_cases a
    · have := (χ.coord f x i).2
      rw [← hX i] at this
      exact this
    · have := (χ.coord f y i).2
      rw [← hY i] at this
      exact this)
  rw [← χ.formalKernelMap_univPoint (fun i => ((0 : Fin 2), i)) f φ hC x hX,
    ← χ.formalKernelMap_univPoint (fun i => ((1 : Fin 2), i)) f φ hC y hY, ← map_add,
    χ.coord_map MvPowerSeries.C f φ hC]
  rfl

/-- The law has no constant term: `0 + 0 = 0`, read through `X, Y ↦ 0`. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.constantCoeff_lawSeries (j : Fin χ.dim) :
    MvPowerSeries.constantCoeff (χ.lawSeries j) = 0 := by
  have h := χ.coord_add_eq (RingHom.id O) 0 0 MvPowerSeries.constantCoeff
    (RingHom.ext fun r => by simp)
    (fun i => by simp [χ.coord_zero]) (fun i => by simp [χ.coord_zero]) j
  rw [add_zero, χ.coord_zero] at h
  exact h.symm

/-- Substituting tuples without constant term into the law gives the coordinates of the sum. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.coord_add_eq_subst₂ {σ : Type} [Finite σ]
    (x y : 𝒜.formalKernel (MvPowerSeries.C (σ := σ) (R := O)))
    (hx : ∀ i, MvPowerSeries.constantCoeff (χ.coord MvPowerSeries.C x i : MvPowerSeries σ O) = 0)
    (hy : ∀ i, MvPowerSeries.constantCoeff (χ.coord MvPowerSeries.C y i : MvPowerSeries σ O) = 0)
    (j : Fin χ.dim) :
    (χ.coord MvPowerSeries.C (x + y) j : MvPowerSeries σ O) =
      MvFormalGroup.subst₂ (χ.lawSeries j)
        (fun i => (χ.coord MvPowerSeries.C x i : MvPowerSeries σ O))
        (fun i => (χ.coord MvPowerSeries.C y i : MvPowerSeries σ O)) := by
  let a : Fin 2 × Fin χ.dim → MvPowerSeries σ O := fun s =>
    ![fun i => (χ.coord MvPowerSeries.C x i : MvPowerSeries σ O),
      fun i => (χ.coord MvPowerSeries.C y i : MvPowerSeries σ O)] s.1 s.2
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero (by
    rintro ⟨b, i⟩
    fin_cases b
    · exact hx i
    · exact hy i)
  have h := χ.coord_add_eq MvPowerSeries.C x y (MvPowerSeries.substAlgHom ha).toRingHom
    (MvPowerSeries.substAlgHom ha).comp_algebraMap
    (fun i => by
      change MvPowerSeries.substAlgHom ha _ = _
      rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X ha]
      rfl)
    (fun i => by
      change MvPowerSeries.substAlgHom ha _ = _
      rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X ha]
      rfl) j
  rw [h]
  change MvPowerSeries.substAlgHom ha _ = _
  rw [MvPowerSeries.coe_substAlgHom]
  rfl

/-- Substituting tuples without constant term into the law gives series without constant
term. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.constantCoeff_subst₂_lawSeries {τ : Type*}
    {a b : Fin χ.dim → MvPowerSeries τ O} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) (j : Fin χ.dim) :
    MvPowerSeries.constantCoeff (MvFormalGroup.subst₂ (χ.lawSeries j) a b) = 0 := by
  have h : ∀ s : Fin 2 × Fin χ.dim, MvPowerSeries.constantCoeff (![a, b] s.1 s.2) = 0 := by
    rintro ⟨s, i⟩
    fin_cases s
    · exact ha i
    · exact hb i
  exact MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_of_constantCoeff_zero h)
    h (χ.constantCoeff_lawSeries j)

/-- The linear terms of the law, from `x + y = v` over `O[[Y]]` with one of `x`, `y` zero, read
through `killCompl`, which keeps one of `X`, `Y` and sends the other to zero. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.coeff_single_lawSeries_aux (a : Fin 2)
    (j i : Fin χ.dim) (x y : 𝒜.formalKernel (MvPowerSeries.C (σ := Fin χ.dim) (R := O)))
    (hxy : x + y = χ.univPoint id)
    (hx : ∀ i, (χ.coord MvPowerSeries.C x i : MvPowerSeries (Fin χ.dim) O) =
      if a = 0 then MvPowerSeries.X i else 0)
    (hy : ∀ i, (χ.coord MvPowerSeries.C y i : MvPowerSeries (Fin χ.dim) O) =
      if a = 1 then MvPowerSeries.X i else 0) :
    MvPowerSeries.coeff (Finsupp.single (a, i) 1) (χ.lawSeries j) = if i = j then 1 else 0 := by
  classical
  let e : Fin χ.dim ↪ Fin 2 × Fin χ.dim := ⟨fun i => (a, i), fun _ _ h => (Prod.ext_iff.1 h).2⟩
  have hk : ∀ b i, MvPowerSeries.killCompl (R := O) e (MvPowerSeries.X (b, i)) =
      if a = b then MvPowerSeries.X i else 0 := by
    intro b i
    split_ifs with hb
    · subst hb
      exact MvPowerSeries.killCompl_X (e := e) i
    · refine MvPowerSeries.killCompl_X_eq_zero ?_
      rintro ⟨i', hi'⟩
      exact hb (Prod.ext_iff.1 hi').1
  have h := χ.coord_add_eq MvPowerSeries.C x y (MvPowerSeries.killCompl (R := O) e).toRingHom
    (MvPowerSeries.killCompl (R := O) e).comp_algebraMap
    (fun i => by
      change MvPowerSeries.killCompl e _ = _
      rw [hk, hx])
    (fun i => by
      change MvPowerSeries.killCompl e _ = _
      rw [hk, hy]) j
  rw [hxy, χ.coord_univPoint] at h
  have h' := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  change _ = MvPowerSeries.coeff _ (MvPowerSeries.killCompl e _) at h'
  rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_single, MvPowerSeries.coeff_X,
    show e i = (a, i) from rfl] at h'
  rw [← h']
  simp [Finsupp.single_left_inj]

/-- The linear part of the law is `X + Y`: `x + 0 = x` and `0 + y = y`. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.coeff_single_lawSeries (j : Fin χ.dim)
    (a : Fin 2) (i : Fin χ.dim) :
    MvPowerSeries.coeff (Finsupp.single (a, i) 1) (χ.lawSeries j) = if i = j then 1 else 0 := by
  fin_cases a
  · exact χ.coeff_single_lawSeries_aux 0 j i (χ.univPoint id) 0 (add_zero _)
      (fun i => by simp [χ.coord_univPoint]) (fun i => by simp [χ.coord_zero])
  · exact χ.coeff_single_lawSeries_aux 1 j i 0 (χ.univPoint id) (zero_add _)
      (fun i => by simp [χ.coord_zero]) (fun i => by simp [χ.coord_univPoint])

/-- The law is commutative, since `𝒜` is: `y + x = x + y` over `O[[X, Y]]`. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.lawSeries_comm (j : Fin χ.dim) :
    MvFormalGroup.subst₂ (χ.lawSeries j) (fun i => MvPowerSeries.X (R := O) ((1 : Fin 2), i))
      (fun i => MvPowerSeries.X (R := O) ((0 : Fin 2), i)) = χ.lawSeries j := by
  have h := χ.coord_add_eq_subst₂ (χ.univPoint fun i => ((1 : Fin 2), i))
    (χ.univPoint fun i => ((0 : Fin 2), i)) (fun i => by simp [χ.coord_univPoint])
    (fun i => by simp [χ.coord_univPoint]) j
  simp only [χ.coord_univPoint] at h
  rw [← h, add_comm]
  rfl

/-- The law is associative, since `𝒜` is: `(x + y) + z = x + (y + z)` over `O[[X, Y, Z]]`. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.assoc_lawSeries (j : Fin χ.dim) :
    MvFormalGroup.subst₂ (χ.lawSeries j)
        (fun i => MvFormalGroup.subst₂ (χ.lawSeries i)
          (fun i => MvPowerSeries.X (R := O) ((0 : Fin 3), i))
          (fun i => MvPowerSeries.X (R := O) ((1 : Fin 3), i)))
        (fun i => MvPowerSeries.X (R := O) ((2 : Fin 3), i)) =
      MvFormalGroup.subst₂ (χ.lawSeries j) (fun i => MvPowerSeries.X (R := O) ((0 : Fin 3), i))
        (fun i => MvFormalGroup.subst₂ (χ.lawSeries i)
          (fun i => MvPowerSeries.X (R := O) ((1 : Fin 3), i))
          (fun i => MvPowerSeries.X (R := O) ((2 : Fin 3), i))) := by
  let w : Fin 3 → 𝒜.formalKernel (MvPowerSeries.C (σ := Fin 3 × Fin χ.dim) (R := O)) :=
    fun b => χ.univPoint fun i => (b, i)
  have hw : ∀ b i, (χ.coord MvPowerSeries.C (w b) i : MvPowerSeries (Fin 3 × Fin χ.dim) O) =
      MvPowerSeries.X (b, i) := fun b i => χ.coord_univPoint _ i
  have hw0 : ∀ b i, MvPowerSeries.constantCoeff
      (χ.coord MvPowerSeries.C (w b) i : MvPowerSeries (Fin 3 × Fin χ.dim) O) = 0 := by
    intro b i
    rw [hw]
    exact MvPowerSeries.constantCoeff_X _
  have h01 : ∀ i, (χ.coord MvPowerSeries.C (w 0 + w 1) i :
      MvPowerSeries (Fin 3 × Fin χ.dim) O) = MvFormalGroup.subst₂ (χ.lawSeries i)
        (fun i => MvPowerSeries.X ((0 : Fin 3), i))
        (fun i => MvPowerSeries.X ((1 : Fin 3), i)) := by
    intro i
    rw [χ.coord_add_eq_subst₂ _ _ (hw0 0) (hw0 1)]
    simp only [hw]
  have h12 : ∀ i, (χ.coord MvPowerSeries.C (w 1 + w 2) i :
      MvPowerSeries (Fin 3 × Fin χ.dim) O) = MvFormalGroup.subst₂ (χ.lawSeries i)
        (fun i => MvPowerSeries.X ((1 : Fin 3), i))
        (fun i => MvPowerSeries.X ((2 : Fin 3), i)) := by
    intro i
    rw [χ.coord_add_eq_subst₂ _ _ (hw0 1) (hw0 2)]
    simp only [hw]
  have hX0 : ∀ (b : Fin 3) (i : Fin χ.dim), MvPowerSeries.constantCoeff
      (MvPowerSeries.X (R := O) (b, i)) = 0 := fun b i => MvPowerSeries.constantCoeff_X _
  have hL := χ.coord_add_eq_subst₂ (w 0 + w 1) (w 2)
    (fun i => by rw [h01]; exact χ.constantCoeff_subst₂_lawSeries (hX0 0) (hX0 1) i) (hw0 2) j
  have hR := χ.coord_add_eq_subst₂ (w 0) (w 1 + w 2) (hw0 0)
    (fun i => by rw [h12]; exact χ.constantCoeff_subst₂_lawSeries (hX0 1) (hX0 2) i) j
  simp only [h01, h12, hw] at hL hR
  rw [← hL, ← hR, add_assoc]

/-- The formal group law of `χ`, with its axioms. -/
def _root_.SAV.AbVar.GoodModel.HenselCoordinates.law : MvFormalGroup O χ.dim where
  law := χ.lawSeries
  constantCoeff_law := χ.constantCoeff_lawSeries
  coeff_law_single := χ.coeff_single_lawSeries
  assoc := χ.assoc_lawSeries

end FormalLaw

/-- **The formal group law in given coordinates** (Lemma 2.2, `intnorms.tex`, lines 104–111).
If `O` is Henselian, coordinates `χ` on the good model come with a formal group law: there are
formal coordinates.

Proof (`HenselCoordinates.law`, `HenselCoordinates.coord_add_eq`). `O[[X, Y]]` in `2g`
variables is Henselian (`henselianLocalRing_mvPowerSeries`), and its structure map is local.
Let `x` and `y` be the points with coordinates `X` and `Y` over it, and let the law be the
coordinates of `x + y`. A map `φ : O[[X, Y]] → R` as in `coord_add` is local
(`isLocalHom_of_map_X`), since every non-unit of `O[[X, Y]]` is `c + ∑ X_i u_i + ∑ Y_i v_i`
with `c ∈ 𝔪_O`. By `coord_map` and injectivity of `coord`, `φ` maps
`x` and `y` to the given points, and so `x + y` to their sum: this is `coord_add`. The axioms of
the law follow from `coord_add` along substitution maps out of `O[[X, Y]]`: `x + 0 = x` and
`0 + y = y` give the zero constant term and the linear terms, and associativity and
commutativity of `𝒜`, over `O[[X, Y, Z]]`, give `assoc` and `law_comm`. -/
theorem _root_.SAV.AbVar.GoodModel.HenselCoordinates.nonempty_formalCoordinates
    [HenselianLocalRing O] (χ : 𝒜.HenselCoordinates) : Nonempty 𝒜.FormalCoordinates :=
  ⟨{ dim := χ.dim
     coord := χ.coord
     coord_zero := χ.coord_zero
     coord_map := χ.coord_map
     law := χ.law
     law_comm := χ.lawSeries_comm
     coord_add := χ.coord_add_eq }⟩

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
