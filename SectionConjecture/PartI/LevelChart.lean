import SectionConjecture.PartI.TowerSpace
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.PartI.AbelianCovers
import SectionConjecture.PartI.LevelChart.Extend
import SectionConjecture.PartI.LevelChart.Dimension

/-!
# The cover space at a level, over a chart of `𝒳` (draft Theorem 7.5, `thm:cutoff`)

In the proof of Theorem 7.5 (layerfinite.tex l.228–247) one works, for an irreducible locus `V`
of `𝒳 = ∏_ι X^ι` and a level `b`, on the product `𝒴_b = ∏_ι C_b^ι` of the conjugate covers, with
its finite map to `𝒳` and the product `f` of the conjugate maps `f_b : C_b → F_b` into
`B = (Res_{E/ℚ} F_b)_{ℚ̄} = ∏_ι F_b^ι`. Here we define the part of `𝒴_b` over a chart of
`TowerSpace` and its map to `B`.

* `levelFixedField U`: the function field of the cover cut out by an open subgroup `U` of `π₁(X)`,
  the fixed field of its preimage in `Gal(Ω/F)`;
* `levelChart U b`: its chart over the chart `geomChart K F b` of `X_{K̄}`, the integral closure
  of `geomChart K F b` in `K̄ · levelFixedField U`;
* `LevelChartRing U s`: the tensor product over `K̄` of the conjugate charts, as `ChartRing` is
  for `X`, with `levelChartMap U s : ChartRing K F E s → LevelChartRing U s`;
* `levelProj U s`: the map `Spec (LevelChartRing U s) → TowerSpace K F E`;
* `levelMap`: the map `Spec (LevelChartRing U s) → B` given by points of `F_b` over the two
  charts `levelChart U b`, through `B(R) = F_b(E ⊗_ℚ R) = ∏_σ F_b(R)` (`Restriction.pointEquiv`,
  `splitEquiv`), and `resCoord W σ`: the coordinates of `B(ℚ̄)` under the same identification.

For `U` open, `finite_levelChartMap` gives a finite map of charts. We use this to prove two
facts needed in Theorem 7.5.

* `exists_levelCoord_point` extends a point fixed by the preimage of `U` over the cover charts.
  The argument in `LevelChart.Extend` descends the point to the fraction field, then uses
  properness over the valuation rings at the closed points of the Dedekind chart.
* `exists_dim_closure_levelMap_le` bounds the dimension of the closure of the image in `B` by
  `[E : ℚ]`. The argument in `LevelChart.Dimension` bounds the dimension of the product of the
  conjugate charts by Noether normalization. Finiteness of the cover preserves this bound.
-/

noncomputable section

namespace SectionConjecture.PartI

open IntermediateField

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  {E : IntermediateField ℚ K}

/-! ### Two finiteness criteria for ring maps -/

section FiniteMaps

/-- **A tensor product of finite maps is finite.** Let `φ : ⨂ᵢ Aᵢ → ⨂ᵢ Bᵢ` be a map of finite
tensor products of algebras sending `⨂ᵢ aᵢ` to `⨂ᵢ fᵢ aᵢ`, where each `fᵢ : Aᵢ → Bᵢ` is finite.
Then `φ` is finite: if `Sᵢ` generates `Bᵢ` as an `Aᵢ`-module, the tensors `⨂ᵢ sᵢ` with `sᵢ ∈ Sᵢ`
generate `⨂ᵢ Bᵢ` as a module over `⨂ᵢ Aᵢ`. -/
theorem finite_piTensorProduct_map {R ι : Type*} [CommRing R] [Finite ι] {A B : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i, A i →ₐ[R] B i) (hf : ∀ i, (f i).toRingHom.Finite)
    (φ : PiTensorProduct R A →ₐ[R] PiTensorProduct R B)
    (hφ : ∀ a, φ (PiTensorProduct.tprod R a) = PiTensorProduct.tprod R fun i ↦ f i (a i)) :
    φ.toRingHom.Finite := by
  classical
  have := Fintype.ofFinite ι
  have hgen (i : ι) : ∃ s : Finset (B i), ∀ b : B i, ∃ c : B i → A i,
      ∑ x ∈ s, f i (c x) * x = b := by
    let := (f i).toRingHom.toAlgebra
    have : Module.Finite (A i) (B i) := hf i
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A i) (M := B i)
    refine ⟨s, fun b ↦ ?_⟩
    have hb : b ∈ Submodule.span (A i) (s : Set (B i)) := hs ▸ Submodule.mem_top
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hb
    exact ⟨c, hc⟩
  choose s c hc using hgen
  let := φ.toRingHom.toAlgebra
  let T : Finset (PiTensorProduct R B) := (Fintype.piFinset s).image (PiTensorProduct.tprod R)
  refine ⟨⟨T, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩⟩
  have htprod (b : ∀ i, B i) :
      PiTensorProduct.tprod R b ∈ Submodule.span (PiTensorProduct R A) (T : Set _) := by
    have hb : b = fun i ↦ ∑ x ∈ s i, f i (c i (b i) x) * x := funext fun i ↦ (hc i (b i)).symm
    rw [hb, MultilinearMap.map_sum_finset]
    refine Submodule.sum_mem _ fun t ht ↦ ?_
    have : PiTensorProduct.tprod R (fun i ↦ f i (c i (b i) (t i)) * t i) =
        (PiTensorProduct.tprod R fun i ↦ c i (b i) (t i)) • PiTensorProduct.tprod R t := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, hφ, PiTensorProduct.tprod_mul_tprod]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ ht))
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r b =>
    have : r • PiTensorProduct.tprod R b =
        (algebraMap R (PiTensorProduct R A) r) • PiTensorProduct.tprod R b := by
      rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    rw [this]
    exact Submodule.smul_mem _ _ (htprod b)
  | add x y hx hy => exact add_mem hx hy

/-- Let `A` be a noetherian integrally closed domain with fraction field `K`, and `L/K` a finite
separable extension. A ring map `f : A → C` is finite if `C` embeds into `L` compatibly with `A`
and its image is integral over `A`: then `C` is an `A`-submodule of the integral closure of `A`
in `L`, which is noetherian over `A` (`IsIntegralClosure.isNoetherian`). -/
theorem finite_of_isIntegral_of_injective {A K L C : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [CommRing C] (f : A →+* C) (g : C →+* L)
    (hg : Function.Injective g) (hgf : g.comp f = algebraMap A L)
    (hint : ∀ x, IsIntegral A (g x)) : f.Finite := by
  let := f.toAlgebra
  have := IsIntegralClosure.isNoetherian A K L (integralClosure A L)
  let φ : C →ₗ[A] integralClosure A L :=
    { toFun x := ⟨g x, hint x⟩
      map_add' x y := Subtype.ext (map_add g x y)
      map_smul' a x := Subtype.ext <| by
        change g (f a * x) = a • g x
        rw [map_mul, Algebra.smul_def, ← hgf, RingHom.comp_apply] }
  exact Module.Finite.of_injective φ fun x y h ↦ hg (congrArg Subtype.val h)

end FiniteMaps

section Charts

variable (K F) in
/-- The function field of the cover cut out by a subgroup `U` of `π₁(X)`: the fixed field in `Ω`
of the preimage of `U` in `Gal(Ω/F)`. -/
def levelFixedField (U : Subgroup (Pi1 K F)) : IntermediateField F (Ω F) :=
  fixedField (U.comap (QuotientGroup.mk' (inertiaKernel K F)))

variable (K F) in
/-- The geometric function field `K̄ · levelFixedField U` of the cover. -/
def levelGeom (U : Subgroup (Pi1 K F)) : Subalgebra (Kbar K F) (Ω F) :=
  Algebra.adjoin (Kbar K F) (levelFixedField K F U : Set (Ω F))

variable (K F) in
/-- The chart of the cover over the chart `geomChart K F b` of `X_{K̄}`: the integral closure of
`geomChart K F b` in `K̄ · levelFixedField U`. -/
def levelChart (U : Subgroup (Pi1 K F)) (b : Bool) : Subalgebra (Kbar K F) (Ω F) :=
  (integralClosure (geomChart K F b) (Ω F)).restrictScalars (Kbar K F) ⊓ levelGeom K F U

omit [NumberField K] in
/-- The chart of the curve lies in the chart of the cover. -/
theorem geomChart_le_levelChart (U : Subgroup (Pi1 K F)) (b : Bool) :
    geomChart K F b ≤ levelChart K F U b := by
  intro x hx
  refine ⟨isIntegral_algebraMap (x := (⟨x, hx⟩ : geomChart K F b)), ?_⟩
  refine Algebra.adjoin_le ?_ hx
  rintro _ ⟨a, -, rfl⟩
  refine Algebra.subset_adjoin ?_
  change algebraMap F (Ω F) a ∈ levelFixedField K F U
  exact (levelFixedField K F U).algebraMap_mem a

variable (K F E) in
/-- The chart of the conjugate cover along `ι`: the same ring as `levelChart K F U b`, with the
constants acting through the inverse of `ι.aut`, as in `ConjRing`. -/
def LevelRing (U : Subgroup (Pi1 K F)) (b : Bool) (_ι : Coord K F E) : Type :=
  levelChart K F U b

instance (U : Subgroup (Pi1 K F)) (b : Bool) (ι : Coord K F E) :
    CommRing (LevelRing K F E U b ι) :=
  inferInstanceAs (CommRing (levelChart K F U b))

instance (U : Subgroup (Pi1 K F)) (b : Bool) (ι : Coord K F E) :
    Algebra (Kbar K F) (LevelRing K F E U b ι) :=
  ((algebraMap (Kbar K F) (levelChart K F U b)).comp ι.aut.symm.toRingHom).toAlgebra

variable (K F E) in
/-- The coordinate ring of the cover over the chart `s` of `𝒳`: the tensor product over `K̄` of
the conjugate charts `LevelRing U (s ι) ι`. -/
abbrev LevelChartRing (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) : Type :=
  PiTensorProduct (Kbar K F) fun ι : Coord K F E ↦ LevelRing K F E U (s ι) ι

/-- The inclusion of a conjugate chart of `X` into the corresponding chart of the cover. -/
def conjRingToLevelRing (U : Subgroup (Pi1 K F)) (b : Bool) (ι : Coord K F E) :
    ConjRing K F b ι →ₐ[Kbar K F] LevelRing K F E U b ι where
  toRingHom := (Subalgebra.inclusion (geomChart_le_levelChart U b)).toRingHom
  commutes' _ := rfl

/-- The map of coordinate rings `ChartRing K F E s → LevelChartRing U s`, the tensor product of
the inclusions of the conjugate charts. -/
def levelChartMap (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) :
    ChartRing K F E s →ₐ[Kbar K F] LevelChartRing K F E U s :=
  PiTensorProduct.liftAlgHom
    ((PiTensorProduct.tprod (Kbar K F)).compLinearMap
      fun ι ↦ (conjRingToLevelRing U (s ι) ι).toLinearMap)
    (by simp; rfl)
    (fun x y ↦ by simp; rfl)

variable (K F E) in
/-- **The cover space over a chart** (draft Theorem 7.5): the spectrum of `LevelChartRing U s`. -/
abbrev LevelSpace (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) : Type :=
  PrimeSpectrum (LevelChartRing K F E U s)

/-- The projection of the cover space to the space of base tuples. -/
def levelProj (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) :
    LevelSpace K F E U s → TowerSpace K F E :=
  fun y ↦ chartPoint s (PrimeSpectrum.comap (levelChartMap U s) y)

/-- For `U` open, the function field `levelFixedField U` of the cover is a finite extension of
`F`. The preimage of `U` in `Gal(Ω/F)` is open, hence closed, so it is the fixing subgroup of its
fixed field (`InfiniteGalois.fixingSubgroup_fixedField`). An intermediate field with open fixing
subgroup is finite over `F` (`InfiniteGalois.isOpen_iff_finite`). -/
theorem finiteDimensional_levelFixedField {U : Subgroup (Pi1 K F)}
    (hU : IsOpen (U : Set (Pi1 K F))) : FiniteDimensional F (levelFixedField K F U) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let H := U.comap (QuotientGroup.mk' (inertiaKernel K F))
  have hH : IsOpen (H : Set Gal(Ω F / F)) := hU.preimage QuotientGroup.continuous_mk
  rw [← InfiniteGalois.isOpen_iff_finite]
  change IsOpen ((fixedField H).fixingSubgroup : Set Gal(Ω F / F))
  rwa [InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩]

/-- For `U` open, the chart `levelChart K F U b` of the cover is a finite module over the chart
`geomChart K F b` of the curve. Adjoining `levelFixedField U` to the fraction field `K̄ · F` of
the Dedekind domain `geomChart K F b` gives a finite extension `L`, separable in characteristic
zero, which contains `levelGeom U`. The elements of `levelChart K F U b` are integral over
`geomChart K F b`, so `finite_of_isIntegral_of_injective` applies. -/
theorem finite_inclusion_levelChart (hF : IsCurveFunctionField K F) {U : Subgroup (Pi1 K F)}
    (hU : IsOpen (U : Set (Pi1 K F))) (b : Bool) :
    (Subalgebra.inclusion (geomChart_le_levelChart U b)).toRingHom.Finite := by
  let A := geomChart K F b
  let G := geomField K F
  let M := levelFixedField K F U
  have : FiniteDimensional F M := finiteDimensional_levelFixedField hU
  let : Algebra A G := geomChartAlgebra K F b
  have : IsFractionRing A G := geomChart_isFractionRing hF b
  have : IsDedekindDomain A := geomChart_isDedekindDomain hF b
  let i : F →+* G := (algebraMap F (Ω F)).codRestrict G fun x ↦
    (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ G) ⟨x, rfl⟩
  let : Algebra F G := i.toAlgebra
  have : IsScalarTower F G (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero G := charZero_of_injective_algebraMap i.injective
  let L := adjoin G (M : Set (Ω F))
  have : FiniteDimensional G L := Module.rank_lt_aleph0_iff.mp
    ((adjoin_rank_le_of_isAlgebraic_right G M).trans_lt (Module.rank_lt_aleph0 F M))
  let : Algebra A L := ((algebraMap G L).comp (algebraMap A G)).toAlgebra
  have : IsScalarTower A G L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hL (x : Ω F) (hx : x ∈ levelGeom K F U) : x ∈ L := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact subset_adjoin G _ hx
    | algebraMap r =>
      exact L.algebraMap_mem (⟨r, (le_sup_left : (Kbar K F).toSubfield ≤ G) r.2⟩ : G)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let v : L →ₐ[A] Ω F := { L.val.toRingHom with commutes' := fun _ ↦ rfl }
  let g : levelChart K F U b →+* L :=
    (levelChart K F U b).val.toRingHom.codRestrict L fun x ↦ hL x x.2.2
  exact finite_of_isIntegral_of_injective (K := G) _ g
    (fun x y h ↦ Subtype.ext (congrArg (fun z : L ↦ (z : Ω F)) h)) (RingHom.ext fun _ ↦ rfl)
    fun x ↦ (isIntegral_algHom_iff v L.val.injective).mp x.2.1

/-- **The cover chart is finite over the chart** (draft Theorem 7.5, layerfinite.tex l.3–5:
"`𝒴_n = ∏_i C_n^{(i)}` with its finite map to `𝒳`"). For `U` open, `levelFixedField U` is finite
over `F`, so `K̄ · levelFixedField U` is a finite separable extension of the fraction field
`K̄ · F` of the Dedekind domain `geomChart K F b`, and the integral closure `levelChart K F U b`
is a finite module over it (Mathlib's `IsIntegralClosure.finite`). The tensor product of these
finite maps over the coordinates is finite. -/
theorem finite_levelChartMap (hF : IsCurveFunctionField K F) {U : Subgroup (Pi1 K F)}
    (hU : IsOpen (U : Set (Pi1 K F))) (s : Coord K F E → Bool) :
    (levelChartMap U s).toRingHom.Finite :=
  finite_piTensorProduct_map (fun ι ↦ conjRingToLevelRing U (s ι) ι)
    (fun ι ↦ finite_inclusion_levelChart hF hU (s ι)) (levelChartMap U s)
    fun a ↦ by simp [levelChartMap]

/-- The projection of the cover space is continuous. -/
theorem continuous_levelProj (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) :
    Continuous (levelProj (E := E) U s) :=
  (PrimeSpectrum.continuous_comap _).comp (PrimeSpectrum.continuous_comap _)

/-- A chart of the space of base tuples is a closed subspace, as `TowerRing K F E` is the finite
product of the chart rings. -/
theorem isClosedEmbedding_chartPoint (s : Coord K F E → Bool) :
    Topology.IsClosedEmbedding (chartPoint (K := K) (F := F) (E := E) s) :=
  PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ (Function.surjective_eval s)

/-- The projection of the cover space is closed, since the cover chart is finite. -/
theorem isClosedMap_levelProj (hF : IsCurveFunctionField K F) {U : Subgroup (Pi1 K F)}
    (hU : IsOpen (U : Set (Pi1 K F))) (s : Coord K F E → Bool) :
    IsClosedMap (levelProj (E := E) U s) :=
  (isClosedEmbedding_chartPoint s).isClosedMap.comp
    (PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (finite_levelChartMap hF hU s).to_isIntegral)

/-- The fibres of the projection of the cover space are discrete, since the cover chart is
finite. -/
theorem isDiscrete_levelProj_preimage (hF : IsCurveFunctionField K F) {U : Subgroup (Pi1 K F)}
    (hU : IsOpen (U : Set (Pi1 K F))) (s : Coord K F E → Bool) (x : TowerSpace K F E) :
    IsDiscrete (levelProj (E := E) U s ⁻¹' {x}) := by
  let := (levelChartMap (E := E) U s).toRingHom.toAlgebra
  have : Module.Finite (ChartRing K F E s) (LevelChartRing K F E U s) :=
    finite_levelChartMap hF hU s
  by_cases hx : x ∈ Set.range (chartPoint s)
  · obtain ⟨η, rfl⟩ := hx
    refine (Algebra.QuasiFinite.isDiscrete_comap_preimage_singleton
      (R := ChartRing K F E s) (S := LevelChartRing K F E U s) η).mono fun y hy ↦ ?_
    exact (isClosedEmbedding_chartPoint s).injective hy
  · refine Set.Subsingleton.isDiscrete fun y hy ↦ (hx ⟨_, hy⟩).elim

/-- The cover space over a chart is noetherian, since the cover chart is finite over the
noetherian chart. -/
theorem isNoetherianRing_levelChartRing (hF : IsCurveFunctionField K F) {U : Subgroup (Pi1 K F)}
    (hU : IsOpen (U : Set (Pi1 K F))) (s : Coord K F E → Bool) :
    IsNoetherianRing (LevelChartRing K F E U s) := by
  classical
  have : IsNoetherianRing (ChartRing K F E s) := by
    have : ∀ i : Coord K F E, Algebra.FiniteType (Kbar K F) (ConjRing K F (s i) i) :=
      fun i ↦ finiteType_conjRing hF _ i
    exact isNoetherianRing_piTensorProduct (Kbar K F)
      (fun i : Coord K F E ↦ ConjRing K F (s i) i)
  let := (levelChartMap (E := E) U s).toRingHom.toAlgebra
  have : Module.Finite (ChartRing K F E s) (LevelChartRing K F E U s) :=
    finite_levelChartMap hF hU s
  exact Algebra.FiniteType.isNoetherianRing (ChartRing K F E s) _

end Charts

section Deck

variable (K F) in
/-- **The deck transformations of the cover cut out by `U`, over `K̄`**: the elements of
`Gal(Ω/F)` that fix `K̄` pointwise and map `K̄ · levelFixedField U` onto itself. Modulo the elements
fixing `K̄ · levelFixedField U`, this is the deck group of the cover over `X_{K̄}`. -/
def levelDeck (U : Subgroup (Pi1 K F)) : Subgroup Gal(Ω F / F) where
  carrier := {g | (∀ a ∈ Kbar K F, g a = a) ∧
    g '' (levelGeom K F U : Set (Ω F)) = levelGeom K F U}
  mul_mem' {g h} hg hh := by
    refine ⟨fun a ha ↦ by rw [AlgEquiv.mul_apply, hh.1 a ha, hg.1 a ha], ?_⟩
    change (fun a ↦ g (h a)) '' _ = _
    rw [← Set.image_image, hh.2, hg.2]
  one_mem' := ⟨fun _ _ ↦ rfl, Set.image_id' _⟩
  inv_mem' {g} hg := by
    refine ⟨fun a ha ↦ (AlgEquiv.symm_apply_eq g).mpr (hg.1 a ha).symm, ?_⟩
    change g.symm '' _ = _
    conv_lhs => rw [← hg.2]
    rw [Set.image_image]
    simp

omit [NumberField K] in
/-- A deck transformation fixes the charts of `X_{K̄}` pointwise. -/
theorem levelDeck_apply_of_mem_geomChart {U : Subgroup (Pi1 K F)} {g : Gal(Ω F / F)}
    (hg : g ∈ levelDeck K F U) {b : Bool} {a : Ω F} (ha : a ∈ geomChart K F b) : g a = a := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, -, rfl⟩ := hx
    exact g.commutes y
  | algebraMap k => exact hg.1 _ k.2
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

omit [NumberField K] in
/-- A deck transformation maps the chart of the cover into itself. -/
theorem levelDeck_apply_mem {U : Subgroup (Pi1 K F)} {g : Gal(Ω F / F)}
    (hg : g ∈ levelDeck K F U) {b : Bool} {a : Ω F} (ha : a ∈ levelChart K F U b) :
    g a ∈ levelChart K F U b := by
  refine ⟨?_, hg.2 ▸ Set.mem_image_of_mem g ha.2⟩
  let gb : Ω F →ₐ[geomChart K F b] Ω F :=
    { (g : Ω F →+* Ω F) with
      commutes' := fun c ↦ levelDeck_apply_of_mem_geomChart hg c.2 }
  exact IsIntegral.map gb ha.1

/-- A deck transformation as an endomorphism of the conjugate chart `LevelRing U b ι` of the
cover. It is `K̄`-linear for every conjugate structure, since it fixes `K̄`. -/
def levelDeckRing {U : Subgroup (Pi1 K F)} (g : levelDeck K F U) (b : Bool) (ι : Coord K F E) :
    LevelRing K F E U b ι →ₐ[Kbar K F] LevelRing K F E U b ι where
  toRingHom := (g.1 : Ω F →+* Ω F).restrict (levelChart K F U b) (levelChart K F U b)
    fun _ ha ↦ levelDeck_apply_mem g.2 ha
  commutes' k := Subtype.ext (g.2.1 _ (ι.aut.symm k).2)

/-- A family of deck transformations, one for each coordinate, as an endomorphism of the
coordinate ring of the cover space over the chart `s`: the tensor product of the
`levelDeckRing (g ι)`. -/
def levelDeckMap {U : Subgroup (Pi1 K F)} (s : Coord K F E → Bool)
    (g : Coord K F E → levelDeck K F U) :
    LevelChartRing K F E U s →ₐ[Kbar K F] LevelChartRing K F E U s :=
  PiTensorProduct.liftAlgHom
    ((PiTensorProduct.tprod (Kbar K F)).compLinearMap
      fun ι ↦ (levelDeckRing (g ι) (s ι) ι).toLinearMap)
    (by simp; rfl)
    (fun x y ↦ by simp; rfl)

end Deck

section Map

open SAV AV Weil

variable (K F) in
/-- The chart `levelChart K F U b` as a `K`-algebra, through the constants `K ⊆ K̄`, and hence as an
`E`-algebra. The points of `F_b` over it are the maps from the chart of the cover to `F_b`. -/
def LevelCoord (_E : IntermediateField ℚ K) (U : Subgroup (Pi1 K F)) (b : Bool) : Type :=
  levelChart K F U b

instance (U : Subgroup (Pi1 K F)) (b : Bool) : CommRing (LevelCoord K F E U b) :=
  inferInstanceAs (CommRing (levelChart K F U b))

instance (U : Subgroup (Pi1 K F)) (b : Bool) : Algebra K (LevelCoord K F E U b) :=
  ((algebraMap (Kbar K F) (levelChart K F U b)).comp (algebraMap K (Kbar K F))).toAlgebra

/-- The inclusion of the chart of the cover into `Ω`, as an `E`-algebra map. -/
def levelCoordVal (U : Subgroup (Pi1 K F)) (b : Bool) : LevelCoord K F E U b →ₐ[E] Ω F where
  toRingHom := (levelChart K F U b).val.toRingHom
  commutes' a := by
    change ((algebraMap (Kbar K F) (Ω F)) (algebraMap K (Kbar K F) (a : K))) =
      algebraMap K (Ω F) (a : K)
    rfl

/-- An automorphism `σ ∈ Gal(Ω/F)` as an automorphism of `Ω` over `E`. -/
def galAlgHomE (σ : Gal(Ω F / F)) : Ω F →ₐ[E] Ω F where
  toRingHom := (σ : Ω F ≃+* Ω F).toRingHom
  commutes' a := by
    change σ (algebraMap K (Ω F) (a : K)) = algebraMap K (Ω F) (a : K)
    rw [IsScalarTower.algebraMap_apply K F (Ω F), AlgEquiv.commutes]

/-- The subfield of `Ω` generated by the constants and the function field of the cover. -/
private def levelGeomField (U : Subgroup (Pi1 K F)) : Subfield (Ω F) := by
  let S : Subalgebra F (Ω F) :=
    { (levelGeom K F U).toSubring with
      algebraMap_mem' := fun x ↦ Algebra.subset_adjoin ((levelFixedField K F U).algebraMap_mem x) }
  exact (Subalgebra.IsAlgebraic.toIntermediateField
    (S := S) (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x)).toSubfield

/-- The inclusion of the cover chart into its geometric function field. -/
private abbrev levelChartAlgebra (U : Subgroup (Pi1 K F)) (b : Bool) :
    Algebra (levelChart K F U b) (levelGeomField U) :=
  ((levelChart K F U b).val.toRingHom.codRestrict (levelGeomField U).toSubring
    fun x ↦ x.2.2).toAlgebra

/-- The fraction field of the cover chart is the geometric function field of the cover
(draft Theorem 7.5, layerfinite.tex l.231–232). -/
private theorem levelChart_isFractionRing (hF : IsCurveFunctionField K F)
    (U : Subgroup (Pi1 K F)) (b : Bool) :
    letI := levelChartAlgebra U b
    IsFractionRing (levelChart K F U b) (levelGeomField U) := by
  let R := geomChart K F b
  let C := levelChart K F U b
  let G := geomField K F
  let L := levelGeomField U
  let : Algebra R G := geomChartAlgebra K F b
  let : IsFractionRing R G := geomChart_isFractionRing hF b
  let : Algebra R C := (Subalgebra.inclusion (geomChart_le_levelChart U b)).toRingHom.toAlgebra
  let : Algebra C L := levelChartAlgebra U b
  let : Algebra R L := ((algebraMap C L).comp (algebraMap R C)).toAlgebra
  have : IsScalarTower R C L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let i : F →+* G := (algebraMap F (Ω F)).codRestrict G fun x ↦
    (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ G) ⟨x, rfl⟩
  let : Algebra F G := i.toAlgebra
  have : IsScalarTower F G (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic G (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) G
  have : IsScalarTower R G (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic R (Ω F) := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic G (Ω F))
  have : IsScalarTower R L (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic R L :=
    Algebra.IsAlgebraic.tower_bot_of_injective (algebraMap L (Ω F)).injective
  have : IsIntegralClosure C R L := by
    refine ⟨fun x y h ↦ Subtype.ext (congrArg (fun z : L ↦ (z : Ω F)) h), ?_⟩
    intro x
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom R L (Ω F))
      (algebraMap L (Ω F)).injective]
    constructor
    · exact fun hx ↦ ⟨⟨x.val, hx, x.2⟩, rfl⟩
    · rintro ⟨y, hy⟩
      have hy' : (y : Ω F) = (x : Ω F) := congrArg (fun z : L ↦ (z : Ω F)) hy
      change IsIntegral R (x : Ω F)
      exact hy' ▸ y.2.1
  exact IsIntegralClosure.isFractionRing_of_algebraic R C fun x hx ↦
    Subtype.ext (congrArg (fun z : L ↦ (z : Ω F)) hx)

/-- A finite cover chart is Dedekind (draft Theorem 7.5, layerfinite.tex l.231–232). -/
theorem levelChart_isDedekindDomain (hF : IsCurveFunctionField K F)
    {U : Subgroup (Pi1 K F)} (b : Bool)
    (hfinite : (Subalgebra.inclusion (geomChart_le_levelChart U b)).toRingHom.Finite) :
    IsDedekindDomain (levelChart K F U b) := by
  let R := geomChart K F b
  let C := levelChart K F U b
  let L := levelGeomField U
  let : Algebra R C := (Subalgebra.inclusion (geomChart_le_levelChart U b)).toRingHom.toAlgebra
  let : Algebra C L := levelChartAlgebra U b
  let : Algebra R L := ((algebraMap C L).comp (algebraMap R C)).toAlgebra
  have : IsScalarTower R C L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R L (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite R C := hfinite
  have : IsDedekindDomain R := geomChart_isDedekindDomain hF b
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing R C
  have : Ring.DimensionLEOne C := Ring.DimensionLEOne.of_isIntegral R C
  have : IsFractionRing C L := levelChart_isFractionRing hF U b
  have : IsIntegrallyClosed C := (isIntegrallyClosed_iff L).mpr fun {x} hx ↦ by
    have hxR : IsIntegral R x := isIntegral_trans (R := R) x hx
    refine ⟨⟨x.val, ?_, x.2⟩, rfl⟩
    exact hxR.map (IsScalarTower.toAlgHom R L (Ω F))
  exact { }

/-- Elements of the fixed field are fractions of the cover chart
(draft Theorem 7.5, layerfinite.tex l.231–232). -/
theorem exists_fraction_levelChart (hF : IsCurveFunctionField K F)
    {U : Subgroup (Pi1 K F)} (b : Bool) :
    ∀ z ∈ levelFixedField K F U, ∃ a d : levelChart K F U b,
      d ≠ 0 ∧ z * (d : Ω F) = (a : Ω F) := by
  let C := levelChart K F U b
  let L := levelGeomField U
  let : Algebra C L := levelChartAlgebra U b
  have : IsFractionRing C L := levelChart_isFractionRing hF U b
  intro z hz
  let x : L := ⟨z, Algebra.subset_adjoin hz⟩
  obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors C) x
  exact ⟨a, d.val, nonZeroDivisors.ne_zero d.property, congrArg Subtype.val h⟩

/-- **The generic value extends over the cover chart** (draft Theorem 7.5, layerfinite.tex
l.231–232; the maps `f_b : C_b → F_b` are morphisms). Let `U` be open and `g ∈ A(Ω)` a point of an
abelian variety over `E` fixed by the preimage of `U` in `Gal(Ω/F)`. Then `g` comes from a point
over the fixed field `levelFixedField U` (Galois descent for points over fields), hence over the
field `K̄ · levelFixedField U`. Its subring `levelChart K F U b` is a Dedekind domain with that
fraction field, and `A` is proper, so the point extends over it (valuative criterion of
properness; for curves, Hartshorne, *Algebraic Geometry*, I.6.8 and II.4.7). -/
theorem exists_levelCoord_point (hF : IsCurveFunctionField K F) {U : Subgroup (Pi1 K F)}
    (hU : IsOpen (U : Set (Pi1 K F))) (b : Bool) {A : AbVar E} (g : A.Point (Ω F))
    (hg : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → A.map (galAlgHomE σ) g = g) :
    ∃ P : A.Point (LevelCoord K F E U b), A.map (levelCoordVal U b) P = g := by
  have : IsDedekindDomain (LevelCoord K F E U b) :=
    levelChart_isDedekindDomain hF b (finite_inclusion_levelChart hF hU b)
  let i := levelCoordVal (E := E) U b
  have hi : Function.Injective i := fun _ _ h => Subtype.ext h
  let H := U.comap (QuotientGroup.mk' (inertiaKernel K F))
  let s : H → Ω F →ₐ[E] Ω F := fun σ => galAlgHomE σ.val
  have hs : ∀ z, (∀ t, s t z = z) → ∃ a d : LevelCoord K F E U b, d ≠ 0 ∧ z * i d = i a := by
    intro z hz
    exact exists_fraction_levelChart hF (U := U) b z hz
  exact exists_integral_point_of_fixed A i hi s hs g (fun σ => hg σ.val σ.property)

variable (j : AlgebraicClosure ℚ →+* Kbar K F)

/-- The coordinate of `𝒳` matching an embedding `σ : E → ℚ̄`, through `j : ℚ̄ → K̄`. -/
def coordOf (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) : Coord K F E :=
  j.comp σ.toRingHom

/-- `LevelChartRing U s` as an algebra over `ℚ̄`, through `j : ℚ̄ → K̄`. -/
abbrev levelAlgebra (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) :
    Algebra (AlgebraicClosure ℚ) (LevelChartRing K F E U s) :=
  ((algebraMap (Kbar K F) _).comp j).toAlgebra

open Classical in
/-- The coordinate `σ` of the map to `B`: the chart `levelChart U (s ι)` of the coordinate
`ι = coordOf σ` included into `LevelChartRing U s`, as an `E`-algebra map into `Twist σ`. -/
def levelCoordIncl (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool)
    (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) :
    letI := levelAlgebra (E := E) j U s
    LevelCoord K F E U (s (coordOf j σ)) →ₐ[E] Twist σ (LevelChartRing K F E U s) :=
  letI := levelAlgebra (E := E) j U s
  { toRingHom := (PiTensorProduct.singleAlgHom (R := Kbar K F)
      (A := fun ι : Coord K F E ↦ LevelRing K F E U (s ι) ι) (coordOf j σ)).toRingHom
    commutes' := fun a ↦ by
      have h : (algebraMap E (LevelCoord K F E U (s (coordOf j σ))) a :
          LevelRing K F E U (s (coordOf j σ)) (coordOf j σ)) =
          algebraMap (Kbar K F) (LevelRing K F E U (s (coordOf j σ)) (coordOf j σ))
            (j (σ a)) := by
        have hj : j (σ a) = (coordOf j σ) a := rfl
        change (algebraMap (Kbar K F) (levelChart K F U _)
            (algebraMap K (Kbar K F) (a : K)) : levelChart K F U _) =
          algebraMap (Kbar K F) (levelChart K F U _) ((coordOf j σ).aut.symm _)
        rw [hj, ← Coord.aut_apply_embedding (coordOf j σ) a, RingEquiv.symm_apply_apply]
      change (PiTensorProduct.singleAlgHom (R := Kbar K F)
        (A := fun ι : Coord K F E ↦ LevelRing K F E U (s ι) ι) (coordOf j σ))
          (algebraMap E (LevelCoord K F E U (s (coordOf j σ))) a) = _
      rw [h, AlgHom.commutes]
      rfl }

/-- **The map of the cover space to `B`, as a point** (draft Theorem 7.5: "let `f` be the product
of the conjugates of `f_b` on `𝒴_b`"). Given points `P b` of `F` over the two charts of the cover,
the point of `B = (Res_{E/ℚ} F)_{ℚ̄}` over `LevelChartRing U s` whose coordinate `σ` is `P (s ι)`
on the factor `ι = coordOf σ`, through `B(R) = F(E ⊗_ℚ R) = ∏_σ F(Twist σ R)`. -/
def levelPoint (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) {Fb : AbVar E}
    (W : Restriction ℚ E Fb) (P : ∀ b : Bool, Fb.Point (LevelCoord K F E U b)) :
    letI := levelAlgebra (E := E) j U s
    (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (LevelChartRing K F E U s) :=
  letI := levelAlgebra (E := E) j U s
  haveI : IsScalarTower ℚ (AlgebraicClosure ℚ) (LevelChartRing K F E U s) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  ((baseChangePointEquiv W.abVar _).trans <| (W.pointEquiv _).trans <|
    (Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) _)).trans <|
      piRingPointEquiv Fb fun σ : E →ₐ[ℚ] AlgebraicClosure ℚ ↦
        Twist σ (LevelChartRing K F E U s)).symm
    fun σ ↦ Fb.map (levelCoordIncl j U s σ) (P (s (coordOf j σ)))

/-- **The map of the cover space to `B`** (draft Theorem 7.5), the underlying map of
`levelPoint`. -/
def levelMap (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) {Fb : AbVar E}
    (W : Restriction ℚ E Fb) (P : ∀ b : Bool, Fb.Point (LevelCoord K F E U b)) :
    LevelSpace K F E U s → (W.abVar.baseChange (AlgebraicClosure ℚ)).sch.left :=
  fun y ↦ (Additive.toMul (levelPoint j U s W P)).left y

/-- The map of the cover space to `B` is continuous. -/
theorem continuous_levelMap (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) {Fb : AbVar E}
    (W : Restriction ℚ E Fb) (P : ∀ b : Bool, Fb.Point (LevelCoord K F E U b)) :
    Continuous (levelMap j U s W P) :=
  (Additive.toMul (levelPoint j U s W P)).left.continuous

/-- The level chart remains of finite type over `ℚ̄` through the given identification with `K̄`
(draft Theorem 7.5, `layerfinite.tex`, lines 236–237). -/
private theorem finiteType_levelAlgebra (j : AlgebraicClosure ℚ →+* Kbar K F)
    (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool)
    (h : Algebra.FiniteType (Kbar K F) (LevelChartRing K F E U s)) :
    letI := levelAlgebra (E := E) j U s
    Algebra.FiniteType (AlgebraicClosure ℚ) (LevelChartRing K F E U s) := by
  let e := IsAlgClosure.equivOfAlgebraic ℚ K (Kbar K F) (AlgebraicClosure ℚ)
  have hj : Function.Surjective j :=
    (Algebra.IsAlgebraic.algHom_bijective₂ j.toRatAlgHom e.toAlgHom).1.2
  let := levelAlgebra (E := E) j U s
  apply RingHom.finiteType_algebraMap.mp
  change ((algebraMap (Kbar K F) (LevelChartRing K F E U s)).comp j).FiniteType
  exact (RingHom.finiteType_algebraMap.mpr h).comp (RingHom.FiniteType.of_surjective j hj)

/-- **The coordinates of a point of `B = (Res_{L/ℚ} F)_{ℚ̄}`** over a `ℚ̄`-algebra `R`, through
`B(R) = F(L ⊗_ℚ R) = ∏_σ F(Twist σ R)`, the identification by which `levelPoint` is defined. -/
def resPointEquiv {L : Type} [Field L] [NumberField L] {Fb : AbVar L} (W : Restriction ℚ L Fb)
    (R : Type) [CommRing R] [Algebra (AlgebraicClosure ℚ) R] [Algebra ℚ R]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) R] :
    (W.abVar.baseChange (AlgebraicClosure ℚ)).Point R ≃+
      ∀ σ : L →ₐ[ℚ] AlgebraicClosure ℚ, Fb.Point (Twist σ R) :=
  (baseChangePointEquiv W.abVar _).trans <| (W.pointEquiv _).trans <|
    (Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) _)).trans <|
      piRingPointEquiv Fb fun σ ↦ Twist σ R

/-- The coordinate `σ` of a `ℚ̄`-point of `B = (Res_{L/ℚ} F)_{ℚ̄}`: a point of `F` over `ℚ̄`, with
`L` acting through `σ`. -/
def resCoord {L : Type} [Field L] [NumberField L] {Fb : AbVar L} (W : Restriction ℚ L Fb)
    (σ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ) →+
      Fb.Point (Twist σ (AlgebraicClosure ℚ)) :=
  (Pi.evalAddMonoidHom (fun σ ↦ Fb.Point (Twist σ (AlgebraicClosure ℚ))) σ).comp
    (resPointEquiv W (AlgebraicClosure ℚ)).toAddMonoidHom

/-- A `ℚ̄`-point of `B = (Res_{L/ℚ} F)_{ℚ̄}` all of whose coordinates vanish is zero. -/
theorem eq_zero_of_resCoord_eq_zero {L : Type} [Field L] [NumberField L] {Fb : AbVar L}
    (W : Restriction ℚ L Fb)
    {z : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ)}
    (hz : ∀ σ, resCoord W σ z = 0) : z = 0 := by
  apply (resPointEquiv W (AlgebraicClosure ℚ)).injective
  rw [map_zero]
  exact funext hz

/-- **The images of the cover space have dimension at most `[E : ℚ]`** (draft Theorem 7.5,
layerfinite.tex l.236–237: each image has dimension at most the number of coordinates). The ring
`LevelChartRing U s` is a tensor product over `K̄` of `[E : ℚ]` finitely generated domains of
dimension one, so its residue fields have transcendence degree at most `[E : ℚ]` over
`K̄ ≅ ℚ̄`. The map to `B` is over `ℚ̄`, so the residue field of the image point embeds into that of
`y`, and the closure of a point of a scheme of finite type over `ℚ̄` has dimension equal to the
transcendence degree of its residue field. -/
theorem exists_dim_closure_levelMap_le (hF : IsCurveFunctionField K F) {U : Subgroup (Pi1 K F)}
    (hU : IsOpen (U : Set (Pi1 K F))) (s : Coord K F E → Bool) {Fb : AbVar E}
    (W : Restriction ℚ E Fb) (P : ∀ b : Bool, Fb.Point (LevelCoord K F E U b))
    (y : LevelSpace K F E U s) :
    ∃ e : ℕ, topologicalKrullDim (closure {levelMap j U s W P y}) = e ∧
      e ≤ Module.finrank ℚ E := by
  have hC : Algebra.FiniteType (Kbar K F) (ChartRing K F E s) := by
    have (i : Coord K F E) : Algebra.FiniteType (Kbar K F) (ConjRing K F (s i) i) :=
      finiteType_conjRing hF _ i
    exact finiteType_piTensorProduct (Kbar K F)
      (fun i : Coord K F E ↦ ConjRing K F (s i) i)
  let := (levelChartMap (E := E) U s).toRingHom.toAlgebra
  have : Module.Finite (ChartRing K F E s) (LevelChartRing K F E U s) :=
    finite_levelChartMap hF hU s
  have : IsScalarTower (Kbar K F) (ChartRing K F E s) (LevelChartRing K F E U s) :=
    IsScalarTower.of_algebraMap_eq fun t => ((levelChartMap U s).commutes t).symm
  have hL : Algebra.FiniteType (Kbar K F) (LevelChartRing K F E U s) :=
    Algebra.FiniteType.trans (S := ChartRing K F E s) hC inferInstance
  let := levelAlgebra (E := E) j U s
  have : Algebra.FiniteType (AlgebraicClosure ℚ) (LevelChartRing K F E U s) :=
    finiteType_levelAlgebra j U s hL
  have hdim := dim_closure_image_le (X := (W.abVar.baseChange (AlgebraicClosure ℚ)).sch)
    (Additive.toMul (levelPoint j U s W P)) y
  obtain ⟨e, he⟩ := Standard.exists_nat_topologicalKrullDim_eq
    (W.abVar.baseChange (AlgebraicClosure ℚ)).sch.hom
    (Z := closure {levelMap j U s W P y}) isClosed_closure isIrreducible_singleton.closure
  refine ⟨e, he, ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp ?_)⟩
  have hd : (e : WithBot ℕ∞) ≤ ringKrullDim (LevelChartRing K F E U s) := he ▸ hdim
  exact hd.trans ((TauCeti.ringKrullDim_le_of_isIntegral (R := ChartRing K F E s)).trans
    (ringKrullDim_chartRing_le hF s))

end Map

section Field

/-! ### The function field of the cover

`levelGeom U` is a field and the fraction field of each chart `levelChart U b`, so an injective map
of a chart into a field extends uniquely to it (`exists_levelGeom_lift`). -/

open Classical in
/-- `levelChartMap` on the coordinate `ι`: the inclusion of the conjugate chart of `X` into the
conjugate chart of the cover. -/
theorem levelChartMap_chartCoord (U : Subgroup (Pi1 K F))
    (s : Coord K F E → Bool) (ι : Coord K F E) (a : ConjRing K F (s ι) ι) :
    levelChartMap U s (chartCoord s ι a) =
      PiTensorProduct.singleAlgHom (R := Kbar K F)
        (A := fun ι ↦ LevelRing K F E U (s ι) ι) ι (conjRingToLevelRing U (s ι) ι a) := by
  simp only [levelChartMap, chartCoord, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply]
  congr 1
  funext ι'
  exact Pi.apply_mulSingle (fun ι' ↦ (conjRingToLevelRing U (s ι') ι').toLinearMap)
    (fun ι' ↦ map_one (conjRingToLevelRing U (s ι') ι')) ι a ι'

open Classical in
/-- `levelDeckMap` on the coordinate `ι` is the deck transformation `g ι`. -/
theorem levelDeckMap_single {U : Subgroup (Pi1 K F)}
    (s : Coord K F E → Bool) (g : Coord K F E → levelDeck K F U) (ι : Coord K F E)
    (a : LevelRing K F E U (s ι) ι) :
    levelDeckMap s g (PiTensorProduct.singleAlgHom (R := Kbar K F)
        (A := fun ι ↦ LevelRing K F E U (s ι) ι) ι a) =
      PiTensorProduct.singleAlgHom (R := Kbar K F)
        (A := fun ι ↦ LevelRing K F E U (s ι) ι) ι (levelDeckRing (g ι) (s ι) ι a) := by
  simp only [levelDeckMap, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply]
  congr 1
  funext ι'
  exact Pi.apply_mulSingle (fun ι' ↦ (levelDeckRing (g ι') (s ι') ι').toLinearMap)
    (fun ι' ↦ map_one (levelDeckRing (g ι') (s ι') ι')) ι a ι'

omit [NumberField K] in
/-- The function field of the cover is closed under inverses, since it is algebraic over `F`. -/
theorem levelGeom_inv_mem (U : Subgroup (Pi1 K F)) {x : Ω F} (hx : x ∈ levelGeom K F U) :
    x⁻¹ ∈ levelGeom K F U := by
  let A : Subalgebra F (Ω F) :=
    { (levelGeom K F U).toSubsemiring with
      algebraMap_mem' := fun c ↦ Algebra.subset_adjoin ((levelFixedField K F U).algebraMap_mem c) }
  exact Subalgebra.inv_mem_of_algebraic (A := A) (x := ⟨x, hx⟩)
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x)

omit [NumberField K] in
/-- The function field of the cover is a field. -/
theorem isField_levelGeom (U : Subgroup (Pi1 K F)) : IsField (levelGeom K F U) where
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} hx := ⟨⟨(x : Ω F)⁻¹, levelGeom_inv_mem U x.2⟩,
    Subtype.ext (mul_inv_cancel₀ fun h ↦ hx (Subtype.ext h))⟩

/-- Every element of the function field of the cover has a nonzero denominator in the chart of
`X`: it is algebraic over the fraction field `K̄ F` of `geomChart K F b`
(`geomChart_isFractionRing`). -/
theorem exists_mul_mem_levelChart (hF : IsCurveFunctionField K F) (U : Subgroup (Pi1 K F))
    (b : Bool) {z : Ω F} (hz : z ∈ levelGeom K F U) :
    ∃ y : geomChart K F b, y ≠ 0 ∧ (y : Ω F) * z ∈ levelChart K F U b := by
  let G := geomField K F
  let : Algebra (geomChart K F b) G := geomChartAlgebra K F b
  have : IsFractionRing (geomChart K F b) G := geomChart_isFractionRing hF b
  let j : F →+* G := (algebraMap F (Ω F)).codRestrict G
    fun x ↦ (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ geomField K F) ⟨x, rfl⟩
  let : Algebra F G := j.toAlgebra
  have : IsScalarTower F G (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic G (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) G
  have : IsScalarTower (geomChart K F b) G (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have halg : IsAlgebraic (geomChart K F b) z :=
    (IsFractionRing.isAlgebraic_iff (geomChart K F b) G (Ω F)).mpr
      (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨y, hy, hint⟩ := halg.exists_integral_multiple
  refine ⟨y, hy, ⟨hint, ?_⟩⟩
  exact mul_mem ((inf_le_right : levelChart K F U b ≤ levelGeom K F U)
    (geomChart_le_levelChart U b y.2)) hz

/-- An injective map of a chart of the cover into a field extends, uniquely, to the function
field of the cover: `levelGeom U` is the fraction field of `levelChart U b`, by
`levelGeom_inv_mem` and `exists_mul_mem_levelChart`. -/
theorem exists_levelGeom_lift (hF : IsCurveFunctionField K F) (U : Subgroup (Pi1 K F))
    (b : Bool) {R : Type} [Field R] (f : levelChart K F U b →+* R)
    (hf : Function.Injective f) :
    ∃ ε : levelGeom K F U →+* R, Function.Injective ε ∧
      (∀ a : levelChart K F U b, ε (Subalgebra.inclusion inf_le_right a) = f a) ∧
      ∀ ε' : levelGeom K F U →+* R,
        (∀ a : levelChart K F U b, ε' (Subalgebra.inclusion inf_le_right a) = f a) → ε' = ε := by
  let : Algebra (levelChart K F U b) (levelGeom K F U) :=
    (Subalgebra.inclusion (inf_le_right : levelChart K F U b ≤ levelGeom K F U)).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (levelChart K F U b) (levelGeom K F U)) :=
    Subalgebra.inclusion_injective _
  have : IsFractionRing (levelChart K F U b) (levelGeom K F U) := by
    refine (isLocalization_iff _ _).mpr ⟨fun y ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, ?_⟩⟩
    · have hy : ((y : levelChart K F U b) : Ω F) ≠ 0 := fun h ↦
        nonZeroDivisors.coe_ne_zero y (Subtype.ext h)
      refine isUnit_iff_exists_inv.mpr ⟨⟨((y : levelChart K F U b) : Ω F)⁻¹,
        levelGeom_inv_mem U ((inf_le_right : levelChart K F U b ≤ levelGeom K F U)
          (y : levelChart K F U b).2)⟩, Subtype.ext (mul_inv_cancel₀ hy)⟩
    · obtain ⟨y, hy0, hyz⟩ := exists_mul_mem_levelChart hF U b z.2
      refine ⟨(⟨_, hyz⟩, ⟨⟨y, geomChart_le_levelChart U b y.2⟩,
        mem_nonZeroDivisors_of_ne_zero fun h ↦ hy0 (Subtype.ext (congrArg Subtype.val h :))⟩), ?_⟩
      exact Subtype.ext (mul_comm _ _)
    · rw [hinj hxy]
  have hu : ∀ y : nonZeroDivisors (levelChart K F U b), IsUnit (f y) := fun y ↦
    (map_ne_zero_iff f hf).mpr (nonZeroDivisors.coe_ne_zero y) |>.isUnit
  refine ⟨IsLocalization.lift hu, ?_, fun a ↦ IsLocalization.lift_eq hu a, fun ε' hε' ↦ ?_⟩
  · exact IsLocalization.lift_injective_iff (M := nonZeroDivisors (levelChart K F U b)) hu
      |>.mpr fun x y ↦ ⟨fun h ↦ congrArg f (hinj h), fun h ↦ congrArg _ (hf h)⟩
  · refine IsLocalization.ringHom_ext (nonZeroDivisors (levelChart K F U b)) ?_
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.lift_eq]
    exact hε' a

/-- A deck transformation as an automorphism of the function field of the cover. -/
def levelGeomAut {U : Subgroup (Pi1 K F)} (g : levelDeck K F U) :
    levelGeom K F U →ₐ[E] levelGeom K F U where
  toFun x := ⟨(g : Gal(Ω F / F)) x, by
    have h := Set.mem_image_of_mem (g : Gal(Ω F / F)) x.2
    rwa [g.2.2] at h⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext ((galAlgHomE (E := E) (g : Gal(Ω F / F))).commutes c)

end Field

end SectionConjecture.PartI

end
