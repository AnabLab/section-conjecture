import SectionConjecture.LogBound.MarkedCharts.Mixed
import SectionConjecture.LogBound.MarkedCharts.LineSheet
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Spin
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FormalBranches

/-!
# Restriction of a mixed marking to the lines through the centre

The mixed estimate (20.1) (`trmark.tex`, "Uniform charts at the places",
l.222–256, `eq:series5`) is obtained from the two-slot estimate of
openai/math on the lines `u = q + (1, ξ) t` through the centre `q`. This file
restricts one room lift (`MarkedChart.RoomLift`) to all these lines at once.

For a direction `ξ ∈ \bar{ℚ}^g`, the centre of the universal line chart
(`Coords.lineBottom`) is `U.centre q ξ`, and the substitution `rest ξ`
(`u_0 ↦ t`, `u_{j+1} ↦ ξ_j t`, `z ↦ z`) turns
* the Taylor expansion of the chart into the formal movement of openai/math
  on the line chart (`MarkedChart.motion_lineBase`, `MarkedChart.gx_lineBase`);
* the lift `δ` of the room lift into a lift to the same root room over the
  line, hence a marking `RoomLift.lineMarking ξ` of the level and an
  openai/math voice `RoomLift.lineVoice ξ` on the pulled-back level
  (`RoomLift.isVoice_lineVoice`).

All these voices come from the same room and the same lift `δ`, hence with
one common cusp determination: clearing the pole of the room
(`Room.sweep`) gives one power series `f` in `(u, z^{1/e})` and one shift
`n` (zero off the cusp) such that the mixed marking is `f z^{-n/e}` and
every line marking is `(rest ξ f) z^{-n/e}` (`RoomLift.sweep`). On
coefficients: the coefficient of `t^k z^{l-n}` of the line voice is
`Σ_{|I| = k} ξ^{I′} ·` (the coefficient of `u^I z^{l-n}` of the mixed
marking), with the same mixed marking for every `ξ`
(`RoomLift.coeff_lineMarking`, `RoomLift.coeff_lineVoice`).
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison MvPowerSeries
open scoped TensorProduct

/-! ### Monomials as Puiseux series -/

section SewLemmas

variable {J : Type*} [Finite J] {K : Type*} [Field K]

/-- A monomial is a single Puiseux term. -/
theorem sew_monomial (n : J →₀ ℕ) (a : K) :
    sew J K (monomial n a) = HahnSeries.single (Sew.extend J n) a := by
  classical
  refine HahnSeries.ext (funext fun i => ?_)
  rw [HahnSeries.coeff_single]
  by_cases h : 0 ≤ i
  · obtain ⟨j, rfl⟩ := (Sew.mem_range_extend i).mpr h
    rw [coeff_sew, coeff_monomial, Sew.extend_injective.eq_iff]
    split_ifs <;> rfl
  · rw [coeff_sew_of_not_nonneg _ h, ite_eq_right]
    rintro rfl
    exact h ((Sew.mem_range_extend _).1 ⟨n, rfl⟩)

/-- Constants are constants. -/
theorem sew_C (a : K) : sew J K (C a) = HahnSeries.C a := by
  rw [← monomial_zero_eq_C_apply, sew_monomial, map_zero, HahnSeries.C_apply]

/-- The constant coefficient of a power series seen as a Puiseux series. -/
theorem coeff_zero_sew (f : MvPowerSeries J K) : (sew J K f).coeff 0 = constantCoeff f := by
  have h := coeff_sew f 0
  rwa [map_zero, coeff_zero_eq_constantCoeff_apply] at h

/-- Exponents of power series in `(t, z)` as exponents of Puiseux series. -/
theorem extend_bool (n : Bool →₀ ℕ) : Sew.extend Bool n = pair (n true : ℤ) (n false) := by
  funext b
  cases b <;> rfl

/-- The line variable `t`. -/
theorem sew_X_true : sew Bool K (X true) = HahnSeries.single (pair 1 0) 1 := by
  rw [X_def, sew_monomial, extend_bool]
  simp

/-- The root variable `z` of a line chart, as a Puiseux series in `(t, z)`. -/
def zLine : Puiseux Bool qbar := HahnSeries.single (pair 0 1) 1

/-- The root variable `z`. -/
theorem sew_X_false : sew Bool qbar (X false) = zLine := by
  rw [X_def, sew_monomial, extend_bool, zLine]
  simp

/-- The root variable `z` is a unit. -/
theorem isUnit_zLine : IsUnit zLine :=
  (Units.mkOfMulEqOne zLine (HahnSeries.single (-pair 0 1) 1) (by
    rw [zLine, HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl)).isUnit

/-- Powers of the root variable `z`. -/
theorem zLine_pow (n : ℕ) : zLine ^ n = HahnSeries.single (pair 0 (n : ℤ)) 1 := by
  have h : n • (pair 0 1 : Bool → ℤ) = pair 0 (n : ℤ) := by
    funext b
    cases b <;> simp [pair]
  rw [zLine, HahnSeries.single_pow, one_pow, h]

end SewLemmas

/-! ### The substitution to a line -/

section Rest

variable {K : Type*} [Field K] {g : ℕ} (ξ : Fin g → K)

/-- Rescaling a variable. -/
theorem rescale_X_eq {σ : Type*} (a : σ → K) (s : σ) : rescale a (X s) = C (a s) * X s := by
  classical
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h
    simp
  · simp

/-- The substitution fixes constants. -/
theorem rest_C (a : K) : rest ξ (C a) = C a := by
  classical
  have h : rescale (lineWeight ξ) (C a) = C a := by
    ext n
    rw [coeff_rescale, coeff_C]
    split_ifs with hn
    · subst hn
      simp
    · simp
  simp [rest, h]

/-- The substitution on a variable. -/
theorem rest_X (s : Option (Fin (g + 1))) : rest ξ (X s) = C (lineWeight ξ s) * X s.isSome := by
  simp [rest, rescale_X_eq]

/-- The substitution `z ↦ z`. -/
theorem rest_X_none : rest ξ (X none) = X false := by
  simp [rest_X, lineWeight]

/-- The substitution `u_0 ↦ t`. -/
theorem rest_X_zero : rest ξ (X (some 0)) = X true := by
  simp [rest_X, lineWeight]

/-- The substitution `u_{j+1} ↦ ξ_j t`. -/
theorem rest_X_succ (j : Fin g) : rest ξ (X (some j.succ)) = C (ξ j) * X true := by
  simp [rest_X, lineWeight]

/-- The substitution preserves constant coefficients. -/
theorem constantCoeff_rest (f : MvPowerSeries (Option (Fin (g + 1))) K) :
    constantCoeff (rest ξ f) = constantCoeff f := by
  rw [rest, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    constantCoeff_rename, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul]

variable (K) in
/-- Power series in `(t, z)` not involving `z`. -/
def zFree : Subring (MvPowerSeries Bool K) where
  carrier := {f | ∀ n : Bool →₀ ℕ, n false ≠ 0 → coeff n f = 0}
  mul_mem' {f f'} hf hf' n hn := by
    classical
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h : p.1 false = 0
    · rw [hf' p.2 (by rw [← hp] at hn; simpa [h] using hn), mul_zero]
    · rw [hf p.1 h, zero_mul]
  one_mem' n hn := by
    classical
    rw [coeff_one, ite_eq_right]
    rintro rfl
    exact hn rfl
  add_mem' {f f'} hf hf' n hn := by
    rw [map_add, hf n hn, hf' n hn, add_zero]
  zero_mem' n _ := map_zero _
  neg_mem' {f} hf n hn := by
    rw [map_neg, hf n hn, neg_zero]

/-- Membership in `zFree`: no coefficient involving `z`. -/
theorem mem_zFree {f : MvPowerSeries Bool K} :
    f ∈ zFree K ↔ ∀ n : Bool →₀ ℕ, n false ≠ 0 → coeff n f = 0 :=
  Iff.rfl

/-- Constants do not involve `z`. -/
theorem C_mem_zFree (a : K) : C a ∈ zFree K := by
  classical
  refine mem_zFree.2 fun n hn => ?_
  rw [coeff_C, ite_eq_right]
  rintro rfl
  exact hn rfl

/-- Series in `u` alone restrict to series in `t` alone. -/
theorem rest_rename_mem (f : MvPowerSeries (Fin (g + 1)) K) :
    rest ξ (rename (R := K) some f) ∈ zFree K := by
  refine mem_zFree.2 fun n hn => ?_
  rw [coeff_rest]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hm
  rw [coeff_rename_eq_zero, mul_zero]
  rintro ⟨y, rfl⟩
  apply hn
  rw [← hm, ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; simp at h)

/-- A series not involving `z` gives a Puiseux series supported on the
nonnegative `t`-axis. -/
theorem support_sew_of_mem {f : MvPowerSeries Bool K} (hf : f ∈ zFree K) :
    ∀ i ∈ (sew Bool K f).support, 0 ≤ i true ∧ i false = 0 := by
  intro i hi
  have h : 0 ≤ i := by
    by_contra h
    exact hi (coeff_sew_of_not_nonneg f h)
  obtain ⟨n, rfl⟩ := (Sew.mem_range_extend i).mpr h
  refine ⟨h true, ?_⟩
  have hn : n false = 0 := by
    by_contra hn
    exact hi ((coeff_sew f n).trans (mem_zFree.1 hf n hn))
  rw [extend_bool]
  simp [pair, hn]

end Rest

/-! ### The pulled-back level -/

section PullInc

variable {A A' : Type} [CommRing A] [CommRing A'] (ι : A →+* A') (C : PuncturedLineData A)
  {G : Type} [Group G] (F : Torsor C.B G)

/-- The level inside its pullback: `y ↦ 1 ⊗ y`. -/
def Torsor.pullInc : F.A →+* (Torsor.pull ι C F).A :=
  let _ := pullAlgebra ι C
  Algebra.TensorProduct.includeRight.toRingHom

/-- The inclusion of the level in its pullback is `y ↦ 1 ⊗ y`. -/
theorem Torsor.pullInc_apply (y : F.A) :
    let _ := pullAlgebra ι C
    Torsor.pullInc ι C F y = ((1 : (C.map ι).B) ⊗ₜ[C.B] y : (C.map ι).B ⊗[C.B] F.A) :=
  rfl

end PullInc

namespace Coords

/-- Powers of the root variable `z^{1/e}` of a mixed marking. -/
theorem zRoot_pow {S : Bottom} (U : Coords S) (n : ℕ) :
    U.zRoot ^ n = HahnSeries.single (Pi.single none (n : ℤ)) 1 := by
  have h : n • (Pi.single none 1 : U.Var → ℤ) = Pi.single none (n : ℤ) := by
    funext k
    rcases k with _ | k <;> simp
  rw [zRoot, HahnSeries.single_pow, one_pow, h]

end Coords

namespace MarkedChart

variable {S : Bottom} (M : MarkedChart S) (U : Coords S) (ξ : Fin U.g → qbar)

/-! ### The formal movement on a line -/

/-- The Taylor expansion of the chart at the centre, restricted to the line
in the direction `(1, ξ)`. -/
def lineSeries : S.A →+* Puiseux Bool qbar :=
  (sew Bool qbar).comp ((rest ξ).comp ((rename (R := qbar) some).toRingHom.comp (U.taylor M.q)))

/-- The formal movement on the line chart, as power series: the directions
go to `ξ`. -/
def lineSer : U.lineBase →+* MvPowerSeries Bool qbar :=
  MvPolynomial.eval₂Hom ((rest ξ).comp ((rename (R := qbar) some).toRingHom.comp (U.taylor M.q)))
    fun j => C (ξ j)

/-- The formal movement on the line chart: the base goes to its restricted
Taylor expansion and the directions to `ξ`. -/
def lineBase : U.lineBase →+* Puiseux Bool qbar :=
  MvPolynomial.eval₂Hom (M.lineSeries U ξ) fun j => HahnSeries.C (ξ j)

/-- The line movement on the chart of `U′`. -/
theorem lineBase_C (a : S.A) : M.lineBase U ξ (MvPolynomial.C a) = M.lineSeries U ξ a :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- The line movement on the chart of `U′`, through `ι`. -/
theorem lineBase_ι (a : S.A) : M.lineBase U ξ (U.ι a) = M.lineSeries U ξ a :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- The line movement on the directions. -/
theorem lineBase_X (j : Fin U.g) : M.lineBase U ξ (MvPolynomial.X j) = HahnSeries.C (ξ j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The line movement comes from power series in `(t, z)`. -/
theorem lineBase_eq : M.lineBase U ξ = (sew Bool qbar).comp (M.lineSer U ξ) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
  · rw [lineBase_C]
    simp [lineSer, lineSeries]
  · rw [lineBase_X]
    simp [lineSer, sew_C]

/-- The restricted Taylor expansion of an étale coordinate. -/
theorem lineSeries_u (i : Fin (U.g + 1)) :
    M.lineSeries U ξ (U.u i) =
      HahnSeries.C (M.q (U.u i)) + sew Bool qbar (rest ξ (X (some i))) := by
  simp [lineSeries, U.taylor_u, rest_C, sew_C]

/-- The constant terms of the line movement are the centre of the line chart. -/
theorem constantCoeff_lineSer : constantCoeff.comp (M.lineSer U ξ) = U.centre M.q ξ := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
  · simp [lineSer, Coords.centre, constantCoeff_rest, U.constantCoeff_taylor]
  · simp [lineSer, Coords.centre]

/-- The line movement does not involve `z`. -/
theorem lineSer_mem (x : U.lineBase) : M.lineSer U ξ x ∈ zFree qbar := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    rw [lineSer, MvPolynomial.eval₂Hom_C]
    exact rest_rename_mem ξ _
  | add p p' hp hp' =>
    rw [map_add]
    exact add_mem hp hp'
  | mul_X p j hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rw [lineSer, MvPolynomial.eval₂Hom_X']
    exact C_mem_zFree _

/-- **The formal movement on a line.** The restricted Taylor expansion is
the formal movement of openai/math on the universal line chart at the
centre in the direction `(1, ξ)`. -/
theorem motion_lineBase : Motion (some U.sheet) (U.centre M.q ξ) (M.lineBase U ξ) where
  moves := by
    refine (U.moves_iff _ _ _).2 ⟨fun j => ?_, ?_, fun j => ?_⟩
    · simp [lineBase_X, Coords.centre]
    · rw [lineBase_C, lineSeries_u, rest_X_zero, sew_X_true]
      simp [Coords.centre]
    · rw [lineBase_C, lineSeries_u, rest_X_succ, map_mul, sew_C, sew_X_true]
      simp [Coords.centre]
  coeff_zero x := by
    rw [lineBase_eq, RingHom.comp_apply, coeff_zero_sew, ← RingHom.comp_apply,
      constantCoeff_lineSer]
  support x := by
    rw [lineBase_eq]
    exact support_sew_of_mem (M.lineSer_mem U ξ x)

/-- The chosen formal movement of openai/math on the line chart is the
restricted Taylor expansion. -/
theorem gx_lineBase : gx (some U.sheet) (U.centre M.q ξ) = M.lineBase U ξ :=
  (gx_motion _ _).unique (M.motion_lineBase U ξ)

/-! ### The markings on the lines -/

namespace RoomLift

variable {M U} (L : M.RoomLift U)

/-- The restricted lift sends the rail to the restricted Taylor expansion
and the line root to `z`. -/
theorem rest_comp_lift : ((sew Bool qbar).comp ((rest ξ).comp L.δ)).comp L.r.rail =
    Polynomial.eval₂RingHom (M.lineSeries U ξ) zLine := by
  rw [RingHom.comp_assoc, RingHom.comp_assoc, L.lift]
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [MarkedChart.lineSeries]
  · simp [rest_X_none, sew_X_false]

/-- The restricted lift passes to the punctured room (openai/math's `Room.pass`). -/
theorem exists_linePass : ∃ k : L.r.M →+* Puiseux Bool qbar,
    (∀ x, k (algebraMap L.r.E L.r.M x) = sew Bool qbar (rest ξ (L.δ x))) ∧
    (∀ x : S.A, k (L.r.take (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x))) =
      M.lineSeries U ξ x) ∧
    k (L.r.take (algebraMap S.C.B M.F.A S.C.w)) = M.lineSeries U ξ S.c + zLine ^ (M.e : ℕ) :=
  L.r.pass (M.lineSeries U ξ) zLine (fun _ => isUnit_zLine) _ (L.rest_comp_lift ξ)

/-- The map from the punctured room to Puiseux series on the line in the
direction `(1, ξ)`. -/
def linePass : L.r.M →+* Puiseux Bool qbar := (L.exists_linePass ξ).choose

/-- On the room, the line pass is the restricted lift. -/
theorem linePass_algebraMap (x : L.r.E) :
    L.linePass ξ (algebraMap L.r.E L.r.M x) = sew Bool qbar (rest ξ (L.δ x)) :=
  (L.exists_linePass ξ).choose_spec.1 x

/-- The marking of the level on the line in the direction `(1, ξ)`. -/
def lineMarking : M.F.A →+* Puiseux Bool qbar := (L.linePass ξ).comp L.r.take

/-- On the base, the line marking is the restricted Taylor expansion. -/
theorem lineMarking_base (x : S.A) :
    L.lineMarking ξ (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)) = M.lineSeries U ξ x :=
  (L.exists_linePass ξ).choose_spec.2.1 x

/-- On the line coordinate, the line marking is `c + z^e`. -/
theorem lineMarking_line :
    L.lineMarking ξ (algebraMap S.C.B M.F.A S.C.w) = M.lineSeries U ξ S.c + zLine ^ (M.e : ℕ) :=
  (L.exists_linePass ξ).choose_spec.2.2

/-! ### The voices on the lines -/

/-- The value of the line coordinate `w` under the line marking. -/
def lineW : Puiseux Bool qbar := L.lineMarking ξ (algebraMap S.C.B M.F.A S.C.w)

/-- The line coordinate stays away from the punctures under the line marking. -/
theorem lineW_clear : ∀ i ∈ (S.C.map U.ι).holes, IsUnit (L.lineW ξ - M.lineBase U ξ i) := by
  intro i hi
  obtain ⟨d, hd, rfl⟩ := S.C.mem_map_iff.1 hi
  have h := (S.C.w_clear d hd).map ((L.lineMarking ξ).comp (algebraMap S.C.B M.F.A))
  rwa [map_sub, RingHom.comp_apply, RingHom.comp_apply, L.lineMarking_base,
    ← M.lineBase_ι U ξ] at h

/-- The point of the pulled-back punctured lines over the line chart. -/
def lineB : (S.C.map U.ι).B →+* Puiseux Bool qbar :=
  (S.C.map U.ι).ptHom (M.lineBase U ξ) (L.lineW ξ) (L.lineW_clear ξ)

/-- The point of the pulled-back lines lies over the line marking. -/
theorem lineB_mapB :
    (L.lineB ξ).comp (S.C.mapB U.ι) = (L.lineMarking ξ).comp (algebraMap S.C.B M.F.A) := by
  refine S.C.hom_ext (fun r => ?_) ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, PuncturedLineData.mapB_base, lineB,
      PuncturedLineData.ptHom_base, lineBase_ι, lineMarking_base]
  · rw [RingHom.comp_apply, RingHom.comp_apply, PuncturedLineData.mapB_w, lineB,
      PuncturedLineData.ptHom_w, lineW]

/-- The voice on the pulled-back level over the line in the direction
`(1, ξ)`: the point `lineB` of the pulled-back lines, and the line marking
on the level. -/
def lineVoice : (Torsor.pull U.ι S.C M.F).A →+* Puiseux Bool qbar :=
  let _ := pullAlgebra U.ι S.C
  let _ : Algebra S.C.B (Puiseux Bool qbar) :=
    ((L.lineMarking ξ).comp (algebraMap S.C.B M.F.A)).toAlgebra
  let f : (S.C.map U.ι).B →ₐ[S.C.B] Puiseux Bool qbar :=
    { toRingHom := L.lineB ξ, commutes' := fun r => RingHom.congr_fun (L.lineB_mapB ξ) r }
  let g : M.F.A →ₐ[S.C.B] Puiseux Bool qbar :=
    { toRingHom := L.lineMarking ξ, commutes' := fun _ => rfl }
  (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).toRingHom

/-- On the pulled-back lines, the line voice is the point `lineB`. -/
theorem lineVoice_algebraMap (b : (S.C.map U.ι).B) :
    L.lineVoice ξ (algebraMap (S.C.map U.ι).B (Torsor.pull U.ι S.C M.F) b) = L.lineB ξ b := by
  change L.lineB ξ b * L.lineMarking ξ 1 = _
  rw [map_one, mul_one]

/-- On the level, the line voice is the line marking. -/
theorem lineVoice_pullInc (y : M.F.A) :
    L.lineVoice ξ (Torsor.pullInc U.ι S.C M.F y) = L.lineMarking ξ y := by
  change L.lineB ξ 1 * L.lineMarking ξ y = _
  rw [map_one, one_mul]

/-- On the level, the line voice is the line marking: `1 ⊗ y ↦ lineMarking ξ y`. -/
theorem lineVoice_one_tmul (y : M.F.A) :
    let _ := pullAlgebra U.ι S.C
    L.lineVoice ξ ((1 : (S.C.map U.ι).B) ⊗ₜ[S.C.B] y) = L.lineMarking ξ y :=
  L.lineVoice_pullInc ξ y

/-- **The line voices.** The restriction of a room lift to the line in the
direction `(1, ξ)` is an openai/math voice of the pulled-back level on the
universal line chart (`Coords.lineBottom`) at the centre `U.centre q ξ`. -/
theorem isVoice_lineVoice :
    IsVoice (some U.sheet) (S.C.map U.ι) (U.ι S.c) (U.centre M.q ξ) (Torsor.pull U.ι S.C M.F) M.e
      (L.lineVoice ξ) where
  base x := by
    rw [L.lineVoice_algebraMap, lineB, PuncturedLineData.ptHom_base, M.gx_lineBase]
  line := by
    rw [L.lineVoice_algebraMap, lineB, PuncturedLineData.ptHom_w, M.gx_lineBase, lineBase_ι, lineW,
      lineMarking_line, zLine_pow]

/-! ### One cusp determination for all lines -/

/-- **One cusp determination.** Clearing the pole of the room gives one power
series `f` in `(u, z^{1/e})` and one shift `n`, zero off the cusp, such that
the mixed marking of `y` is `f z^{-n/e}` and its marking on every line is
`(rest ξ f) z^{-n/e}`. -/
theorem sweep (y : M.F.A) :
    ∃ (f : MvPowerSeries U.Var qbar) (n : ℕ), (S.c ∉ S.C.holes → n = 0) ∧
      (∀ j, (L.marking y).coeff j = (sew U.Var qbar f).coeff (j + Pi.single none (n : ℤ))) ∧
      ∀ ξ i,
        (L.lineMarking ξ y).coeff i = (sew Bool qbar (rest ξ f)).coeff (i + pair 0 (n : ℤ)) := by
  obtain ⟨x, n, hn, h⟩ := L.r.sweep (L.r.take y)
  have hm : L.marking y * U.zRoot ^ n = sew U.Var qbar (L.δ x) :=
    h (U.baseSeries M.q) U.zRoot L.sew_comp_lift L.pass_algebraMap
  have hl (ξ : Fin U.g → qbar) :
      L.lineMarking ξ y * zLine ^ n = sew Bool qbar (rest ξ (L.δ x)) :=
    h (M.lineSeries U ξ) zLine (L.rest_comp_lift ξ) (L.linePass_algebraMap ξ)
  refine ⟨L.δ x, n, hn, fun j => ?_, fun ξ i => ?_⟩
  · rw [← hm, U.zRoot_pow, HahnSeries.coeff_mul_single_add, mul_one]
  · rw [← hl, zLine_pow, HahnSeries.coeff_mul_single_add, mul_one]

/-- **The coefficients on the lines.** With one shift `n` (zero off the cusp),
for every direction `ξ` the coefficient of `t^k z^{l-n}` of the line marking
is the sum of `ξ^{I′}` times the coefficient of `u^I z^{l-n}` of the mixed
marking, over the exponents `I` of `u` of total degree `k` (here grouped as
the exponents `m` over `(k, l)`). The mixed marking is the same for all `ξ`. -/
theorem coeff_lineMarking (y : M.F.A) :
    ∃ n : ℕ, (S.c ∉ S.C.holes → n = 0) ∧ ∀ (ξ : Fin U.g → qbar) (k l : ℕ),
      (L.lineMarking ξ y).coeff (pair (k : ℤ) ((l : ℤ) - n)) =
        (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain Option.isSome)
          (Finsupp.single true k + Finsupp.single false l)).toFinset.sum fun m =>
            (m.prod fun s e => lineWeight ξ s ^ e) *
              (L.marking y).coeff (Sew.extend U.Var m - Pi.single none (n : ℤ)) := by
  obtain ⟨f, n, hn, hm, hl⟩ := L.sweep y
  refine ⟨n, hn, fun ξ k l => ?_⟩
  have e : pair (k : ℤ) ((l : ℤ) - n) + pair 0 (n : ℤ) =
      Sew.extend Bool (Finsupp.single true k + Finsupp.single false l) := by
    rw [extend_bool]
    funext b
    cases b <;> simp [pair]
  rw [hl, e, coeff_sew, coeff_rest]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hm, sub_add_cancel, coeff_sew]

/-- **The coefficients of the line voices**, as in `coeff_lineMarking`: the
same mixed marking for every direction `ξ`. -/
theorem coeff_lineVoice (y : M.F.A) :
    ∃ n : ℕ, (S.c ∉ S.C.holes → n = 0) ∧ ∀ (ξ : Fin U.g → qbar) (k l : ℕ),
      (L.lineVoice ξ (Torsor.pullInc U.ι S.C M.F y)).coeff (pair (k : ℤ) ((l : ℤ) - n)) =
        (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain Option.isSome)
          (Finsupp.single true k + Finsupp.single false l)).toFinset.sum fun m =>
            (m.prod fun s e => lineWeight ξ s ^ e) *
              (L.marking y).coeff (Sew.extend U.Var m - Pi.single none (n : ℤ)) := by
  obtain ⟨n, hn, h⟩ := L.coeff_lineMarking y
  exact ⟨n, hn, fun ξ k l => by rw [L.lineVoice_pullInc]; exact h ξ k l⟩

end RoomLift

end MarkedChart

end

end SectionConjecture.LogBound.MarkedCharts
