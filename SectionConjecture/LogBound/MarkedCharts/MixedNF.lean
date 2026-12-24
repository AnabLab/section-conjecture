import SectionConjecture.LogBound.MarkedCharts.Mixed
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Orbit
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction

/-!
# Mixed markings: one number field

The coefficients of the mixed markings of a marked chart (§20.1, `trmark.tex`
l.222–256) all lie in one number field. This is the analogue for mixed markings
of openai/math's `CompositeHeights.Reed.nf`:
* two mixed markings differ by a unique element of the group
  (`MarkedChart.exists_push_eq`);
* conjugating a mixed marking by `τ : qbar →+* qbar` conjugates the centre
  (`Coords.up_comp_baseSeries`), so the Galois orbit of a mixed marking is finite:
  conjugates with the same restriction to the (finite) field of the centre differ
  by an element of the group;
* a ring map to Puiseux series with finite Galois orbit has all its coefficients
  in one number field (`nf_of_finite'`, after openai/math's
  `CompositeHeights.nf_of_finite`).
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison MvPowerSeries

/-! ### Galois naturality -/

/-- Sewing commutes with a change of coefficients. -/
theorem up_sew {J : Type*} [Finite J] {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (f : MvPowerSeries J K) : Puiseux.up φ (sew J K f) = sew J L (MvPowerSeries.map φ f) := by
  refine HahnSeries.ext (funext fun i => ?_)
  rw [Puiseux.coeff_up]
  by_cases h : 0 ≤ i
  · obtain ⟨j, rfl⟩ := (Sew.mem_range_extend i).mpr h
    rw [coeff_sew, coeff_sew, coeff_map]
  · rw [coeff_sew_of_not_nonneg _ h, coeff_sew_of_not_nonneg _ h, map_zero]

namespace Coords

variable {S : Bottom} (U : Coords S)

/-- The root variable is fixed by a change of coefficients. -/
theorem up_zRoot (τ : qbar →+* qbar) : Puiseux.up τ U.zRoot = U.zRoot := by
  rw [zRoot, Puiseux.up_single, map_one]

/-- Galois naturality of the Taylor expansion as a mixed Puiseux series: conjugating
the expansion at `q` gives the expansion at the conjugate centre. -/
theorem up_comp_baseSeries (q : S.A →+* qbar) (τ : qbar →+* qbar) :
    (Puiseux.up τ).comp (U.baseSeries q) = U.baseSeries (τ.comp q) := by
  refine RingHom.ext fun a => ?_
  change Puiseux.up τ (sew U.Var qbar (rename some (U.taylor q a))) =
    sew U.Var qbar (rename some (U.taylor (τ.comp q) a))
  rw [up_sew, ← rename_map, ← U.taylor_map q τ, RingHom.comp_apply]

end Coords

namespace MarkedChart

variable {S : Bottom} {M : MarkedChart S} {U : Coords S}

/-- A conjugate of a mixed marking on the base: the expansion at the conjugate centre. -/
theorem IsMixed.up_base {χ : M.F.A →+* Puiseux U.Var qbar} (h : M.IsMixed U χ)
    (τ : qbar →+* qbar) (x : S.A) :
    Puiseux.up τ (χ (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x))) =
      U.baseSeries (τ.comp M.q) x := by
  rw [h.base, ← U.up_comp_baseSeries, RingHom.comp_apply]

/-- A conjugate of a mixed marking on the line coordinate. -/
theorem IsMixed.up_line {χ : M.F.A →+* Puiseux U.Var qbar} (h : M.IsMixed U χ)
    (τ : qbar →+* qbar) :
    Puiseux.up τ (χ (algebraMap S.C.B M.F.A S.C.w)) =
      U.baseSeries (τ.comp M.q) S.c + U.zRoot ^ (M.e : ℕ) := by
  rw [h.line, map_add, map_pow, U.up_zRoot, ← U.up_comp_baseSeries, RingHom.comp_apply]

/-- The conjugate of a mixed marking by a coefficient map fixing the centre is again a
mixed marking. -/
theorem IsMixed.up {χ : M.F.A →+* Puiseux U.Var qbar} (h : M.IsMixed U χ)
    {τ : qbar →+* qbar} (hτ : τ.comp M.q = M.q) : M.IsMixed U ((Puiseux.up τ).comp χ) :=
  ⟨fun x => by rw [RingHom.comp_apply, h.up_base, hτ], by rw [RingHom.comp_apply, h.up_line, hτ]⟩

variable (M U) in
/-- Two ring maps from the level to mixed Puiseux series that agree on the base and on
the line coordinate differ by an element of the group. -/
theorem exists_push_eq_of {y z : M.F.A →+* Puiseux U.Var qbar}
    (hb : ∀ x : S.A, y (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)) =
      z (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)))
    (hw : y (algebraMap S.C.B M.F.A S.C.w) = z (algebraMap S.C.B M.F.A S.C.w)) :
    ∃ g : M.G, M.F.push g y = z := by
  have := CompositeHeights.coreDomain U.Var qbar
  have := CompositeHeights.countable_cage S.C
  exact (M.F.unique_push y z (S.C.hom_ext hb hw)).exists

/-- Two mixed markings differ by a unique element of the group. -/
theorem exists_push_eq {S : Bottom} (M : MarkedChart S) (U : Coords S)
    (χ χ' : M.MixedMarking U) : ∃ g : M.G, M.F.push g χ.1 = χ'.1 :=
  M.exists_push_eq_of U (fun x => by rw [χ.2.base, χ'.2.base]) (by rw [χ.2.line, χ'.2.line])

/-- The Galois orbit of a mixed marking is finite: conjugates agreeing on the field of the
centre differ by an element of the group. -/
theorem IsMixed.finite_orbit {χ : M.F.A →+* Puiseux U.Var qbar} (h : M.IsMixed U χ) :
    (Set.range fun σ : Gal(qbar/ℚ) => (Puiseux.up σ.toRingEquiv.toRingHom).comp χ).Finite := by
  let f : S.A →ₐ[ℚ] qbar := M.q.toRatAlgHom
  have : Algebra.FiniteType ℚ f.range :=
    .of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Algebra.IsIntegral ℚ f.range := .of_injective f.range.val Subtype.val_injective
  have : Module.Finite ℚ f.range := Algebra.IsIntegral.finite
  let key (σ : Gal(qbar/ℚ)) : f.range →ₐ[ℚ] qbar := σ.toAlgHom.comp f.range.val
  let y (σ : Gal(qbar/ℚ)) := (Puiseux.up σ.toRingEquiv.toRingHom).comp χ
  choose lift hlift using Set.rangeFactorization_surjective (f := key)
  refine (Set.finite_range fun p : Set.range key × M.G =>
    M.F.push p.2 (y (lift p.1))).subset ?_
  rintro _ ⟨σ, rfl⟩
  let k := Set.rangeFactorization key σ
  have hq : (lift k).toRingEquiv.toRingHom.comp M.q = σ.toRingEquiv.toRingHom.comp M.q :=
    RingHom.ext fun a =>
      DFunLike.congr_fun (congrArg Subtype.val (hlift k)) ⟨f a, f.mem_range_self a⟩
  obtain ⟨g, hg⟩ := exists_push_eq_of M U (y := y (lift k)) (z := y σ)
    (fun x => by rw [RingHom.comp_apply, RingHom.comp_apply, h.up_base, h.up_base, hq])
    (by rw [RingHom.comp_apply, RingHom.comp_apply, h.up_line, h.up_line, hq])
  exact ⟨⟨k, g⟩, hg⟩

end MarkedChart

/-! ### One number field -/

/-- A ring map to Puiseux series over `qbar` (in any variables) with finite Galois orbit
has all its coefficients in one number field. This is openai/math's
`CompositeHeights.nf_of_finite`, stated there for `Puiseux Bool qbar`. -/
theorem nf_of_finite' {R J : Type} [CommRing R] (χ : R →+* Puiseux J qbar)
    (h : (Set.range fun σ : Gal(qbar/ℚ) =>
      (Puiseux.up σ.toRingEquiv.toRingHom).comp χ).Finite) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧ ∀ x i, (χ x).coeff i ∈ K := by
  let tup (π : R →+* Puiseux J qbar) (p : R × (J → ℤ)) := (π p.1).coeff p.2
  refine ⟨Arith.jointField (tup χ), ?_, fun x i => Arith.mem_jointField (tup χ) (x, i)⟩
  apply FiniteDimensional.of_finrank_pos
  rw [← Arith.jointDegree_eq, ← Arith.ncard_conjugateTuples]
  have hf : (Arith.conjugateTuples (tup χ)).Finite :=
    (h.image tup).subset (by rintro _ ⟨σ, rfl⟩; exact ⟨_, ⟨σ, rfl⟩, rfl⟩)
  exact (Set.ncard_pos hf).mpr (Set.range_nonempty _)

/-- **One number field.** All coefficients of all mixed markings of a marked chart lie in
one number field. -/
theorem MarkedChart.mixed_nf {S : Bottom} (M : MarkedChart S) (U : Coords S) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧
      ∀ (χ : M.MixedMarking U) (y : M.F.A) (j : U.Var → ℤ), (χ.1 y).coeff j ∈ K := by
  obtain ⟨χ₀, h₀⟩ := M.exists_isMixed U
  obtain ⟨K, hK, hχ₀⟩ := nf_of_finite' χ₀ h₀.finite_orbit
  refine ⟨K, hK, fun χ y j => ?_⟩
  obtain ⟨g, hg⟩ := M.exists_push_eq U ⟨χ₀, h₀⟩ χ
  rw [← hg, Torsor.push_apply]
  exact hχ₀ _ j

end

end SectionConjecture.LogBound.MarkedCharts
