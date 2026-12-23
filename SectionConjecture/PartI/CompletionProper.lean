import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import OAI.NumberTheory.ShaAV.Statement.Place

/-!
# Completions at finite places as local fields

The logarithms in the second test of Criterion 6.1 (`crit:sc`, `eq:mv`) are taken on
`J(K_v)` for the completions `K_v = (SAV.Place.finite w).Completion` of openai/math. The
local logarithm (`AV.OriginChart.exists_hasLog`) and its bound (`AV.Local.exists_bound_hasLog`)
need an ultrametric proper normed field in which `‖p‖ < 1`. We prove these properties for
the normed field structure that openai/math puts on the completion, so no change of topology
is needed. The completion is a finite extension of `ℚ_p`, which gives local compactness.
-/

open IsDedekindDomain NumberField

namespace SectionConjecture.PartI

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

/-- The completion at a finite place is a finite extension of `ℚ_p` with continuous structure
map, for its residue characteristic `p`. This realizes `K_v` as a local field in the test of
draft Criterion 6.1 (`crit:sc`, `eq:mv`). -/
theorem exists_padic_finiteDimensional :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : ℚ_[p] →+* (SAV.Place.finite w).Completion),
      Continuous ι ∧
      (letI := ι.toAlgebra; FiniteDimensional ℚ_[p] (SAV.Place.finite w).Completion) := by
  let v := w.under (𝓞 ℚ)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hu := HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (A := 𝓞 ℚ) ℚ K v w
  let ι0 : v.adicCompletion ℚ →+* w.adicCompletion K :=
    (HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
      ((UniformSpace.Completion.mapRingHom _ hu.continuous).comp
        (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom)
  have hι0 : Continuous ι0 :=
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K w).comp
      ((UniformSpace.Completion.continuous_map).comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion ℚ v))
  let : Algebra (v.adicCompletion ℚ) (w.adicCompletion K) := ι0.toAlgebra
  have : ContinuousSMul (v.adicCompletion ℚ) (w.adicCompletion K) :=
    continuousSMul_of_algebraMap _ _ hι0
  have : IsScalarTower ℚ (v.adicCompletion ℚ) (w.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ by
      rw [← RingHom.comp_apply]
      exact congrFun (congrArg DFunLike.coe (Subsingleton.elim _ _)) _
  have hfin : Module.Finite (v.adicCompletion ℚ) (w.adicCompletion K) := inferInstance
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  let p := (Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes)
  have : Fact p.val.Prime := ⟨p.property⟩
  refine ⟨p.val, inferInstance, ι0.comp e.symm.toRingHom, hι0.comp e.symm.continuous, ?_⟩
  let : Algebra ℚ_[p.val] (v.adicCompletion ℚ) := e.symm.toRingHom.toAlgebra
  let : Algebra ℚ_[p.val] (w.adicCompletion K) := (ι0.comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower ℚ_[p.val] (v.adicCompletion ℚ) (w.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite ℚ_[p.val] (v.adicCompletion ℚ) :=
    Module.Finite.of_surjective (Algebra.linearMap ℚ_[p.val] (v.adicCompletion ℚ))
      e.symm.surjective
  show Module.Finite ℚ_[p.val] (w.adicCompletion K)
  exact Module.Finite.trans (v.adicCompletion ℚ) (w.adicCompletion K)

/-- The norm on the completion at a finite place is ultrametric (draft §6, `sec:solv`). -/
instance isUltrametricDist_completion :
    IsUltrametricDist (SAV.Place.finite w).Completion := by
  change IsUltrametricDist (w.adicCompletion K)
  open scoped Valued in infer_instance

/-- The residue characteristic has norm less than one: a continuous ring map from `ℚ_p` sends
`p ^ n → 0`. -/
theorem norm_natCast_lt_one_of_continuous {p : ℕ} [Fact p.Prime]
    (ι : ℚ_[p] →+* (SAV.Place.finite w).Completion) (hι : Continuous ι) :
    ‖(p : (SAV.Place.finite w).Completion)‖ < 1 := by
  have h0 : Filter.Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_natCast_lt_one_iff.mpr dvd_rfl)
  have h1 := ((hι.tendsto 0).comp h0).norm
  simp only [Function.comp_def, map_pow, map_natCast, map_zero, norm_zero, norm_pow] at h1
  by_contra hge
  rw [not_lt] at hge
  have hle : ∀ n : ℕ, 1 ≤ ‖(p : (SAV.Place.finite w).Completion)‖ ^ n := fun n => one_le_pow₀ hge
  have := ge_of_tendsto' h1 hle
  exact absurd this (by norm_num)

/-- **Completions at finite places are proper** (draft Criterion 6.1, `crit:sc`: the local
groups are compact). The completion is a finite-dimensional `ℚ_p`-space, hence locally
compact, and a locally compact nontrivially normed field is proper. -/
instance properSpace_completion : ProperSpace (SAV.Place.finite w).Completion := by
  obtain ⟨p, _, ι, hι, hfin⟩ := exists_padic_finiteDimensional w
  let E := (SAV.Place.finite w).Completion
  let : Algebra ℚ_[p] E := ι.toAlgebra
  have : ContinuousSMul ℚ_[p] E := continuousSMul_of_algebraMap _ _ hι
  obtain ⟨φ⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (𝕜 := ℚ_[p])
    (E := E) (F := Fin (Module.finrank ℚ_[p] E) → ℚ_[p]) (by simp)
  have : LocallyCompactSpace E :=
    (φ.toHomeomorph.locallyCompactSpace_iff).mpr inferInstance
  have hp := norm_natCast_lt_one_of_continuous w ι hι
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let : NontriviallyNormedField E := NontriviallyNormedField.ofNormNeOne ⟨p, hp0, hp.ne⟩
  exact .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace E

end SectionConjecture.PartI
