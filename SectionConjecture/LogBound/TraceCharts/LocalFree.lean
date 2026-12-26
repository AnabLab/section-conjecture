import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import OAI.NumberTheory.Transcendence.AffineSol
import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A free presentation of a finite étale algebra near a point

Part of #2120 (row H6 of the work list on #2098, oai-miner's 8094838610). A finite étale algebra
`D` over `R` is only locally free. At a complex point `φ` of `R` there is `f` with `φ f ≠ 0`
such that `D_f` is free over `R_f` (`exists_free`), from the free locus
(`Module.FinitePresentation.exists_free_localizedModule_powers`). It stays finite étale.

The points of `D_f` over a point `u` of `R_f` are the points of `D` over the restriction of `u`
to `R` (`solEquiv`). An evaluation `ρ` of `R` gives one of `R_f`, by division where `ρ z f ≠ 0`
(`evalAway`); it is holomorphic there if `ρ` is (`contDiffOn_evalAway`).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.LocalFree

open OAI.NumberTheory.Transcendence

variable {R : Type} [CommRing R] (D : Type) [CommRing D] [Algebra R D]

/-- `D` with the image of `f` inverted, an algebra over `R_f`. -/
abbrev Away (f : R) : Type := Localization (Algebra.algebraMapSubmonoid D (Submonoid.powers f))

variable {D}

/-- `D_f` is the localized module of `D` at the powers of `f`. -/
def equiv (f : R) : LocalizedModule (Submonoid.powers f) D ≃ₗ[Localization.Away f] Away D f :=
  LinearEquiv.extendScalarsOfIsLocalization (Submonoid.powers f) (Localization.Away f)
    (IsLocalizedModule.iso (Submonoid.powers f)
      (IsScalarTower.toAlgHom R D (Away D f)).toLinearMap)

instance (f : R) [Module.Finite R D] : Module.Finite (Localization.Away f) (Away D f) :=
  Module.Finite.equiv (equiv f)

/-- **Free near a point.** At a complex point `φ` of `R`, a finite étale `R`-algebra becomes free
after inverting some `f` with `φ f ≠ 0`. -/
theorem exists_free [Algebra.Etale R D] [Module.Finite R D] (φ : R →+* ℂ) :
    ∃ f : R, φ f ≠ 0 ∧ Module.Free (Localization.Away f) (Away D f) := by
  let p := RingHom.ker φ
  have : p.IsPrime := RingHom.ker_isPrime φ
  have : Module.FinitePresentation R D :=
    Module.FinitePresentation.of_finite_of_finitePresentation R D
  have : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl D) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl D) (Localization.AtPrime p)
  exact ⟨r, fun h => hr (RingHom.mem_ker.mpr h), Module.Free.of_equiv (equiv r)⟩

instance (f : R) [Algebra.Etale R D] [Module.Finite R D] :
    Algebra.Etale (Localization.Away f) (Away D f) := by
  have : IsLocalization ((Submonoid.powers f).map (algebraMap R D)) (Away D f) :=
    Localization.isLocalization
  have : Algebra.FormallyEtale (Localization.Away f) (Away D f) :=
    Algebra.FormallyEtale.localization_map (R := R) (S := D) (Rₘ := Localization.Away f)
      (Sₘ := Away D f) (Submonoid.powers f)
  have : Module.FinitePresentation R D :=
    Module.FinitePresentation.of_finite_of_finitePresentation R D
  have : Module.FinitePresentation (Localization.Away f) (Away D f) :=
    Module.FinitePresentation.of_equiv (equiv f)
  exact {}

/-! ### Points over `R_f` -/

variable (φ : R →+* ℂ) {f : R} (hf : φ f ≠ 0)

/-- The point of `R_f` extending `φ`. -/
def pointAway : Localization.Away f →+* ℂ :=
  IsLocalization.Away.lift f (g := φ) (Ne.isUnit hf)

@[simp]
theorem pointAway_algebraMap (a : R) :
    pointAway φ hf (algebraMap R (Localization.Away f) a) = φ a :=
  IsLocalization.Away.lift_eq f _ a

theorem pointAway_mk' (a : R) (s : Submonoid.powers f) :
    pointAway φ hf (IsLocalization.mk' (Localization.Away f) a s) * φ s = φ a := by
  rw [← pointAway_algebraMap φ hf (s : R), ← map_mul, IsLocalization.mk'_spec,
    pointAway_algebraMap]

theorem algebraMap_algebraMap (f : R) (a : R) :
    algebraMap D (Away D f) (algebraMap R D a) =
      algebraMap (Localization.Away f) (Away D f) (algebraMap R (Localization.Away f) a) := by
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

variable {u : Localization.Away f →+* ℂ} {φ}

theorem isUnit_sol (hu : ∀ a, u (algebraMap R (Localization.Away f) a) = φ a) (q : Sol φ D)
    (y : Algebra.algebraMapSubmonoid D (Submonoid.powers f)) : IsUnit (q.toRingHom (y : D)) := by
  obtain ⟨y, a, ha, rfl⟩ := y
  change IsUnit (q (algebraMap R D a))
  rw [q.commutes, ← hu]
  exact (IsLocalization.map_units (Localization.Away f) ⟨a, ha⟩).map u

/-- **Restriction of points along `D → D_f`** is a bijection, for every point `u` of `R_f`
over `φ`. -/
def solEquiv (hu : ∀ a, u (algebraMap R (Localization.Away f) a) = φ a) :
    Sol u (Away D f) ≃ Sol φ D where
  toFun q := ⟨q.toRingHom.comp (algebraMap D (Away D f)), fun a => by
    change q (algebraMap D (Away D f) (algebraMap R D a)) = φ a
    rw [algebraMap_algebraMap, q.commutes, hu]⟩
  invFun q := ⟨IsLocalization.lift (isUnit_sol hu q), fun b => by
    change (IsLocalization.lift (isUnit_sol hu q)).comp
      (algebraMap (Localization.Away f) (Away D f)) b = u b
    congr 1
    refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply]
    rw [← algebraMap_algebraMap, IsLocalization.lift_eq (isUnit_sol hu q) (algebraMap R D a)]
    exact (q.commutes' a).trans (hu a).symm⟩
  left_inv q := by
    cases q with
    | mk q hq =>
      dsimp only
      congr 1
      exact IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid D (Submonoid.powers f))
        (IsLocalization.lift_comp (M := Algebra.algebraMapSubmonoid D (Submonoid.powers f))
          (S := Away D f) (P := ℂ) (g := q.comp (algebraMap D (Away D f))) _)
  right_inv q := by
    cases q with
    | mk q hq =>
      dsimp only
      congr 1
      ext d
      rw [RingHom.comp_apply]
      exact IsLocalization.lift_eq (isUnit_sol hu ⟨q, hq⟩) d

theorem solEquiv_apply (hu : ∀ a, u (algebraMap R (Localization.Away f) a) = φ a)
    (q : Sol u (Away D f)) (d : D) : solEquiv hu q d = q (algebraMap D (Away D f) d) :=
  rfl

/-- A finite étale algebra has finitely many points over a complex point, free or not. -/
theorem finite_sol [Algebra.Etale R D] [Module.Finite R D] (ψ : R →+* ℂ) : Finite (Sol ψ D) := by
  obtain ⟨f, hf, hfree⟩ := exists_free (D := D) ψ
  have := Sol.finite (A := Away D f) (pointAway ψ hf)
  exact Finite.of_equiv _ (solEquiv (pointAway_algebraMap ψ hf))

/-! ### A totalized evaluation over `R_f` -/

variable {Z : Type} (ρ : Z → R →+* ℂ) {z₀ : Z} (hz₀ : ρ z₀ f ≠ 0)

open Classical in
/-- The evaluation of `R_f` at `ρ z` where `ρ z f ≠ 0`, and at `ρ z₀` elsewhere. -/
def evalAway (z : Z) : Localization.Away f →+* ℂ :=
  if h : ρ z f ≠ 0 then pointAway (ρ z) h else pointAway (ρ z₀) hz₀

theorem evalAway_of_ne {z : Z} (h : ρ z f ≠ 0) : evalAway ρ hz₀ z = pointAway (ρ z) h := by
  unfold evalAway
  split_ifs
  rfl

theorem evalAway_algebraMap {z : Z} (h : ρ z f ≠ 0) (a : R) :
    evalAway ρ hz₀ z (algebraMap R (Localization.Away f) a) = ρ z a := by
  rw [evalAway_of_ne ρ hz₀ h, pointAway_algebraMap]

/-- The totalized evaluation is holomorphic where `ρ` is and `f` does not vanish. -/
theorem contDiffOn_evalAway {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ρ : E → R →+* ℂ} {z₀ : E} (hz₀ : ρ z₀ f ≠ 0) {V : Set E}
    (hρ : ∀ r, ContDiffOn ℂ 1 (fun z => ρ z r) V) (hV : ∀ z ∈ V, ρ z f ≠ 0)
    (b : Localization.Away f) : ContDiffOn ℂ 1 (fun z => evalAway ρ hz₀ z b) V := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) b
  have hs : ∀ z ∈ V, ρ z s ≠ 0 := by
    obtain ⟨k, hk⟩ := s.2
    intro z hz
    rw [← hk, map_pow]
    exact pow_ne_zero k (hV z hz)
  refine ((hρ a).div (hρ s) hs).congr fun z hz => ?_
  rw [Pi.div_apply, evalAway_of_ne ρ hz₀ (hV z hz), eq_div_iff (hs z hz), pointAway_mk']

end SectionConjecture.LogBound.TraceCharts.LocalFree
