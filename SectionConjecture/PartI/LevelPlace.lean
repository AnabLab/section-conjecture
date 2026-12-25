import SectionConjecture.Standard.PadicPlace
import OAI.NumberTheory.ShaAV.Statement.Place

/-!
# The place below an embedding into `ℂ_ℓ`

For the logarithm step of draft Theorem 7.5 (`exists_coeff_of_jointLogTest` in
`PartI/LevelLogs.lean`; layerfinite.tex l.240–242: "the logarithm condition passes down [...]
through the factor projection by functoriality"), an embedding `σ : K → ℂ_ℓ` is compared with the
logarithm test at the place `w = cpPlace σ` below it, through the continuous extension
`K_w → ℂ_ℓ` of `σ` (`Standard.adicCompletionToCp`).

* `norm_natCast_lt_one_cpPlace`: `w` lies above `ℓ`, so it is one of the places of the test
  (`JointLogTest`).
* `padicRingHom_ext`: continuous ring maps out of `ℚ_ℓ` agree, as `ℚ` is dense in `ℚ_ℓ`. So the
  map `ℚ_ℓ → K_w` of the test, followed by `K_w → ℂ_ℓ`, is the inclusion `ℚ_ℓ → ℂ_ℓ`.
-/

open IsDedekindDomain
open scoped NumberField

namespace SectionConjecture.PartI

/-- **Continuous ring maps out of `ℚ_p` agree** (for `B(ℚ_ℓ) = ∏_{v ∣ ℓ} F_b(K_v)` in draft
Theorem 7.5, layerfinite.tex l.243–244: the map `ℚ_ℓ → K_v` of the test, followed by
`K_v → ℂ_ℓ`, is the inclusion). Two continuous ring maps from `ℚ_p` to a Hausdorff ring agree on
`ℚ`, which is dense in `ℚ_p`. -/
theorem padicRingHom_ext {p : ℕ} [Fact p.Prime] {M : Type*} [Semiring M] [TopologicalSpace M]
    [T2Space M] {f g : ℚ_[p] →+* M} (hf : Continuous f) (hg : Continuous g) : f = g := by
  have h : (f : ℚ_[p] → M) ∘ ((↑) : ℚ → ℚ_[p]) = g ∘ ((↑) : ℚ → ℚ_[p]) := by
    funext q
    exact RingHom.congr_fun (RingHom.ext_rat (f.comp (Rat.castHom ℚ_[p]))
      (g.comp (Rat.castHom ℚ_[p]))) q
  exact RingHom.coe_inj ((Padic.denseRange_ratCast p).equalizer hf hg h)

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- **The place of an embedding `σ : K → ℂ_p` lies above `p`** (for `B(ℚ_ℓ) = ∏_{v ∣ ℓ} F_b(K_v)`
in draft Theorem 7.5, layerfinite.tex l.243–244): `p` has norm less than one in the completion at
`cpPlace σ`, so this place is one of those of the logarithm test (`JointLogTest`). -/
theorem norm_natCast_lt_one_cpPlace (σ : K →+* ℂ_[p]) :
    ‖(p : (SAV.Place.finite (Standard.cpPlace σ)).Completion)‖ < 1 := by
  have hm : (p : 𝓞 K) ∈ (Standard.cpPlace σ).asIdeal := by
    rw [Standard.mem_cpPlace_iff, show ((p : 𝓞 K) : K) = p by simp, map_natCast,
      show ((p : ℂ_[p])) = ((p : ℚ_[p]) : ℂ_[p]) by simp, PadicComplex.norm_extends',
      Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  have h := (NumberField.FinitePlace.norm_lt_one_iff_mem K (Standard.cpPlace σ) (p : 𝓞 K)).mpr hm
  have h' : ‖(p : (Standard.cpPlace σ).adicCompletion K)‖ < 1 := by
    simpa only [map_natCast] using h
  exact h'

end SectionConjecture.PartI
