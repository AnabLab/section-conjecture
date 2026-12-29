import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.InvariantSum
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BaseChangeKernel
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BaseChangeTower
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.Brauer.SumFormula
import SectionConjecture.Standard.BrauerReciprocity.CyclotomicLocalDegree

/-!
# Local splitting of global Brauer classes by cyclic cyclotomic extensions

The three steps of the proof of J. S. Milne, *Class Field Theory*, version 4.03, Chapter VII,
Proposition 7.2 (p. 220), that every Brauer class of a number field splits over a cyclic
cyclotomic extension:

* a global Brauer class is locally trivial at almost every finite place;
* an extension of number fields splits a class killed by `m` once its local degrees above the
  places where the class is locally nontrivial are multiples of `m` and the class is trivial at
  the real places below the real places of the extension (Hasse principle);
* there is a totally complex cyclic cyclotomic extension whose local degrees at finitely many
  given finite places are multiples of a given integer (Milne, Lemma 7.3).

Here `K_v` is `v.adicCompletion K`, and for a place `w` of `L` over `v` the extension `L_w / K_v`
is the algebra `IsDedekindDomain.HeightOneSpectrum.adicCompletionExtensionAlgebra`. It is a
finite extension, so `Module.finrank K_v L_w` is the local degree `[L_w : K_v]`.
-/

open IsDedekindDomain NumberField TauCeti.ClassFieldTheory
open scoped AdicCompletionExtension

namespace SectionConjecture.Standard

/-- **Standard result.** A Brauer class of a number field is locally trivial at all but finitely
many finite places.

J. S. Milne, *Class Field Theory*, version 4.03, Chapter VII, proof of Proposition 7.2 (p. 220:
`inv_v(β_v) = 0` for almost all `v`, because `H²(L/K)` maps into the direct sum
`H²(G, I_L) = ⊕_v H²(L_v/K_v)` of Proposition 2.5(b), p. 205). The class is inflated from a
finite Galois extension `E/K`, by a cocycle with values in the `S`-units for a finite set `S`
containing the places ramified in `E`, and the cohomology of the units of an unramified local
extension vanishes (Milne, Chapter III, Proposition 1.1, p. 97). TauCeti proves this upstream as
`TauCeti.ClassFieldTheory.hasFiniteSupport_finiteInvAt`
(`TauCeti/NumberTheory/ClassFieldTheory/Global/InvariantSum.lean`), not in the pinned version;
the proof here uses its port in `Ported/TauCeti/ClassFieldTheory/Global/InvariantSum.lean`. -/
theorem finite_setOf_brBaseChange_adicCompletion_ne_zero (K : Type) [Field K] [NumberField K]
    (x : Br K) :
    {v : HeightOneSpectrum (𝓞 K) | brBaseChange K (v.adicCompletion K) x ≠ 0}.Finite :=
  (hasFiniteSupport_finiteInvAt K x).subset fun v hv ↦ mt (finiteInvAt_eq_zero_iff K v x).1 hv

/-- **Standard result.** Let `L/K` be an extension of number fields and `x` a Brauer class of `K`
killed by `m`. If `m` divides the local degree `[L_w : K_v]` at every finite place `w` of `L`
over a finite place `v` of `K` where `x` is locally nontrivial, and `x` is trivial at the real
place of `K` below each real embedding of `L`, then `x` splits over `L`.

J. S. Milne, *Class Field Theory*, version 4.03, Chapter VII, proof of Proposition 7.2 (p. 220).
At a finite place, `inv_w (x_L) = [L_w : K_v] · inv_v (x)` (Chapter III, Theorem 2.1, p. 103),
which vanishes since `m · inv_v (x) = 0`; at a real place `w` of `L`, `L_w = K_v = ℝ`; and
`Br ℂ = 0`. So `x_L` is locally trivial everywhere, and vanishes by the Hasse principle,
Chapter VII, Theorem 7.1 (p. 219). TauCeti proves this upstream as
`TauCeti.ClassFieldTheory.brBaseChange_eq_zero_of_dvd_finrank_adicCompletion`
(`TauCeti/NumberTheory/ClassFieldTheory/Global/Brauer/Splitting.lean`), not in the pinned
version. The proof here uses the ports of the Hasse principle
`TauCeti.ClassFieldTheory.brLocalization_injective`
(`Ported/TauCeti/ClassFieldTheory/Global/Brauer/SumFormula.lean`) and of
`brBaseChange_brBaseChange` and `brBaseChange_eq_zero_of_dvd_finrank`
(`Ported/TauCeti/ClassFieldTheory/Brauer/BaseChangeTower.lean`). -/
theorem brBaseChange_eq_zero_of_dvd_finrank_adicCompletion (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {m : ℕ} {x : Br K} (hx : m • x = 0)
    (hfin : ∀ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
      [w.asIdeal.LiesOver v.asIdeal], brBaseChange K (v.adicCompletion K) x ≠ 0 →
        m ∣ Module.finrank (v.adicCompletion K) (w.adicCompletion L))
    (hreal : ∀ σ : L →+* ℝ, letI : Algebra K ℝ := (σ.comp (algebraMap K L)).toAlgebra
      brBaseChange K ℝ x = 0) :
    brBaseChange K L x = 0 := by
  refine brLocalization_injective L ?_
  rw [map_zero]
  refine Prod.ext (DFinsupp.ext fun w ↦ ?_) (funext fun w ↦ ?_)
  · -- `x_L` at `w ∣ v` is the base change of `x_v`, which is zero or dies in `L_w / K_v`.
    rw [brLocalization_fst_apply]
    let v := w.under (𝓞 K)
    have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    have : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) :=
      .of_algebraMap_eq fun r ↦ (IsScalarTower.algebraMap_apply K L (w.adicCompletion L) r).trans
        (HeightOneSpectrum.adicCompletionExtension_coe K L v w r).symm
    rw [brBaseChange_brBaseChange K L (w.adicCompletion L),
      ← brBaseChange_brBaseChange K (v.adicCompletion K) (w.adicCompletion L)]
    by_cases hv : brBaseChange K (v.adicCompletion K) x = 0
    · rw [hv, map_zero]
      rfl
    · exact brBaseChange_eq_zero_of_dvd_finrank _ _ (hfin v w hv) _
        (by rw [← map_nsmul, hx, map_zero])
  · rw [brLocalization_snd_apply]
    rcases w.isReal_or_isComplex with hw | hw
    · -- `L_w ≃ ℝ` over `L`, so `x_L` at `w` is the base change of `x_ℝ`.
      let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
      let σ : L →+* ℝ := (e : w.Completion →+* ℝ).comp (algebraMap L w.Completion)
      let : Algebra K ℝ := (σ.comp (algebraMap K L)).toAlgebra
      let : Algebra ℝ w.Completion := (e.symm : ℝ →+* w.Completion).toAlgebra
      let : Algebra K w.Completion := ((algebraMap L w.Completion).comp (algebraMap K L)).toAlgebra
      have : IsScalarTower K L w.Completion := .of_algebraMap_eq fun _ ↦ rfl
      have : IsScalarTower K ℝ w.Completion :=
        .of_algebraMap_eq fun r ↦ (e.symm_apply_apply _).symm
      rw [brBaseChange_brBaseChange K L w.Completion,
        ← brBaseChange_brBaseChange K ℝ w.Completion, hreal σ, map_zero]
      rfl
    · -- `L_w ≃ ℂ` is separably closed, so its Brauer group is trivial.
      let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
      have : IsSepClosed w.Completion := by
        have := IsAlgClosed.of_ringEquiv ℂ w.Completion e.symm
        infer_instance
      exact Subsingleton.elim _ _

/-- **Standard result.** Given a number field `K`, a finite set `S` of finite places of `K` and an
integer `m > 0`, there is a totally complex cyclic cyclotomic extension `L` of `K` such that `m`
divides the local degree `[L_w : K_v]` at every place `w` of `L` over a place `v ∈ S`.

J. S. Milne, *Class Field Theory*, version 4.03, Chapter VII, Lemma 7.3 (p. 220). Milne's proof
takes, for primes `ℓ`, the fixed field `L(ℓ^r)` of the subgroup `Δ` of order `ℓ - 1` (resp. `2`)
of `Gal(ℚ(ζ_{ℓ^r})/ℚ)`. For `ℓ` odd, `Δ` contains complex conjugation, so `L(ℓ^r)` is totally
real; for `ℓ = 2` one must take `Δ = {1, 2^{r-1} - 1}`, so that `L(2^r) = ℚ(ζ - ζ⁻¹)` is cyclic of
degree `2^{r-2}` and, for `r ≥ 3`, totally complex. With that choice, the compositum of the
`L(ℓ^r)` for distinct `ℓ`, including `ℓ = 2`, is a totally complex cyclic extension of `ℚ`, and
its compositum with `K` has the required properties. TauCeti proves the local part upstream for
each `ℓ` separately (`TauCeti.ClassFieldTheory.eventually_exists_isCyclic_brLocalization_eq_zero`,
`TauCeti/NumberTheory/ClassFieldTheory/Global/Cyclotomic/Splitting.lean`), with cyclic subfields
whose degrees for distinct `ℓ` need not be coprime; it is not in the pinned version. This needs
further decomposition. -/
theorem exists_isCyclic_cyclotomic_dvd_finrank_adicCompletion (K : Type) [Field K]
    [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) {m : ℕ} (hm : m ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L) ∧
      (∃ (N : ℕ) (_ : NeZero N), Nonempty (L →ₐ[K] CyclotomicField N K)) ∧
      IsTotallyComplex L ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
        [w.asIdeal.LiesOver v.asIdeal], v ∈ S →
          m ∣ Module.finrank (v.adicCompletion K) (w.adicCompletion L) := by
  obtain ⟨N, hN, h⟩ := exists_isCyclic_dvd_ramificationIdx_mul_inertiaDeg K S (n := 2 * m)
    (mul_ne_zero two_ne_zero hm)
  have hN : NeZero N := ⟨hN⟩
  obtain ⟨E, hcyc, -, hcx, hdeg⟩ := h N hN dvd_rfl
  have := IsCyclotomicExtension.isAbelianGalois {N} K (CyclotomicField N K)
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, hcyc,
    ⟨N, hN, ⟨E.val⟩⟩, hcx (dvd_mul_right 2 m), fun v w _ hv ↦ ?_⟩
  have : Finite (𝓞 E ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  rw [HeightOneSpectrum.finrank_adicCompletion]
  exact (dvd_mul_left m 2).trans (hdeg v hv w.asIdeal)

/-- A totally complex field has no real embedding. -/
theorem isEmpty_ringHom_real_of_isTotallyComplex (L : Type) [Field L] [IsTotallyComplex L] :
    IsEmpty (L →+* ℝ) := by
  refine ⟨fun σ ↦ ?_⟩
  have h := IsTotallyComplex.isComplex (InfinitePlace.mk (Complex.ofRealHom.comp σ))
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_mk_iff] at h
  exact h (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun a ↦ by simp))

end SectionConjecture.Standard
