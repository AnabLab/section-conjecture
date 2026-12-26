import SectionConjecture.Standard.StrictInertia
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import SectionConjecture.Standard.InertiaFieldUnramified
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.RamificationGroup

/-!
# The valuation ring of the inertia field

Let `W` be a valuation subring of an algebraic closure `Ω` of a field `k`. The inertia field
`inertiaField k W` consists of the elements of the separable closure of `k` in `Ω` fixed by the
inertia group of `W`. Its valuation ring `W ∩ T` is the strict henselization of `W ∩ k`:
* it is a henselian local ring with separably closed residue field
  (`henselianLocalRing_inertiaField`);
* it is a discrete valuation ring when `W ∩ k` is one (`isDiscreteValuationRing_inertiaField`).

So a curve with a good model over the discrete valuation ring `W ∩ k` has a point over the
inertia field, and the Néron–Ogg–Shafarevich criterion compares good reduction over `k` and
over the inertia field (`Standard/PicardZeroReduction.lean`).
-/

namespace SectionConjecture.Standard

variable (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

/-- The inertia field of a valuation subring `W` of `Ω` over `k`: the elements of the separable
closure of `k` in `Ω` fixed by the inertia group of `W`, that is, by the automorphisms of `Ω / k`
that preserve `W` and act trivially on its residue field. -/
noncomputable abbrev inertiaField (W : ValuationSubring Ω) : IntermediateField k Ω :=
  IntermediateField.fixedField ((W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype) ⊓
    separableClosure k Ω

/-- **Standard result.** The valuation ring of the inertia field is strictly henselian.

Let `Ω` be an algebraic closure of a field `k`, `W` a valuation subring of `Ω`, and
`T = inertiaField k W`. Then `W ∩ T` is a henselian local ring with separably closed residue
field: it is the strict henselization of the valuation ring `W ∩ k`.

Stacks Project, Section 58.13 (Tag 0BSD) and Lemma 58.13.1 (Tag 0BSW) with its proof: for a
normal local ring `A` with fraction field `K`, the integral closure `A^{sep}` of `A` in a
separable closure `K^{sep}`, a maximal ideal `𝔪^{sep}` of `A^{sep}` and its inertia group
`I ⊆ Gal(K^{sep} / K)`, the strict henselization of `A` is `A^{sh} = ((A^{sep})_{𝔪^{sep}})^I`.
It is strictly henselian, with residue field a separable algebraic closure of the residue field
of `A` (Stacks, Lemma 10.155.2, Tag 04GP). Here `A = W ∩ k` is a valuation ring, `K^{sep}` is
the separable closure of `k` in `Ω`, and `(A^{sep})_{𝔪^{sep}} = W ∩ K^{sep}` for the centre
`𝔪^{sep}` of `W` on `A^{sep}`. Restriction to `K^{sep}` identifies the automorphisms of `Ω / k`
with `Gal(K^{sep} / k)`, and the inertia group of `W` with that of `W ∩ K^{sep}`, because
`Ω / K^{sep}` is purely inseparable.

In characteristic zero, where `K^{sep} = Ω`, this is
`Standard.exists_henselianLocalRing_inertiaField` (`Standard/CoverSpecialization.lean`).
Searched Mathlib, TauCeti and openai/math: Mathlib has the decomposition and inertia subgroups
of a valuation subring, and inertia fields of finite Galois extensions of Dedekind domains
(`IsInertiaField`); openai/math has strictly henselian local rings (`StrictHenselian`) and the
valuation rings of algebraically closed fields (`strictHenselian_val`); none has inertia fields
of valuations in infinite extensions.
Proof: from `Inertia.lifts_inertiaField` and `Inertia.strict_of_lifts_along`. -/
theorem henselianLocalRing_inertiaField [IsAlgClosure k Ω] (W : ValuationSubring Ω) :
    HenselianLocalRing (W.comap (algebraMap (inertiaField k W) Ω)) ∧
      IsSepClosed (IsLocalRing.ResidueField (W.comap (algebraMap (inertiaField k W) Ω))) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have : IsAlgClosed (IsLocalRing.ResidueField W) :=
    (OAI.NumberTheory.Transcendence.Deep.aic_val W).residueField
  have := Inertia.isLocalHom_restrict_comap W (algebraMap (inertiaField k W) Ω)
  exact Inertia.strict_of_lifts_along _ (Inertia.lifts_inertiaField k W)

/-- **Standard result.** The inertia field is unramified: if `W ∩ k` is a discrete valuation
ring, so is the valuation ring `W ∩ T` of the inertia field `T = inertiaField k W`, for a
valuation subring `W` of an algebraic closure `Ω` of `k`.

`W ∩ T` is the strict henselization of `W ∩ k` (Stacks Project, Lemma 58.13.1, Tag 0BSW, and
its proof; see `henselianLocalRing_inertiaField`). The strict henselization of a noetherian
local ring is noetherian (Stacks, Lemma 15.47.3, Tag 06LJ) of the same dimension (Lemma 15.47.7,
Tag 06LK), and it is regular when the ring is (Lemma 15.47.10, Tag 06LN). So `W ∩ T` is a
regular local ring of dimension one, that is, a discrete valuation ring (Stacks,
Lemma 10.119.7, Tag 00PD).

Searched Mathlib, TauCeti and openai/math: Mathlib has inertia fields of finite Galois
extensions of Dedekind domains (`IsInertiaField`), but none has the strict henselization of a
discrete valuation ring or the inertia field of a valuation in an infinite extension.
This needs further decomposition. -/
theorem isDiscreteValuationRing_inertiaField [IsAlgClosure k Ω] (W : ValuationSubring Ω)
    [IsDiscreteValuationRing (W.comap (algebraMap k Ω))] :
    IsDiscreteValuationRing (W.comap (algebraMap (inertiaField k W) Ω)) :=
  InertiaFieldUnramified.isDiscreteValuationRing_comap W

/-- **The residue field extension of an algebraic extension of valued fields is algebraic.**
Let `L / K` be algebraic and `W` a valuation ring of `L`. Then the residue field of `W` is
algebraic over the residue field of `W ∩ K`. For `x ∈ W` and a nonzero polynomial `f` over `K`
with `f(x) = 0`, divide `f` by a coefficient `c` of largest valuation: the quotient has
coefficients in `W ∩ K` and the coefficient `1` at the place of `c`, so its reduction is a
nonzero polynomial vanishing at the residue class of `x`. -/
theorem isAlgebraic_residueField_comap {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (W : ValuationSubring L) :
    haveI := Inertia.isLocalHom_restrict_comap W (algebraMap K L)
    letI := (IsLocalRing.ResidueField.map
      ((algebraMap K L).restrict (W.comap (algebraMap K L)) W fun _ ↦ id)).toAlgebra
    Algebra.IsAlgebraic (IsLocalRing.ResidueField (W.comap (algebraMap K L)))
      (IsLocalRing.ResidueField W) := by
  set O := W.comap (algebraMap K L)
  set ι : O →+* W := (algebraMap K L).restrict O W fun _ ↦ id
  have := Inertia.isLocalHom_restrict_comap W (algebraMap K L)
  let := (IsLocalRing.ResidueField.map ι).toAlgebra
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨f, hf0, hfx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (x : L)
  obtain ⟨j, hj, hmax⟩ := f.support.exists_max_image (fun i ↦ O.valuation (f.coeff i))
    (Polynomial.support_nonempty.mpr hf0)
  have hc : f.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hc' : 0 < O.valuation (f.coeff j) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
  set g := Polynomial.C (f.coeff j)⁻¹ * f
  have hmem : (↑g.coeffs : Set K) ⊆ O.toSubring := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    change _ ∈ O
    rw [Polynomial.coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hi' : i ∈ f.support
    · exact (inv_mul_le_one₀ hc').mpr (hmax i hi')
    · rw [Polynomial.notMem_support_iff.mp hi', map_zero, mul_zero]
      exact zero_le_one
  let G : Polynomial O := g.toSubring O.toSubring hmem
  have hGj : G.coeff j = 1 := Subtype.ext <| by
    rw [Polynomial.coeff_toSubring, Polynomial.coeff_C_mul, inv_mul_cancel₀ hc]
    rfl
  have hGx : G.eval₂ ι x = 0 := Subtype.ext <| by
    change W.subtype (G.eval₂ ι x) = W.subtype 0
    rw [Polynomial.hom_eval₂, map_zero]
    change G.eval₂ ((algebraMap K L).comp O.toSubring.subtype) (x : L) = 0
    rw [← Polynomial.eval₂_map, Polynomial.map_toSubring, ← Polynomial.aeval_def, map_mul,
      Polynomial.aeval_C, hfx, mul_zero]
  refine ⟨G.map (IsLocalRing.residue O), fun h ↦ ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · j) h
    simp only [Polynomial.coeff_map, hGj, map_one, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra,
      IsLocalRing.ResidueField.map_comp_residue, ← Polynomial.hom_eval₂, hGx, map_zero]

/-- **The residue field of the inertia field is algebraically closed when that of `W ∩ k` is
perfect.** It is separably closed (`henselianLocalRing_inertiaField`) and algebraic over the
residue field of `W ∩ k` (`isAlgebraic_residueField_comap`), hence perfect
(`Algebra.IsAlgebraic.perfectField`); a perfect separably closed field is algebraically closed.
-/
theorem isAlgClosed_residueField_inertiaField [IsAlgClosure k Ω] (W : ValuationSubring Ω)
    [PerfectField (IsLocalRing.ResidueField (W.comap (algebraMap k Ω)))] :
    IsAlgClosed (IsLocalRing.ResidueField (W.comap (algebraMap (inertiaField k W) Ω))) := by
  have : Algebra.IsAlgebraic k Ω := IsAlgClosure.isAlgebraic
  obtain ⟨-, _⟩ := henselianLocalRing_inertiaField k W
  set W' := W.comap (algebraMap (inertiaField k W) Ω)
  have hW : W'.comap (algebraMap k (inertiaField k W)) = W.comap (algebraMap k Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have : PerfectField (IsLocalRing.ResidueField (W'.comap (algebraMap k (inertiaField k W)))) := by
    rw [hW]
    infer_instance
  have := Inertia.isLocalHom_restrict_comap W' (algebraMap k (inertiaField k W))
  let := (IsLocalRing.ResidueField.map ((algebraMap k (inertiaField k W)).restrict
    (W'.comap (algebraMap k (inertiaField k W))) W' fun _ ↦ id)).toAlgebra
  have : Algebra.IsAlgebraic (IsLocalRing.ResidueField
      (W'.comap (algebraMap k (inertiaField k W)))) (IsLocalRing.ResidueField W') :=
    isAlgebraic_residueField_comap (K := k) W'
  have : PerfectField (IsLocalRing.ResidueField W') :=
    Algebra.IsAlgebraic.perfectField (IsLocalRing.ResidueField
      (W'.comap (algebraMap k (inertiaField k W))))
  infer_instance

end SectionConjecture.Standard
