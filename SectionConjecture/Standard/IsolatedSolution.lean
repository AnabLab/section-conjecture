import SectionConjecture.Standard.CompactTypeSpecialFibreAut
import SectionConjecture.Standard.CoverSpecialization.FieldExtension
import SectionConjecture.Standard.IsolatedSolution.Fibre
import SectionConjecture.Standard.IsolatedSolution.GenericPoint
import SectionConjecture.Standard.IsolatedSolution.Height

/-!
# Lifting an isolated solution of a polynomial system

In the polynomial construction for §5, `prop:arbitrary-roots`, of
*The p-adic section conjecture* (6 October 2026), one needs to lift solutions
even when the residue characteristic divides the exponent. The equations
can have an isolated multiple root. A height argument and quasi-finiteness
supply a point of the generic fibre specializing to it. A dominating
valuation ring realizes the prescribed reduction.
-/

namespace SectionConjecture.Standard.IsolatedSolution

variable {R : Type*} [CommRing R] [IsDomain R]

open MvPolynomial

/-- On a one-dimensional base an isolated solution of a square system in
the special fibre admits a generic solution specializing to it. The kernel
condition records the specialization and does not require a simple root. -/
theorem exists_solution_specializing [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥)
    (c : ι → R) (F : κ → MvPolynomial ι R) (hcard : Fintype.card κ ≤ Fintype.card ι)
    (hF : ∀ i, eval c (F i) ∈ p)
    (hisol : ∀ J : Ideal (MvPolynomial ι R), J.IsPrime → (∀ i, F i ∈ J) →
      J ≤ p.comap (eval c) → J.under R = p → J = p.comap (eval c))
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (L : Type*) [Field L] [IsAlgClosed L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] :
    ∃ f : MvPolynomial ι R →ₐ[R] L, (∀ i, f (F i) = 0) ∧ RingHom.ker f ≤ p.comap (eval c) := by
  let m := p.comap (eval c)
  have : m.IsMaximal := Ideal.comap_isMaximal_of_surjective (eval c)
    (fun r ↦ ⟨C r, eval_C _⟩)
  have hm : m.under R = p := by
    ext r
    change eval c (C r) ∈ p ↔ r ∈ p
    rw [eval_C]
  obtain ⟨P, hP, hPm, hPF⟩ :=
    exists_prime_lt_comap_eval_of_card_le p hp c F hcard hF
  obtain ⟨f, hf⟩ := exists_point_with_ker (m := m) hPm
    (fun J hJ hPJ hJm hu ↦ hisol J hJ (fun i ↦ hPJ (hPF i)) hJm (hu.trans hm)) K L
  refine ⟨f, fun i ↦ ?_, hf.le.trans hPm.le⟩
  exact RingHom.mem_ker.mp (show F i ∈ RingHom.ker f by rw [hf]; exact hPF i)

/-- The valuation of a lift can be prescribed over the coefficient ring
when the valuation of the algebraic closure is unique. The lifted solution
has the same residue in every coordinate. -/
theorem lift_square_system [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥)
    (c : ι → R) (F : κ → MvPolynomial ι R) (hcard : Fintype.card κ ≤ Fintype.card ι)
    (hF : ∀ i, eval c (F i) ∈ p)
    (hisol : ∀ J : Ideal (MvPolynomial ι R), J.IsPrime → (∀ i, F i ∈ J) →
      J ≤ p.comap (eval c) → J.under R = p → J = p.comap (eval c))
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {L : Type*} [Field L] [IsAlgClosed L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (U : ValuationSubring L)
    (hu : ∀ V : ValuationSubring L, (∀ r, algebraMap R L r ∈ V) →
      (∀ r : R, r ∈ p → V.valuation (algebraMap R L r) < 1) → V = U) :
    ∃ y : ι → L, (∀ i, aeval y (F i) = 0) ∧
      ∀ i, U.valuation (y i - algebraMap R L (c i)) < 1 := by
  obtain ⟨f, hf, hker⟩ := exists_solution_specializing p hp c F hcard hF hisol K L
  have : (p.comap (eval c)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective (eval c) (fun r ↦ ⟨C r, eval_C _⟩)
  obtain ⟨V, g, hg, hm⟩ := CoverSpecialization.exists_valuationSubring_comap
    f.toRingHom (p.comap (eval c)) hker
  have hsmall (a : MvPolynomial ι R) (ha : eval c a ∈ p) : V.valuation (f a) < 1 := by
    have hx : g a ∈ IsLocalRing.maximalIdeal V := by
      change a ∈ (IsLocalRing.maximalIdeal V).comap g
      rw [hm]
      exact ha
    have he : (g a : L) = f a := hg a
    rw [← he]
    exact V.mem_nonunits_iff.mp (V.coe_mem_nonunits_iff.mpr hx)
  have hconst (r : R) : f (C r) = algebraMap R L r := f.commutes r
  have he : V = U := by
    apply hu
    · intro r
      rw [← hconst]
      exact (show (g (C r) : L) = f (C r) from hg _) ▸ (g (C r)).2
    · intro r hr
      rw [← hconst]
      exact hsmall _ (by rwa [eval_C])
  refine ⟨f ∘ X, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (DFunLike.congr_fun (aeval_unique f) (F i)).symm.trans (hf i)
  · rw [← he, Function.comp_apply, ← hconst, ← map_sub f]
    exact hsmall _ (by simp)

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A valuation dominating a valuation ring restricts to it on its fraction field. -/
private theorem comap_eq_of_dominates (O : ValuationSubring K) [Algebra O L]
    [IsScalarTower O K L] (V : ValuationSubring L) (h : ∀ r, algebraMap O L r ∈ V)
    (hm : ∀ r : O, r ∈ IsLocalRing.maximalIdeal O → V.valuation (algebraMap O L r) < 1) :
    V.comap (algebraMap K L) = O := by
  have hc (r : O) : algebraMap O L r = algebraMap K L r :=
    IsScalarTower.algebraMap_apply O K L r
  ext x
  constructor
  · intro hx
    by_contra ho
    have hx0 : x ≠ 0 := fun he ↦ ho (he.symm ▸ zero_mem O)
    let r : O := ⟨x⁻¹, (O.mem_or_inv_mem x).resolve_left ho⟩
    have hr : r ∈ IsLocalRing.maximalIdeal O :=
      O.coe_mem_nonunits_iff.mp (O.inv_mem_nonunits_iff.mpr (.inr ho))
    have hn := V.mem_nonunits_iff.mpr (hm r hr)
    rw [hc, show (r : K) = x⁻¹ from rfl, map_inv₀, V.inv_mem_nonunits_iff] at hn
    exact hn.elim ((map_ne_zero (algebraMap K L)).mpr hx0)
      (fun hn' ↦ hn' hx)
  · intro hx
    change algebraMap K L x ∈ V
    simpa only [hc] using h ⟨x, hx⟩

universe u

/-- Henselian version for a fixed algebraic closure and extension of the
valuation. It suffices to test the special fibre on geometric solutions. -/
theorem lift_of_integral {K : Type u} [Field K] (O : ValuationSubring K)
    [HenselianLocalRing O] [IsNoetherianRing O] [Ring.KrullDimLE 1 O]
    (hp : IsLocalRing.maximalIdeal O ≠ ⊥) {ι : Type u} {κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → O) (F : κ → MvPolynomial ι O) (hcard : Fintype.card κ ≤ Fintype.card ι)
    (hF : ∀ i, eval c (F i) ∈ IsLocalRing.maximalIdeal O)
    (hisol : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra O E],
      RingHom.ker (algebraMap O E) = IsLocalRing.maximalIdeal O → ∀ y : ι → E,
      (∀ i, aeval y (F i) = 0) →
      (∀ a : MvPolynomial ι O, eval c a ∉ IsLocalRing.maximalIdeal O → aeval y a ≠ 0) →
      ∀ i, IsIntegral O (y i))
    {L : Type*} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L]
    [Algebra O L] [IsScalarTower O K L]
    (U : ValuationSubring L) (hU : U.comap (algebraMap K L) = O) :
    ∃ y : ι → L, (∀ i, aeval y (F i) = 0) ∧
      ∀ i, U.valuation (y i - algebraMap O L (c i)) < 1 := by
  refine lift_square_system _ hp c F hcard hF ?_ K U ?_
  · intro J hJ
    exact isolated_of_integral _ c F hisol J
  · intro V h hm
    exact ValuationSubring.eq_of_comap_eq_of_henselian (comap_eq_of_dominates O V h hm) hU

end SectionConjecture.Standard.IsolatedSolution
