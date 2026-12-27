import OAI.RingTheory.Dimension.KrullDimension
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.GoingUp
import SectionConjecture.Phase2.FiniteProjection.Forms

/-!
# Homogeneous primes and finite projections

Preparations for `prop:minimal-products` in §5 of *The Abelian Zilber–Pink Conjecture* (24
September 2026, `05-minimal.tex`). The factors of the auxiliary products are treated as homogeneous
prime ideals `p` of the polynomial ring in the homogeneous coordinates. If `r` linear forms `t` have
no common zero on the cone of `p` apart from the origin, and `p` has codimension `|σ| - r`, the
projection by `t` is finite and surjective. Over a general point of the target there is a point of
the cone at which a given polynomial outside `p` does not vanish (`exists_point_over`).
-/

open MvPolynomial OAI.RingTheory.Dimension

namespace SectionConjecture.Phase2.MinimalProducts

open FiniteProjection

variable {k σ : Type} [Field k]

/-- An ideal which contains the homogeneous components of its elements. -/
def IsHom (p : Ideal (MvPolynomial σ k)) : Prop :=
  ∀ P ∈ p, ∀ n, homogeneousComponent n P ∈ p

/-- The linear forms `t` have no common zero on the zero locus of `p` except the origin. -/
def NoZero [Fintype σ] {r : ℕ} (p : Ideal (MvPolynomial σ k)) (t : Fin r → σ → k) : Prop :=
  ∀ v ∈ zeroLocus k p, (∀ i, ∑ j, t i j * v j = 0) → v = 0

theorem isHom_iff {p : Ideal (MvPolynomial σ k)} :
    letI := gradedAlgebra (σ := σ) (R := k)
    IsHom p ↔ p.IsHomogeneous (homogeneousSubmodule σ k) := by
  let _ := gradedAlgebra (σ := σ) (R := k)
  refine ⟨fun h n P hP => ?_, fun h P hP n => ?_⟩
  · have h1 := decomposition.decompose'_apply P n
    exact (congrArg (· ∈ p) h1).mpr (h P hP n)
  · have h1 := decomposition.decompose'_apply P n
    exact (congrArg (· ∈ p) h1).mp (h n hP)

theorem IsHom.sup_span {p : Ideal (MvPolynomial σ k)} (hp : IsHom p) {P : MvPolynomial σ k} {e : ℕ}
    (hP : P.IsHomogeneous e) : IsHom (p ⊔ Ideal.span {P}) := by
  let _ := gradedAlgebra (σ := σ) (R := k)
  rw [isHom_iff] at hp ⊢
  refine hp.sup (Ideal.homogeneous_span _ _ ?_)
  rintro _ rfl
  exact ⟨e, hP⟩

/-- Minimal primes over a homogeneous ideal are homogeneous. -/
theorem IsHom.of_mem_minimalPrimes {J q : Ideal (MvPolynomial σ k)} (hJ : IsHom J)
    (hq : q ∈ J.minimalPrimes) : IsHom q := by
  let _ := gradedAlgebra (σ := σ) (R := k)
  rw [isHom_iff] at hJ ⊢
  have h1 := hq.1.1.homogeneousCore (𝒜 := homogeneousSubmodule σ k)
  have h2 := Ideal.toIdeal_homogeneousCore_le (homogeneousSubmodule σ k) q
  have h3 : J ≤ (q.homogeneousCore (homogeneousSubmodule σ k)).toIdeal := by
    rw [← hJ.toIdeal_homogeneousCore_eq_self]
    exact Ideal.homogeneousCore_mono _ hq.1.2
  rw [← le_antisymm h2 (hq.2 ⟨h1, h3⟩ h2)]
  exact HomogeneousIdeal.isHomogeneous _

/-- The zero locus of a homogeneous ideal is a cone. -/
theorem IsHom.isCone {p : Ideal (MvPolynomial σ k)} (hp : IsHom p) : IsCone (zeroLocus k p) := by
  intro v hv c P hP
  rw [← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [aeval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous n P),
    hv _ (hp P hP n), mul_zero]

variable [Fintype σ]

/-- **Krull's principal ideal theorem** in the exact form used for the components of a hypersurface
section: the codimension grows by one. -/
theorem height_of_mem_minimalPrimes {p q : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    {P : MvPolynomial σ k} (hP : P ∉ p) (hq : q ∈ (p ⊔ Ideal.span {P}).minimalPrimes) :
    q.height = p.height + 1 := by
  have hqp : q.IsPrime := hq.1.1
  have hpq : p ≤ q := le_sup_left.trans hq.1.2
  have hPq : P ∈ q := hq.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P))
  refine le_antisymm ?_ (Ideal.height_add_one_le_of_lt_of_isPrime
    (lt_of_le_of_ne hpq fun h => hP (h ▸ hPq)))
  let π := Ideal.Quotient.mk p
  have hker : RingHom.ker π ≤ q := by rwa [Ideal.mk_ker]
  have hcomap : (q.map π).comap π = q := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
  have hq' : (q.map π).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hmin : q.map π ∈ (Ideal.span {π P}).minimalPrimes := by
    refine ⟨⟨hq', ?_⟩, fun a ⟨ha, hPa⟩ haq => ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem _ hPq
    · have h1 : q ≤ a.comap π := by
        refine hq.2 ⟨Ideal.comap_isPrime _ _, sup_le ?_ ?_⟩ ?_
        · intro x hx
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
          exact a.zero_mem
        · rw [Ideal.span_singleton_le_iff_mem]
          exact hPa (Ideal.mem_span_singleton_self _)
        · rw [← hcomap]
          exact Ideal.comap_mono haq
      exact Ideal.map_le_iff_le_comap.mpr h1
  have h1 : (q.map π).height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  have h2 := height_add_enatTrdeg_quotient k p
  have h3 := height_add_enatTrdeg_quotient k q
  have h4 := height_add_enatTrdeg_quotient k (q.map π)
  have e : ((MvPolynomial σ k ⧸ p) ⧸ q.map π) ≃ₐ[k] MvPolynomial σ k ⧸ q :=
    DoubleQuot.quotQuotEquivQuotOfLEₐ k hpq
  rw [enatTrdeg_eq_of_algEquiv e] at h4
  have hf : enatTrdeg k (MvPolynomial σ k ⧸ q) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := enatTrdeg k (MvPolynomial σ k)) ?_ (h3 ▸ le_add_self)
    rw [enatTrdeg_mvPolynomial, ENat.card_eq_coe_fintype_card]
    exact ENat.natCast_ne_top _
  rw [← ENat.add_le_add_iff_right hf, h3, ← h2, ← h4, add_assoc]
  gcongr

variable {r : ℕ}

/-- The projection by linear forms without common zeros. -/
noncomputable def projHom (p : Ideal (MvPolynomial σ k)) (t : Fin r → σ → k) :
    MvPolynomial (Fin r) k →ₐ[k] MvPolynomial σ k ⧸ p :=
  (Ideal.Quotient.mkₐ k p).comp (aeval fun i => lin (t i))

variable [IsAlgClosed k]

/-- The coordinate ring is integral over the linear forms. -/
theorem projHom_isIntegral {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    {t : Fin r → σ → k} (ht : NoZero p t) : (projHom p t).toRingHom.IsIntegral := by
  have : Infinite k := IsAlgClosed.instInfinite
  have hrad : vanishingIdeal k (zeroLocus k p) = p := IsPrime.vanishingIdeal_zeroLocus p
  have h := proj_isIntegral hh.isCone t fun q hq hpq hL j => by
    have h1 : X j ∈ vanishingIdeal k (zeroLocus k q) := by
      rw [mem_vanishingIdeal_iff]
      intro v hv
      have := ht v (fun P hP => hv P (hpq (hrad.ge hP))) fun i => by simpa using hv _ (hL i)
      simp [this]
    rwa [IsPrime.vanishingIdeal_zeroLocus] at h1
  have aux : ∀ q, q = p → (((Ideal.Quotient.mkₐ k q).comp
      (aeval fun i => lin (t i))).toRingHom.IsIntegral ↔ (projHom p t).toRingHom.IsIntegral) := by
    rintro _ rfl
    rfl
  refine (aux _ hrad).mp ?_
  have : proj (zeroLocus k p) t = (Ideal.Quotient.mkₐ k _).comp (aeval fun i => lin (t i)) := by
    ext i
    simp [proj]
  rwa [← this]

/-- In the right codimension the linear forms are algebraically independent. -/
theorem projHom_injective {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    (hr : p.height + r = Fintype.card σ) {t : Fin r → σ → k} (ht : NoZero p t) :
    Function.Injective (projHom p t) := by
  have hi := projHom_isIntegral hh ht
  rw [injective_iff_map_eq_zero]
  by_contra! hne
  obtain ⟨P, hP, hP0⟩ := hne
  set K := RingHom.ker (projHom p t)
  have hK : K.IsPrime := RingHom.ker_isPrime _
  have hK0 : ⊥ < K := bot_lt_iff_ne_bot.mpr fun h => hP0 (by
    rw [← Ideal.mem_bot, ← h]
    exact hP)
  have h1 := height_add_enatTrdeg_quotient k K
  let g : (MvPolynomial (Fin r) k ⧸ K) →ₐ[k] MvPolynomial σ k ⧸ p := Ideal.kerLiftAlg (projHom p t)
  have hg : Function.Injective g := Ideal.kerLiftAlg_injective _
  have hgi : g.toRingHom.IsIntegral := by
    refine RingHom.IsIntegral.tower_top (Ideal.Quotient.mk K) g.toRingHom ?_
    have : g.toRingHom.comp (Ideal.Quotient.mk K) = (projHom p t).toRingHom :=
      RingHom.ext fun _ => rfl
    rwa [this]
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin r) k ⧸ K) (MvPolynomial σ k ⧸ p) :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin r) k ⧸ K) (MvPolynomial σ k ⧸ p) := ⟨hgi⟩
  have : FaithfulSMul (MvPolynomial (Fin r) k ⧸ K) (MvPolynomial σ k ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have h2 := enatTrdeg_eq_of_isIntegral k (MvPolynomial (Fin r) k ⧸ K) (MvPolynomial σ k ⧸ p)
  have h3 := height_add_enatTrdeg_quotient k p
  rw [enatTrdeg_mvPolynomial, ENat.card_eq_coe_fintype_card] at h1 h3
  rw [Fintype.card_fin, ← h2] at h1
  have hp1 : p.height ≠ ⊤ := fun h => by simp [h] at hr
  rw [← hr] at h3
  replace h3 := le_antisymm ((ENat.add_le_add_iff_left hp1).mp h3.le)
    ((ENat.add_le_add_iff_left hp1).mp h3.ge)
  rw [h3] at h1
  have h4 : K.height = 0 := by
    have : K.height + r ≤ 0 + r := by rw [h1, zero_add]
    exact le_bot_iff.mp ((ENat.add_le_add_iff_right (ENat.natCast_ne_top r)).mp this)
  have h5 := Ideal.height_add_one_le_of_lt_of_isPrime hK0
  rw [h4] at h5
  simp at h5

/-- **Points of a general fibre**: over a general point of the target of a finite projection there
is a point of the zero locus of `p` at which a given polynomial outside `p` does not vanish. -/
theorem exists_point_over {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p)
    (hr : p.height + r = Fintype.card σ) {t : Fin r → σ → k} (ht : NoZero p t)
    {G : MvPolynomial σ k} (hG : G ∉ p) :
    ∃ R : MvPolynomial (Fin r) k, R ≠ 0 ∧ ∀ μ : Fin r → k, eval μ R ≠ 0 →
      ∃ v ∈ zeroLocus k p, (∀ i, ∑ j, t i j * v j = μ i) ∧ eval v G ≠ 0 := by
  have hi := projHom_isIntegral hh ht
  have hj := projHom_injective hh hr ht
  let _ := (projHom p t).toRingHom.toAlgebra
  have hint : Algebra.IsIntegral (MvPolynomial (Fin r) k) (MvPolynomial σ k ⧸ p) := ⟨hi⟩
  have hG' : Ideal.Quotient.mk p G ≠ 0 := fun h => hG (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨R, hR, hdvd⟩ := (hint.isIntegral (Ideal.Quotient.mk p G)).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hG')
  refine ⟨R, hR, fun μ hμ => ?_⟩
  have hm : (vanishingIdeal k {μ}).IsMaximal :=
    isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨μ, rfl⟩
  obtain ⟨M, hM, hMμ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := MvPolynomial σ k ⧸ p) (vanishingIdeal k {μ}) (by
      exact ((RingHom.injective_iff_ker_eq_bot (projHom p t).toRingHom).mp hj).le.trans bot_le)
  have hM' : (M.comap (Ideal.Quotient.mk p)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨v, hv⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hM'
  have hmem (Q : MvPolynomial σ k) : Ideal.Quotient.mk p Q ∈ M ↔ eval v Q = 0 := by
    rw [← Ideal.mem_comap, hv, mem_vanishingIdeal_singleton_iff]
    rfl
  have hmem' (Q : MvPolynomial (Fin r) k) : projHom p t Q ∈ M ↔ eval μ Q = 0 := by
    have : Q ∈ M.under (MvPolynomial (Fin r) k) ↔ eval μ Q = 0 := by
      rw [hMμ, mem_vanishingIdeal_singleton_iff]
      rfl
    exact this
  refine ⟨v, fun Q hQ => ?_, fun i => ?_, fun h => hμ ?_⟩
  · refine (hmem Q).mp ?_
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hQ]
    exact M.zero_mem
  · have h1 := (hmem' (X i - C (μ i))).mpr (by simp)
    have h2 : projHom p t (X i - C (μ i)) = Ideal.Quotient.mk p (lin (t i) - C (μ i)) := by
      simp [projHom]
    rw [h2, hmem, map_sub, eval_C, sub_eq_zero] at h1
    rw [← h1]
    exact (aeval_lin (t i) v).symm
  · rw [← hmem']
    exact M.mem_of_dvd hdvd ((hmem G).mpr h)

end SectionConjecture.Phase2.MinimalProducts
