import SectionConjecture.PartI.LogBounded
import SectionConjecture.PartI.CompletionProper
import Mathlib.NumberTheory.Padics.LocalField

/-!
# Compatible division towers of local points vanish

Draft §6 (`sec:solv`, "The two tests"): "The resulting local lifts `x_{n,v}` of each `x_v` are
compatible and unique as a system. Indeed the difference of two such systems belongs to
`(T_p J_X)^{G_{K_v}} = 0` by finiteness of local torsion."

We prove the vanishing in the form used there. Over a proper ultrametric normed field, a
local point divisible by every positive integer is zero (the finite-quotient argument of draft
Lemma 8.1, `lem:avoid`). Hence every compatible tower `x_n` with `ℓ^n x_n = 0` and
`ℓ x_{n+1} = x_n` is zero: each `x_n` is divisible by every positive integer. This applies to
the completions of openai/math at finite places.
-/

open SAV

namespace SectionConjecture.AV.Local

section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L] {G : AbVar k}
  [IsUltrametricDist L] [ProperSpace L]

/-- **Only zero is divisible by every positive integer** in the local points over a proper
ultrametric normed field (draft Lemma 8.1, `lem:avoid`: "its finite quotients separate
points"). A uniform multiple lands in every small coordinate ball at the origin. -/
theorem eq_zero_of_forall_nsmul_local (x : G.Point L)
    (hx : ∀ n : ℕ, 0 < n → ∃ y : G.Point L, n • y = x) : x = 0 := by
  obtain ⟨O⟩ := originChart_nonempty G
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := O.R)
  obtain ⟨F⟩ := law O L hs
  have h (ε : ℝ) (hε : 0 < ε) :
      ∃ v : O.R →ₐ[k] L, O.toChart.point v = x ∧ Near s (O.atZero L) v ε := by
    let t := min ε (min F.radius (1 / (F.K + 1)))
    have hK : 0 < F.K + 1 := add_pos_of_nonneg_of_pos F.nonneg one_pos
    have ht : 0 < t := lt_min hε (lt_min F.pos (one_div_pos.mpr hK))
    have hr : t ≤ min F.radius (1 / (F.K + 1)) := min_le_right _ _
    have hc : F.K * t ≤ 1 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans
        ((le_div_iff₀ hK).mp (hr.trans (min_le_right _ _)))
    obtain ⟨m, hm, hmP⟩ := F.exists_nsmul_near ht (hr.trans (min_le_left _ _)) hc
    obtain ⟨y, rfl⟩ := hx m hm
    obtain ⟨v, hv, hv'⟩ := hmP y
    exact ⟨v, hv, hv'.mono (min_le_left _ _)⟩
  obtain ⟨v, hv, _⟩ := h 1 one_pos
  have he : v = O.atZero L := by
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro a ha
    apply eq_of_norm_sub_le_zero
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
    obtain ⟨w, hw, hw'⟩ := h ε hε
    rw [O.toChart.point_injective (hv.trans hw.symm)]
    exact hw' a ha
  rw [← hv, he, O.point_atZero]

end

open ValuativeRel in
open scoped Valued in
/-- Over a nonarchimedean local field, only the origin is divisible by every positive integer. -/
theorem eq_zero_of_forall_nsmul_nonarchimedean_local_field {k L : Type} [Field k] [Field L]
    [Algebra k L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {G : AbVar k} (x : G.Point L) (hx : ∀ n : ℕ, 0 < n → ∃ y : G.Point L, n • y = x) :
    x = 0 := by
  let := IsTopologicalAddGroup.rightUniformSpace L
  have := isUniformAddGroup_of_addCommGroup (G := L)
  let : (Valued.v (R := L)).RankOne :=
    { hom' := (IsRankLeOne.nonempty.some.emb (R := L)).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  have : ProperSpace L := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace L
  exact eq_zero_of_forall_nsmul_local x hx

end SectionConjecture.AV.Local

namespace SectionConjecture.PartI

/-- **A compatible `ℓ`-power division tower is zero** when only zero is divisible by every
positive integer (draft §6, `sec:solv`: `(T_p J_X)^{G_{K_v}} = 0`). The prime-to-`ℓ` part of
an integer is invertible on `ℓ`-power torsion, and the `ℓ`-power part is absorbed by the
tower. -/
theorem eq_zero_of_compatible_tower {A : Type*} [AddCommGroup A]
    (hA : ∀ x : A, (∀ n : ℕ, 0 < n → ∃ y : A, n • y = x) → x = 0) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (x : ℕ → A) (hx0 : ∀ n, ℓ ^ n • x n = 0) (hstep : ∀ n, ℓ • x (n + 1) = x n) (n : ℕ) :
    x n = 0 := by
  have hpow (j : ℕ) : x n = ℓ ^ j • x (n + j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [ih, ← hstep (n + j), ← mul_nsmul', ← pow_succ, add_assoc]
  refine hA _ fun m hm => ?_
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' ℓ hℓ.one_lt.ne'
  have hcop : Nat.Coprime m' (ℓ ^ (n + e)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hm'))
  have hb := Nat.gcd_eq_gcd_ab m' (ℓ ^ (n + e))
  rw [hcop, Nat.cast_one] at hb
  let z := x (n + e)
  have hz : z = m' • (Nat.gcdA m' (ℓ ^ (n + e)) • z) := by
    have hN : ((ℓ ^ (n + e) : ℕ) : ℤ) • z = 0 := by rw [natCast_zsmul]; exact hx0 _
    calc z = (1 : ℤ) • z := (one_zsmul z).symm
      _ = ((m' : ℤ) * Nat.gcdA m' (ℓ ^ (n + e)) +
            ((ℓ ^ (n + e) : ℕ) : ℤ) * Nat.gcdB m' (ℓ ^ (n + e))) • z := by rw [hb]
      _ = m' • (Nat.gcdA m' (ℓ ^ (n + e)) • z) := by
        rw [add_zsmul, mul_comm (((ℓ ^ (n + e) : ℕ) : ℤ)), mul_smul, mul_smul, hN, smul_zero,
          add_zero, natCast_zsmul]
  refine ⟨Nat.gcdA m' (ℓ ^ (n + e)) • z, ?_⟩
  rw [hpow e, mul_nsmul', ← hz]

variable {K : Type} [Field K] [NumberField K]

/-- **Compatible division towers of local points vanish** at every finite place (draft §6,
`sec:solv`: the local lifts `x_{n,v}` are unique as a system since
`(T_p J_X)^{G_{K_v}} = 0`). -/
theorem eq_zero_of_compatible_tower_completion (J : AbVar K)
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (x : ℕ → J.Point (SAV.Place.finite w).Completion)
    (hx0 : ∀ n, ℓ ^ n • x n = 0) (hstep : ∀ n, ℓ • x (n + 1) = x n) (n : ℕ) : x n = 0 :=
  eq_zero_of_compatible_tower (AV.Local.eq_zero_of_forall_nsmul_local (G := J)) hℓ x hx0
    hstep n

end SectionConjecture.PartI
