import SectionConjecture.Ported.WeilCurves.Hurwitz.Tame

/-!
# Dedekind's lower bound for the different exponent

`d(Q|P) ≥ e(Q|P) − 1` in any characteristic, for `WeilCurves` places. It is used in
`SectionConjecture.Standard.ArtinSchreierPRank`. The lemma has its own file: with the imports of
that file, instance search for the different ideal times out.
-/

noncomputable section

open Module IsDedekindDomain WeilCurves.FunctionField

namespace SectionConjecture.ArtinSchreierPRank

/-- The places of `WeilCurves`. -/
local notation "WPlace" => WeilCurves.FunctionField.Place

section Dedekind

variable {k F K : Type} [Field k] [Field F] [Algebra k F] [Field K] [Algebra k K] [Algebra K F]
  [IsScalarTower k K F] [PerfectField k] [IsFunctionField k K] [IsFunctionField k F]
  [FiniteDimensional K F]

attribute [local instance] Ideal.Quotient.field FractionRing.liftAlgebra
  FractionRing.isScalarTower_liftAlgebra

set_option maxHeartbeats 400000 in
-- the different ideal of `O'_P / O_P` unfolds the quotient algebra structures, as in `Tame.lean`
/-- **Dedekind's lower bound** `d(Q|P) ≥ e(Q|P) − 1`, in any characteristic. The proof is the
first half of `WeilCurves.FunctionField.diffExp_eq_of_charZero`. -/
theorem ramIndex_sub_one_le_diffExp [Algebra.IsSeparable K F] (Q : WPlace k F) :
    ramIndex K Q - 1 ≤ diffExp K Q := by
  classical
  set P := Q.restrict (K := K) with hPdef
  have hQ : Q.restrict (K := K) = P := rfl
  set B := intClo F P
  set 𝔮 := (toPrime hQ).asIdeal
  set 𝔭 := IsLocalRing.maximalIdeal P.1
  have hepos : 0 < ramIndex K Q := ramIndex_pos Q
  set e := (ramIndex K Q).toNat
  have he' : (e : ℤ) = ramIndex K Q := Int.toNat_of_nonneg hepos.le
  have he0 : e ≠ 0 := by omega
  set π : P.1 := ⟨unifier P, P.mem_of_ord_nonneg (by rw [ord_unifier]; omega)⟩
  have hp : 𝔭 = Ideal.span {π} := maximalIdeal_eq_span_unifier
  set πB : B := algebraMap P.1 B π
  have hπB : (πB : F) = algebraMap K F (unifier P) := algebraMap_place_apply P π
  have hπ0 : unifier P ≠ 0 := by
    intro h; have := ord_unifier P; rw [h, P.ord_zero] at this; omega
  have hπB0 : πB ≠ 0 := by
    intro h
    apply hπ0
    have : (πB : F) = 0 := by rw [h]; rfl
    rw [hπB] at this
    exact (map_eq_zero _).mp this
  have hpB : 𝔭.map (algebraMap P.1 B) = Ideal.span {πB} := by
    rw [hp, Ideal.map_span, Set.image_singleton]
  have hdvd : 𝔮 ^ e ∣ 𝔭.map (algebraMap P.1 B) := by
    rw [hpB, dvd_span_iff hQ hπB0]
    change (e : ℤ) ≤ Q.ord (πB : F)
    rw [hπB]; exact he'.le
  have hp0 : 𝔭 ≠ ⊥ := by
    rw [hp]; intro h
    rw [Ideal.span_singleton_eq_bot] at h
    exact hπ0 (congrArg Subtype.val h)
  obtain ⟨r, hr⟩ := (Submodule.IsPrincipal.principal (differentIdeal P.1 B) :
    ∃ r, differentIdeal P.1 B = Submodule.span B {r})
  obtain ⟨hr0, hrord⟩ := ord_differentIdeal_gen hQ (r := r) hr
  have hlow : 𝔮 ^ (e - 1) ∣ differentIdeal P.1 B :=
    pow_sub_one_dvd_differentIdeal_aux P.1 K F 𝔮 he0 hp0 hdvd
  rw [hr, dvd_span_iff hQ hr0] at hlow
  rw [diffExp, ← hrord]
  push_cast [Nat.one_le_iff_ne_zero.mpr he0] at hlow
  omega

end Dedekind

end SectionConjecture.ArtinSchreierPRank
