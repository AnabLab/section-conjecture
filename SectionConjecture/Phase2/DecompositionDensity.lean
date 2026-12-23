import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Topology.Algebra.Valued.NormedValued
import SectionConjecture.Phase2.LocalSection

/-!
# Rank-one approximation and decomposition groups

For the point transfer in §3 of *The p-adic section conjecture*, the
decomposition group of the chosen prolongation controls which algebraic
elements belong to the completion.
-/

namespace SectionConjecture.Phase2

open MonoidWithZeroHom in
/-- A maximal proper valuation subring admits a real-valued rank-one valuation,
as needed for the completion in *The p-adic section conjecture*, §3
(`lem:point-transfer`) and §4 (`prop:first-stage`). -/
theorem rankOne_of_isCoatom {M : Type*} [Field M] (W : ValuationSubring M)
    (hr : IsCoatom W) : Nonempty W.valuation.RankOne := by
  have : W.valuation.IsNontrivial := not_not.mp (mt W.eq_top_iff.mpr hr.1)
  suffices MulArchimedean W.ValueGroup by
    exact Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
      (MulArchimedean.comap ValueGroup₀.embedding.toMonoidHom ValueGroup₀.embedding_strictMono)
  constructor
  intro α β hβ
  obtain ⟨x, rfl⟩ := W.valuation_surjective α
  obtain ⟨y, rfl⟩ := W.valuation_surjective β
  -- The elements bounded by powers of the value of y form a strict overring of W.
  let S : Subring M := {
    carrier := {z | ∃ n : ℕ, W.valuation z ≤ W.valuation y ^ n}
    zero_mem' := ⟨0, by simp⟩
    one_mem' := ⟨0, by simp⟩
    neg_mem' := by
      rintro a ⟨n, ha⟩
      exact ⟨n, (W.valuation.map_neg a).trans_le ha⟩
    add_mem' := by
      rintro a b ⟨m, ha⟩ ⟨n, hb⟩
      rcases W.valuation.map_add' a b with h | h
      · exact ⟨m, h.trans ha⟩
      · exact ⟨n, h.trans hb⟩
    mul_mem' := by
      rintro a b ⟨m, ha⟩ ⟨n, hb⟩
      refine ⟨m + n, ?_⟩
      rw [map_mul, pow_add]
      exact mul_le_mul ha hb zero_le zero_le
  }
  have hWS : W.toSubring ≤ S := fun z hz ↦ ⟨0, by simpa using hz⟩
  let Z := W.ofLE S hWS
  have hyZ : y ∈ Z := ⟨1, (pow_one _).ge⟩
  have hlt : W < Z := ⟨hWS, fun h ↦ hβ.not_ge ((W.valuation_le_one_iff y).mpr (h hyZ))⟩
  change x ∈ Z
  rw [hr.2 Z hlt]
  exact ValuationSubring.mem_top x

end SectionConjecture.Phase2
