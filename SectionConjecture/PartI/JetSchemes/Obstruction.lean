import SectionConjecture.PartI.JetSchemes.WittDifferential
import SectionConjecture.PartI.JetSchemes.TwistedDerivation

/-! # Obstruction to a splitting over the function field -/

open scoped IntermediateField
open TauCeti KaehlerDifferential

namespace SectionConjecture.LocalCover

open LogDifferential

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

local notation "W₂" => TruncatedWittVector p 2

/-- The second component of a lift into the dual numbers over Frobenius
transforms by the p-th power of the change of parameter. -/
theorem dualNumber_chain_rule (g : K →+* DualNumber K)
    (hg : ∀ x : K, (g x).fst = x ^ p) {x : K} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ K] (t : K) :
    (g t).snd = derivativeOfSeparating hx t ^ p * (g x).snd := by
  have h := iteratedFrobeniusLeibniz_apply (L := K) p 1 hx (fun y ↦ (g y).snd)
  simp only [pow_one, Algebra.algebraMap_self_apply] at h
  apply h _ _ t
  · intro a b
    rw [map_add]
    rfl
  · intro a b
    rw [map_mul, DualNumber.snd_mul, hg, hg, mul_comm (g a).snd]

variable [CharP k p]

/-- Draft §2, lines 269–282. There is no splitting of the first Witt coordinate
modulo p on the function field that is integral on the uniformizers of the curve. -/
theorem no_integral_wittMod_section (hK : IsFunctionField k K) (hg : 2 ≤ genus k K)
    (s : K →+* wittMod p K) (hs : ∀ t, wittModRed p K (s t) = t)
    (hint : ∀ P : Place k K, ∃ t : K, P.ord t = 1 ∧
      ∃ w : W₂ K, wittModMk p K w = s t ∧ w.coeff 1 ∈ P.integers) :
    False := by
  have : Infinite (Place k K) := Place.infinite hK
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Place k K))
  obtain ⟨x, hQ, w, hw, -⟩ := hint Q
  obtain ⟨hx, hsep⟩ := uniformizer_separating p hK Q hQ
  let _ := hsep
  let g := (wittModDiffHom p (derivativeOfSeparating hx)).comp s
  have hf (t : K) : (g t).fst = t ^ p := by
    obtain ⟨u, hu⟩ := wittModMk_surjective p K (s t)
    have h := hs t
    rw [← hu, wittModRed_mk] at h
    rw [show g t = wittModDiffHom p (derivativeOfSeparating hx) (s t) from rfl, ← hu]
    exact congrArg (· ^ p) h
  have form (t : K) (a : W₂ K) (ha : wittModMk p K a = s t) :
      (g t).snd = t ^ (p - 1) * derivativeOfSeparating hx t +
        derivativeOfSeparating hx (a.coeff 1) := by
    have hc := hs t
    rw [← ha, wittModRed_mk] at hc
    rw [show g t = wittModDiffHom p (derivativeOfSeparating hx) (s t) from rfl, ← ha]
    change a.coeff 0 ^ (p - 1) * derivativeOfSeparating hx (a.coeff 0) + _ = _
    rw [hc]
  have hn : (g x).snd ≠ 0 := by
    rw [form x w hw, derivativeOfSeparating_self, mul_one]
    exact dividedDifferential_ne_zero Q (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hK) hQ hx _
  apply hn
  apply eq_zero_of_regular_frobenius_differential (p := p) hK hg p (Fact.out : p.Prime).one_lt hx
  intro P
  obtain ⟨t, ht, a, ha, hi⟩ := hint P
  obtain ⟨htr, htsep⟩ := uniformizer_separating p hK P ht
  let _ := htsep
  refine ⟨t, ht, D_ne_zero_of_separating htr, ?_⟩
  intro _
  have hP := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hK
  have he : derivativeOfSeparating hx (a.coeff 1) =
      derivativeOfSeparating htr (a.coeff 1) * derivativeOfSeparating hx t := by
    exact (derivativeOfSeparating hx).apply_eq_derivativeOfSeparating_smul htr _
  have hn' := dividedDifferential_ne_zero (p := p) P hP ht htr (a.coeff 1)
  have hd : derivativeOfSeparating hx t ≠ 0 := by
    intro he'
    have h := derivativeOfSeparating_smul_D hx t
    rw [he', zero_smul] at h
    exact D_ne_zero_of_separating htr h.symm
  rw [← dualNumber_chain_rule p g hf hx, form t a ha, he, ← add_mul, P.ord_mul hn' hd,
    ord_derivativeOfSeparating_of_ord_one (p := p) hK hx htr P ht, Int.neg_add_cancel_right]
  exact P.mem_integers_iff_ord_nonneg.mp
    (P.integers.toSubring.add_mem
      (P.integers.pow_mem (P.mem_integers_iff_ord_nonneg.mpr (by rw [ht]; decide)) _)
      (derivativeOfSeparating_mem_integers P hP ht htr hi))

end SectionConjecture.LocalCover
