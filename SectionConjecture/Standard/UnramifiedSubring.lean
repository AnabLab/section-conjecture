import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.Zorn

/-!
# Unramified extensions with large residue field

Let `V` be a valuation ring of an algebraically closed field `Ω` and `R₀ ⊆ V` a subring whose
elements in the maximal ideal of `V` are the multiples of `π` in `R₀`. There is a larger subring
`R` with the same property whose residues are all those of the elements of `V` that are algebraic
over `R₀` (`UnramifiedSubring.exists_subring`): the analogue of the maximal unramified extension of
a discrete valuation ring (Stacks Project, Tag 03C3).

`R` is a maximal subring with the property (Zorn). It is closed under inverses of units of `V`. For
an element `e`, take a monic polynomial `p` over `R` of minimal degree with `p(e)` in the maximal
ideal, and a root `b` of `p` with the same residue as `e`. By minimality, a polynomial `h` over `R`
of smaller degree with `h(b)` in the maximal ideal has all its coefficients there, so in `π R`. So
`R[b]` has the property, and `b ∈ R`.
-/

namespace SectionConjecture.UnramifiedSubring

open Polynomial

variable {Ω : Type*} [Field Ω] {V : ValuationSubring Ω} {R : Subring Ω}

theorem valuation_coe_le_one (hR : R ≤ V.toSubring) (r : R) : V.valuation (r : Ω) ≤ 1 :=
  (V.valuation_le_one_iff _).mpr (hR r.2)

/-- Polynomials over `R ⊆ V` preserve congruences modulo the maximal ideal. -/
theorem valuation_aeval_sub_lt (hR : R ≤ V.toSubring) (h : R[X]) {a b : Ω}
    (ha : V.valuation a ≤ 1) (hb : V.valuation b ≤ 1) (hab : V.valuation (a - b) < 1) :
    V.valuation (aeval a h - aeval b h) < 1 := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Valuation.map_add_lt _ hp hq
  | monomial n r =>
    rw [aeval_monomial, aeval_monomial, ← mul_sub, map_mul]
    refine (mul_le_of_le_one_left zero_le (valuation_coe_le_one hR r)).trans_lt ?_
    obtain ⟨c, hc⟩ : ∃ c ∈ V, a ^ n - b ^ n = (a - b) * c := by
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow
        (⟨a, (V.valuation_le_one_iff a).mp ha⟩ : V) ⟨b, (V.valuation_le_one_iff b).mp hb⟩ n
      exact ⟨c, c.2, congrArg Subtype.val hc⟩
    rw [hc.2, map_mul]
    exact mul_lt_one_of_lt_of_le hab ((V.valuation_le_one_iff c).mpr hc.1)

/-- If no monic polynomial of degree less than `d` takes a value in the maximal ideal at `e`, then
a polynomial of degree less than `d` with this property has all its coefficients there. -/
theorem valuation_coeff_lt (hR : R ≤ V.toSubring)
    (hinv : ∀ u ∈ R, V.valuation u = 1 → u⁻¹ ∈ R) {e : Ω} (he : V.valuation e ≤ 1) {d : ℕ}
    (hd : ∀ p : R[X], p.Monic → V.valuation (aeval e p) < 1 → d ≤ p.natDegree) (m : ℕ) :
    ∀ h : R[X], h.natDegree < m → h.natDegree < d → V.valuation (aeval e h) < 1 →
      ∀ i, V.valuation (h.coeff i : Ω) < 1 := by
  induction m with
  | zero => intro h hm; omega
  | succ m ih =>
    intro h hm hhd hv
    have hlead : V.valuation (h.leadingCoeff : Ω) < 1 := by
      by_contra hlt
      have h1 := le_antisymm (valuation_coe_le_one hR _) (not_lt.mp hlt)
      have hne : (h.leadingCoeff : Ω) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h1
        exact zero_ne_one h1
      let u : R := ⟨_, hinv _ h.leadingCoeff.2 h1⟩
      have hu : u * h.leadingCoeff = 1 := Subtype.ext (inv_mul_cancel₀ hne)
      have hmon : (C u * h).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one hu
      have h2 := hd _ hmon (by
        rw [map_mul, map_mul, aeval_C]
        exact (mul_le_of_le_one_left zero_le (valuation_coe_le_one hR u)).trans_lt hv)
      exact absurd (h2.trans (natDegree_C_mul_le u h)) (not_le.mpr hhd)
    have hmon : V.valuation (aeval e (monomial h.natDegree h.leadingCoeff)) < 1 := by
      rw [aeval_monomial, map_mul, map_pow]
      exact mul_lt_one_of_lt_of_le hlead (pow_le_one₀ zero_le he)
    have hsplit := h.eraseLead_add_monomial_natDegree_leadingCoeff
    rcases Nat.eq_zero_or_pos h.natDegree with h0 | hpos
    · intro i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rwa [leadingCoeff, h0] at hlead
      · rw [coeff_eq_zero_of_natDegree_lt (h0 ▸ hi)]
        simp
    have hel : V.valuation (aeval e h.eraseLead) < 1 := by
      have : aeval e h.eraseLead =
          aeval e h - aeval e (monomial h.natDegree h.leadingCoeff) := by
        rw [eq_sub_iff_add_eq, ← map_add, hsplit]
      rw [this]
      exact Valuation.map_sub_lt _ hv hmon
    have hdeg := h.eraseLead_natDegree_le
    have := ih h.eraseLead (by omega) (by omega) hel
    intro i
    by_cases hi : i = h.natDegree
    · exact hi ▸ hlead
    · rw [← eraseLead_coeff_of_ne i hi]
      exact this i

/-- If a monic polynomial `p` takes a value in the maximal ideal of `V` at `e`, then `p` has a root
with the same residue as `e`. -/
theorem exists_root_sub_lt [IsAlgClosed Ω] {A : Type*} [CommRing A] [Algebra A Ω] {p : A[X]}
    (hp : p.Monic) {e : Ω} (h : V.valuation (aeval e p) < 1) :
    ∃ b, aeval b p = 0 ∧ V.valuation (e - b) < 1 := by
  set P := p.map (algebraMap A Ω) with hP
  have hPm : P.Monic := hp.map _
  have h1 : aeval e p = (P.roots.map fun b => e - b).prod := by
    rw [aeval_def, ← eval_map, ← hP]
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hPm]
    simp [eval_multiset_prod, Multiset.map_map]
  by_contra! hno
  have h2 : 1 ≤ V.valuation (P.roots.map fun b => e - b).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_induction (1 ≤ ·) _ (fun _ _ => one_le_mul) le_rfl ?_
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
    refine hno b ?_
    have := (mem_roots hPm.ne_zero).mp hb
    rwa [IsRoot.def, hP, eval_map, ← aeval_def] at this
  exact absurd (h1 ▸ h) (not_lt.mpr h2)

/-- **Unramified extensions with large residue field.** Let `Ω` be algebraically closed, `V` a
valuation ring of `Ω`, and `R₀ ⊆ E ⊆ V` subrings, with `E` integrally closed in `Ω` and closed under
inverses of units of `V`, such that every residue of `E` is integral over `R₀`. If the elements of
`R₀` in the maximal ideal of `V` are multiples of `π` in `R₀`, there is a subring `R` of `E` over
`R₀` with the same property and with the same residues as `E`. -/
theorem exists_subring [IsAlgClosed Ω] (R₀ E : Subring Ω) (hE : E ≤ V.toSubring) (h₀ : R₀ ≤ E)
    (hint : ∀ x, IsIntegral E x → x ∈ E) (hinv : ∀ u ∈ E, V.valuation u = 1 → u⁻¹ ∈ E) (π : Ω)
    (hπ : ∀ r ∈ R₀, V.valuation r < 1 → ∃ r' ∈ R₀, r = π * r')
    (hres : ∀ e ∈ E, ∃ p : R₀[X], p.Monic ∧ V.valuation (aeval e p) < 1) :
    ∃ R : Subring Ω, R₀ ≤ R ∧ R ≤ E ∧ (∀ r ∈ R, V.valuation r < 1 → ∃ r' ∈ R, r = π * r') ∧
      ∀ e ∈ E, ∃ r ∈ R, V.valuation (e - r) < 1 := by
  obtain ⟨R, hR₀, hmax⟩ := zorn_le_nonempty₀
    {R : Subring Ω | R₀ ≤ R ∧ R ≤ E ∧ ∀ r ∈ R, V.valuation r < 1 → ∃ r' ∈ R, r = π * r'}
    (fun c hc hchain y hy => by
      refine ⟨sSup c, ⟨(hc hy).1.trans (le_sSup hy), sSup_le fun S hS => (hc hS).2.1, ?_⟩,
        fun S hS => le_sSup hS⟩
      intro r hr hlt
      obtain ⟨S, hS, hrS⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hchain.directedOn).mp hr
      obtain ⟨r', hr', h⟩ := (hc hS).2.2 r hrS hlt
      exact ⟨r', le_sSup hS hr', h⟩) R₀ ⟨le_rfl, h₀, hπ⟩
  obtain ⟨-, hRE, hRπ⟩ := hmax.prop
  have hRV : R ≤ V.toSubring := hRE.trans hE
  refine ⟨R, hR₀, hRE, hRπ, ?_⟩
  -- `R` contains the inverses of its elements that are units of `V`
  have hRinv : ∀ u ∈ R, V.valuation u = 1 → u⁻¹ ∈ R := by
    intro u hu hu1
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu1
    let R' : Subring Ω :=
      { carrier := {y | ∃ n : ℕ, u ^ n * y ∈ R}
        zero_mem' := ⟨0, by simp⟩
        one_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro y z ⟨n, hn⟩ ⟨l, hl⟩
          refine ⟨n + l, ?_⟩
          rw [show u ^ (n + l) * (y + z) = u ^ l * (u ^ n * y) + u ^ n * (u ^ l * z) by ring]
          exact add_mem (mul_mem (pow_mem hu l) hn) (mul_mem (pow_mem hu n) hl)
        mul_mem' := by
          rintro y z ⟨n, hn⟩ ⟨l, hl⟩
          refine ⟨n + l, ?_⟩
          rw [show u ^ (n + l) * (y * z) = (u ^ n * y) * (u ^ l * z) by ring]
          exact mul_mem hn hl
        neg_mem' := by
          rintro y ⟨n, hn⟩
          refine ⟨n, ?_⟩
          rw [mul_neg]
          exact neg_mem hn }
    have hRR' : R ≤ R' := fun y hy => ⟨0, by simpa using hy⟩
    refine hmax.le_of_ge ⟨hR₀.trans hRR', ?_, ?_⟩ hRR' ⟨1, by simp [hu0, R.one_mem]⟩
    · rintro y ⟨n, hn⟩
      have : y = u⁻¹ ^ n * (u ^ n * y) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul]
      rw [this]
      exact mul_mem (pow_mem (hinv u (hRE hu) hu1) n) (hRE hn)
    · rintro y ⟨n, hn⟩ hlt
      obtain ⟨r', hr', h⟩ := hRπ _ hn (by rwa [map_mul, map_pow, hu1, one_pow, one_mul])
      refine ⟨u⁻¹ ^ n * r', ⟨n, ?_⟩, ?_⟩
      · rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, one_mul]
      · rw [mul_left_comm, ← h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul]
  intro e heE
  have he : V.valuation e ≤ 1 := (V.valuation_le_one_iff e).mpr (hE heE)
  -- a monic polynomial of minimal degree
  have hex : ∃ d, ∃ p : R[X], p.Monic ∧ V.valuation (aeval e p) < 1 ∧ p.natDegree = d := by
    obtain ⟨p, hp, h⟩ := hres e heE
    refine ⟨_, p.map (Subring.inclusion hR₀), hp.map _, ?_, rfl⟩
    rwa [aeval_def, eval₂_map, show (algebraMap R Ω).comp (Subring.inclusion hR₀) =
      algebraMap R₀ Ω from rfl, ← aeval_def]
  classical
  obtain ⟨p, hp, hpe, hpd⟩ := Nat.find_spec hex
  have hd : ∀ h : R[X], h.Monic → V.valuation (aeval e h) < 1 → p.natDegree ≤ h.natDegree :=
    fun h hh hhe => hpd ▸ Nat.find_min' hex ⟨h, hh, hhe, rfl⟩
  -- a root with the residue of `e`
  obtain ⟨b, hb, heb⟩ : ∃ b, aeval b p = 0 ∧ V.valuation (e - b) < 1 :=
    exists_root_sub_lt hp hpe
  have hbint : IsIntegral R b := ⟨p, hp, by rwa [← aeval_def]⟩
  have hbE : b ∈ E := by
    refine hint b ⟨p.map (Subring.inclusion hRE), hp.map _, ?_⟩
    rwa [eval₂_map, show (algebraMap E Ω).comp (Subring.inclusion hRE) = algebraMap R Ω from rfl,
      ← aeval_def]
  have hbV : V.valuation b ≤ 1 := (V.valuation_le_one_iff b).mpr (hE hbE)
  refine ⟨b, ?_, heb⟩
  let R' : Subring Ω := (Algebra.adjoin R {b}).toSubring
  have hRR' : R ≤ R' := fun r hr => (Algebra.adjoin R {b}).algebraMap_mem ⟨r, hr⟩
  have hR'mem (h : R[X]) : aeval b h ∈ R' := aeval_mem_adjoin_singleton R b
  refine hmax.le_of_ge ⟨hR₀.trans hRR', ?_, ?_⟩ hRR' (Algebra.self_mem_adjoin_singleton R b)
  · intro y hy
    obtain ⟨h, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval R b ▸ hy :
      y ∈ (aeval b : R[X] →ₐ[R] Ω).range)
    change aeval b h ∈ E
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hRE (h.coeff i).2) (pow_mem hbE i)
  · intro y hy hlt
    obtain ⟨h, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval R b ▸ hy :
      y ∈ (aeval b : R[X] →ₐ[R] Ω).range)
    change V.valuation (aeval b h) < 1 at hlt
    change ∃ r' ∈ R', aeval b h = _
    rw [← aeval_modByMonic_eq_self_of_root (p := h) hb] at hlt ⊢
    set g := h %ₘ p
    have hgd : g.natDegree < p.natDegree := by
      refine natDegree_modByMonic_lt h hp ?_
      rintro rfl
      simp at hb
    have hge : V.valuation (aeval e g) < 1 := by
      have := Valuation.map_add_lt _ (valuation_aeval_sub_lt hRV g he hbV heb) hlt
      rwa [sub_add_cancel] at this
    have hc := valuation_coeff_lt hRV hRinv he hd _ g (Nat.lt_succ_self _) hgd hge
    choose c hcR hc using fun i => hRπ _ (g.coeff i).2 (hc i)
    refine ⟨∑ i ∈ Finset.range (g.natDegree + 1), c i * b ^ i, ?_, ?_⟩
    · exact sum_mem fun i _ => mul_mem (hRR' (hcR i))
        (pow_mem (Algebra.self_mem_adjoin_singleton R b) i)
    · rw [aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← hc i]
      rfl

end SectionConjecture.UnramifiedSubring
