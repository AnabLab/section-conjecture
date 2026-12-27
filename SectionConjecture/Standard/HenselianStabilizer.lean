import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import SectionConjecture.Standard.HenselianExtension
import SectionConjecture.Standard.IndependentValuations
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Containment

/-!
# Valuation rings preserved by a Galois group

Let `M` be an algebraic closure of a field `K` and `q` a prime number. We collect what we need
to go from a valuation ring of `M` that is preserved by some automorphisms to a henselian
valuation ring of `K`, for `exists_henselian_of_sylow`.

* `exists_coarsest`: if `τ` acts trivially on the residue field of some valuation ring of `M`
  with `q` invertible, there is a largest such ring. It is preserved by all `g` such that `τ`
  commutes with `g τ g⁻¹` (`stab_of_commute`).
* `exists_inert_of_not_stab`: a valuation ring that is preserved by a Sylow pro-`q` subgroup `P`,
  but not by all of `Gal(M/K)`, has a proper coarsening on whose residue field an open subgroup of
  `P` acts trivially.
* `exists_henselian_of_stab`: if all of `Gal(M/K)` preserves `W`, then `W ∩ K` is henselian; if
  moreover some nontrivial `q`-element acts trivially on the residue field of `W`, and `q` is
  invertible in `W`, then the value group of `W ∩ K` is not `q`-divisible.
-/

namespace SectionConjecture.Standard.IndependentValuations

open Polynomial hiding map_ne_zero

/-! ### Automorphisms of order `q` -/

section Roots

variable {C : Type*} [Field C] {q : ℕ} [Fact q.Prime]

/-- `s` maps a `q`-th root of unity to a power of it. -/
theorem exists_apply_eq_pow {ζ : C} (hζ : ζ ^ q = 1) (s : C →+* C) :
    ∃ u : ℕ, s ζ = ζ ^ u := by
  by_cases h1 : ζ = 1
  · exact ⟨0, by simp [h1]⟩
  have hp : IsPrimitiveRoot ζ q := by
    have := IsPrimitiveRoot.orderOf ζ
    rwa [orderOf_eq_prime hζ h1] at this
  obtain ⟨u, -, hu⟩ := hp.eq_pow_of_pow_eq_one (ξ := s ζ) (by rw [← map_pow, hζ, map_one])
  exact ⟨u, hu.symm⟩

/-- An automorphism whose orbits have `q`-power length fixes the `q`-th roots of unity. -/
theorem apply_root_of_unity {ζ : C} (hζ : ζ ^ q = 1) (s : C →+* C) {k : ℕ}
    (h : s^[q ^ k] ζ = ζ) : s ζ = ζ := by
  obtain ⟨u, hu⟩ := exists_apply_eq_pow hζ s
  have h1 : ∀ n, s^[n] ζ = ζ ^ (u ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_pow, hu, ← pow_mul, pow_succ']
  have h2 : u ^ q ^ k ≡ u [MOD q] := by
    have : ((u ^ q ^ k : ℕ) : ZMod q) = (u : ZMod q) := by
      push_cast; exact ZMod.pow_card_pow _
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp this
  rw [hu, show ζ ^ u = ζ ^ u ^ q ^ k from ?_, ← h1, h]
  rw [← pow_mod_orderOf ζ u, ← pow_mod_orderOf ζ (u ^ q ^ k)]
  congr 1
  exact ((h2.of_dvd (orderOf_dvd_of_pow_eq_one hζ))).symm

/-- An automorphism `s` with `s ^ q` trivial on `y`, but `s y ≠ y`, has an eigenvector whose
eigenvalue is a nontrivial `q`-th root of unity; it is a linear combination of the conjugates
of `y`. -/
theorem exists_eigenvector (hq : (q : C) ≠ 0) {ζ : C} (hζ : IsPrimitiveRoot ζ q) (s : C →+* C)
    (hsζ : s ζ = ζ) {y : C} (hy : s^[q] y = y) (hy' : s y ≠ y) :
    ∃ j : ℕ, ∃ a : C, a = ∑ i ∈ Finset.range q, (ζ⁻¹ ^ j) ^ i * s^[i] y ∧ a ≠ 0 ∧
      ∃ ω : C, ω ^ q = 1 ∧ ω ≠ 1 ∧ s a = ω * a := by
  have hq0 : 0 < q := (Fact.out : q.Prime).pos
  let e : ℕ → C := fun j => ∑ i ∈ Finset.range q, (ζ⁻¹ ^ j) ^ i * s^[i] y
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hq0.ne'
  have he : ∀ j, s (e j) = ζ ^ j * e j := by
    intro j
    have h1 := Finset.sum_range_succ (fun i => (ζ⁻¹ ^ j) ^ i * s^[i] y) q
    rw [Finset.sum_range_succ', hy, pow_zero, Function.iterate_zero_apply, ← pow_mul,
      mul_comm j, pow_mul, hζ.inv.pow_eq_one, one_pow] at h1
    have h2 := add_right_cancel h1
    have h3 : e j = _ := h2.symm
    rw [h3]
    change s (∑ i ∈ Finset.range q, (ζ⁻¹ ^ j) ^ (i + 1) * s^[i + 1] y) = _
    rw [h2, map_sum, ← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_pow, map_inv₀, hsζ, Function.iterate_succ_apply', ← mul_assoc,
      pow_succ' _ i, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_mul]
  have hsum : ∑ j ∈ Finset.range q, e j = q * y := by
    simp only [e]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hq0)]
    · simp
    · intro i hi hi0
      rw [← Finset.sum_mul]
      have h1 : (∑ j ∈ Finset.range q, (ζ⁻¹ ^ j) ^ i) = 0 := by
        have h2 : IsPrimitiveRoot (ζ⁻¹ ^ i) q := hζ.inv.pow_of_coprime i
          (((Fact.out : q.Prime).coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi))).symm)
        rw [← h2.geom_sum_eq_zero (Fact.out : q.Prime).one_lt]
        exact Finset.sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [h1, zero_mul]
  obtain ⟨j, hj, hj0, hjq⟩ : ∃ j, e j ≠ 0 ∧ j ≠ 0 ∧ j < q := by
    by_contra! hcon
    have h1 : ∑ j ∈ Finset.range q, e j = e 0 :=
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hq0) fun j hj hj0 => by
        by_contra h
        exact absurd (Finset.mem_range.mp hj) (not_lt.mpr (hcon j h hj0))
    apply hy'
    have h2 := he 0
    rw [← h1, hsum, pow_zero, one_mul, map_mul, map_natCast] at h2
    exact mul_left_cancel₀ hq h2
  exact ⟨j, e j, rfl, hj, ζ ^ j, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow],
    hζ.pow_ne_one_of_pos_of_lt hj0 hjq, he j⟩

omit [Fact q.Prime] in
theorem exists_isPrimitiveRoot [IsAlgClosed C] (hq : (q : C) ≠ 0) :
    ∃ ζ : C, IsPrimitiveRoot ζ q := by
  have : NeZero (q : C) := ⟨hq⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot C q

/-- Artin–Schreier: an algebraically closed field has no automorphism of prime order `q`, different
from the characteristic, if `√-1` is fixed for `q = 2`. -/
theorem eq_self_of_iterate_eq [IsAlgClosed C] (hq : (q : C) ≠ 0) (s : C →+* C)
    (hs : ∀ y, s^[q] y = y) (hi : q = 2 → ∃ i : C, i ^ 2 = -1 ∧ s i = i) (y : C) : s y = y := by
  by_contra hy
  have hroot : ∀ ρ : C, ρ ^ q = 1 → s ρ = ρ := fun ρ hρ =>
    apply_root_of_unity hρ s (k := 1) (by rw [pow_one]; exact hs ρ)
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot hq
  obtain ⟨-, a, -, ha0, ω, hω, hω1, hsa⟩ :=
    exists_eigenvector hq hζ s (hroot ζ hζ.pow_eq_one) (hs y) hy
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (Fact.out : q.Prime).pos
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (Fact.out : q.Prime).ne_zero] at hb
    exact ha0 hb.symm
  obtain ⟨η, hη⟩ : ∃ η, s b = η * b := ⟨s b / b, by field_simp⟩
  have hηq : η ^ q = ω := by
    have : (s b) ^ q = ω * b ^ q := by rw [← map_pow, hb, hsa]
    rw [hη, mul_pow] at this
    exact mul_right_cancel₀ (pow_ne_zero _ hb0) this
  have hη0 : η ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hη
    exact hb0 ((map_eq_zero s).mp hη)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, s η = ρ * η := ⟨s η / η, by field_simp⟩
  have hρq : ρ ^ q = 1 := by
    have : (s η) ^ q = η ^ q := by rw [← map_pow, hηq, hroot ω hω]
    rw [hρ, mul_pow] at this
    exact mul_right_cancel₀ (pow_ne_zero _ hη0) (this.trans (one_mul _).symm)
  have hit : ∀ n, s^[n] b = ρ ^ (∑ i ∈ Finset.range n, i) * η ^ n * b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_mul, map_pow, map_pow, hroot ρ hρq, hρ,
        hη, Finset.sum_range_succ]
      ring
  have h1 := hit q
  rw [hs b, hηq] at h1
  have h2 : ρ ^ (∑ i ∈ Finset.range q, i) * ω = 1 :=
    mul_right_cancel₀ hb0 (h1.symm.trans (one_mul b).symm)
  rcases (Fact.out : q.Prime).eq_two_or_odd' with h | h
  · obtain ⟨i, hisq, hsi⟩ := hi h
    subst h
    have hω' : ω = -1 := (mul_self_eq_one_iff.mp (by rw [← sq, hω])).resolve_left hω1
    have hηi : η = i ∨ η = -i := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hηq, hω', hisq])
    have hsη : s η = η := by rcases hηi with h | h <;> simp [h, hsi]
    have hρ1 : ρ = 1 := mul_right_cancel₀ hη0 ((hρ.symm.trans hsη).trans (one_mul η).symm)
    rw [hρ1, one_pow, one_mul] at h2
    exact hω1 h2
  · obtain ⟨c, hc⟩ : q ∣ ∑ i ∈ Finset.range q, i := by
      rw [Finset.sum_range_id]
      obtain ⟨m, rfl⟩ := h
      exact ⟨m, by rw [Nat.add_sub_cancel]; exact Nat.div_eq_of_eq_mul_left two_pos (by ring)⟩
    rw [hc, pow_mul, hρq, one_pow, one_mul] at h2
    exact hω1 h2

end Roots

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

theorem coe_pow_apply (σ : M ≃ₐ[K] M) (n : ℕ) (x : M) :
    (σ ^ n) x = (σ : M →+* M)^[n] x := by
  rw [AlgEquiv.coe_pow]; rfl

/-- If `q` is invertible in `W`, nontrivial `q`-th roots of unity are not congruent to `1`. -/
theorem valuation_root_sub_one {W : ValuationSubring M} {q : ℕ} [Fact q.Prime]
    (hq : W.valuation (q : M) = 1) {ω : M} (hω : ω ^ q = 1) (hω1 : ω ≠ 1) :
    ¬ W.valuation (ω - 1) < 1 := by
  intro h
  have h0 : ∑ i ∈ Finset.range q, ω ^ i = 0 := by
    have := mul_geom_sum ω q
    rw [hω, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω1)
  have hω' : ω ∈ W := by
    have := add_mem (W.mem_of_valuation_le_one _ h.le) (one_mem W)
    simpa using this
  have h1 : (q : M) = -∑ i ∈ Finset.range q, (ω ^ i - 1) := by
    rw [Finset.sum_sub_distrib, h0]; simp
  rw [h1, Valuation.map_neg] at hq
  refine absurd hq (ne_of_lt (W.valuation.map_sum_lt one_ne_zero fun i _ => ?_))
  rw [← mul_geom_sum, map_mul]
  refine (mul_le_of_le_one_right' ?_).trans_lt h
  exact (W.valuation_le_one_iff _).mpr (sum_mem fun j _ => pow_mem hω' j)

theorem valuation_eq_one_of_le {W U : ValuationSubring M} (h : W ≤ U) {x : M}
    (hx : W.valuation x = 1) : U.valuation x = 1 := by
  have h0 : x ≠ 0 := by rintro rfl; simp at hx
  refine IsUnitIn.of_mem (h (W.mem_of_valuation_le_one _ hx.le))
    (h (W.mem_of_valuation_le_one _ ?_)) h0
  rw [map_inv₀, hx, inv_one]

theorem valuation_lt_one_iff_inv {W : ValuationSubring M} {x : M} :
    W.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ W := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]

theorem valuation_comap_natCast {W : ValuationSubring M} {q : ℕ} (hq : W.valuation (q : M) = 1)
    (g : M →+* M) : (W.comap g).valuation (q : M) = 1 := by
  have h0 : (q : M) ≠ 0 := by intro h; rw [h] at hq; simp at hq
  refine IsUnitIn.of_mem ?_ ?_ h0
  · rw [ValuationSubring.mem_comap, map_natCast]
    exact W.mem_of_valuation_le_one _ hq.le
  · rw [ValuationSubring.mem_comap, map_inv₀, map_natCast]
    exact W.mem_of_valuation_le_one _ (by rw [map_inv₀, hq, inv_one])

section Alg

variable [Algebra.IsAlgebraic K M]

/-- If `W` is contained in `U`, and `σ` preserves `W`, then `σ` preserves `U`. -/
theorem stab_of_le {W U : ValuationSubring M} (h : W ≤ U) {σ : M ≃ₐ[K] M} (hσ : Stab W σ) :
    Stab U σ := by
  have hW : W ≤ U.comap (σ : M →+* M) := fun x hx => h ((hσ x).mpr hx)
  have key : ∀ (τ : M ≃ₐ[K] M), Stab W τ → U ≤ U.comap (τ : M →+* M) → Stab U τ :=
    fun τ _ h' => stab_of_forall fun x hx => h' hx
  rcases (ValuationSubring.le_total_ideal W).total ⟨U, h⟩ ⟨_, hW⟩ with h1 | h1
  · exact key σ hσ h1
  · have h2 : Stab U σ⁻¹ := stab_of_forall fun x hx => h1 (by
      change σ (σ⁻¹ x) ∈ U
      rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
    simpa using h2.inv

omit [Algebra.IsAlgebraic K M] in
theorem stab_comap {W : ValuationSubring M} {g σ : M ≃ₐ[K] M} (h : Stab W (g * σ * g⁻¹)) :
    Stab (W.comap (g : M →+* M)) σ := fun x => by
  have := h (g x)
  rwa [← AlgEquiv.mul_apply, inv_mul_cancel_right] at this

omit [Algebra.IsAlgebraic K M] in
theorem inert_comap {W : ValuationSubring M} {g σ : M ≃ₐ[K] M} (h : Inert W (g * σ * g⁻¹)) :
    Inert (W.comap (g : M →+* M)) σ := fun x hx => by
  have := h (g x) hx
  rw [← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply, ← map_sub,
    valuation_lt_one_iff_inv] at this
  rw [valuation_lt_one_iff_inv]
  refine this.imp (fun h => (map_eq_zero g).mp h) fun h h' => h ?_
  rw [← map_inv₀]; exact h'

/-- If `W` and `g⁻¹ W` are comparable, then `g` preserves `W`. -/
theorem stab_of_comparable {W : ValuationSubring M} {g : M ≃ₐ[K] M}
    (h : W ≤ W.comap (g : M →+* M) ∨ W.comap (g : M →+* M) ≤ W) : Stab W g := by
  rcases h with h | h
  · exact stab_of_forall fun x hx => h hx
  · have h2 : Stab W g⁻¹ := stab_of_forall fun x hx => h (by
      change g (g⁻¹ x) ∈ W
      rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
    simpa using h2.inv

variable [IsAlgClosed M]

/-- Among the valuation rings in which `q` is invertible and on whose residue field `τ` acts
trivially there is a largest one, if there is any. -/
theorem exists_coarsest {q : ℕ} {τ : M ≃ₐ[K] M} {W : ValuationSubring M}
    (hW : Inert W τ) (hq : W.valuation (q : M) = 1) :
    ∃ U, Inert U τ ∧ U.valuation (q : M) = 1 ∧
      ∀ W', Inert W' τ → W'.valuation (q : M) = 1 → W' ≤ U := by
  have hdir : ∀ W₁ W₂ : ValuationSubring M, Inert W₁ τ ∧ W₁.valuation (q : M) = 1 →
      Inert W₂ τ ∧ W₂.valuation (q : M) = 1 → ∃ U, (Inert U τ ∧ U.valuation (q : M) = 1) ∧
        W₁ ≤ U ∧ W₂ ≤ U := by
    intro W₁ W₂ h₁ h₂
    by_cases h12 : W₁ ≤ W₂
    · exact ⟨W₂, h₂, h12, le_rfl⟩
    by_cases h21 : W₂ ≤ W₁
    · exact ⟨W₁, h₁, le_rfl, h21⟩
    exact ⟨W₁ ⊔ W₂, ⟨inert_sup h₁.1.stab h₂.1.stab h12 h21,
      valuation_eq_one_of_le le_sup_left h₁.2⟩, le_sup_left, le_sup_right⟩
  let U : ValuationSubring M :=
    { carrier := {x | ∃ W' : ValuationSubring M, (Inert W' τ ∧ W'.valuation (q : M) = 1) ∧ x ∈ W'}
      mul_mem' := by
        rintro x y ⟨W₁, h₁, hx⟩ ⟨W₂, h₂, hy⟩
        obtain ⟨U, hU, h1, h2⟩ := hdir _ _ h₁ h₂
        exact ⟨U, hU, mul_mem (h1 hx) (h2 hy)⟩
      one_mem' := ⟨W, ⟨hW, hq⟩, one_mem _⟩
      add_mem' := by
        rintro x y ⟨W₁, h₁, hx⟩ ⟨W₂, h₂, hy⟩
        obtain ⟨U, hU, h1, h2⟩ := hdir _ _ h₁ h₂
        exact ⟨U, hU, add_mem (h1 hx) (h2 hy)⟩
      zero_mem' := ⟨W, ⟨hW, hq⟩, zero_mem _⟩
      neg_mem' := by
        rintro x ⟨W₁, h₁, hx⟩
        exact ⟨W₁, h₁, neg_mem hx⟩
      mem_or_inv_mem' := fun x => (W.mem_or_inv_mem x).imp (fun h => ⟨W, ⟨hW, hq⟩, h⟩)
        fun h => ⟨W, ⟨hW, hq⟩, h⟩ }
  have hle : ∀ W', Inert W' τ → W'.valuation (q : M) = 1 → W' ≤ U := fun W' h h' x hx =>
    ⟨W', ⟨h, h'⟩, hx⟩
  refine ⟨U, ?_, valuation_eq_one_of_le (hle W hW hq) hq, hle⟩
  rintro x ⟨W₁, h₁, hx⟩
  rw [valuation_lt_one_iff_inv]
  by_contra! hcon
  obtain ⟨h0, W₂, h₂, hx'⟩ := hcon
  obtain ⟨U', hU', h1, h2⟩ := hdir _ _ h₁ h₂
  have h3 := hU'.1 x (h1 hx)
  rw [valuation_lt_one_iff_inv] at h3
  exact h3.elim h0 fun h => h (h2 hx')

/-- The largest valuation ring for `τ` is preserved by `g` if `τ` commutes with `g τ g⁻¹`. -/
theorem stab_of_commute {q : ℕ} {τ : M ≃ₐ[K] M} {U : ValuationSubring M} (hU : Inert U τ)
    (hq : U.valuation (q : M) = 1) (hmax : ∀ W', Inert W' τ → W'.valuation (q : M) = 1 → W' ≤ U)
    {g : M ≃ₐ[K] M} (hg : Commute τ (g * τ * g⁻¹)) : Stab U g := by
  apply stab_of_comparable
  by_contra! hcon
  -- `g τ g⁻¹` preserves `U`
  have h1 : Stab U (g * τ * g⁻¹) := by
    refine stab_of_comparable (Or.inr (hmax _ (inert_comap ?_) ?_))
    · rwa [← hg.eq, mul_inv_cancel_right]
    · exact valuation_comap_natCast hq _
  have h2 := inert_sup hU.stab (stab_comap h1) hcon.1 hcon.2
  exact hcon.2 (le_sup_right.trans (hmax _ h2 (valuation_eq_one_of_le le_sup_left hq)))

end Alg

/-! ### Passing from a Sylow subgroup to the whole Galois group -/

section Sylow

open TauCeti

/-- If `P` is a Sylow pro-`q` subgroup of `G` and `N` an open normal subgroup, then every
conjugate of `P ∩ N` is conjugate to a subgroup of `P` by an element of `N`. -/
theorem exists_mem_conj_mem {q : ℕ} [Fact q.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {P : Subgroup G}
    (hP : IsProPSylow q P) (N : OpenNormalSubgroup G) (g : G) :
    ∃ n ∈ N.toSubgroup, ∀ ρ ∈ P, ρ ∈ N.toSubgroup → n * g * ρ * (n * g)⁻¹ ∈ P := by
  have hNn : N.toSubgroup.Normal := N.isNormal'
  have hNc : IsClosed (N.toSubgroup : Set G) := N.toOpenSubgroup.isClosed
  have : CompactSpace N.toSubgroup := isCompact_iff_compactSpace.mp hNc.isCompact
  set P' := P ⊓ N.toSubgroup
  have hP'c : IsClosed (P' : Set G) := hP.isClosed.inter hNc
  have hP'q : IsProP q (P'.subgroupOf N.toSubgroup) :=
    (Subgroup.isProP_subgroupOf_iff inf_le_right).mpr (hP.isProP.mono inf_le_left)
  -- `P ∩ N` is a Sylow subgroup of `N`
  have hSyl : IsProPSylow q (P'.subgroupOf N.toSubgroup) := by
    obtain ⟨S, hS, hle⟩ := hP'q.exists_le_isProPSylow
    suffices h : S ≤ P'.subgroupOf N.toSubgroup from le_antisymm hle h ▸ hS
    have hS'q : IsProP q (S.map N.toSubgroup.subtype) :=
      hS.isProP.of_surjective (N.toSubgroup.subtype.subgroupMap S)
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
        (N.toSubgroup.subtype.subgroupMap_surjective S)
    obtain ⟨x, hx⟩ := hS'q.exists_le_map_conj hP
    have h1 : P' ≤ S.map N.toSubgroup.subtype := fun ρ hρ =>
      ⟨⟨ρ, hρ.2⟩, hle (Subgroup.mem_subgroupOf.mpr hρ), rfl⟩
    have h2 : S.map N.toSubgroup.subtype ≤ P'.map (MulAut.conj x).toMonoidHom := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨ρ, hρ, hρs⟩ := hx ⟨s, hs, rfl⟩
      refine ⟨ρ, ⟨hρ, ?_⟩, hρs⟩
      have h3 : ρ = x⁻¹ * (s : G) * x⁻¹⁻¹ := by
        have : x * ρ * x⁻¹ = s := hρs
        rw [← this]; group
      rw [h3]
      exact hNn.conj_mem _ s.2 _
    have h3 : S.map N.toSubgroup.subtype ≤ P' := by
      rw [P'.eq_iInf_sup_openNormalSubgroup hP'c]
      refine le_iInf fun U => ?_
      have hf : Finite (G ⧸ U.toSubgroup) := inferInstance
      let π := QuotientGroup.mk' U.toSubgroup
      have h4 : (P'.map (MulAut.conj x).toMonoidHom).map π =
          (P'.map π).map (MulAut.conj (π x)).toMonoidHom := by
        rw [Subgroup.map_map, Subgroup.map_map]
        congr 1
      have h5 : P'.map π = (S.map N.toSubgroup.subtype).map π := by
        refine Subgroup.eq_of_le_of_card_ge (Subgroup.map_mono h1) ?_
        refine (Subgroup.card_le_of_le ((Subgroup.map_mono h2).trans h4.le)).trans ?_
        exact (Subgroup.card_map_of_injective (MulAut.conj (π x)).injective).le
      intro s hs
      have h6 : π s ∈ P'.map π := h5 ▸ Subgroup.mem_map_of_mem π hs
      rwa [← Subgroup.mem_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at h6
    intro s hs
    exact Subgroup.mem_subgroupOf.mpr (h3 ⟨s, hs, rfl⟩)
  -- the conjugate of `P ∩ N` by `g`
  set Q := P'.map (MulAut.conj g).toMonoidHom
  have hQN : Q ≤ N.toSubgroup := by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hNn.conj_mem _ hρ.2 _
  have hQq : IsProP q (Q.subgroupOf N.toSubgroup) := by
    refine (Subgroup.isProP_subgroupOf_iff hQN).mpr ?_
    exact (hP.isProP.mono (inf_le_left : P' ≤ P)).of_surjective
      ((MulAut.conj g).toMonoidHom.subgroupMap P')
      (continuous_induced_rng.mpr ((IsTopologicalGroup.continuous_conj g).comp
        continuous_subtype_val)) ((MulAut.conj g).toMonoidHom.subgroupMap_surjective P')
  obtain ⟨n, hn⟩ := hQq.exists_le_map_conj hSyl
  refine ⟨(n : G)⁻¹, N.toSubgroup.inv_mem n.2, fun ρ hρ hρN => ?_⟩
  have h1 : g * ρ * g⁻¹ ∈ Q := ⟨ρ, ⟨hρ, hρN⟩, rfl⟩
  obtain ⟨p, hp, hpn⟩ := hn (show (⟨_, hQN h1⟩ : N.toSubgroup) ∈ Q.subgroupOf N.toSubgroup from
    Subgroup.mem_subgroupOf.mpr h1)
  have h2 : (n : G) * p * (n : G)⁻¹ = g * ρ * g⁻¹ := congrArg Subtype.val hpn
  have h3 : (n : G)⁻¹ * g * ρ * ((n : G)⁻¹ * g)⁻¹ = p := by
    rw [show (n : G)⁻¹ * g * ρ * ((n : G)⁻¹ * g)⁻¹ = (n : G)⁻¹ * (g * ρ * g⁻¹) * n by group, ← h2]
    group
  rw [h3]
  exact (Subgroup.mem_subgroupOf.mp hp).1

variable [Algebra.IsAlgebraic K M] [IsAlgClosed M]

/-- A valuation ring that is preserved by a Sylow pro-`q` subgroup `P`, but not by all of
`Gal(M/K)`, has a proper coarsening on whose residue field an open subgroup of `P` acts
trivially. -/
theorem exists_inert_of_not_stab {q : ℕ} [Fact q.Prime] [CompactSpace Gal(M/K)]
    {P : Subgroup Gal(M/K)} (hP : IsProPSylow q P) {W : ValuationSubring M}
    (hW : ∀ ρ ∈ P, Stab W ρ) {g : Gal(M/K)} (hg : ¬ Stab W g) :
    ∃ U, W ≤ U ∧ ¬ U ≤ W ∧ ∃ N : OpenNormalSubgroup Gal(M/K), ∀ ρ ∈ P, ρ ∈ N.toSubgroup →
      Inert U ρ := by
  obtain ⟨x, hx⟩ := not_forall.mp hg
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (stabilizer_isOpen_of_isIntegral (K := K) (g x)) (one_mem _)
  obtain ⟨n, hn, hnP⟩ := exists_mem_conj_mem hP N g
  have hnx : n (g x) = g x := hN hn
  have hh : ¬ Stab W (n * g) := fun h => hx (by rw [← h x, AlgEquiv.mul_apply, hnx])
  have hcomp : ¬ (W ≤ W.comap ((n * g : Gal(M/K)) : M →+* M) ∨
      W.comap ((n * g : Gal(M/K)) : M →+* M) ≤ W) := fun h => hh (stab_of_comparable h)
  rw [not_or] at hcomp
  refine ⟨_, le_sup_left, fun h => hcomp.2 (le_sup_right.trans h), N, fun ρ hρ hρN => ?_⟩
  exact inert_sup (hW ρ hρ) (stab_comap (hW _ (hnP ρ hρ hρN))) hcomp.1 hcomp.2

end Sylow

/-! ### Descent to the base field -/

section Descent

variable [Algebra.IsAlgebraic K M] [IsAlgClosed M]

/-- If `Gal(M/K)` preserves the valuation ring `W` of the algebraic closure `M` of `K`, then
`W ∩ K` is henselian. -/
theorem henselianLocalRing_comap {W : ValuationSubring M} (hW : ∀ g : Gal(M/K), Stab W g) :
    HenselianLocalRing (W.comap (algebraMap K M)) where
  is_henselian := by
    set V := W.comap (algebraMap K M)
    intro f hf a ha hu
    let φ : V →+* W := valuationSubringComapHom (algebraMap K M) W
    have hφ : Function.Injective φ := fun x y h =>
      Subtype.ext ((algebraMap K M).injective (congrArg Subtype.val h))
    have hlt : ∀ x : W, x ∈ IsLocalRing.maximalIdeal W ↔ W.valuation x < 1 :=
      fun x => W.valuation_lt_one_iff x
    have hφm : ∀ x : V, φ x ∈ IsLocalRing.maximalIdeal W ↔ x ∈ IsLocalRing.maximalIdeal V := by
      intro x
      rw [hlt, V.valuation_lt_one_iff, valuation_lt_one_iff_inv, valuation_lt_one_iff_inv]
      refine or_congr (map_eq_zero (algebraMap K M)) (not_congr ?_)
      rw [ValuationSubring.mem_comap, map_inv₀]; rfl
    -- a root of `f` in `M`
    let F := f.map φ
    have hFm : (F.map W.subtype).Monic := (hf.map φ).map W.subtype
    have hroot : ∀ y : W, (F.map W.subtype).IsRoot y ↔ F.IsRoot y := fun y => by
      rw [IsRoot, IsRoot, show (y : M) = W.subtype y from rfl, eval_map_apply]
      exact map_eq_zero_iff _ W.subtype_injective
    obtain ⟨r, hr, har⟩ : ∃ r ∈ (F.map W.subtype).roots, W.valuation (φ a - r) <
        W.valuation (1 : M) := by
      refine exists_root_close hFm ?_
      rw [map_one, one_pow, show ((φ a : W) : M) = W.subtype (φ a) from rfl, eval_map_apply,
        eval_map_apply]
      exact (hlt _).mp ((hφm _).mpr ha)
    rw [map_one] at har
    rw [mem_roots hFm.ne_zero] at hr
    have hrW : ∀ {s : M}, W.valuation (φ a - s) < 1 → s ∈ W := fun {s} hs => by
      have := sub_mem (φ a).2 (W.mem_of_valuation_le_one _ hs.le)
      simpa using this
    have hdu : ∀ s : W, W.valuation (φ a - s) < 1 → IsUnit (F.derivative.eval s) := by
      intro s hs
      have h1 : IsUnit (F.derivative.eval (φ a)) := by
        rw [derivative_map, eval_map_apply]
        exact hu.map φ
      have h2 : F.derivative.eval (φ a) - F.derivative.eval s ∈ IsLocalRing.maximalIdeal W :=
        Ideal.mem_of_dvd _ (sub_dvd_eval_sub _ _ _) ((hlt (φ a - s)).mpr hs)
      by_contra h3
      exact (IsLocalRing.mem_maximalIdeal _).mp
        ((Submodule.sub_mem_iff_left _ ((IsLocalRing.mem_maximalIdeal _).mpr h3)).mp h2) h1
    -- it is unique
    have huniq : ∀ s : M, (F.map W.subtype).IsRoot s → W.valuation (φ a - s) < 1 → s = r := by
      intro s hs has
      let r' : W := ⟨r, hrW har⟩
      let s' : W := ⟨s, hrW has⟩
      have hr' := (hroot r').mp hr
      have hs' := (hroot s').mp hs
      obtain ⟨k, hk⟩ := binomExpansion F r' (s' - r')
      rw [add_sub_cancel, hs', hr'] at hk
      have h1 : s' - r' ∈ IsLocalRing.maximalIdeal W := by
        rw [hlt]
        have := W.valuation.map_sub_lt har has
        simpa using this
      have h2 : IsUnit (F.derivative.eval r' + k * (s' - r')) := by
        by_contra h3
        exact (IsLocalRing.mem_maximalIdeal _).mp ((Submodule.add_mem_iff_left _
          (Ideal.mul_mem_left _ k h1)).mp ((IsLocalRing.mem_maximalIdeal _).mpr h3)) (hdu r' har)
      have h3 : (F.derivative.eval r' + k * (s' - r')) * (s' - r') = 0 := by
        rw [hk]; ring
      have h4 := (mul_eq_zero.mp h3).resolve_left h2.ne_zero
      exact congrArg Subtype.val (sub_eq_zero.mp h4)
    -- hence it is fixed by the Galois group, and it is separable
    have hKM : F.map W.subtype = (f.map V.subtype).map (algebraMap K M) := by
      rw [Polynomial.map_map, Polynomial.map_map]; rfl
    have hfix : ∀ g : Gal(M/K), g r = r := by
      intro g
      refine huniq _ ?_ ?_
      · rw [IsRoot, hKM, eval_map_algebraMap] at hr ⊢
        rw [← AlgEquiv.coe_toAlgHom, aeval_algHom_apply, hr, map_zero]
      · have h1 := ((hW g).lt_one_iff _).mpr har
        rwa [map_sub, show ((φ a : W) : M) = algebraMap K M a from rfl, AlgEquiv.commutes] at h1
    have hsep : IsSeparable K r := by
      have hint : IsIntegral K r := Algebra.IsIntegral.isIntegral r
      refine (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).mpr fun h0 => ?_
      rw [IsRoot, hKM, eval_map_algebraMap] at hr
      obtain ⟨c, hc⟩ := minpoly.dvd K r hr
      have h1 := (hdu ⟨r, hrW har⟩ har).map W.subtype
      rw [← eval_map_apply, ← derivative_map, hKM, derivative_map, hc, derivative_mul, h0,
        zero_mul, zero_add, eval_map_algebraMap, map_mul] at h1
      simp at h1
    obtain ⟨c, hc⟩ : ∃ c, algebraMap K M c = r := by
      by_contra hcon
      have hnot : r ∉ (⊥ : Subalgebra K M) := fun h => hcon (Algebra.mem_bot.mp h)
      obtain ⟨y, hy, hyr⟩ := (notMem_iff_exists_ne_and_isConjRoot hsep
        (IsAlgClosed.splits _)).mp hnot
      have : Normal K M := normal_iff.mpr fun x =>
        ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
      obtain ⟨g, hg⟩ := isConjRoot_iff_exists_algEquiv.mp hyr
      have h1 : y = r := g.injective (hg.trans (hfix g).symm)
      first | exact hy h1 | exact hy h1.symm
    have hcV : c ∈ V := by rw [ValuationSubring.mem_comap, hc]; exact hrW har
    have hcφ : φ ⟨c, hcV⟩ = ⟨r, hrW har⟩ := Subtype.ext hc
    refine ⟨⟨c, hcV⟩, hφ ?_, ?_⟩
    · rw [map_zero, ← eval_map_apply, hcφ]
      exact (hroot ⟨r, hrW har⟩).mp hr
    · rw [← hφm, map_sub, hcφ, hlt]
      exact (Valuation.map_sub_swap _ _ _).trans_lt har

omit [Algebra.IsAlgebraic K M] [IsAlgClosed M] in
theorem natCast_residueField_ne_zero {W : ValuationSubring M} {q : ℕ}
    (hq : W.valuation (q : M) = 1) :
    (q : IsLocalRing.ResidueField (W.comap (algebraMap K M))) ≠ 0 := by
  set V := W.comap (algebraMap K M)
  rw [← map_natCast (IsLocalRing.residue V), Ne, IsLocalRing.residue_eq_zero_iff,
    V.valuation_lt_one_iff, valuation_lt_one_iff_inv, ValuationSubring.mem_comap]
  have h0 : (q : M) ≠ 0 := by intro h; rw [h] at hq; simp at hq
  rintro (h | h)
  · apply h0
    have := congrArg (algebraMap K M) h
    simpa using this
  · refine h (W.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, map_inv₀]
    simp [hq]

/-- If a nontrivial `q`-element acts trivially on the residue field of `W`, and `q` is invertible in
`W`, then the value group of `W ∩ K` is not `q`-divisible. -/
theorem exists_valuation_ne_pow_of_inert {q : ℕ} [Fact q.Prime] {W : ValuationSubring M}
    (hq : W.valuation (q : M) = 1) {ρ : Gal(M/K)} (hρ : Inert W ρ) (hρ1 : ρ ≠ 1)
    (hρq : ∀ x, ∃ k : ℕ, (ρ ^ q ^ k) x = x) :
    ∃ x : K, x ≠ 0 ∧ ∀ y : K, (W.comap (algebraMap K M)).valuation x ≠
      (W.comap (algebraMap K M)).valuation y ^ q := by
  by_contra! hcon
  have hq0 : (q : M) ≠ 0 := by intro h; rw [h] at hq; simp at hq
  -- a power of `ρ` that has order `q` on some element
  obtain ⟨x, hx⟩ : ∃ x, ρ x ≠ x := by
    by_contra! h; exact hρ1 (AlgEquiv.ext h)
  classical
  have hk := Nat.find_spec (hρq x)
  set k := Nat.find (hρq x)
  have hk0 : k ≠ 0 := fun h => hx (by rw [h] at hk; simpa using hk)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  set σ := ρ ^ q ^ m
  have hσx : σ x ≠ x := Nat.find_min (hρq x) (show m < k by omega)
  have hσ : Inert W σ := hρ.pow _
  have hσq : (σ : M →+* M)^[q] x = x := by
    rw [← coe_pow_apply, ← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hm]; exact hk
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot (C := M) hq0
  have hσζ : (σ : M →+* M) ζ = ζ := by
    obtain ⟨l, hl⟩ := hρq ζ
    refine apply_root_of_unity hζ.pow_eq_one _ (k := l) ?_
    rw [← coe_pow_apply, ← pow_mul, mul_comm, pow_mul]
    have : ∀ n : ℕ, ((ρ ^ q ^ l) ^ n) ζ = ζ := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hl, ih]
    exact this _
  obtain ⟨-, a, -, ha0, ω, hω, hω1, hσa⟩ := exists_eigenvector hq0 hζ _ hσζ hσq hσx
  -- a power of `a` prime to `q` has the value of an element of `K`
  obtain ⟨n, hn, c, hc0, hac⟩ := exists_valuation_pow_eq (K := K) W ha0
  obtain ⟨e, l, hl, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' q
    (Fact.out : q.Prime).ne_one
  have hdiv : ∀ e : ℕ, ∀ c : K, c ≠ 0 → ∃ d : K, d ≠ 0 ∧
      W.valuation (algebraMap K M c) = W.valuation (algebraMap K M d) ^ q ^ e := by
    intro e
    induction e with
    | zero => intro c hc; exact ⟨c, hc, by simp⟩
    | succ e ih =>
      intro c hc
      obtain ⟨d, hd⟩ := hcon c hc
      rw [← map_pow, ← valuation_algebraMap_eq_iff (V := W.comap (algebraMap K M)) rfl, map_pow,
        map_pow] at hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [map_zero, map_zero, zero_pow (Fact.out : q.Prime).ne_zero, map_eq_zero,
          map_eq_zero] at hd
        exact hc hd
      obtain ⟨d', hd'0, hd'⟩ := ih d hd0
      exact ⟨d', hd'0, by rw [hd, hd', ← pow_mul, pow_succ]⟩
  obtain ⟨d, hd0, hd⟩ := hdiv e c hc0
  have hd0' : algebraMap K M d ≠ 0 := by simpa using hd0
  have had : W.valuation a ^ l = W.valuation (algebraMap K M d) := by
    refine (pow_left_inj₀ zero_le zero_le
      (pow_ne_zero e (Fact.out : q.Prime).ne_zero)).mp ?_
    rw [← pow_mul, mul_comm, hac, hd]
  set u := a ^ l / algebraMap K M d
  have hu : W.valuation u = 1 := by
    rw [map_div₀, map_pow, had, div_self ((map_ne_zero _).mpr hd0')]
  have hσu : σ u - u = (ω ^ l - 1) * u := by
    have hσa' : σ a = ω * a := hσa
    simp only [u, map_div₀, map_pow, hσa', AlgEquiv.commutes, mul_pow]
    ring
  have h1 := hσ u (W.mem_of_valuation_le_one _ hu.le)
  rw [hσu, map_mul, hu, mul_one] at h1
  refine valuation_root_sub_one hq (by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]) ?_ h1
  intro h
  exact hl (orderOf_eq_prime hω hω1 ▸ orderOf_dvd_of_pow_eq_one h)

end Descent

end SectionConjecture.Standard.IndependentValuations
