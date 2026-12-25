import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Tactic.Abel

/-!
# The commutator pairing of a theta group, in elementary terms

Let `M` be a line bundle on an abelian variety, `t_a` the translation by a point `a`, and write
`Δ_a = t_a - 1`. By the theorem of the square, `Δ_{a+b} M - Δ_a M - Δ_b M` is principal, so for
`n • a = 0` there is a function `φ_a` with `div φ_a = n Δ_a M`. The Weil pairing of the
polarization of `M` on the `n`-torsion is the constant

`e_n(a, b) = Δ_b φ_a - Δ_a φ_b`

(written additively): the commutator of lifts of `a` and `b` to the theta group of `M^n`
(D. Mumford, *Abelian Varieties*, §23).

This file proves the properties of `e_n` that use only the group-theoretic structure, recorded in
`TranslationSystem`: groups `F` ("functions") and `D` ("divisors") on which a group `P` ("points")
acts by translations, an equivariant map `div : F → D` whose kernel is a group `C` ("constants"),
and an element `M` of `D` satisfying the theorem of the square.

* `TranslationSystem.weil_add_left`, `weil_swap`: `e_n` is bilinear and antisymmetric;
* `TranslationSystem.weil_mul`: `e_{mn}(a, b) = e_n(m a, b)` for `b` killed by `n`;
* `TranslationSystem.exists_invariant_frame`: if `P` is divisible and `e_n(a, b) = 0` for all `a`
  killed by `n`, then the pullback of `Δ_b M` by multiplication by `n` is the divisor of a function
  invariant under the `n`-torsion;
* `TranslationSystem.weil_eq_coboundary`: Galois cocycles with values in the theta group. If
  `(a_σ, φ_σ)`, `(b_σ, ψ_σ)` and `(a_σ + b_σ, ω_σ)` are cocycles in the theta group, then
  `e_n(b_σ, σ a_τ)` is a coboundary of constants.
* `TranslationSystem.exists_kummer_coboundary`: the Kummer cocycle `σ ↦ σ R - R` of a rational point
  `n • R` lifts to such a cocycle (Yu. Zarhin, *Noncommutative cohomology and Mumford groups*,
  Math. Notes 15 (1974), 241–244).
-/

namespace SectionConjecture.Standard

/-- Functions and divisors on a group with translations. `F` plays the role of the rational
functions on an abelian variety, `D` of its divisors, `P` of its points and `C` of the constants;
`M` is a divisor for which the theorem of the square holds. All groups are written additively. -/
structure TranslationSystem (P F D C : Type*) [AddCommGroup P] [AddCommGroup F] [AddCommGroup D]
    [AddCommGroup C] where
  /-- Translation of functions. -/
  t : P → F →+ F
  /-- Translation of divisors. -/
  td : P → D →+ D
  t_zero (f : F) : t 0 f = f
  t_add (a b : P) (f : F) : t (a + b) f = t a (t b f)
  td_zero (f : D) : td 0 f = f
  td_add (a b : P) (f : D) : td (a + b) f = td a (td b f)
  /-- The divisor of a function. -/
  div : F →+ D
  div_t (a : P) (f : F) : div (t a f) = td a (div f)
  /-- Constant functions. -/
  const : C →+ F
  const_injective : Function.Injective const
  t_const (a : P) (c : C) : t a (const c) = const c
  div_const (c : C) : div (const c) = 0
  exists_const (f : F) : div f = 0 → ∃ c, const c = f
  /-- The divisor whose theta group is studied. -/
  M : D
  square (a b : P) : ∃ f, div f = td (a + b) M - td a M - td b M + M

namespace TranslationSystem

variable {P F D C : Type*} [AddCommGroup P] [AddCommGroup F] [AddCommGroup D] [AddCommGroup C]
  (S : TranslationSystem P F D C)

/-- `f` is a frame of level `n` at `a`: `div f = n (t_a M - M)`. The pairs `(a, f)` are the
elements of the theta group of `n M`. -/
def IsFrame (n : ℕ) (a : P) (f : F) : Prop :=
  S.div f = n • (S.td a S.M - S.M)

variable {S} {n : ℕ} {a b : P} {f g : F}

theorem t_comm (a b : P) (f : F) : S.t a (S.t b f) = S.t b (S.t a f) := by
  rw [← S.t_add, ← S.t_add, add_comm]

theorem td_comm (a b : P) (f : D) : S.td a (S.td b f) = S.td b (S.td a f) := by
  rw [← S.td_add, ← S.td_add, add_comm]

theorem IsFrame.add (hf : S.IsFrame n a f) (hg : S.IsFrame n b g) :
    S.IsFrame n (a + b) (f + S.t a g) := by
  unfold IsFrame at *
  rw [map_add, hf, S.div_t, hg, map_nsmul, map_sub, ← S.td_add, ← nsmul_add]
  congr 1
  abel

theorem IsFrame.exists_const (hf : S.IsFrame n a f) (hg : S.IsFrame n a g) :
    ∃ c, g = f + S.const c := by
  obtain ⟨c, hc⟩ := S.exists_const (g - f) (by
    rw [map_sub, show S.div g = _ from hg, show S.div f = _ from hf, sub_self])
  exact ⟨c, by rw [hc]; abel⟩

/-- The class of `t_a M - M` modulo principal divisors is additive in `a`. -/
theorem exists_div_nsmul (n : ℕ) (a : P) :
    ∃ f, S.div f = S.td (n • a) S.M - S.M - n • (S.td a S.M - S.M) := by
  induction n with
  | zero => exact ⟨0, by simp [S.td_zero]⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := S.square (n • a) a
    refine ⟨f + g, ?_⟩
    rw [map_add, hf, hg, succ_nsmul, succ_nsmul]
    abel

theorem exists_frame (h : n • a = 0) : ∃ f, S.IsFrame n a f := by
  obtain ⟨f, hf⟩ := S.exists_div_nsmul n a
  refine ⟨-f, ?_⟩
  rw [IsFrame, map_neg, hf, h, S.td_zero]
  abel

/-- For frames `f` at `a` and `g` at `b`, the function `Δ_b f - Δ_a g` is constant. -/
theorem exists_commutator (hf : S.IsFrame n a f) (hg : S.IsFrame n b g) :
    ∃ c, S.const c = (S.t b f - f) - (S.t a g - g) := by
  apply S.exists_const
  unfold IsFrame at hf hg
  simp only [map_sub, S.div_t, hf, hg, map_nsmul, td_comm b a, nsmul_sub]
  abel

open Classical in
variable (S) in
/-- **The commutator pairing** `e_n(a, b) = Δ_b φ_a - Δ_a φ_b`, for any frames `φ_a`, `φ_b` of
level `n` (`const_weil`); it is `0` when there are none. -/
noncomputable def weil (n : ℕ) (a b : P) : C :=
  if h : ∃ c, ∃ f g, S.IsFrame n a f ∧ S.IsFrame n b g ∧
    S.const c = (S.t b f - f) - (S.t a g - g) then h.choose else 0

theorem const_weil (hf : S.IsFrame n a f) (hg : S.IsFrame n b g) :
    S.const (S.weil n a b) = (S.t b f - f) - (S.t a g - g) := by
  have h : ∃ c, ∃ f g, S.IsFrame n a f ∧ S.IsFrame n b g ∧
      S.const c = (S.t b f - f) - (S.t a g - g) := by
    obtain ⟨c, hc⟩ := exists_commutator hf hg
    exact ⟨c, f, g, hf, hg, hc⟩
  rw [weil, dite_eq_left h]
  obtain ⟨f', g', hf', hg', e⟩ := h.choose_spec
  rw [e]
  obtain ⟨c, rfl⟩ := hf.exists_const hf'
  obtain ⟨d, rfl⟩ := hg.exists_const hg'
  simp only [map_add, S.t_const]
  abel

theorem weil_swap (ha : n • a = 0) (hb : n • b = 0) : S.weil n b a = -S.weil n a b := by
  obtain ⟨f, hf⟩ := S.exists_frame ha
  obtain ⟨g, hg⟩ := S.exists_frame hb
  apply S.const_injective
  rw [map_neg, const_weil hf hg, const_weil hg hf]
  abel

theorem weil_add_left {a' : P} (ha : n • a = 0) (ha' : n • a' = 0) (hb : n • b = 0) :
    S.weil n (a + a') b = S.weil n a b + S.weil n a' b := by
  obtain ⟨f, hf⟩ := S.exists_frame ha
  obtain ⟨f', hf'⟩ := S.exists_frame ha'
  obtain ⟨g, hg⟩ := S.exists_frame hb
  apply S.const_injective
  have h := congrArg (S.t a) (const_weil hf' hg)
  rw [S.t_const] at h
  rw [map_add, h, const_weil (hf.add hf') hg, const_weil hf hg]
  simp only [map_add, map_sub, S.t_add, t_comm b a]
  abel

theorem weil_add_right {b' : P} (ha : n • a = 0) (hb : n • b = 0) (hb' : n • b' = 0) :
    S.weil n a (b + b') = S.weil n a b + S.weil n a b' := by
  rw [← neg_inj, ← weil_swap ha (by rw [smul_add, hb, hb', add_zero]), weil_add_left hb hb' ha,
    weil_swap ha hb, weil_swap ha hb']
  abel

/-- The pairing as a homomorphism on the `n`-torsion. -/
noncomputable def weilHom (S : TranslationSystem P F D C) (n : ℕ) :
    AddSubgroup.torsionBy P (n : ℤ) →+ AddSubgroup.torsionBy P (n : ℤ) →+ C :=
  AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (fun b ↦ S.weil n a b) fun b b' ↦
      weil_add_right (AddSubgroup.torsionBy.nsmul_iff.mp a.2)
        (AddSubgroup.torsionBy.nsmul_iff.mp b.2) (AddSubgroup.torsionBy.nsmul_iff.mp b'.2))
    fun a a' ↦ AddMonoidHom.ext fun b ↦ weil_add_left (AddSubgroup.torsionBy.nsmul_iff.mp a.2)
        (AddSubgroup.torsionBy.nsmul_iff.mp a'.2) (AddSubgroup.torsionBy.nsmul_iff.mp b.2)

@[simp] theorem weilHom_apply (S : TranslationSystem P F D C) (n : ℕ)
    (a b : AddSubgroup.torsionBy P (n : ℤ)) : S.weilHom n a b = S.weil n a b := rfl

/-! ### Change of level -/

/-- The sum `f + t_a f + ⋯ + t_{(m-1)a} f`. -/
def orbitSum (S : TranslationSystem P F D C) (a : P) (m : ℕ) : F →+ F :=
  ∑ i ∈ Finset.range m, S.t (i • a)

theorem orbitSum_succ (m : ℕ) (f : F) :
    S.orbitSum a (m + 1) f = S.orbitSum a m f + S.t (m • a) f := by
  simp [orbitSum, Finset.sum_range_succ]

/-- Telescoping: `Δ_{m a} f` is the sum of the translates of `Δ_a f`. -/
theorem orbitSum_sub (m : ℕ) (f : F) :
    S.orbitSum a m (S.t a f - f) = S.t (m • a) f - f := by
  induction m with
  | zero => simp [orbitSum, S.t_zero]
  | succ m ih => rw [orbitSum_succ, ih, map_sub, ← S.t_add, succ_nsmul]; abel

theorem orbitSum_const (m : ℕ) (c : C) : S.orbitSum a m (S.const c) = m • S.const c := by
  simp [orbitSum, S.t_const]

theorem orbitSum_t (m : ℕ) (f : F) : S.orbitSum a m (S.t b f) = S.t b (S.orbitSum a m f) := by
  induction m with
  | zero => simp [orbitSum]
  | succ m ih => rw [orbitSum_succ, orbitSum_succ, ih, map_add, t_comm]

theorem div_orbitSum {x : D} (hf : S.div f = S.td a x - x) (m : ℕ) :
    S.div (S.orbitSum a m f) = S.td (m • a) x - x := by
  induction m with
  | zero => simp [orbitSum, S.td_zero]
  | succ m ih => rw [orbitSum_succ, map_add, ih, S.div_t, hf, map_sub, ← S.td_add, succ_nsmul]; abel

/-- `Δ_a Δ_b M` is principal. -/
theorem exists_div_second (a b : P) :
    ∃ f, S.div f = S.td a (S.td b S.M - S.M) - (S.td b S.M - S.M) := by
  obtain ⟨f, hf⟩ := S.square a b
  refine ⟨f, ?_⟩
  rw [hf, map_sub, ← S.td_add]
  abel

/-- For every `x`, comparing the two ways to see `Δ_x (Δ_{m a} M - m Δ_a M)` as a principal divisor
gives a constant, additive in `x`. -/
theorem exists_levelHom (S : TranslationSystem P F D C) (a : P) (m : ℕ) {q : F}
    (hq : S.div q = S.td (m • a) S.M - S.M - m • (S.td a S.M - S.M)) :
    ∃ r : P →+ C, ∀ x θ, S.div θ = S.td a (S.td x S.M - S.M) - (S.td x S.M - S.M) →
      S.const (r x) = (S.t x q - q) - (S.orbitSum a m θ - m • θ) := by
  have key (x : P) : ∃ c, ∀ θ, S.div θ = S.td a (S.td x S.M - S.M) - (S.td x S.M - S.M) →
      S.const c = (S.t x q - q) - (S.orbitSum a m θ - m • θ) := by
    obtain ⟨θ, hθ⟩ := S.exists_div_second a x
    obtain ⟨c, hc⟩ := S.exists_const ((S.t x q - q) - (S.orbitSum a m θ - m • θ)) (by
      simp only [map_sub, map_nsmul, div_orbitSum hθ, S.div_t, hq, hθ, nsmul_sub, td_comm x]
      abel)
    refine ⟨c, fun θ' hθ' ↦ ?_⟩
    obtain ⟨d, hd⟩ := S.exists_const (θ' - θ) (by rw [map_sub, hθ, hθ', sub_self])
    rw [show θ' = θ + S.const d by rw [hd]; abel, hc, map_add, orbitSum_const, smul_add]
    abel
  choose r hr using key
  refine ⟨AddMonoidHom.mk' r fun x y ↦ ?_, hr⟩
  obtain ⟨θ, hθ⟩ := S.exists_div_second a x
  obtain ⟨η, hη⟩ := S.exists_div_second a y
  apply S.const_injective
  have h := congrArg (S.t x) (hr y η hη)
  rw [S.t_const] at h
  rw [map_add, h, hr x θ hθ, hr (x + y) (θ + S.t x η) (by
    simp only [map_add, map_sub, hθ, S.div_t, hη, S.td_add, td_comm x a]
    abel)]
  simp only [map_add, map_sub, map_nsmul, S.t_add, orbitSum_t, smul_add]
  abel

/-- **Change of level**: `e_{mn}(a, b) = e_n(m a, b)` if `n b = 0` and `m n a = 0`. -/
theorem weil_mul {m : ℕ} (ha : (m * n) • a = 0) (hb : n • b = 0) :
    S.weil (m * n) a b = S.weil n (m • a) b := by
  obtain ⟨φ, hφ⟩ := S.exists_frame ha
  obtain ⟨ψ, hψ⟩ := S.exists_frame hb
  obtain ⟨q, hq⟩ := S.exists_div_nsmul m a
  obtain ⟨r, hr⟩ := S.exists_levelHom a m hq
  obtain ⟨θ, hθ⟩ := S.exists_div_second a b
  have hφ' : S.IsFrame n (m • a) (φ + n • q) := by
    unfold IsFrame at *
    rw [map_add, hφ, map_nsmul, hq, mul_comm m n, mul_smul, ← nsmul_add]
    congr 1
    abel
  have hψ' : S.IsFrame (m * n) b (m • ψ) := by
    unfold IsFrame at *
    rw [map_nsmul, hψ, mul_smul]
  obtain ⟨c, hc⟩ := S.exists_const (S.t a ψ - ψ - n • θ) (by
    unfold IsFrame at hψ
    simp only [map_sub, map_nsmul, S.div_t, hψ, hθ, nsmul_sub]
    abel)
  have hr0 : n • S.const (r b) = 0 := by
    rw [← map_nsmul, ← map_nsmul, hb, map_zero, map_zero]
  rw [hr b θ hθ] at hr0
  have e : S.t a ψ - ψ = n • θ + S.const c := by rw [hc]; abel
  have e' : S.t (m • a) ψ - ψ = n • S.orbitSum a m θ + m • S.const c := by
    rw [← orbitSum_sub, e, map_add, map_nsmul, orbitSum_const]
  apply S.const_injective
  rw [const_weil hφ hψ', const_weil hφ' hψ, e', map_nsmul, ← smul_sub, e, map_add, map_nsmul]
  simp only [smul_sub, smul_add] at hr0 ⊢
  rw [← mul_smul, mul_comm m n, mul_smul]
  rw [← sub_eq_zero, ← neg_eq_zero, ← hr0]
  abel

/-! ### Nondegeneracy -/

/-- **An invariant function.** Let `[n]^*` be pullback along multiplication by `n` on functions
and divisors, and suppose `[n]^* Δ_b M` is `n Δ_b M` up to principal divisors for all `b`. If `P`
is divisible by `n` and `b` is an `n`-torsion point orthogonal to all `n`-torsion points, then
`[n]^* Δ_b M` is the divisor of a function invariant under the `n`-torsion. -/
theorem exists_invariant_frame (ν : F →+ F) (νd : D →+ D) (hν : ∀ f, S.div (ν f) = νd (S.div f))
    (hνt : ∀ a f, S.t a (ν f) = ν (S.t (n • a) f))
    (hνtd : ∀ a f, S.td a (νd f) = νd (S.td (n • a) f))
    (hsq : ∀ b, ∃ f, S.div f = νd (S.td b S.M - S.M) - n • (S.td b S.M - S.M))
    (hP : ∀ x : P, ∃ y, n • y = x) (hb : n • b = 0)
    (h : ∀ a, n • a = 0 → S.weil n a b = 0) :
    ∃ g, S.div g = νd (S.td b S.M - S.M) ∧ ∀ a, n • a = 0 → S.t a g = g := by
  have key (a : P) (ha : n • a = 0) (φ : F) (hφ : S.IsFrame n a φ) (x : P) :
      ∃ c, ∀ f, S.div f = νd (S.td x S.M - S.M) - n • (S.td x S.M - S.M) →
        S.const c = (S.t a f - f) + (S.t x φ - φ) := by
    obtain ⟨f, hf⟩ := hsq x
    unfold IsFrame at hφ
    obtain ⟨c, hc⟩ := S.exists_const ((S.t a f - f) + (S.t x φ - φ)) (by
      simp only [map_add, map_sub, S.div_t, hf, hφ, map_nsmul, hνtd, ha, S.td_zero, nsmul_sub,
        td_comm a x]
      abel)
    refine ⟨c, fun f' hf' ↦ ?_⟩
    obtain ⟨d, hd⟩ := S.exists_const (f' - f) (by rw [map_sub, hf, hf', sub_self])
    rw [show f' = f + S.const d by rw [hd]; abel, hc, map_add, S.t_const]
    abel
  choose! s hs using key
  have hs' (a : P) (ha : n • a = 0) (φ : F) (hφ : S.IsFrame n a φ) (x y : P) :
      s a φ (x + y) = s a φ x + s a φ y := by
    obtain ⟨f, hf⟩ := hsq x
    obtain ⟨g, hg⟩ := hsq y
    -- `t_x Δ_y M - t_{n x} Δ_y M` is principal
    obtain ⟨u, hu⟩ := S.exists_div_second x y
    obtain ⟨v, hv⟩ := S.exists_div_second (n • x) y
    apply S.const_injective
    have h := congrArg (S.t x) (hs a ha φ hφ y g hg)
    rw [S.t_const] at h
    rw [map_add, h, hs a ha φ hφ x f hf, hs a ha φ hφ (x + y) (f + S.t x g + ν (u - v)) (by
      rw [map_add S.div, map_add S.div, hf, S.div_t, hg, hν, map_sub S.div, hu, hv]
      simp only [map_sub, map_nsmul, hνtd, S.td_add, nsmul_sub]
      abel)]
    simp only [map_add, map_sub, hνt, ha, S.t_zero, S.t_add, t_comm a x]
    abel
  have hs₂ (a a' : P) (ha : n • a = 0) (ha' : n • a' = 0) (φ φ' : F) (hφ : S.IsFrame n a φ)
      (hφ' : S.IsFrame n a' φ') (x : P) :
      s (a + a') (φ + S.t a φ') x = s a φ x + s a' φ' x := by
    obtain ⟨f, hf⟩ := hsq x
    apply S.const_injective
    have h := congrArg (S.t a) (hs a' ha' φ' hφ' x f hf)
    rw [S.t_const] at h
    rw [map_add, h, hs a ha φ hφ x f hf,
      hs (a + a') (by rw [smul_add, ha, ha', add_zero]) _ (hφ.add hφ') x f hf]
    simp only [map_add, map_sub, S.t_add, t_comm x a]
    abel
  -- `s` does not depend on the frame
  have hs₃ (a : P) (ha : n • a = 0) (φ φ' : F) (hφ : S.IsFrame n a φ) (hφ' : S.IsFrame n a φ')
      (x : P) : s a φ x = s a φ' x := by
    obtain ⟨f, hf⟩ := hsq x
    obtain ⟨c, rfl⟩ := hφ.exists_const hφ'
    apply S.const_injective
    rw [hs a ha φ hφ x f hf, hs a ha _ hφ' x f hf, map_add, S.t_const]
    abel
  have h0 : S.IsFrame n (0 : P) 0 := by simp [IsFrame, S.td_zero]
  have hs₀ (φ : F) (hφ : S.IsFrame n (0 : P) φ) (x : P) : s 0 φ x = 0 := by
    have h := hs₂ 0 0 (smul_zero n) (smul_zero n) 0 0 h0 h0 x
    simp only [add_zero, map_zero] at h
    rw [hs₃ 0 (smul_zero n) φ 0 hφ h0]
    exact left_eq_add.mp h
  have hm (a : P) (ha : n • a = 0) (φ : F) (hφ : S.IsFrame n a φ) (x : P) (m : ℕ) :
      ∀ φ', S.IsFrame n (m • a) φ' → s (m • a) φ' x = m • s a φ x := by
    induction m with
    | zero =>
      intro φ' hφ'
      rw [zero_nsmul] at hφ' ⊢
      rw [hs₀ φ' hφ', zero_nsmul]
    | succ m ih =>
      intro φ' hφ'
      have hma : n • m • a = 0 := by rw [smul_comm, ha, smul_zero]
      obtain ⟨φ₁, hφ₁⟩ := S.exists_frame hma
      rw [succ_nsmul] at hφ' ⊢
      rw [hs₃ _ (by rw [smul_add, hma, ha, add_zero]) φ' _ hφ' (hφ₁.add hφ),
        hs₂ _ _ hma ha _ _ hφ₁ hφ, ih _ hφ₁, succ_nsmul]
  have hzero (a : P) (ha : n • a = 0) (φ : F) (hφ : S.IsFrame n a φ) (x : P) : s a φ x = 0 := by
    obtain ⟨y, rfl⟩ := hP x
    have hlin : s a φ (n • y) = n • s a φ y :=
      map_nsmul (AddMonoidHom.mk' (s a φ) (hs' a ha φ hφ)) n y
    have h1 : S.IsFrame n (n • a) 0 := by rwa [ha]
    rw [hlin, ← hm a ha φ hφ y n 0 h1, ha, hs₀ 0 h0]
  obtain ⟨ψ, hψ⟩ := S.exists_frame hb
  obtain ⟨f, hf⟩ := hsq b
  refine ⟨ψ + f, ?_, fun a ha ↦ ?_⟩
  · unfold IsFrame at hψ
    rw [map_add, hψ, hf]
    abel
  · obtain ⟨φ, hφ⟩ := S.exists_frame ha
    have h1 := hs a ha φ hφ b f hf
    rw [hzero a ha φ hφ, map_zero] at h1
    have h2 := const_weil hφ hψ
    rw [h a ha, map_zero] at h2
    rw [map_add, ← sub_eq_zero]
    calc _ = ((S.t a f - f) + (S.t b φ - φ)) - ((S.t b φ - φ) - (S.t a ψ - ψ)) := by abel
      _ = 0 := by rw [← h1, ← h2, sub_zero]

/-! ### Cocycles with values in the theta group -/

section Galois

variable {G : Type*} [Group G] (ρP : G → P →+ P) (ρF : G → F →+ F) (ρD : G → D →+ D)
  (ρC : G → C →+ C)

/-- **The Kummer cocycle of a rational point lifts to the theta group.** Let `R` be a point with
`n R` rational, and `h` a function with `div h = n (t_R M - M) - (t_{n R} M - M)`. Then
`φ_σ = t_{-R}(σ h - h)` is a frame at `σ R - R`, and `φ_{στ} = φ_σ + t_{σR - R}(σ φ_τ)`. -/
theorem isFrame_kummer {ρP : P →+ P} {ρF : F →+ F} {ρD : D →+ D}
    (hdiv : ∀ f, S.div (ρF f) = ρD (S.div f)) (htd : ∀ a f, ρD (S.td a f) = S.td (ρP a) (ρD f))
    (hM : ρD S.M = S.M) {R : P} (hR : ρP (n • R) = n • R) {h : F}
    (hh : S.div h = n • (S.td R S.M - S.M) - (S.td (n • R) S.M - S.M)) :
    S.IsFrame n (ρP R - R) (S.t (-R) (ρF h - h)) := by
  unfold IsFrame
  rw [S.div_t, map_sub, hdiv, hh]
  simp only [map_sub, map_nsmul ρD, map_nsmul (S.td _), htd, hM, hR, ← S.td_add, nsmul_sub]
  simp only [neg_add_cancel, S.td_zero, ← sub_eq_neg_add]
  abel

theorem kummer_frame_mul (hρF : ∀ σ τ f, ρF (σ * τ) f = ρF σ (ρF τ f))
    (ht : ∀ σ a f, ρF σ (S.t a f) = S.t (ρP σ a) (ρF σ f)) (R : P) (h : F) (σ τ : G) :
    S.t (-R) (ρF (σ * τ) h - h) = S.t (-R) (ρF σ h - h) +
      S.t (ρP σ R - R) (ρF σ (S.t (-R) (ρF τ h - h))) := by
  rw [ht, ← S.t_add, map_neg, show ρP σ R - R + -ρP σ R = -R by abel, ← map_add, map_sub (ρF σ),
    ← hρF]
  congr 1
  abel

/-- **The commutator of theta group cocycles is a coboundary.** If `(a_σ, φ_σ)`, `(b_σ, ψ_σ)` and
`(a_σ + b_σ, ω_σ)` are cocycles with values in the theta group of `n M`, and
`ω_σ = φ_σ + t_{a_σ} ψ_σ + c_σ`, then `e_n(b_σ, σ a_τ) = c_σ + σ c_τ - c_{στ}`. -/
theorem weil_eq_coboundary (hρC : ∀ σ c, ρF σ (S.const c) = S.const (ρC σ c))
    (hdiv : ∀ σ f, S.div (ρF σ f) = ρD σ (S.div f))
    (ht : ∀ σ a f, ρF σ (S.t a f) = S.t (ρP σ a) (ρF σ f))
    (htd : ∀ σ a f, ρD σ (S.td a f) = S.td (ρP σ a) (ρD σ f))
    (hM : ∀ σ, ρD σ S.M = S.M) {a b : G → P} {φ ψ ω : G → F} {c : G → C} (σ τ : G)
    (hφ : S.IsFrame n (a τ) (φ τ)) (hψ : S.IsFrame n (b σ) (ψ σ))
    (ha : a (σ * τ) = a σ + ρP σ (a τ))
    (hφ' : φ (σ * τ) = φ σ + S.t (a σ) (ρF σ (φ τ)))
    (hψ' : ψ (σ * τ) = ψ σ + S.t (b σ) (ρF σ (ψ τ)))
    (hω' : ω (σ * τ) = ω σ + S.t (a σ + b σ) (ρF σ (ω τ)))
    (hω : ∀ σ, ω σ = φ σ + S.t (a σ) (ψ σ) + S.const (c σ)) :
    S.weil n (b σ) (ρP σ (a τ)) = c σ + ρC σ (c τ) - c (σ * τ) := by
  have hφσ : S.IsFrame n (ρP σ (a τ)) (ρF σ (φ τ)) := by
    unfold IsFrame at *
    rw [hdiv, hφ, map_nsmul, map_sub, htd, hM]
  apply S.const_injective
  rw [hω (σ * τ), hω σ, hω τ, hφ', hψ', ha] at hω'
  have h := congrArg (S.t (a σ)) (const_weil hψ hφσ)
  rw [S.t_const] at h
  rw [h, map_sub S.const, map_add S.const]
  simp only [map_add, map_sub, ht, hρC, S.t_const, S.t_add] at hω' ⊢
  rw [t_comm (b σ) (ρP σ (a τ))] at hω'
  rw [← sub_eq_zero] at hω' ⊢
  rw [← hω']
  abel

/-- **The commutator of two Kummer cocycles is a coboundary of constants.** Let `n R` and `n R'` be
fixed by `G`, and let `h`, `h'`, `h''` be functions with divisor `n Δ_x M - Δ_{n x} M` for
`x = R, R', R + R'`. Then `e_n(σ R' - R', σ(τ R - R)) = c_σ + σ c_τ - c_{στ}`, and `c_{στ} = c_σ`
for every `τ` that fixes `R`, `R'`, `h`, `h'` and `h''`. -/
theorem exists_kummer_coboundary (hρP : ∀ σ τ a, ρP (σ * τ) a = ρP σ (ρP τ a))
    (hρF : ∀ σ τ f, ρF (σ * τ) f = ρF σ (ρF τ f))
    (hρC : ∀ σ c, ρF σ (S.const c) = S.const (ρC σ c))
    (hdiv : ∀ σ f, S.div (ρF σ f) = ρD σ (S.div f))
    (ht : ∀ σ a f, ρF σ (S.t a f) = S.t (ρP σ a) (ρF σ f))
    (htd : ∀ σ a f, ρD σ (S.td a f) = S.td (ρP σ a) (ρD σ f))
    (hM : ∀ σ, ρD σ S.M = S.M) {R R' : P} (hR : ∀ σ, ρP σ (n • R) = n • R)
    (hR' : ∀ σ, ρP σ (n • R') = n • R') {h h' h'' : F}
    (hh : S.div h = n • (S.td R S.M - S.M) - (S.td (n • R) S.M - S.M))
    (hh' : S.div h' = n • (S.td R' S.M - S.M) - (S.td (n • R') S.M - S.M))
    (hh'' : S.div h'' = n • (S.td (R + R') S.M - S.M) - (S.td (n • (R + R')) S.M - S.M)) :
    ∃ c : G → C, (∀ σ τ, S.weil n (ρP σ R' - R') (ρP σ (ρP τ R - R)) =
        c σ + ρC σ (c τ) - c (σ * τ)) ∧
      ∀ σ τ, ρP τ R = R → ρP τ R' = R' → ρF τ h = h → ρF τ h' = h' → ρF τ h'' = h'' →
        c (σ * τ) = c σ := by
  let φ : G → F := fun σ ↦ S.t (-R) (ρF σ h - h)
  let ψ : G → F := fun σ ↦ S.t (-R') (ρF σ h' - h')
  let ω : G → F := fun σ ↦ S.t (-(R + R')) (ρF σ h'' - h'')
  have hφ σ : S.IsFrame n (ρP σ R - R) (φ σ) := isFrame_kummer (hdiv σ) (htd σ) (hM σ) (hR σ) hh
  have hψ σ : S.IsFrame n (ρP σ R' - R') (ψ σ) :=
    isFrame_kummer (hdiv σ) (htd σ) (hM σ) (hR' σ) hh'
  have hadd σ : ρP σ (R + R') - (R + R') = (ρP σ R - R) + (ρP σ R' - R') := by
    rw [map_add]
    abel
  have hω σ : S.IsFrame n ((ρP σ R - R) + (ρP σ R' - R')) (ω σ) := by
    rw [← hadd]
    exact isFrame_kummer (hdiv σ) (htd σ) (hM σ) (by rw [smul_add, map_add, hR, hR']) hh''
  choose c hc using fun σ ↦ ((hφ σ).add (hψ σ)).exists_const (hω σ)
  refine ⟨c, fun σ τ ↦ ?_, fun σ τ h1 h2 h3 h4 h5 ↦ ?_⟩
  · refine weil_eq_coboundary (S := S) (ρP := ρP) (ρF := ρF) (ρD := ρD) (ρC := ρC) hρC hdiv ht htd
      hM (a := fun σ ↦ ρP σ R - R) (b := fun σ ↦ ρP σ R' - R') (φ := φ) (ψ := ψ) (ω := ω) (c := c)
      σ τ (hφ τ) (hψ σ) ?_ (kummer_frame_mul ρP ρF hρF ht R h σ τ)
      (kummer_frame_mul ρP ρF hρF ht R' h' σ τ) ?_ hc
    · rw [hρP, map_sub]
      abel
    · rw [← hadd]
      exact kummer_frame_mul ρP ρF hρF ht (R + R') h'' σ τ
  · apply S.const_injective
    have e1 : φ (σ * τ) = φ σ := by simp only [φ, hρF, h3]
    have e2 : ψ (σ * τ) = ψ σ := by simp only [ψ, hρF, h4]
    have e3 : ω (σ * τ) = ω σ := by simp only [ω, hρF, h5]
    have e4 : ρP (σ * τ) R = ρP σ R := by rw [hρP, h1]
    have e := (hc (σ * τ)).symm
    rw [e1, e2, e3, e4, hc σ] at e
    exact add_left_cancel e

end Galois

/-! ### Change of ground field -/

/-- Commutator pairings are compatible with maps of translation systems. -/
theorem weil_map {P' F' D' C' : Type*} [AddCommGroup P'] [AddCommGroup F'] [AddCommGroup D']
    [AddCommGroup C'] {S' : TranslationSystem P' F' D' C'} (iP : P →+ P') (iF : F →+ F')
    (iD : D →+ D') (iC : C →+ C') (hC : ∀ c, iF (S.const c) = S'.const (iC c))
    (hdiv : ∀ f, S'.div (iF f) = iD (S.div f)) (ht : ∀ a f, iF (S.t a f) = S'.t (iP a) (iF f))
    (htd : ∀ a f, iD (S.td a f) = S'.td (iP a) (iD f)) (hM : iD S.M = S'.M)
    (ha : n • a = 0) (hb : n • b = 0) :
    S'.weil n (iP a) (iP b) = iC (S.weil n a b) := by
  have hframe {x : P} {f : F} (hf : S.IsFrame n x f) : S'.IsFrame n (iP x) (iF f) := by
    unfold IsFrame at *
    rw [hdiv, hf, map_nsmul, map_sub, htd, hM]
  obtain ⟨f, hf⟩ := S.exists_frame ha
  obtain ⟨g, hg⟩ := S.exists_frame hb
  apply S'.const_injective
  rw [← hC, const_weil hf hg, const_weil (hframe hf) (hframe hg)]
  simp only [map_sub, ht]

end TranslationSystem

end SectionConjecture.Standard
