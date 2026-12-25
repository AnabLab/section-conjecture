import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.PoleCost
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Radical
import Mathlib.Data.Pi.Interval

/-!
# Substituting fixed series of zero constant term into Puiseux expansions

The substitution of fixed local series of zero constant term into Puiseux expansions, with
coefficient budgets (`trchoice.tex` §23.1 item 1, l.47–60: "fixed local substitutions of zero
constant term use no more base degrees than the total new degree"; `trmark.tex` §20, the
arguments `x_c(Δ) = Q_ϖ + ξ_A(Δ)` and `x_a(t,e,Δ) = Q_a(t,e) + ξ_A(Δ)`). Modelled on openai/math's
`Puiseux.Load`, the monomial case.

* `Subst J J' K`: the variables `J` split into kept ones, renamed into `J'` by `ι`, and moved
  ones `u_j`, replaced by series `U j` in the new variables of `J'`, of zero constant term.
* `Subst.run`: the substitution, as the sum of a summable family; `Subst.hom` is the ring hom
  on `Subst.Rooted`, the series nonnegative in the moved variables.
* `Subst.coeff_run_mem`: the coefficients stay in any subring containing those of `f` and `U`.
* `Subst.bill_run`: if each `U j` costs at most `exp (-h j)`, the substitution preserves `Bill`
  (with the pole renamed). At infinity the full weighted ℓ¹ bound `Bulk` is kept.
* `bill_slope`: raising the slopes by `δ` (per variable) buys a discount `d` on a series whose
  support points all have `δ`-depth at least `d`; `Subst.bill_raise` and `Subst.bill_U_raise`
  are the uniform case for series in the new variables of zero constant term.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence.VolumeComparison
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
  (Bill depth depth_add_left depth_smul bill_closed bill_sum bill_single bill_prod hsum_regroup
    bddBelow)
open OAI.NumberTheory.Transcendence.Arith (completedAt)
open HahnSeries Filter

/-- Kept variables are renamed by `ι`; moved variables are replaced by series `U j`, of zero
constant term, in the new variables. -/
structure Subst (J J' K : Type) [Field K] where
  /-- The moved variables. -/
  moved : Finset J
  /-- The renaming, used on kept variables only. -/
  ι : J → J'
  ι_inj : ∀ i j, i ∉ moved → j ∉ moved → ι i = ι j → i = j
  /-- The new variables. -/
  new : Finset J'
  new_ι : ∀ j, j ∉ moved → ι j ∉ new
  /-- The substituted series, used on moved variables only. -/
  U : J → Puiseux J' K
  U_supp : ∀ j ∈ moved, ∀ a ∈ (U j).support, 0 ≤ a ∧ a ≠ 0 ∧ ∀ x ∉ new, a x = 0

/-- Series all of whose coefficients lie in the subring `T`. -/
def coeffIn {L K : Type} [Field K] (T : Subring K) : Subring (Puiseux L K) where
  carrier := {f | ∀ a, f.coeff a ∈ T}
  zero_mem' _ := T.zero_mem
  one_mem' a := by
    change (1 : Puiseux L K).coeff a ∈ T
    rw [coeff_one]
    split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  add_mem' hf hg a := by
    change (_ + _ : Puiseux L K).coeff a ∈ T
    rw [coeff_add]
    exact T.add_mem (hf a) (hg a)
  neg_mem' hf a := by
    change (- _ : Puiseux L K).coeff a ∈ T
    rw [coeff_neg]
    exact T.neg_mem (hf a)
  mul_mem' hf hg a := by
    change (_ * _ : Puiseux L K).coeff a ∈ T
    rw [coeff_mul]
    exact T.sum_mem fun p _ => T.mul_mem (hf _) (hg _)

/-- Membership in `coeffIn T`. -/
lemma mem_coeffIn {L K : Type} [Field K] {T : Subring K} {f : Puiseux L K} :
    f ∈ coeffIn T ↔ ∀ a, f.coeff a ∈ T := Iff.rfl

/-- A monomial with coefficient in `T` has coefficients in `T`. -/
lemma single_mem_coeffIn {L K : Type} [Field K] {T : Subring K} (c : L → ℤ) {x : K}
    (hx : x ∈ T) : single c x ∈ coeffIn (L := L) T := by
  refine mem_coeffIn.mpr fun a => ?_
  rw [coeff_single]
  split_ifs
  · exact hx
  · exact T.zero_mem

/-- Raising the slopes by `δ` (any variables) buys a discount `d` on a series all of whose
support points have `δ`-depth at least `d`. -/
theorem bill_slope {J' K : Type} [Fintype J'] [Field K] {e' : J' → ℕ+} {v : Option Nat.Primes}
    {σ : K →+* completedAt v} {h' : J' → ℝ} {δ : J' → ℝ} {c d : ℝ} {g : Puiseux J' K}
    (hg : ∀ a ∈ g.support, d ≤ depth e' δ a) (H : Bill e' v σ h' 0 c g) :
    Bill e' v σ (h' + δ) 0 (c - d) g := by
  refine H.discount fun a ha => ⟨H.support a ha, ?_⟩
  rw [add_zero, depth_add_left]
  linarith [hg a ha]

namespace Subst

variable {J J' K : Type} [Field K] (s : Subst J J' K)

/-! ## Powers of the substituted series -/

/-- The product of the substituted series to the powers given by the moved part of `i`. -/
def prodU (i : J → ℤ) : Puiseux J' K := ∏ j ∈ s.moved, s.U j ^ (i j).toNat

/-- `prodU` is multiplicative on exponents nonnegative in the moved variables. -/
lemma prodU_add {i k : J → ℤ} (hi : ∀ j ∈ s.moved, 0 ≤ i j) (hk : ∀ j ∈ s.moved, 0 ≤ k j) :
    s.prodU (i + k) = s.prodU i * s.prodU k := by
  rw [prodU, prodU, prodU, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Pi.add_apply, Int.toNat_add (hi j hj) (hk j hj), pow_add]

/-- Support points nonnegative, in the new variables only, of new degree at least `n`. -/
def Heavy (n : ℕ) (g : Puiseux J' K) : Prop :=
  ∀ c ∈ g.support, 0 ≤ c ∧ (∀ x ∉ s.new, c x = 0) ∧ (n : ℤ) ≤ ∑ x ∈ s.new, c x

/-- The unit series is heavy of degree `0`. -/
lemma heavy_one : s.Heavy 0 (1 : Puiseux J' K) := by
  intro c hc
  have : c = 0 := by
    by_contra h
    simp [h] at hc
  subst this
  simp

/-- New degrees add under products. -/
lemma Heavy.mul {s : Subst J J' K} {n k : ℕ} {f g : Puiseux J' K} (hf : s.Heavy n f)
    (hg : s.Heavy k g) : s.Heavy (n + k) (f * g) := by
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset hc
  obtain ⟨a0, an, ad⟩ := hf a ha
  obtain ⟨b0, bn, bd⟩ := hg b hb
  refine ⟨add_nonneg a0 b0, fun x hx => by simp [an x hx, bn x hx], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  push_cast
  linarith

/-- New degrees multiply under powers. -/
lemma Heavy.pow {s : Subst J J' K} {n : ℕ} {f : Puiseux J' K} (hf : s.Heavy n f) (k : ℕ) :
    s.Heavy (k * n) (f ^ k) := by
  induction k with
  | zero => simpa using s.heavy_one
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf

/-- New degrees add under finite products. -/
lemma heavy_prod {ι : Type} {t : Finset ι} {n : ι → ℕ} {F : ι → Puiseux J' K}
    (h : ∀ a ∈ t, s.Heavy (n a) (F a)) : s.Heavy (∑ a ∈ t, n a) (∏ a ∈ t, F a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.heavy_one
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A nonzero exponent `≥ 0` in the new variables only has new degree at least one. -/
lemma one_le_sum_new {a : J' → ℤ} (h0 : 0 ≤ a) (hne : a ≠ 0) (hn : ∀ x ∉ s.new, a x = 0) :
    1 ≤ ∑ x ∈ s.new, a x := by
  obtain ⟨x, hx⟩ : ∃ x, a x ≠ 0 := by
    by_contra! H
    exact hne (funext H)
  have xn : x ∈ s.new := by
    by_contra H
    exact hx (hn x H)
  have h1 : (1 : ℤ) ≤ a x := by
    have := h0 x
    simp only [Pi.zero_apply] at this
    omega
  exact h1.trans (Finset.single_le_sum (f := a) (fun y _ => h0 y) xn)

/-- Each substituted series has new degree at least one. -/
lemma heavy_U {j : J} (hj : j ∈ s.moved) : s.Heavy 1 (s.U j) := by
  intro c hc
  obtain ⟨c0, cne, cn⟩ := s.U_supp j hj c hc
  exact ⟨c0, cn, by simpa using s.one_le_sum_new c0 cne cn⟩

/-- `prodU i` has new degree at least the total moved degree of `i`. -/
lemma heavy_prodU (i : J → ℤ) : s.Heavy (∑ j ∈ s.moved, (i j).toNat) (s.prodU i) := by
  have := s.heavy_prod (t := s.moved) (n := fun j => (i j).toNat * 1)
    (F := fun j => s.U j ^ (i j).toNat) fun j hj => (s.heavy_U hj).pow _
  simpa [prodU] using this

/-- The price of a product of powers of the `U j`: one payment per factor. -/
lemma bill_prodU [Fintype J'] {e' : J' → ℕ+} {v : Option Nat.Primes}
    {σ : K →+* completedAt v} {h : J → ℝ} {h' : J' → ℝ}
    (hU : ∀ j ∈ s.moved, Bill e' v σ h' 0 (-(h j)) (s.U j)) (i : J → ℤ) :
    Bill e' v σ h' 0 (∑ j ∈ s.moved, ((i j).toNat : ℝ) * -(h j)) (s.prodU i) := by
  have := bill_prod (s := s.moved) (r := fun j => (i j).toNat • (0 : J' → ℤ))
    (p := fun j => ((i j).toNat : ℝ) * -(h j)) (F := fun j => s.U j ^ (i j).toNat)
    (fun j hj => (hU j hj).pow (i j).toNat)
  simpa [prodU] using this

section Main

variable [Fintype J] [DecidableEq J] [DecidableEq J']

/-! ## Renaming the kept part of an exponent -/

/-- The kept part of an exponent, renamed: `i j` at `ι j` for kept `j`, and `0` elsewhere. -/
def rename : (J → ℤ) →+ (J' → ℤ) where
  toFun i x := ∑ j ∈ s.movedᶜ with s.ι j = x, i j
  map_zero' := by ext; simp
  map_add' i k := by ext x; simp [Finset.sum_add_distrib]

/-- Unfolding `rename`. -/
lemma rename_apply (i : J → ℤ) (x : J') :
    s.rename i x = ∑ j ∈ s.movedᶜ with s.ι j = x, i j := rfl

/-- `rename` reads the kept coordinate `j` at `ι j`. -/
lemma rename_ι {j : J} (hj : j ∉ s.moved) (i : J → ℤ) : s.rename i (s.ι j) = i j := by
  rw [rename_apply, Finset.sum_eq_single j]
  · intro k hk hkj
    simp only [Finset.mem_filter, Finset.mem_compl] at hk
    exact absurd (s.ι_inj k j hk.1 hj hk.2) hkj
  · intro hj'
    simp [hj] at hj'

/-- `rename` vanishes on the new variables. -/
lemma rename_new {x : J'} (hx : x ∈ s.new) (i : J → ℤ) : s.rename i x = 0 := by
  rw [rename_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_compl] at hj
  exact absurd (hj.2 ▸ hx) (s.new_ι j hj.1)

/-- `rename` preserves nonnegativity. -/
lemma rename_nonneg {i : J → ℤ} (hi : 0 ≤ i) : 0 ≤ s.rename i := by
  intro x
  rw [rename_apply]
  exact Finset.sum_nonneg fun j _ => hi j

/-- `rename` is monotone. -/
lemma rename_mono {i k : J → ℤ} (h : i ≤ k) : s.rename i ≤ s.rename k := by
  have := s.rename_nonneg (sub_nonneg.mpr h)
  rw [map_sub] at this
  exact sub_nonneg.mp this

/-- `rename` kills exponents supported on the moved variables. -/
lemma rename_eq_zero {i : J → ℤ} (hi : ∀ j, j ∉ s.moved → i j = 0) : s.rename i = 0 := by
  ext x
  rw [rename_apply]
  exact Finset.sum_eq_zero fun j hj =>
    hi j (Finset.mem_compl.mp (Finset.mem_filter.mp hj).1)

variable [Fintype J']

/-! ## The summable family -/

/-- The term of the substitution at the exponent `i` (zero if `i` is negative somewhere on the
moved variables). -/
def term (f : Puiseux J K) (i : J → ℤ) : Puiseux J' K :=
  if ∀ j ∈ s.moved, 0 ≤ i j then single (s.rename i) (f.coeff i) * s.prodU i else 0

/-- Support points of a term: the exponent is in the support and nonnegative on the moved
variables, and the point is its renaming plus a support point of `prodU`. -/
lemma support_term {f : Puiseux J K} {i : J → ℤ} {a : J' → ℤ}
    (ha : a ∈ (s.term f i).support) :
    i ∈ f.support ∧ (∀ j ∈ s.moved, 0 ≤ i j) ∧
      ∃ c ∈ (s.prodU i).support, s.rename i + c = a := by
  unfold term at ha
  split_ifs at ha with hi
  · obtain ⟨x, hx, c, hc, rfl⟩ := support_mul_subset ha
    by_cases h : x = s.rename i
    · subst h
      exact ⟨by simpa using hx, hi, c, hc, rfl⟩
    · simp [h] at hx
  · simp at ha

/-- A lower bound for `f` gives a lower bound, renamed, for all terms. -/
lemma rename_le_of_mem {f : Puiseux J K} {m : J → ℤ} (hm : m ∈ lowerBounds f.support)
    {i : J → ℤ} {a : J' → ℤ} (ha : a ∈ (s.term f i).support) : s.rename m ≤ a := by
  obtain ⟨hi, -, c, hc, rfl⟩ := s.support_term ha
  exact (s.rename_mono (hm hi)).trans (le_add_of_nonneg_right (s.heavy_prodU i c hc).1)

/-- The exponents contributing to `a` lie in a box: the kept part is read off from `a`, and the
moved part is bounded by the new degree of `a`. -/
lemma mem_box {f : Puiseux J K} {i : J → ℤ} {a : J' → ℤ} (ha : a ∈ (s.term f i).support) :
    (∀ j, j ∉ s.moved → i j = a (s.ι j)) ∧
      (∀ j ∈ s.moved, 0 ≤ i j ∧ i j ≤ ∑ x ∈ s.new, a x) := by
  obtain ⟨-, hi, c, hc, rfl⟩ := s.support_term ha
  obtain ⟨-, cn, cd⟩ := s.heavy_prodU i c hc
  refine ⟨fun j hj => ?_, fun j hj => ⟨hi j hj, ?_⟩⟩
  · simp [s.rename_ι hj, cn _ (s.new_ι j hj)]
  · have e1 : ∑ x ∈ s.new, (s.rename i + c) x = ∑ x ∈ s.new, c x :=
      Finset.sum_congr rfl fun x hx => by simp [s.rename_new hx]
    rw [e1]
    have h1 : (i j).toNat ≤ ∑ j ∈ s.moved, (i j).toNat :=
      Finset.single_le_sum (f := fun j => (i j).toNat) (fun _ _ => Nat.zero_le _) hj
    have h2 : ((i j).toNat : ℤ) ≤ ((∑ j ∈ s.moved, (i j).toNat : ℕ) : ℤ) := Nat.cast_le.mpr h1
    have h3 := hi j hj
    omega

/-- The summable family of terms of the substitution. -/
def family (f : Puiseux J K) : SummableFamily (J' → ℤ) K (J → ℤ) where
  toFun := s.term f
  isPWO_iUnion_support' := by
    obtain ⟨m, hm⟩ := bddBelow f
    refine (Set.IsPWO.pi (s := fun x => Set.Ici (s.rename m x)) fun _ =>
      Set.IsWF.isPWO bddBelow_Ici.wellFoundedOn_lt).mono
        (Set.iUnion_subset fun i a ha x _ => s.rename_le_of_mem hm ha x)
  finite_co_support' a := by
    let lo : J → ℤ := fun j => if j ∈ s.moved then 0 else a (s.ι j)
    let up : J → ℤ := fun j => if j ∈ s.moved then ∑ x ∈ s.new, a x else a (s.ι j)
    refine (Set.finite_Icc lo up).subset fun i hia => ?_
    change a ∈ (s.term f i).support at hia
    obtain ⟨hk, hmv⟩ := s.mem_box hia
    refine Set.mem_Icc.mpr ⟨fun j => ?_, fun j => ?_⟩
    · by_cases hj : j ∈ s.moved
      · simp [lo, hj, (hmv j hj).1]
      · simp [lo, hj, hk j hj]
    · by_cases hj : j ∈ s.moved
      · simp [up, hj, (hmv j hj).2]
      · simp [up, hj, hk j hj]

/-! ## The substitution -/

/-- The substitution `u_j ↦ U j` (moved), `x_j ↦ x_{ι j}` (kept), as a sum of terms. -/
def run (f : Puiseux J K) : Puiseux J' K := (s.family f).hsum

/-- Coefficients of `run f` are those of large enough finite partial sums. -/
lemma soon (f : Puiseux J K) (a : J' → ℤ) :
    ∀ᶠ t in atTop, (∑ i ∈ t, s.term f i).coeff a = (s.run f).coeff a := by
  classical
  let t := (s.family f).finite_co_support a
  filter_upwards [eventually_ge_atTop t.toFinset] with u hu
  rw [coeff_sum]
  exact (SummableFamily.coeff_hsum_eq_sum_of_subset
    (s := s.family f) (fun _ hi => hu (t.mem_toFinset.mpr hi))).symm

/-- `run` is additive. -/
lemma run_add (f g : Puiseux J K) : s.run (f + g) = s.run f + s.run g := by
  rw [run, run, run, ← SummableFamily.hsum_add]
  apply congrArg
  apply SummableFamily.ext
  intro i
  change s.term _ i = s.term f i + s.term g i
  unfold term
  split_ifs <;> simp [add_mul]

/-- `run` of a monomial is its single term. -/
lemma run_single (i : J → ℤ) (x : K) : s.run (single i x) = s.term (single i x) i := by
  ext a
  rw [run, SummableFamily.coeff_hsum, finsum_eq_single _ i]
  · rfl
  · intro k hk
    change (s.term _ k).coeff a = 0
    simp [term, hk]

/-- `run` of a monomial nonnegative in the moved variables. -/
lemma run_single_of_nonneg {i : J → ℤ} (hi : ∀ j ∈ s.moved, 0 ≤ i j) (x : K) :
    s.run (single i x) = single (s.rename i) x * s.prodU i := by
  rw [run_single, term, ite_eq_left hi, coeff_single_same]

/-- A moved variable goes to its series. -/
theorem run_single_moved {j : J} (hj : j ∈ s.moved) :
    s.run (single (Pi.single j 1) (1 : K)) = s.U j := by
  have hok : ∀ k ∈ s.moved, 0 ≤ (Pi.single j 1 : J → ℤ) k := fun k _ => by
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  have hr : s.rename (Pi.single j 1) = 0 := s.rename_eq_zero fun k hk => by
    have : k ≠ j := fun e => hk (e ▸ hj)
    simp [this]
  have hp : s.prodU (Pi.single j 1) = s.U j := by
    rw [prodU, Finset.prod_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd hj h
  rw [s.run_single_of_nonneg hok, hr, hp, single_zero_one, one_mul]

/-- An exponent vanishing on the moved variables is only renamed. -/
theorem run_single_kept {i : J → ℤ} (hi : ∀ j ∈ s.moved, i j = 0) (x : K) :
    s.run (single i x) = single (s.rename i) x := by
  rw [s.run_single_of_nonneg (fun j hj => (hi j hj).ge) x, prodU, Finset.prod_eq_one, mul_one]
  intro j hj
  rw [hi j hj]
  simp

/-- `run` fixes constants. -/
lemma run_C (x : K) : s.run (C x) = C x := by
  have := s.run_single_kept (i := 0) (fun _ _ => rfl) x
  simpa [C_apply] using this

/-- `run` maps `0` to `0`. -/
lemma run_zero : s.run 0 = 0 := by simpa using s.run_C 0

/-- `run` maps `1` to `1`. -/
lemma run_one : s.run 1 = 1 := by simpa using s.run_C 1

/-- Series whose exponents are nonnegative in the moved variables. -/
def Rooted : Subring (Puiseux J K) where
  carrier := {f | ∀ i ∈ f.support, ∀ j ∈ s.moved, 0 ≤ i j}
  zero_mem' := by simp
  one_mem' := by
    intro i hi j _
    have : i = 0 := by
      by_contra h
      simp [h] at hi
    simp [this]
  add_mem' hf hg i hi := (support_add_subset _ _ hi).elim (hf i) (hg i)
  neg_mem' hf i hi := hf i (support_neg_subset _ hi)
  mul_mem' := by
    intro f g hf hg i hi j hj
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset hi
    exact add_nonneg (hf a ha j hj) (hg b hb j hj)

/-- `run` is multiplicative on series nonnegative in the moved variables. -/
lemma run_mul {f g : Puiseux J K} (hf : f ∈ s.Rooted) (hg : g ∈ s.Rooted) :
    s.run (f * g) = s.run f * s.run g := by
  rw [run, run, run, ← SummableFamily.hsum_mul]
  apply hsum_regroup _ _ (fun p => p.1 + p.2)
    (Finset.antidiagonal f.isPWO_support g.isPWO_support)
  · exact fun _ _ h => (Finset.mem_antidiagonal.mp h).2.2
  · intro p hp
    change s.term f _ * s.term g _ ≠ 0 at hp
    refine Finset.mem_antidiagonal.mpr ⟨fun e => hp ?_, fun e => hp ?_, rfl⟩
    all_goals simp [term, e]
  · intro a
    change s.term _ _ = _
    have hok {p : (J → ℤ) × (J → ℤ)}
        (hp : p ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support a) :
        (∀ j ∈ s.moved, 0 ≤ p.1 j) ∧ (∀ j ∈ s.moved, 0 ≤ p.2 j) :=
      ⟨hf p.1 (Finset.mem_antidiagonal.mp hp).1, hg p.2 (Finset.mem_antidiagonal.mp hp).2.1⟩
    by_cases ha : ∀ j ∈ s.moved, 0 ≤ a j
    · have sm {ι : Type} (t : Finset ι) (x : ι → K) :
          single (s.rename a) (∑ i ∈ t, x i) = ∑ i ∈ t, single (s.rename a) (x i) :=
        map_sum (single.addMonoidHom _) _ _
      rw [term, ite_eq_left ha, coeff_mul, sm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      change _ = s.term f p.1 * s.term g p.2
      obtain ⟨o₁, o₂⟩ := hok hp
      obtain ⟨-, -, eq⟩ := Finset.mem_antidiagonal.mp hp
      rw [term, term, ite_eq_left o₁, ite_eq_left o₂, ← eq, map_add, s.prodU_add o₁ o₂,
        ← single_mul_single]
      ring
    · rw [term, ite_eq_right ha]
      refine (Finset.sum_eq_zero fun p hp => ?_).symm
      obtain ⟨o₁, o₂⟩ := hok hp
      obtain ⟨-, -, eq⟩ := Finset.mem_antidiagonal.mp hp
      subst eq
      exact absurd (fun j hj => add_nonneg (o₁ j hj) (o₂ j hj)) ha

/-- The substitution as a ring hom on the series nonnegative in the moved variables. -/
def hom : s.Rooted →+* Puiseux J' K where
  toFun f := s.run f
  map_one' := s.run_one
  map_mul' f g := s.run_mul f.2 g.2
  map_zero' := s.run_zero
  map_add' f g := s.run_add f g

/-- `hom` is `run`. -/
@[simp] lemma hom_apply (f : s.Rooted) : s.hom f = s.run f := rfl

/-! ## Coefficients in a subring -/

/-- If the coefficients of `f` and of the `U j` lie in a subring `T`, so do those of
`run f`. -/
theorem coeff_run_mem (T : Subring K) {f : Puiseux J K} (hf : ∀ i, f.coeff i ∈ T)
    (hU : ∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ T) (a : J' → ℤ) :
    (s.run f).coeff a ∈ T := by
  obtain ⟨t, ht⟩ := (s.soon f a).exists
  rw [← ht]
  have hp (i : J → ℤ) : s.prodU i ∈ coeffIn (L := J') T := by
    unfold prodU
    exact Subring.prod_mem _ fun j hj => Subring.pow_mem _ (mem_coeffIn.mpr (hU j hj)) _
  have : ∑ i ∈ t, s.term f i ∈ coeffIn (L := J') T := Subring.sum_mem _ fun i _ => by
    unfold term
    split_ifs
    · exact Subring.mul_mem _ (single_mem_coeffIn _ (hf i)) (hp i)
    · exact Subring.zero_mem _
  exact mem_coeffIn.mp this a

/-! ## Price bound -/

section Price

variable {e : J → ℕ+} {e' : J' → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
  {h : J → ℝ} {h' : J' → ℝ}

/-- Depth splits into the renamed kept part and the moved part (moved root orders `1`). -/
lemma depth_rename (he : ∀ j, j ∉ s.moved → e' (s.ι j) = e j) (he1 : ∀ j ∈ s.moved, e j = 1)
    (hh : ∀ j, j ∉ s.moved → h' (s.ι j) = h j) (k : J → ℤ) :
    depth e h k = depth e' h' (s.rename k) + ∑ j ∈ s.moved, h j * k j := by
  have h1 : depth e' h' (s.rename k) = ∑ j ∈ s.movedᶜ, h j / (e j : ℕ) * (k j : ℝ) := by
    refine Eq.trans ?_ (Finset.sum_fiberwise s.movedᶜ s.ι _)
    rw [depth]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [rename_apply, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hjc, rfl⟩ := Finset.mem_filter.mp hj
    rw [he j (Finset.mem_compl.mp hjc), hh j (Finset.mem_compl.mp hjc)]
  have h2 : ∑ j ∈ s.moved, h j / (e j : ℕ) * (k j : ℝ) = ∑ j ∈ s.moved, h j * k j :=
    Finset.sum_congr rfl fun j hj => by rw [he1 j hj]; simp
  rw [h1, ← h2, depth, Finset.sum_compl_add_sum]

/-- Price bound for the substitution: if each `U j` costs at most `exp (-h j)` (paying for the
source weight of `u_j`), the substitution keeps the bill, with the pole renamed. -/
theorem bill_run {m : J → ℤ} {b : ℝ} {f : Puiseux J K}
    (he : ∀ j, j ∉ s.moved → e' (s.ι j) = e j) (he1 : ∀ j ∈ s.moved, e j = 1)
    (hh : ∀ j, j ∉ s.moved → h' (s.ι j) = h j) (hm : ∀ j ∈ s.moved, m j = 0)
    (hU : ∀ j ∈ s.moved, Bill e' v σ h' 0 (-(h j)) (s.U j))
    (H : Bill e v σ h m b f) : Bill e' v σ h' (s.rename m) b (s.run f) := by
  classical
  apply bill_closed _ (s.soon f)
  apply Eventually.of_forall
  intro t0
  let p (i : J → ℤ) := Real.log ‖σ (f.coeff i)‖ - depth e h (i + m)
  let t := t0.filter fun i => i ∈ f.support
  have ts : t ⊆ t0 := Finset.filter_subset ..
  rw [← Finset.sum_subset ts (by
    intro i his hit
    have hi : f.coeff i = 0 :=
      not_ne_iff.mp (fun hne => hit (Finset.mem_filter.mpr ⟨his, hne⟩))
    simp [term, hi])]
  have pos {i} (hi : i ∈ t) : 0 < ‖σ (f.coeff i)‖ :=
    norm_pos_iff.mpr ((map_ne_zero σ).mpr (Finset.mem_filter.mp hi).2)
  refine bill_sum (p := p) ?_ ?_ ?_
  · intro i hi
    have hi' : i ∈ f.support := (Finset.mem_filter.mp hi).2
    have hok : ∀ j ∈ s.moved, 0 ≤ i j := fun j hj => by
      have := H.support i hi' j
      simpa [hm j hj] using this
    have hsum : ∑ j ∈ s.moved, ((i j).toNat : ℝ) * -(h j) =
        -∑ j ∈ s.moved, h j * ((i + m) j : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Pi.add_apply, hm j hj, add_zero]
      have : ((i j).toNat : ℝ) = (i j : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (hok j hj)]
      rw [this]
      ring
    rw [term, ite_eq_left hok, ← add_zero (s.rename m)]
    refine ((bill_single (j := s.rename i) (x := f.coeff i)
      (b := Real.log ‖σ (f.coeff i)‖ - depth e' h' (s.rename i + s.rename m)) ?_ ?_).mul
      (s.bill_prodU hU i)).mono_b (le_of_eq ?_)
    · rw [← map_add]
      exact s.rename_nonneg (H.support i hi')
    · rw [sub_add_cancel, Real.exp_log (pos hi)]
    · dsimp only [p]
      rw [s.depth_rename he he1 hh (i + m), map_add, hsum]
      ring
  · intro arch
    calc ∑ i ∈ t, Real.exp (p i)
        = ∑ i ∈ t, ‖σ (f.coeff i)‖ * Real.exp (-depth e h (i + m)) :=
          Finset.sum_congr rfl fun i hi => by
            rw [show p i = Real.log ‖σ (f.coeff i)‖ + -depth e h (i + m) by
              dsimp only [p]; ring, Real.exp_add, Real.exp_log (pos hi)]
      _ ≤ Real.exp b := H.range arch _
  · intro _ i hi
    have hlog := (Real.log_le_iff_le_exp (pos hi)).mpr (H.norm_le i)
    dsimp only [p]
    linarith only [hlog]

end Price

end Main

/-! ## Paying for the substitution by slope -/

section Slope

variable [DecidableEq J'] {e' : J' → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
  {h' : J' → ℝ}

/-- The slope `e' x` on the new variables `x`, and `0` elsewhere: one per mesh step. -/
def newSlope (e' : J' → ℕ+) : J' → ℝ := fun x => if x ∈ s.new then ((e' x : ℕ) : ℝ) else 0

/-- The indicator of the new variables. -/
def newIndicator : J' → ℝ := fun x => if x ∈ s.new then 1 else 0

/-- With root order `1` on the new variables, `newSlope` is the indicator. -/
lemma newSlope_eq_newIndicator (he' : ∀ x ∈ s.new, e' x = 1) :
    s.newSlope e' = s.newIndicator := by
  funext x
  by_cases hx : x ∈ s.new
  · simp [newSlope, newIndicator, hx, he' x hx]
  · simp [newSlope, newIndicator, hx]

/-- `newSlope` vanishes on the renamed kept variables. -/
lemma newSlope_ι {j : J} (hj : j ∉ s.moved) : s.newSlope e' (s.ι j) = 0 := by
  simp [newSlope, s.new_ι j hj]

variable [Fintype J']

/-- The depth for `newSlope` is the new degree. -/
lemma depth_newSlope (a : J' → ℤ) : depth e' (s.newSlope e') a = ∑ x ∈ s.new, (a x : ℝ) := by
  rw [depth, ← Finset.sum_subset (Finset.subset_univ s.new)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have : ((e' x : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [newSlope, ite_eq_left hx, div_self this, one_mul]
  · intro x _ hx
    simp [newSlope, hx]

/-- Uniform raise: a series supported on nonzero exponents `≥ 0` in the new variables pays `δ`
for a slope increase of `δ` per mesh step in the new variables. -/
theorem bill_raise {c δ : ℝ} {g : Puiseux J' K}
    (hg : ∀ a ∈ g.support, 0 ≤ a ∧ a ≠ 0 ∧ ∀ x ∉ s.new, a x = 0) (hδ : 0 ≤ δ)
    (H : Bill e' v σ h' 0 c g) : Bill e' v σ (h' + δ • s.newSlope e') 0 (c - δ) g := by
  refine bill_slope (fun a ha => ?_) H
  obtain ⟨a0, ane, an⟩ := hg a ha
  have h1 : (1 : ℝ) ≤ ∑ x ∈ s.new, (a x : ℝ) := by exact_mod_cast s.one_le_sum_new a0 ane an
  rw [depth_smul, s.depth_newSlope]
  have := mul_le_mul_of_nonneg_left h1 hδ
  linarith

/-- A bound `c` for `U j` gives the hypothesis of `bill_run` for slopes raised uniformly by
`δ ≥ c + r` per mesh step in the new variables. -/
theorem bill_U_raise {j : J} (hj : j ∈ s.moved) {c δ r : ℝ} (hδ : 0 ≤ δ) (hcδ : c + r ≤ δ)
    (H : Bill e' v σ h' 0 c (s.U j)) :
    Bill e' v σ (h' + δ • s.newSlope e') 0 (-r) (s.U j) :=
  (s.bill_raise (s.U_supp j hj) hδ H).mono_b (by linarith)

end Slope

end Subst

end

end SectionConjecture.LogBound.MovingGates
