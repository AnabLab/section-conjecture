import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# The `p`-parts of the groups fixed by powers of an automorphism

Draft §2, `intnorms.tex` l.433–441. Let `φ` be an injective endomorphism of an abelian group `G`
with finitely many points of order `p`, and suppose each `φ^n` (`n > 0`) has finitely many fixed
points. Then the `p`-parts of the groups `G^{φ^f}` have bounded exponent as long as `v_p(f)` is
bounded (`exists_pow_mul_nsmul_eq_zero_of_isPeriodicPt`). The draft applies this to Frobenius
acting on the points of the special fibre over `F̄_p`.

The proof follows the draft's congruence filtration. `φ` permutes the finite group `G[p]`, so
some `φ^o` fixes it. If `ψ` fixes `G[p^{j+1}]`, then `ψ^p` fixes `G[p^{j+2}]`: for `x` in it,
`ψ x - x` is killed by `p` and fixed by `ψ`. Hence `φ^{o p^j}` fixes `G[p^{j+1}]`, and a point of
`G[p^{j+1}]` fixed by `φ^f` is fixed by `φ^{gcd(f, o p^j)}`, which divides `φ^{o p^{H'}}`.
-/

namespace SectionConjecture.AV

open Function

variable {G : Type*} [AddCommGroup G] (φ : G →+ G)

/-- An injective endomorphism of `G` permutes the finite group `G[n]`, so some positive power of
it fixes `G[n]`. -/
theorem exists_iterate_eq_of_nsmul_eq_zero (hφ : Injective φ) (n : ℕ)
    (hG : Finite {x : G // n • x = 0}) :
    ∃ o : ℕ, 0 < o ∧ ∀ x : G, n • x = 0 → φ^[o] x = x := by
  let T := {x : G // n • x = 0}
  let g : T → T := fun x => ⟨φ x, by rw [← map_nsmul, x.2, map_zero]⟩
  have hg : Injective g := fun x y h => Subtype.ext (hφ (congrArg Subtype.val h))
  let e : Equiv.Perm T := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  refine ⟨orderOf e, (isOfFinOrder_of_finite e).orderOf_pos, fun x hx => ?_⟩
  have h1 : (e ^ orderOf e) ⟨x, hx⟩ = ⟨x, hx⟩ := by rw [pow_orderOf_eq_one]; rfl
  rw [Equiv.Perm.coe_pow] at h1
  have h2 : ∀ m (y : T), (g^[m] y : G) = φ^[m] y := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih => intro y; rw [iterate_succ_apply', iterate_succ_apply', ← ih]
  have h3 := congrArg Subtype.val h1
  rw [show (⇑e : T → T) = g from rfl, h2] at h3
  exact h3

variable (p : ℕ)

/-- **The congruence filtration.** If `φ^o` fixes `G[p]`, then `φ^{o p^j}` fixes `G[p^{j+1}]`. -/
theorem iterate_pow_eq_of_nsmul_eq_zero {o : ℕ} (ho : ∀ x : G, p • x = 0 → φ^[o] x = x)
    (j : ℕ) : ∀ x : G, p ^ (j + 1) • x = 0 → φ^[o * p ^ j] x = x := by
  induction j with
  | zero => simpa using ho
  | succ j ih =>
    intro x hx
    let φ' : AddMonoid.End G := φ
    let ψ : AddMonoid.End G := φ' ^ (o * p ^ j)
    have hψ : ∀ y, (ψ : G → G) y = φ^[o * p ^ j] y := fun y => by
      change (⇑(φ' ^ (o * p ^ j))) y = _
      rw [AddMonoid.End.coe_pow]
      rfl
    set y := ψ x - x with hy
    have hpx : ψ (p • x) = p • x := by
      rw [hψ]
      exact ih _ (by rw [smul_smul, ← pow_succ]; exact hx)
    have hpy : p • y = 0 := by
      rw [hy, smul_sub, ← map_nsmul, hpx, sub_self]
    have hψy : ψ y = y := by
      rw [hψ]
      exact ih _ (by rw [pow_succ, mul_smul, hpy, smul_zero])
    have hψx : ψ x = x + y := (add_sub_cancel x (ψ x)).symm
    have hit : ∀ m : ℕ, (ψ : G → G)^[m] x = x + m • y := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [iterate_succ_apply', ihm, map_add, map_nsmul, hψy, hψx, succ_nsmul', add_assoc]
    have : φ^[o * p ^ (j + 1)] x = (ψ : G → G)^[p] x := by
      rw [pow_succ, ← mul_assoc, iterate_mul]
      congr 1
    rw [this, hit, hpy, add_zero]

omit [AddCommGroup G] in
theorem gcd_dvd_mul_pow_of_padicValNat_le [hp : Fact p.Prime] {f o a H' : ℕ} (hf : 0 < f)
    (ho : 0 < o) (hfp : padicValNat p f ≤ H') : Nat.gcd f (o * p ^ a) ∣ o * p ^ H' := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hg0 : Nat.gcd f (o * p ^ a) ≠ 0 := (Nat.gcd_pos_of_pos_left _ hf).ne'
  have hoa : o * p ^ a ≠ 0 := mul_ne_zero ho.ne' (pow_ne_zero _ hp0)
  have hoH : o * p ^ H' ≠ 0 := mul_ne_zero ho.ne' (pow_ne_zero _ hp0)
  rw [← Nat.factorization_le_iff_dvd hg0 hoH, Finsupp.le_def]
  intro r
  have h1 := (Nat.factorization_le_iff_dvd hg0 hf.ne').mpr (Nat.gcd_dvd_left _ _) r
  have h2 := (Nat.factorization_le_iff_dvd hg0 hoa).mpr (Nat.gcd_dvd_right _ _) r
  rw [Nat.factorization_mul ho.ne' (pow_ne_zero _ hp0), Nat.factorization_pow] at h2 ⊢
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hp.out.factorization] at h2 ⊢
  by_cases hr : r = p
  · subst hr
    rw [Nat.factorization_def f hp.out] at h1
    simp only [Finsupp.single_eq_same, mul_one] at h2 ⊢
    omega
  · simp only [Finsupp.single_apply, Ne.symm hr, ite_false, mul_zero, add_zero] at h2 ⊢
    exact h2

/-- The points fixed by `φ^n`, a subgroup. -/
def fixedSubgroup (n : ℕ) : AddSubgroup G :=
  AddMonoidHom.eqLocus (((show AddMonoid.End G from φ) ^ n : AddMonoid.End G) : G →+ G)
    (AddMonoidHom.id G)

theorem mem_fixedSubgroup {n : ℕ} {x : G} : x ∈ fixedSubgroup φ n ↔ φ^[n] x = x := by
  change ((((show AddMonoid.End G from φ) ^ n : AddMonoid.End G)) : G → G) x = x ↔ _
  rw [AddMonoid.End.coe_pow]
  rfl

/-- **The `p`-parts of the groups `G^{φ^f}` have bounded exponent when `v_p(f)` is bounded**
(draft §2 l.433–441). Let `φ` be an injective endomorphism of `G` such that `G[p]` and the fixed
points of each `φ^n`, `n > 0`, are finite. For every `H'` there is `E` such that every `x` fixed by
some `φ^f` with `f > 0` and `v_p(f) ≤ H'` is killed by `p^E m` for some `m` prime to `p`. -/
theorem exists_pow_mul_nsmul_eq_zero_of_iterate_eq [hp : Fact p.Prime] (hφ : Injective φ)
    (hG : Finite {x : G // p • x = 0})
    (hfix : ∀ n : ℕ, 0 < n → Finite {x : G // φ^[n] x = x}) (H' : ℕ) :
    ∃ E : ℕ, ∀ f : ℕ, 0 < f → padicValNat p f ≤ H' → ∀ x : G, φ^[f] x = x →
      ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧ (p ^ E * m) • x = 0 := by
  have hp1 : 1 < p := hp.out.one_lt
  have hfin (n : ℕ) (hn : 0 < n) : Finite (fixedSubgroup φ n) :=
    have := hfix n hn
    Finite.of_equiv _ (Equiv.subtypeEquivRight fun _ => (mem_fixedSubgroup φ).symm)
  obtain ⟨o, ho0, ho⟩ := exists_iterate_eq_of_nsmul_eq_zero φ hφ p hG
  have hD : 0 < o * p ^ H' := mul_pos ho0 (pow_pos (by omega) _)
  have := hfin _ hD
  refine ⟨Nat.card (fixedSubgroup φ (o * p ^ H')), fun f hf hfp x hx => ?_⟩
  have := hfin f hf
  have hN : Nat.card (fixedSubgroup φ f) • x = 0 := by
    have h := card_nsmul_eq_zero' (G := fixedSubgroup φ f) (x := ⟨x, (mem_fixedSubgroup φ).2 hx⟩)
    exact congrArg Subtype.val h
  obtain ⟨a, m, hmp, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := fixedSubgroup φ f)).ne' p hp1.ne'
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hmp (h ▸ dvd_zero p)
  refine ⟨m, hm0, (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hmp)), ?_⟩
  set y := m • x with hy
  have hpy : p ^ (a + 1) • y = 0 := by
    rw [hy, smul_smul, pow_succ', mul_assoc, ← hNm, mul_smul, hN, smul_zero]
  have hyf : IsPeriodicPt φ f y := by
    have h : y ∈ fixedSubgroup φ f := (fixedSubgroup φ f).nsmul_mem
      ((mem_fixedSubgroup φ).2 hx) m
    exact (mem_fixedSubgroup φ).1 h
  have hyo : IsPeriodicPt φ (o * p ^ a) y :=
    iterate_pow_eq_of_nsmul_eq_zero φ p ho a y hpy
  have hyD : y ∈ fixedSubgroup φ (o * p ^ H') := (mem_fixedSubgroup φ).2
    ((hyf.gcd hyo).trans_dvd (gcd_dvd_mul_pow_of_padicValNat_le p hf ho0 hfp))
  have hK : Nat.card (fixedSubgroup φ (o * p ^ H')) • y = 0 :=
    congrArg Subtype.val (card_nsmul_eq_zero' (G := fixedSubgroup φ (o * p ^ H'))
      (x := ⟨y, hyD⟩))
  obtain ⟨b, hb, hob⟩ := (Nat.dvd_prime_pow hp.out).1 (addOrderOf_dvd_of_nsmul_eq_zero hpy)
  have hle : p ^ b ≤ Nat.card (fixedSubgroup φ (o * p ^ H')) :=
    Nat.le_of_dvd Nat.card_pos (hob ▸ addOrderOf_dvd_of_nsmul_eq_zero hK)
  have hbK : b ≤ Nat.card (fixedSubgroup φ (o * p ^ H')) :=
    ((Nat.lt_pow_self hp1).le).trans hle
  rw [mul_smul, ← hy]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (hob ▸ pow_dvd_pow p hbK)

end SectionConjecture.AV
