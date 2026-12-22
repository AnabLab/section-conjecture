import SectionConjecture.PartI.OrbitCount

/-!
# Orbits of an affine map with linear part `≡ 1 (mod p)`

The algebraic content of draft Lemma 4.2 (`lem:splitcount`). Let `M` be an abelian group killed
by `p ^ m`, with `p` an odd prime, and let `F x = D x + a` be an affine bijection of `M` with
`D = 1 + p E`. Then:
* `F ^ (p ^ j) x - x = (∑_{l < p^j} D^l)((D - 1) x + a)`, and the sum is `p ^ j` times a unit
  (the draft: "`p ^ j` times an invertible integral matrix congruent to the identity mod `p`");
* so every orbit has length dividing `p ^ m`;
* if `B (D - 1) = p ^ v`, the fixed points of `F ^ (p ^ j)` inject into the `p ^ (j + v)`-torsion.
Over `(ℤ/p^m)^f` this gives `#orbits ≤ (m + 1) p ^ ((f - 1) m + f v)`.

The draft bounds the fixed points by `p ^ (f j + v_p(det(D - 1)))`, using elementary divisors.
We use an adjugate `B` and get `p ^ (f (j + v))`. The two agree up to a factor `p ^ ((f-1) v)`,
which is independent of `m`, and that is all the draft's `O_b((1+n) p^{(f-1) n})` needs.
-/

namespace SectionConjecture

open Finset

/-! ### The geometric sum `∑_{i < p^j} (1 + p E)^i` -/

theorem geom_sum_add_one_eq {A : Type*} [Ring A] (x : A) (n : ℕ) :
    ∑ i ∈ range n, (x + 1) ^ i = ∑ i ∈ range n, ((n.choose (i + 1) : ℕ) : A) * x ^ i := by
  have h := congrArg (Polynomial.aeval x) (Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R := ℤ) n)
  simpa [Polynomial.aeval_comp, map_sum] using h

/-- For `p` an odd prime and `2 ≤ k ≤ p ^ j`, `p ^ (j + 1)` divides `C(p ^ j, k) p ^ (k - 1)`. -/
theorem prime_pow_dvd_choose_mul {p j i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : i + 2 ≤ p ^ j) :
    p ^ (j + 1) ∣ (p ^ j).choose (i + 2) * p ^ (i + 1) := by
  set w := (i + 2).factorization p
  have hC : p ^ (j - w) ∣ (p ^ j).choose (i + 2) := by
    rw [← Nat.factorization_choose_prime_pow hp hi (by omega)]
    exact Nat.ordProj_dvd _ p
  have hw : w ≤ i := by
    have hle : p ^ w ≤ i + 2 := Nat.ordProj_le p (by omega)
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    rcases Nat.eq_zero_or_pos w with h0 | hpos
    · omega
    have hb : 2 * w + 1 ≤ 3 ^ w := by
      clear hle hpos
      induction w with
      | zero => simp
      | succ n ih => rw [pow_succ]; omega
    have : 3 ^ w ≤ p ^ w := Nat.pow_le_pow_left h3 w
    omega
  calc p ^ (j + 1) ∣ p ^ ((j - w) + (i + 1)) := pow_dvd_pow p (by omega)
    _ = p ^ (j - w) * p ^ (i + 1) := pow_add _ _ _
    _ ∣ _ := mul_dvd_mul_right hC _

/-- `∑_{i < p^j} (p E + 1)^i = p ^ j (1 + p N)` with `N` a polynomial in `E`. -/
theorem geom_sum_prime_pow {A : Type*} [Ring A] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (E : A) (j : ℕ) :
    ∃ N : A, Commute N E ∧
      ∑ i ∈ range (p ^ j), ((p : A) * E + 1) ^ i = ((p ^ j : ℕ) : A) * (1 + (p : A) * N) := by
  set c : ℕ → ℕ := fun i => (p ^ j).choose (i + 2) * p ^ (i + 1) / p ^ (j + 1)
  refine ⟨∑ i ∈ range (p ^ j - 1), (c i : A) * E ^ (i + 1), ?_, ?_⟩
  · exact Commute.sum_left _ _ _ fun i _ =>
      (Nat.cast_commute (c i) E).mul_left (Commute.pow_left (Commute.refl E) _)
  have hpj : p ^ j = (p ^ j - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)).symm
  rw [geom_sum_add_one_eq, hpj, sum_range_succ', ← hpj]
  simp only [pow_zero, mul_one, zero_add, Nat.choose_one_right]
  rw [mul_add, mul_one, add_comm, mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' : i + 2 ≤ p ^ j := by rw [mem_range] at hi; omega
  have hdvd := prime_pow_dvd_choose_mul hp hp2 hi'
  have hc : (p ^ j).choose (i + 2) * p ^ (i + 1) = p ^ j * (p * c i) := by
    rw [← mul_assoc, ← pow_succ, Nat.mul_div_cancel' hdvd]
  rw [(Nat.cast_commute (p : ℕ) E).mul_pow, ← mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul, hc]
  push_cast
  ring_nf
  simp only [mul_assoc]

/-! ### Affine maps on an abelian group -/

section Affine

variable {M : Type*} [AddCommGroup M]

local notation "End" => AddMonoid.End M

theorem End.mul_apply' (f g : End) (x : M) : (f * g) x = f (g x) := rfl
theorem End.add_apply' (f g : End) (x : M) : (f + g) x = f x + g x := rfl
theorem End.sub_apply' (f g : End) (x : M) : (f - g) x = f x - g x := rfl

/-- The affine bijection `x ↦ D x + a`, for `D` a unit of `End M`. -/
def affinePerm (D : Endˣ) (a : M) : Equiv.Perm M where
  toFun x := (D : End) x + a
  invFun y := ((D⁻¹ : Endˣ) : End) (y - a)
  left_inv x := by
    simp only [add_sub_cancel_right, ← End.mul_apply', Units.inv_mul, AddMonoid.End.one_apply]
  right_inv y := by
    simp only [← End.mul_apply', Units.mul_inv, AddMonoid.End.one_apply, sub_add_cancel]

theorem affinePerm_apply (D : Endˣ) (a x : M) : affinePerm D a x = (D : End) x + a := rfl

theorem affinePerm_pow_apply (D : Endˣ) (a x : M) (n : ℕ) :
    (affinePerm D a ^ n) x = ((D : End) ^ n) x + (∑ i ∈ range n, (D : End) ^ i) a := by
  induction n with
  | zero => simp [AddMonoid.End.one_apply]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, affinePerm_apply, geom_sum_succ, pow_succ',
      End.add_apply', AddMonoid.End.one_apply, End.mul_apply', End.mul_apply', map_add,
      add_assoc]

/-- `F ^ n x - x = (∑_{i<n} D ^ i)((D - 1) x + a)`. -/
theorem affinePerm_pow_sub (D : Endˣ) (a x : M) (n : ℕ) :
    (affinePerm D a ^ n) x - x =
      (∑ i ∈ range n, (D : End) ^ i) (((D : End) - 1) x + a) := by
  rw [affinePerm_pow_apply, map_add, ← End.mul_apply', geom_sum_mul, End.sub_apply',
    AddMonoid.End.one_apply]
  abel

/-- If `D = p E + 1` and `M` is killed by `p ^ m`, then `(∑_{i<p^j} D^i) y = 0` forces
`p ^ j • y = 0`. -/
theorem pow_smul_eq_zero_of_geom_sum {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hM : ∀ x : M, p ^ m • x = 0) (D : Endˣ) (E : End) (hD : (D : End) = (p : End) * E + 1)
    (j : ℕ) {y : M} (hy : (∑ i ∈ range (p ^ j), (D : End) ^ i) y = 0) : p ^ j • y = 0 := by
  obtain ⟨N, -, hN⟩ := geom_sum_prime_pow hp hp2 E j
  rw [hD, hN, End.mul_apply', AddMonoid.End.natCast_apply] at hy
  -- `p N` is nilpotent, so `1 + p N` is a unit.
  have hnil : IsNilpotent ((p : End) * N) := by
    refine ⟨m, ?_⟩
    ext z
    rw [(Nat.cast_commute p N).mul_pow, ← Nat.cast_pow, End.mul_apply',
      AddMonoid.End.natCast_apply, hM]
    rfl
  obtain ⟨u, hu⟩ := hnil.isUnit_one_add
  have hz : ((1 + (p : End) * N) * (p ^ j : ℕ)) y = 0 := by
    rw [End.mul_apply', AddMonoid.End.natCast_apply]
    have hc : Commute ((p ^ j : ℕ) : End) (1 + (p : End) * N) := Nat.cast_commute _ _
    rw [← AddMonoid.End.natCast_apply, ← End.mul_apply', ← hc.eq, End.mul_apply',
      AddMonoid.End.natCast_apply, hy]
  rw [← hu, End.mul_apply', AddMonoid.End.natCast_apply] at hz
  have := congrArg (((u⁻¹ : Endˣ) : End) ·) hz
  simpa [← End.mul_apply'] using this

/-- If `D = p E + 1` and `M` is killed by `p ^ m`, then `F ^ (p ^ m) = 1`. -/
theorem affinePerm_pow_eq_one {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hM : ∀ x : M, p ^ m • x = 0) (D : Endˣ) (E : End) (hD : (D : End) = (p : End) * E + 1)
    (a : M) : affinePerm D a ^ (p ^ m) = 1 := by
  obtain ⟨N, -, hN⟩ := geom_sum_prime_pow hp hp2 E m
  ext x
  have h := affinePerm_pow_sub D a x (p ^ m)
  rw [hD, hN, End.mul_apply', AddMonoid.End.natCast_apply, hM] at h
  simpa [sub_eq_zero] using h

/-- Fixed points of `F ^ (p ^ j)` inject into the `p ^ (j + v)`-torsion when
`B (D - 1) = p ^ v`. -/
theorem card_fixedPoints_le [Finite M] {p m v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hM : ∀ x : M, p ^ m • x = 0) (D : Endˣ) (E : End) (hD : (D : End) = (p : End) * E + 1)
    (B : End) (hB : B * ((D : End) - 1) = ((p ^ v : ℕ) : End)) (a : M) (j : ℕ) :
    Nat.card (Function.fixedPoints ⇑(affinePerm D a ^ p ^ j)) ≤
      Nat.card {y : M // p ^ (j + v) • y = 0} := by
  have key : ∀ x ∈ Function.fixedPoints ⇑(affinePerm D a ^ p ^ j),
      p ^ j • (((D : End) - 1) x + a) = 0 := fun x hx =>
    pow_smul_eq_zero_of_geom_sum hp hp2 hM D E hD j (by
      rw [← affinePerm_pow_sub]; exact sub_eq_zero.mpr hx)
  rcases (Function.fixedPoints ⇑(affinePerm D a ^ p ^ j)).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h]; simp
  refine Nat.card_le_card_of_injective (fun x => ⟨x.1 - x₀, ?_⟩) ?_
  · have h1 := key x.1 x.2
    have h2 := key x₀ hx₀
    have h3 : p ^ j • ((D : End) - 1) (x.1 - x₀) = 0 := by
      rw [map_sub, smul_sub]
      rw [smul_add] at h1 h2
      rw [← sub_eq_zero.mpr (h1.trans h2.symm)]
      abel
    have h4 := congrArg B h3
    rw [map_nsmul, ← End.mul_apply', hB, AddMonoid.End.natCast_apply, smul_smul, ← pow_add,
      map_zero] at h4
    exact h4
  · intro x y hxy
    exact Subtype.ext (sub_left_injective (congrArg Subtype.val hxy))

end Affine

/-! ### Counting on `(ℤ/p^m)^f` -/

/-- In `ℤ/p^m`, at most `p ^ k` elements are killed by `p ^ k`. -/
theorem card_zmod_torsion_le {p m : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card {r : ZMod (p ^ m) // p ^ k • r = 0} ≤ p ^ k := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases le_or_gt m k with hmk | hkm
  · calc Nat.card {r : ZMod (p ^ m) // p ^ k • r = 0} ≤ Nat.card (ZMod (p ^ m)) :=
          Finite.card_subtype_le _
      _ = p ^ m := Nat.card_zmod _
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hmk
  · calc Nat.card {r : ZMod (p ^ m) // p ^ k • r = 0}
        ≤ ((range (p ^ m)).filter (p ^ (m - k) ∣ ·)).card := by
          rw [← Nat.card_eq_finsetCard]
          refine Nat.card_le_card_of_injective (fun r => ⟨r.1.val, ?_⟩) ?_
          · have hr := r.2
            rw [← ZMod.natCast_zmod_val r.1, nsmul_eq_mul, ← Nat.cast_mul,
              ZMod.natCast_eq_zero_iff] at hr
            have hpm : p ^ m = p ^ k * p ^ (m - k) := by
              rw [← pow_add, Nat.add_sub_cancel' hkm.le]
            have hr' : p ^ k * p ^ (m - k) ∣ p ^ k * r.1.val := hpm ▸ hr
            refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt r.1), ?_⟩
            exact ( (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp hr')
          · intro r s h
            exact Subtype.ext (ZMod.val_injective _ (congrArg Subtype.val h))
      _ ≤ p ^ (m - (m - k)) := card_filter_dvd_range_le (Nat.sub_le m k)
      _ = p ^ k := by rw [Nat.sub_sub_self hkm.le]

/-- In `(ℤ/p^m)^f`, at most `p ^ (f k)` elements are killed by `p ^ k`. -/
theorem card_pi_zmod_torsion_le {p m : ℕ} (hp : p.Prime) (f k : ℕ) :
    Nat.card {y : Fin f → ZMod (p ^ m) // p ^ k • y = 0} ≤ p ^ (f * k) := by
  have e : {y : Fin f → ZMod (p ^ m) // p ^ k • y = 0} ≃
      (Fin f → {r : ZMod (p ^ m) // p ^ k • r = 0}) :=
    { toFun := fun y i => ⟨y.1 i, by simpa using congrFun y.2 i⟩
      invFun := fun z => ⟨fun i => (z i).1, funext fun i => (z i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (card_zmod_torsion_le hp k) f

/-! ### Orbit counts -/

open MulAction

/-- Passing to a power of a permutation can only increase the number of orbits (draft
Lemma 4.2: "Use a further fixed power so that the linear part `D` is `1` modulo `p`. This only
increases the orbit count."). -/
theorem card_orbits_le_of_pow {X : Type*} [Finite X] (F : Equiv.Perm X) (r : ℕ) :
    Nat.card (orbitRel.Quotient (Subgroup.zpowers F) X) ≤
      Nat.card (orbitRel.Quotient (Subgroup.zpowers (F ^ r)) X) := by
  have hle : Subgroup.zpowers (F ^ r) ≤ Subgroup.zpowers F :=
    Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers F) r)
  have hrel : ∀ x y, (orbitRel (Subgroup.zpowers (F ^ r)) X) x y →
      (orbitRel (Subgroup.zpowers F) X) x y := by
    rintro x y ⟨⟨g, hg⟩, rfl⟩
    exact ⟨⟨g, hle hg⟩, rfl⟩
  refine Nat.card_le_card_of_surjective (Quotient.map' id hrel) ?_
  exact Quotient.ind fun x => ⟨Quotient.mk'' x, rfl⟩

theorem exponent_le {e j f v : ℕ} (hj : j ≤ e) :
    (e - j) + f * (j + v) ≤ e + ((f - 1) * e + f * v) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  rcases f with _ | g
  · simp
  · rw [Nat.add_sub_cancel]
    nlinarith [Nat.zero_le (g * d)]

/-- **Draft Lemma 4.2 (`lem:splitcount`), algebraic form.** An affine bijection `x ↦ D x + a`
of `(ℤ/p^m)^f`, `p` an odd prime, with `D = 1 + p E` and `B (D - 1) = p ^ v`, has at most
`(m + 1) p ^ ((f - 1) m + f v)` orbits. -/
theorem card_orbits_affine_le {p f m v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (D : (AddMonoid.End (Fin f → ZMod (p ^ m)))ˣ) (E B : AddMonoid.End (Fin f → ZMod (p ^ m)))
    (hD : (D : AddMonoid.End _) = (p : AddMonoid.End _) * E + 1)
    (hB : B * ((D : AddMonoid.End _) - 1) = ((p ^ v : ℕ) : AddMonoid.End _))
    (a : Fin f → ZMod (p ^ m)) :
    Nat.card (orbitRel.Quotient (Subgroup.zpowers (affinePerm D a)) (Fin f → ZMod (p ^ m))) ≤
      (m + 1) * p ^ ((f - 1) * m + f * v) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set F := affinePerm D a
  have hM : ∀ x : Fin f → ZMod (p ^ m), p ^ m • x = 0 := fun x => by
    funext i; simp [nsmul_eq_mul]
  obtain ⟨e, he, hFe⟩ := (Nat.dvd_prime_pow hp).mp
    (orderOf_dvd_of_pow_eq_one (affinePerm_pow_eq_one hp hp2 hM D E hD a))
  have hcount := card_orbits_mul_le F hp hFe (fun j => p ^ (f * (j + v))) fun j _ =>
    (card_fixedPoints_le hp hp2 hM D E hD B hB a j).trans (card_pi_zmod_torsion_le hp f _)
  set X := p ^ ((f - 1) * e + f * v)
  have hsum : ∑ j ∈ range (e + 1), p ^ (e - j) * p ^ (f * (j + v)) ≤ (e + 1) * (p ^ e * X) := by
    calc ∑ j ∈ range (e + 1), p ^ (e - j) * p ^ (f * (j + v))
        ≤ ∑ _j ∈ range (e + 1), p ^ e * X := sum_le_sum fun j hj => by
          rw [← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right hp.pos (exponent_le (Nat.lt_succ_iff.mp (mem_range.mp hj)))
      _ = (e + 1) * (p ^ e * X) := by rw [sum_const, card_range, smul_eq_mul]
  have h1 : Nat.card (orbitRel.Quotient (Subgroup.zpowers F) (Fin f → ZMod (p ^ m))) ≤
      (e + 1) * X := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hp.pos e)
    calc _ ≤ _ := hcount.trans hsum
      _ = (e + 1) * X * p ^ e := by ring
  refine h1.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp.pos ?_))
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _

end SectionConjecture
