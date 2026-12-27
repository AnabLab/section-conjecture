import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! # Cyclic enlargement for a torsion two-cocycle -/

open scoped BigOperators

namespace SectionConjecture.Standard.BrauerSupport

/-- An `n`-torsion cocycle factoring through a cyclic quotient of order `d` is a coboundary
on a cyclic enlargement of order `d * n`. The cochain also factors through the enlargement.
This is the cyclic calculation for the finite-support part of Brauer reciprocity
(Milne, *Class Field Theory*, Chapter VIII, §4). -/
theorem exists_cyclic_coboundary {G A : Type} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (n d : ℕ) [NeZero n] [NeZero d]
    (χ : G →* Multiplicative (ZMod (d * n))) (hχ : Function.Surjective χ)
    (c : G → G → A)
    (hc : ∀ x y z, x • c y z - c (x * y) z + c x (y * z) - c x y = 0)
    (hn : ∀ x y, n • c x y = 0)
    (hf : ∀ g g' h h',
      (ZMod.cast (χ g).toAdd : ZMod d) = ZMod.cast (χ g').toAdd →
      (ZMod.cast (χ h).toAdd : ZMod d) = ZMod.cast (χ h').toAdd → c g h = c g' h') :
    ∃ b : ZMod (d * n) → A, ∀ g h,
      g • b (χ h).toAdd - b (χ (g * h)).toAdd + b (χ g).toAdd = c g h := by
  have : NeZero (d * n) := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne n)⟩
  obtain ⟨t, ht⟩ := hχ (Multiplicative.ofAdd (1 : ZMod (d * n)))
  let α (g : G) : ZMod (d * n) := (χ g).toAdd
  have hαt : α t = 1 := congrArg Multiplicative.toAdd ht
  have hαmul (g h : G) : α (g * h) = α g + α h := by
    simp only [α, map_mul, toAdd_mul]
  have hαpow (k : ℕ) : α (t ^ k) = (k : ZMod (d * n)) := by
    calc
      α (t ^ k) = (χ t ^ k).toAdd := congrArg Multiplicative.toAdd (map_pow χ t k)
      _ = k • α t := toAdd_pow _ _
      _ = _ := by rw [hαt, nsmul_one]
  let red := ZMod.castHom (dvd_mul_right d n) (ZMod d)
  let f (k : ℕ) := c (t ^ k) t
  have hp : Function.Periodic f d := by
    intro k
    refine hf (t ^ (k + d)) (t ^ k) t t ?_ rfl
    change red (α (t ^ (k + d))) = red (α (t ^ k))
    simp only [hαpow, map_natCast]
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  let S (k : ℕ) := ∑ j ∈ Finset.range k, f j
  have hSadd (k m : ℕ) : S (k + m) = S k + ∑ j ∈ Finset.range m, f (k + j) :=
    Finset.sum_range_add f k m
  have hSblocks (m : ℕ) : S (d * m) = m • S d := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [Nat.mul_succ, Nat.add_comm (d * m) d, hSadd]
      have hshift : (∑ j ∈ Finset.range (d * m), f (d + j)) = S (d * m) :=
        Finset.sum_congr rfl fun j _ => by simpa only [Nat.add_comm d j] using hp j
      rw [hshift, ih, succ_nsmul']
  have hSzero : S (d * n) = 0 := by
    rw [hSblocks]
    change n • (∑ j ∈ Finset.range d, f j) = 0
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ => hn (t ^ j) t
  have hp' : Function.Periodic f (d * n) := by
    have h := hp.nsmul n
    change Function.Periodic f (n * d) at h
    simpa only [Nat.mul_comm n d] using h
  have hSperiod : Function.Periodic S (d * n) := by
    intro k
    rw [Nat.add_comm k (d * n), hSadd, hSzero, zero_add]
    exact Finset.sum_congr rfl fun j _ => by simpa only [Nat.add_comm (d * n) j] using hp' j
  let β (k : ℕ) := c 1 t - S k
  have hβperiod : Function.Periodic β (d * n) := fun k => congrArg (c 1 t - ·) (hSperiod k)
  have hβone : β 1 = 0 := by simp [β, S, f]
  have hβsucc (k : ℕ) : β (k + 1) = β k - f k := by
    simp only [β, S, Finset.sum_range_succ]
    abel
  let b (q : ZMod (d * n)) := β q.val
  have hb (k : ℕ) : b (k : ZMod (d * n)) = β k := by
    change β ((k : ZMod (d * n)).val) = β k
    rw [ZMod.val_natCast]
    exact hβperiod.map_mod_nat k
  have hαval (g : G) : α g = ((α g).val : ZMod (d * n)) :=
    (ZMod.natCast_zmod_val (α g)).symm
  let δ (g h : G) := g • b (α h) - b (α (g * h)) + b (α g)
  have hδt (g : G) : δ g t = c g t := by
    let k := (α g).val
    have hk : α g = (k : ZMod (d * n)) := hαval g
    have hct : c g t = f k := hf g (t ^ k) t t (congrArg red (hk.trans (hαpow k).symm)) rfl
    have hb1 : b (1 : ZMod (d * n)) = 0 := by
      simpa only [Nat.cast_one] using (hb 1).trans hβone
    have hmul : α (g * t) = ((k + 1 : ℕ) : ZMod (d * n)) := by
      rw [hαmul, hk, hαt, Nat.cast_add_one]
    simp only [δ, hmul, hαt, hb1, smul_zero, hk, hb, hβsucc, hct]
    abel
  have hδ (x y z : G) : x • δ y z - δ (x * y) z + δ x (y * z) - δ x y = 0 := by
    simp only [δ, smul_sub, smul_add, mul_smul, mul_assoc]
    abel
  let e (g h : G) := c g h - δ g h
  have het (g : G) : e g t = 0 := by simp only [e, hδt, sub_self]
  have he (x y z : G) : x • e y z - e (x * y) z + e x (y * z) - e x y = 0 := by
    calc
      _ = (x • c y z - c (x * y) z + c x (y * z) - c x y) -
          (x • δ y z - δ (x * y) z + δ x (y * z) - δ x y) := by
        simp only [e, smul_sub]
        abel
      _ = _ := by rw [hc, hδ, sub_self]
  have he_shift (g h : G) : e g (h * t) = e g h := by
    simpa only [het, smul_zero, sub_self, zero_add, sub_eq_zero] using he g h t
  have he_pow (g : G) (k : ℕ) : e g (t ^ k) = 0 := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact (he_shift g 1).symm.trans (by simpa only [one_mul] using het g)
    | succ k ih => rw [pow_succ, he_shift, ih]
  refine ⟨b, fun g h => ?_⟩
  let k := (α h).val
  have hk : α h = α (t ^ k) := (hαval h).trans (hαpow k).symm
  have hch : c g h = c g (t ^ k) := hf g g h (t ^ k) rfl (congrArg red hk)
  have hz : e g h = 0 := by
    calc
      _ = e g (t ^ k) := by simp only [e, δ, hαmul, hk, hch]
      _ = 0 := he_pow g k
  exact (sub_eq_zero.mp hz).symm

end SectionConjecture.Standard.BrauerSupport
