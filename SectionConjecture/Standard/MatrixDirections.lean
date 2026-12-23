import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Flat.Basic
import SectionConjecture.Standard.CompactRoots

/-!
# Directions of compact p-adic matrix groups

For the homotheties used in (11.4) (`eq:matrix`), work with successive
congruences near the identity. Normalized powers give the logarithmic
directions. Roots in a compact subgroup turn a scalar direction into
actual homotheties.
-/

namespace SectionConjecture.Standard.CompactRoots

section Direction

variable {R Γ : Type*} [Ring R] [Group Γ]

/-- An element is a direction of the image of `ρ` if it is realized to every finite
relative precision at arbitrarily large depths. -/
def Direction (p : ℕ) (ρ : Γ →* R) (x : R) : Prop :=
  ∀ r : ℕ, ∃ m ≥ r, ∃ γ : Γ, Cong (p ^ (m + r)) (1 + p ^ m • x) (ρ γ)

variable {p : ℕ} {ρ : Γ →* R}

private theorem cong_power_at_depth {m r : ℕ} (hm : r ≤ m) (x : R) (k : ℕ) :
    Cong (p ^ (m + r)) (1 + p ^ m • (k • x)) ((1 + p ^ m • x) ^ k) := by
  obtain ⟨z, hz⟩ := exists_one_add_pow_eq (p ^ m • x) k
  have hd : p ^ (m + r) ∣ p ^ m * p ^ m := by
    rw [← pow_add]
    exact pow_dvd_pow p (by omega)
  obtain ⟨d, hd⟩ := hd
  refine ⟨d • (x * x * z), ?_⟩
  rw [hz, smul_mul_smul_mul, hd, mul_smul, ← mul_smul k (p ^ m) x,
    Nat.mul_comm k (p ^ m), mul_smul]

private theorem cong_succ_depth {m r : ℕ} (hm : r + 1 ≤ m) {x y : R}
    (h : Cong (p ^ (m + r)) (1 + p ^ m • x) y) :
    Cong (p ^ (m + 1 + r)) (1 + p ^ (m + 1) • x) (y ^ p) := by
  obtain ⟨a, ha⟩ := h
  have he : y = 1 + p ^ m • (x + p ^ r • a) := by
    rw [ha, smul_add, pow_add p m r, mul_smul, add_assoc]
  have hlin := cong_power_at_depth (p := p) hm (x + p ^ r • a) p
  rw [← he] at hlin
  have hcent : Cong (p ^ (m + (r + 1))) (1 + p ^ (m + 1) • x)
      (1 + p ^ m • (p • (x + p ^ r • a))) := by
    refine ⟨a, ?_⟩
    rw [← mul_smul, ← pow_succ p m, smul_add,
      show m + (r + 1) = m + 1 + r by omega, pow_add p (m + 1) r, mul_smul, add_assoc]
  rw [show m + 1 + r = m + (r + 1) by omega]
  exact hcent.trans hlin

/-- A direction can be realized at every sufficiently large depth for each relative precision. -/
theorem direction_iff_eventually {x : R} :
    Direction p ρ x ↔ ∀ r : ℕ, ∃ b : ℕ, ∀ m ≥ b,
      ∃ γ : Γ, Cong (p ^ (m + r)) (1 + p ^ m • x) (ρ γ) := by
  constructor
  · intro hx r
    obtain ⟨b, hb, γ, hγ⟩ := hx (r + 1)
    refine ⟨b, fun m hm ↦ ?_⟩
    induction m, hm using Nat.le_induction with
    | base => exact ⟨γ, hγ.mono (pow_dvd_pow p (by omega))⟩
    | succ m hm ih =>
      obtain ⟨δ, hδ⟩ := ih
      refine ⟨δ ^ p, ?_⟩
      rw [map_pow]
      exact cong_succ_depth (by omega) hδ
  · intro hx r
    obtain ⟨b, hb⟩ := hx r
    exact ⟨max b r, le_max_right _ _, hb _ (le_max_left _ _)⟩

/-- A finite-precision limit of directions is a direction. -/
theorem direction_of_forall_cong {x : R}
    (h : ∀ r : ℕ, ∃ y : R, Direction p ρ y ∧ Cong (p ^ r) x y) : Direction p ρ x := by
  intro r
  obtain ⟨y, hy, hxy⟩ := h r
  obtain ⟨m, hm, γ, hγ⟩ := hy r
  have hs := Cong.scale (p ^ m) hxy
  rw [← pow_add] at hs
  exact ⟨m, hm, γ, (Cong.add (Cong.refl _ (1 : R)) hs).trans hγ⟩

/-- The identity supplies the zero direction. -/
theorem Direction.zero (p : ℕ) (ρ : Γ →* R) : Direction p ρ 0 := by
  intro r
  exact ⟨r, le_rfl, 1, by simpa only [smul_zero, add_zero, map_one] using Cong.refl _ (1 : R)⟩

private theorem cong_near_one_mul {m r : ℕ} (hm : r ≤ m) (x y : R) :
    Cong (p ^ (m + r)) (1 + p ^ m • (x + y)) ((1 + p ^ m • x) * (1 + p ^ m • y)) := by
  have hc : Cong (p ^ m * p ^ m) (1 + p ^ m • (x + y))
      ((1 + p ^ m • x) * (1 + p ^ m • y)) := by
    have he : (p ^ m • x) * (p ^ m • y) = (p ^ m * p ^ m) • (x * y) := by
      rw [smul_mul_assoc, mul_smul_comm, mul_smul]
    refine ⟨x * y, ?_⟩
    simp only [mul_add, add_mul, mul_one, one_mul, he, smul_add]
    abel
  apply hc.mono
  rw [← pow_add]
  exact pow_dvd_pow p (by omega)

/-- Multiplication of approximants gives addition of their directions. -/
theorem Direction.add {x y : R} (hx : Direction p ρ x) (hy : Direction p ρ y) :
    Direction p ρ (x + y) := by
  intro r
  obtain ⟨b, hb⟩ := direction_iff_eventually.mp hx r
  obtain ⟨c, hc⟩ := direction_iff_eventually.mp hy r
  let m := max r (max b c)
  have hm : r ≤ m := le_max_left _ _
  obtain ⟨γ, hγ⟩ := hb m ((le_max_left b c).trans (le_max_right r _))
  obtain ⟨δ, hδ⟩ := hc m ((le_max_right b c).trans (le_max_right r _))
  refine ⟨m, hm, γ * δ, ?_⟩
  rw [map_mul]
  exact (cong_near_one_mul hm x y).trans
    ((hγ.mul_right (1 + p ^ m • y)).trans (hδ.mul_left (ρ γ)))

/-- A finite sum of directions is a direction. -/
theorem Direction.sum {ι : Type*} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, Direction p ρ (f i)) : Direction p ρ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Direction.zero p ρ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Inverting approximants negates their direction. -/
theorem Direction.neg {x : R} (hx : Direction p ρ x) : Direction p ρ (-x) := by
  intro r
  obtain ⟨m, hm, γ, hγ⟩ := hx r
  have hprod : Cong (p ^ (m + r)) 1 ((1 + p ^ m • (-x)) * (1 + p ^ m • x)) := by
    simpa only [neg_add_cancel, smul_zero, add_zero] using cong_near_one_mul (p := p) hm (-x) x
  have hc := (hprod.trans (hγ.mul_left (1 + p ^ m • (-x)))).mul_right (ρ γ⁻¹)
  rw [one_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at hc
  exact ⟨m, hm, γ⁻¹, hc.symm⟩

/-- Natural powers of approximants give natural multiples of their direction. -/
theorem Direction.nsmul {x : R} (hx : Direction p ρ x) (k : ℕ) : Direction p ρ (k • x) := by
  intro r
  obtain ⟨m, hm, γ, hγ⟩ := hx r
  refine ⟨m, hm, γ ^ k, ?_⟩
  rw [map_pow]
  exact (cong_power_at_depth hm x k).trans (hγ.pow k)

/-- Conjugation of approximants gives conjugation of their directions. -/
theorem Direction.conj {x : R} (hx : Direction p ρ x) (g : Γ) :
    Direction p ρ (ρ g * x * ρ g⁻¹) := by
  intro r
  obtain ⟨m, hm, γ, hγ⟩ := hx r
  have h1 : ρ g * 1 * ρ g⁻¹ = 1 := by rw [mul_one, ← map_mul, mul_inv_cancel, map_one]
  refine ⟨m, hm, g * γ * g⁻¹, ?_⟩
  simpa only [mul_add, mul_smul_comm, add_mul, smul_mul_assoc, h1, map_mul]
    using (hγ.mul_left (ρ g)).mul_right (ρ g⁻¹)

variable [Fact p.Prime] [Algebra ℤ_[p] R]

/-- Natural residues approximate a `ℤ_[p]` scalar to every required precision. -/
theorem Direction.smul {x : R} (hx : Direction p ρ x) (a : ℤ_[p]) : Direction p ρ (a • x) := by
  apply direction_of_forall_cong
  intro r
  let n := (PadicInt.toZModPow r a).val
  obtain ⟨c, hc⟩ := exists_residue a r
  refine ⟨n • x, hx.nsmul n, Cong.symm ⟨c • x, ?_⟩⟩
  calc
    a • x = ((n : ℤ_[p]) + p ^ r • c) • x := congrArg (· • x) hc
    _ = n • x + p ^ r • (c • x) := by
      rw [add_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ r) c, smul_assoc]
      simp only [Nat.cast_smul_eq_nsmul]

/-- The directions of a group image in a `ℤ_[p]`-algebra form a submodule. -/
def directionSubmodule (ρ : Γ →* R) : Submodule ℤ_[p] R where
  carrier := {x | Direction p ρ x}
  zero_mem' := Direction.zero p ρ
  add_mem' := Direction.add
  smul_mem' a _ hx := Direction.smul hx a

/-- Membership in the submodule is the finite-precision approximation condition. -/
@[simp]
theorem mem_directionSubmodule {x : R} : x ∈ directionSubmodule (p := p) ρ ↔ Direction p ρ x :=
  Iff.rfl

end Direction

section CongruenceLimit

variable {p : ℕ} [Fact p.Prime]

private theorem padic_limit_of_successive_cong (a : ℕ → ℤ_[p])
    (ha : ∀ k, ∃ c : ℤ_[p], a (k + 1) = a k + p ^ (k + 1) • c) :
    ∃ L : ℤ_[p], ∀ k, ∃ c : ℤ_[p], L = a k + p ^ (k + 1) • c := by
  let C (k : ℕ) := Set.range fun c : ℤ_[p] ↦ a k + p ^ (k + 1) • c
  have hc : ∀ k, IsClosed (C k) := by
    intro k
    have hcont : Continuous fun c : ℤ_[p] ↦ a k + p ^ (k + 1) • c := by
      simp only [nsmul_eq_mul]
      exact continuous_const.add (continuous_const.mul continuous_id)
    exact (isCompact_range hcont).isClosed
  have hanti : Antitone C := antitone_nat_of_succ_le fun k z ⟨u, hu⟩ ↦ by
    obtain ⟨v, hv⟩ := ha k
    refine ⟨v + p • u, ?_⟩
    change a k + p ^ (k + 1) • (v + p • u) = z
    change a (k + 1) + p ^ (k + 1 + 1) • u = z at hu
    rw [smul_add, ← mul_smul, ← pow_succ, ← add_assoc, ← hv, hu]
  have hne (k : ℕ) : (C k).Nonempty := Set.range_nonempty _
  obtain ⟨L, hL⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hanti.directed_ge hne (fun k ↦ (hc k).isCompact) hc
  refine ⟨L, fun k ↦ ?_⟩
  obtain ⟨c, hc⟩ := Set.mem_iInter.mp hL k
  exact ⟨c, hc.symm⟩

private theorem lattice_limit_of_successive_cong {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (a : ℕ → M) (ha : ∀ k, ∃ c : M, a (k + 1) = a k + p ^ (k + 1) • c) :
    ∃ L : M, ∀ k, ∃ c : M, L = a k + p ^ (k + 1) • c := by
  classical
  let B := Module.Free.chooseBasis ℤ_[p] M
  let e := B.equivFun
  have hcoeff (i : Module.Free.ChooseBasisIndex ℤ_[p] M) :=
    padic_limit_of_successive_cong (fun k ↦ e (a k) i) (fun k ↦ by
      obtain ⟨c, hc⟩ := ha k
      exact ⟨e c i, by rw [hc, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply]⟩)
  choose l hl using hcoeff
  refine ⟨e.symm l, fun k ↦ ?_⟩
  choose c hc using fun i ↦ hl i k
  refine ⟨e.symm c, e.injective ?_⟩
  rw [map_add, map_nsmul, e.apply_symm_apply, e.apply_symm_apply]
  exact funext (hc ·)

end CongruenceLimit

section Logarithm

variable {R : Type*} [Ring R]

private theorem exists_pow_coefficients {p : ℕ} (hp : p ≠ 0) [IsAddTorsionFree R]
    {X : R} (hX : Cong (p ^ 2) 1 X) :
    ∃ a : ℕ → R, (∀ k, X ^ (p ^ k) = 1 + p ^ (k + 2) • a k) ∧
      ∀ k, Cong (p ^ (k + 1)) (a k) (a (k + 1)) := by
  have hdiv (k : ℕ) : Cong (p ^ (k + 2)) 1 (X ^ (p ^ k)) := by
    induction k with
    | zero => simpa only [pow_zero, pow_one, Nat.zero_add] using hX
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      rw [pow_succ p k, pow_mul, ha]
      have h := cong_one_add_pow (p := p) (m := k + 2) (by omega) a
      rw [show k + 2 + 1 = k + 1 + 2 by omega] at h
      exact (Cong.trans ⟨a, rfl⟩ (h.mono (pow_dvd_pow p (by omega))))
  choose a ha using hdiv
  refine ⟨a, ha, fun k ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_one_add_pow_eq (p ^ (k + 2) • a k) p
  have he := ha (k + 1)
  rw [pow_succ p k, pow_mul, ha k, hr, ← mul_smul, ← pow_succ'] at he
  have hfactor :
      p ^ (k + 2) • a k * (p ^ (k + 2) • a k) * r =
        p ^ (k + 1 + 2) • (p ^ (k + 1) • (a k * a k * r)) := by
    rw [smul_mul_smul_mul, ← mul_smul, ← pow_add, ← pow_add,
      show k + 2 + (k + 2) = k + 1 + 2 + (k + 1) by omega]
  rw [hfactor, show k + 2 + 1 = k + 1 + 2 by omega, add_assoc] at he
  refine ⟨a k * a k * r, nsmul_right_injective (pow_ne_zero (k + 1 + 2) hp) ?_⟩
  simpa only [smul_add] using add_left_cancel he.symm

variable {p : ℕ} [Fact p.Prime] [Module ℤ_[p] R]
  [Module.Free ℤ_[p] R] [Module.Finite ℤ_[p] R]

/-- The normalized powers of an element congruent to one modulo `p ^ 2` have
a unique logarithmic limit in a finite free `ℤ_[p]`-lattice. -/
theorem existsUnique_log_limit {X : R} (hX : Cong (p ^ 2) 1 X) :
    ∃! L : R, ∀ k : ℕ, Cong (p ^ (2 * k + 1)) (1 + p ^ k • L) (X ^ (p ^ k)) := by
  have : IsAddTorsionFree R := IsAddTorsionFree.of_isTorsionFree ℤ_[p] R
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨a, ha, hsucc⟩ := exists_pow_coefficients hp hX
  obtain ⟨l, hl⟩ := lattice_limit_of_successive_cong a hsucc
  let L : R := p ^ 2 • l
  have hL (k : ℕ) : Cong (p ^ (2 * k + 1)) (1 + p ^ k • L) (X ^ (p ^ k)) := by
    obtain ⟨c, hc⟩ := hl k
    have he : p ^ (k + 2) • (p ^ (k + 1) • c) = p ^ (2 * k + 3) • c := by
      rw [← mul_smul, ← pow_add, show k + 2 + (k + 1) = 2 * k + 3 by omega]
    have h : Cong (p ^ (2 * k + 3)) (X ^ (p ^ k)) (1 + p ^ k • L) := by
      refine ⟨c, ?_⟩
      change 1 + p ^ k • (p ^ 2 • l) = _
      rw [← mul_smul, ← pow_add, ha k, hc, smul_add, he, ← add_assoc]
    exact h.symm.mono (pow_dvd_pow p (by omega))
  refine ⟨L, hL, fun L' hL' ↦ ?_⟩
  apply eq_of_forall_cong (p := p)
  intro k
  obtain ⟨c, hc⟩ := (hL' k).trans (hL k).symm
  have he : L = L' + p ^ (k + 1) • c := by
    apply nsmul_right_injective (pow_ne_zero k hp)
    change p ^ k • L = p ^ k • (L' + p ^ (k + 1) • c)
    rw [smul_add, ← mul_smul (p ^ k) (p ^ (k + 1)) c, ← pow_add,
      show k + (k + 1) = 2 * k + 1 by omega]
    exact add_left_cancel (a := (1 : R)) (by simpa only [add_assoc] using hc)
  exact (show Cong (p ^ (k + 1)) L' L from ⟨c, he⟩).mono (pow_dvd_pow p (Nat.le_succ k))

end Logarithm

/-- The logarithmic limit supplies approximations at arbitrarily deep levels of
the original monoid image. -/
theorem log_limit_direction {R Γ : Type*} [Ring R] [Monoid Γ] {p : ℕ}
    (ρ : Γ →* R) {γ : Γ} {L : R}
    (hL : ∀ k : ℕ, Cong (p ^ (2 * k + 1)) (1 + p ^ k • L) ((ρ γ) ^ (p ^ k))) :
    ∀ r : ℕ, ∃ m ≥ r, ∃ δ : Γ, Cong (p ^ (m + r)) (1 + p ^ m • L) (ρ δ) := by
  intro r
  refine ⟨r, le_rfl, γ ^ (p ^ r), ?_⟩
  rw [map_pow]
  exact (hL r).mono (pow_dvd_pow p (by omega))

/-- For a compact group acting on a finite free `ℤ_[p]`-module, it suffices to find
the scalar direction to each finite precision. The approximations can occur
at arbitrarily large depths. This gives the homotheties used in Lemma 8.1
(`lem:avoid`) and Proposition 11.1 (`eq:matrix`). -/
theorem exists_homotheties_of_direction {p : ℕ} [Fact p.Prime] {T Γ : Type*}
    [AddCommGroup T] [Module ℤ_[p] T] [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T]
    [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ] [CompactSpace Γ]
    (ρ : Γ →* Module.End ℤ_[p] T)
    (hclosed : ∀ (n : ℕ) (Y : Module.End ℤ_[p] T), IsClosed {γ : Γ | Cong (p ^ n) Y (ρ γ)})
    (hdir : ∀ r : ℕ, ∃ m ≥ r, ∃ γ : Γ, Cong (p ^ (m+r)) (1 + p ^ m • 1) (ρ γ)) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ γ : Γ, ρ γ = (1 + p ^ b : ℕ) • 1 := by
  have := IsAddTorsionFree.of_isTorsionFree ℤ_[p] (Module.End ℤ_[p] T)
  obtain ⟨b₀, hb₀, hroot⟩ := exists_root_end (p := p) ρ (fun n ↦ hclosed n 1)
  refine ⟨b₀, fun b hb ↦ ?_⟩
  have hb' := hb₀.trans hb
  let Y : Module.End ℤ_[p] T := 1 + p ^ b • 1
  have hY : Cong (p ^ 2) 1 Y :=
    Cong.mono (pow_dvd_pow p hb') (show Cong (p ^ b) 1 Y from ⟨1, rfl⟩)
  let C (n : ℕ) := {γ : Γ | Cong (p ^ n) Y (ρ γ)}
  have hC : ∀ n, IsClosed (C n) := fun n ↦ hclosed n Y
  have hanti : Antitone C := fun _ _ h _ he ↦ Cong.mono (pow_dvd_pow p h) he
  have hne : ∀ n, (C n).Nonempty := by
    intro n
    obtain ⟨m, hm, γ, hγ⟩ := hdir (b+n)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ m by omega)
    have hsmall : Cong (p ^ (b+k)) 1 (ρ γ) :=
      Cong.trans ⟨1, rfl⟩ (hγ.mono (pow_dvd_pow p (by omega)))
    obtain ⟨e, he⟩ := exists_power_approx hb' hm hγ
    obtain ⟨δ, hδ, hpow⟩ := exists_iterated_root hroot hb k (γ ^ e)
      (by rw [map_pow]; simpa only [one_pow] using hsmall.pow e)
    have ht : Cong (p ^ (b + (b+n))) Y (ρ δ) := by
      refine cong_of_cong_iterated_powers (Fact.out : p.Prime).ne_zero
        (by omega) hY (hδ.mono (pow_dvd_pow p hb')) k ?_
      rw [hpow, map_pow]
      exact he
    exact ⟨δ, ht.mono (pow_dvd_pow p (by omega))⟩
  obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hanti.directed_ge hne (fun n ↦ (hC n).isCompact) hC
  refine ⟨γ, ?_⟩
  rw [add_smul, one_smul]
  exact (eq_of_forall_cong (p := p) (x := Y) (y := ρ γ)
    (fun n ↦ Set.mem_iInter.mp hγ n)).symm

end SectionConjecture.Standard.CompactRoots

namespace SectionConjecture.Standard.CompactRoots

variable {p : ℕ} [Fact p.Prime] {R Γ : Type*} [Ring R] [Group Γ] [Algebra ℤ_[p] R]

/-- Dividing a direction by a power of `p` just changes the level at which
the approximation is required. -/
theorem direction_of_smul {ρ : Γ →* R} {x : R} {a : ℤ_[p]} (ha : a ≠ 0)
    (h : Direction p ρ (a • x)) : Direction p ρ x := by
  obtain ⟨z, hz⟩ : a ∣ (p : ℤ_[p]) ^ a.valuation := by
    nth_rw 1 [PadicInt.unitCoeff_spec ha]
    simp
  have hh := h.smul z
  rw [← mul_smul, mul_comm z, ← hz, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hh
  intro r
  obtain ⟨m, hm, γ, hγ⟩ := hh (a.valuation + r)
  refine ⟨m + a.valuation, by omega, γ, ?_⟩
  rw [pow_add p m a.valuation, mul_smul, Nat.add_assoc]
  exact hγ

/-- The submodule of directions is saturated, so passing to rational spans and
then intersecting the lattice introduces no new directions. -/
theorem direction_of_mem_span {W : Type*} [AddCommGroup W]
    [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
    {ρ : Γ →* R} (f : R →ₗ[ℤ_[p]] W) (hf : Function.Injective f) {S : Set R}
    (hS : ∀ x ∈ S, Direction p ρ x) {x : R}
    (h : f x ∈ Submodule.span ℚ_[p] (f '' S)) : Direction p ρ x := by
  suffices ∀ w ∈ Submodule.span ℚ_[p] (f '' S),
      ∃ (c : ℤ_[p]), c ≠ 0 ∧ ∃ y, Direction p ρ y ∧ f y = c • w by
    obtain ⟨c, hc, y, hy, he⟩ := this _ h
    apply direction_of_smul hc
    rwa [← hf (he.trans (map_smul f c x).symm)]
  intro w hw
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨1, one_ne_zero, y, hS y hy, (one_smul _ _).symm⟩
  | zero => exact ⟨1, one_ne_zero, 0, Direction.zero p ρ, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha, y, hy, ey⟩ := hu
    obtain ⟨b, hb, z, hz, ez⟩ := hv
    refine ⟨a*b, mul_ne_zero ha hb, b • y + a • z, (hy.smul b).add (hz.smul a), ?_⟩
    rw [map_add, map_smul, map_smul, ey, ez, smul_add, ← mul_smul, ← mul_smul,
      mul_comm b]
  | smul a u _ hu =>
    obtain ⟨c, hc, y, hy, ey⟩ := hu
    obtain ⟨⟨b, d, hd⟩, he⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) a
    have e : a * algebraMap ℤ_[p] ℚ_[p] d = algebraMap ℤ_[p] ℚ_[p] b := he
    refine ⟨d*c, mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hd) hc, b • y, hy.smul b, ?_⟩
    rw [map_smul, ey, mul_smul, smul_comm b c, smul_comm d c,
      ← IsScalarTower.algebraMap_smul ℚ_[p] b, ← IsScalarTower.algebraMap_smul ℚ_[p] d,
      ← mul_smul, mul_comm _ a, e]

end SectionConjecture.Standard.CompactRoots
