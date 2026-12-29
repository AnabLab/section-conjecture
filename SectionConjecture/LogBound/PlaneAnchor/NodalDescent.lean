import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Descent across the closed points of an affine nodal curve
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

namespace NodalDescent

section Points

variable {k T : Type} [Field k] [IsAlgClosed k] [CommRing T] [Algebra k T]
  [Algebra.FiniteType k T]

/-- Every closed point of a finite type algebra over an algebraically closed field is
the kernel of a `k`-point. -/
lemma exists_algHom_of_isMaximal (Q : Ideal T) [Q.IsMaximal] :
    ∃ ψ : T →ₐ[k] k, ∀ t, ψ t = 0 ↔ t ∈ Q := by
  let := Ideal.Quotient.field Q
  have : Module.Finite k (T ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (T ⧸ Q)
  let f : (T ⧸ Q) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨f.comp (Ideal.Quotient.mkₐ k Q), fun t => ?_⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    map_eq_zero_iff f (f : (T ⧸ Q) →+* k).injective, Ideal.Quotient.eq_zero_iff_mem]

/-- A function on a reduced finite type algebra vanishing at every `k`-point is zero. -/
lemma eq_zero_of_forall_algHom [IsReduced T] (z : T) (h : ∀ ψ : T →ₐ[k] k, ψ z = 0) :
    z = 0 := by
  have : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := k)
  have hz : z ∈ (⊥ : Ideal T).jacobson := by
    rw [Ideal.jacobson, Submodule.mem_sInf]
    rintro Q ⟨-, hQ⟩
    obtain ⟨ψ, hψ⟩ := exists_algHom_of_isMaximal (k := k) Q
    exact (hψ z).1 (h ψ)
  rw [← Ideal.radical_eq_jacobson] at hz
  obtain ⟨n, hn⟩ := hz
  exact IsReduced.eq_zero z ⟨n, by simpa using hn⟩

end Points

variable {k A T : Type} [Field k] [CommRing A] [CommRing T] [Algebra k T] [Algebra A T]

variable (k A) in
/-- The value of `u` at a `k`-point of `T` only depends on its image in `A`. -/
def FibreConst (u : T) : Prop :=
  ∀ φ ψ : T →ₐ[k] k, (∀ a : A, φ (algebraMap A T a) = ψ (algebraMap A T a)) → φ u = ψ u

/-- Fibrewise constant functions are stable under multiplication by `A`. -/
lemma FibreConst.mul_left {u : T} (hu : FibreConst k A u) (b : A) :
    FibreConst k A (algebraMap A T b * u) := by
  intro φ ψ h
  rw [map_mul, map_mul, h b, hu φ ψ h]

/-- Fibrewise constant functions are stable under subtracting constants. -/
lemma FibreConst.sub_algebraMap {u : T} (hu : FibreConst k A u) (c : k) :
    FibreConst k A (u - algebraMap k T c) := by
  intro φ ψ h
  rw [map_sub, map_sub, hu φ ψ h, AlgHom.commutes, AlgHom.commutes]

/-- Fibrewise constant functions are stable under powers. -/
lemma FibreConst.pow {u : T} (hu : FibreConst k A u) (n : ℕ) :
    FibreConst k A (u ^ n) := by
  intro φ ψ h
  rw [map_pow, map_pow, hu φ ψ h]

variable (A) in
/-- The denominator ideal of `x`, the elements of `A` multiplying `x` into `A`. -/
def den (x : T) : Ideal A :=
  (LinearMap.range (Algebra.linearMap A T)).comap (LinearMap.toSpanSingleton A T x)

/-- Membership in the denominator ideal. -/
lemma mem_den {x : T} {a : A} :
    a ∈ den A x ↔ ∃ b, algebraMap A T b = algebraMap A T a * x := by
  simp [den, Algebra.smul_def]

/-- The last exponent at which a property eventually true for all large exponents fails. -/
lemma exists_last {p : ℕ → Prop} (h1 : ¬ p 1) (hn : ∃ n, ∀ j, n ≤ j → p j) :
    ∃ j, 1 ≤ j ∧ ¬ p j ∧ ∀ i, j < i → p i := by
  classical
  have hi0 : ∀ j, Nat.find hn ≤ j → p j := Nat.find_spec hn
  have h2 : 2 ≤ Nat.find hn := by
    by_contra h
    exact h1 (hi0 1 (by omega))
  refine ⟨Nat.find hn - 1, by omega, fun hp => ?_, fun i hi => hi0 i (by omega)⟩
  refine Nat.find_min hn (show Nat.find hn - 1 < Nat.find hn by omega) fun j hj => ?_
  rcases eq_or_lt_of_le hj with rfl | hj
  · exact hp
  · exact hi0 j (by omega)

variable [IsAlgClosed k] [Algebra.FiniteType k T]

/-- A closed point of `A` lifts to a `k`-point of an integral extension. -/
lemma exists_algHom_over [Algebra.IsIntegral A T] (inj : Function.Injective (algebraMap A T))
    (m : Ideal A) [m.IsMaximal] :
    ∃ φ : T →ₐ[k] k, ∀ a, φ (algebraMap A T a) = 0 ↔ a ∈ m := by
  obtain ⟨Q, hQ, hQm⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 inj]; exact bot_le)
  obtain ⟨φ, hφ⟩ := exists_algHom_of_isMaximal (k := k) Q
  refine ⟨φ, fun a => ?_⟩
  rw [hφ, ← hQm]
  rfl

/-- If multiplication by `v` preserves `m` and `v` vanishes at every `k`-point over `m`,
then some power of `v` lies in `m`. -/
lemma exists_pow_mem [Module.Finite A T] (m : Ideal A) [m.IsMaximal] (v : T)
    (hP : ∀ a ∈ m, ∃ e ∈ m, algebraMap A T a * v = algebraMap A T e)
    (hv : ∀ ψ : T →ₐ[k] k, (∀ a ∈ m, ψ (algebraMap A T a) = 0) → ψ v = 0) :
    ∃ n, ∃ e ∈ m, v ^ n = algebraMap A T e := by
  classical
  set S := Algebra.adjoin A {v}
  have hS : ∀ s ∈ S, ∀ e ∈ m, ∃ e' ∈ m, s * algebraMap A T e = algebraMap A T e' := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      intro e he
      obtain ⟨e', he', h⟩ := hP e he
      exact ⟨e', he', by rw [mul_comm, h]⟩
    | algebraMap a =>
      intro e he
      exact ⟨a * e, m.mul_mem_left a he, by rw [map_mul]⟩
    | add x y _ _ hx hy =>
      intro e he
      obtain ⟨e1, h1, hx⟩ := hx e he
      obtain ⟨e2, h2, hy⟩ := hy e he
      exact ⟨e1 + e2, m.add_mem h1 h2, by rw [add_mul, hx, hy, map_add]⟩
    | mul x y _ _ hx hy =>
      intro e he
      obtain ⟨e2, h2, hy⟩ := hy e he
      obtain ⟨e1, h1, hx⟩ := hx e2 h2
      exact ⟨e1, h1, by rw [mul_assoc, hy, hx]⟩
  let J : Ideal S := m.map (algebraMap A S)
  have hJ : ∀ s ∈ J, ∃ e ∈ m, (s : T) = algebraMap A T e := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨a, ha, rfl⟩
    | zero => exact ⟨0, m.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨e1, h1, hx⟩ := hx
      obtain ⟨e2, h2, hy⟩ := hy
      exact ⟨e1 + e2, m.add_mem h1 h2, by rw [Subalgebra.coe_add, hx, hy, map_add]⟩
    | smul r x _ hx =>
      obtain ⟨e, he, hx⟩ := hx
      obtain ⟨e', he', h⟩ := hS r r.2 e he
      exact ⟨e', he', by rw [smul_eq_mul, Subalgebra.coe_mul, hx, h]⟩
  have hvS : v ∈ S := Algebra.subset_adjoin rfl
  have hrad : (⟨v, hvS⟩ : S) ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hJP, hPp⟩
    have hPm : Ideal.comap (algebraMap A S) P = m :=
      ((‹m.IsMaximal›).eq_of_le (Ideal.IsPrime.comap _).ne_top
        (Ideal.map_le_iff_le_comap.1 hJP)).symm
    have : Algebra.IsIntegral S T := Algebra.IsIntegral.tower_top A
    obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal T)
      (by
        rw [Ideal.under, Ideal.comap_bot_of_injective _ Subtype.val_injective]
        exact bot_le)
    have hQm : Ideal.comap (algebraMap A T) Q = m := by
      rw [IsScalarTower.algebraMap_eq A S T, ← Ideal.comap_comap]
      exact (congrArg (Ideal.comap (algebraMap A S)) hQP).trans hPm
    have : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A T)
      (algebraMap_isIntegral_iff.mpr inferInstance) Q (hQm ▸ inferInstance)
    obtain ⟨ψ, hψ⟩ := exists_algHom_of_isMaximal (k := k) Q
    have hψv := hv ψ fun a ha => (hψ _).2 (show a ∈ Ideal.comap (algebraMap A T) Q from hQm ▸ ha)
    rw [← hQP]
    exact (hψ v).1 hψv
  obtain ⟨n, hn⟩ := hrad
  obtain ⟨e, he, h⟩ := hJ _ hn
  exact ⟨n, e, he, by simpa using h⟩

end NodalDescent

open NodalDescent

/-- The tangent cone is reduced in degree one and multiplication by a
transverse parameter generates its degree two piece. This is enough to
descend across every closed point once generic scalars are available.
The application takes u to be a primitive extended constantly along
the joining line. -/
theorem nodal_descent {k A T : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    [CommRing T] [Algebra k T] [Algebra A T] [IsScalarTower k A T]
    [Module.Finite A T] [IsReduced T]
    (inj : Function.Injective (algebraMap A T))
    (dim : ∀ p : Ideal A, p.IsPrime → p.IsMaximal ∨ p ∈ minimalPrimes A)
    (tangent : ∀ m : Ideal A, m.IsMaximal →
      (∀ w ∈ m, w ^ 2 ∈ m ^ 3 → w ∈ m ^ 2) ∧
      ∃ t ∈ m, Function.Injective (fun x : A => t * x) ∧
        m ^ 2 ≤ Ideal.span {t} * m ⊔ m ^ 3)
    (generic : ∀ u : T, (∀ φ ψ : T →ₐ[k] k,
      (∀ a : A, φ (algebraMap A T a) = ψ (algebraMap A T a)) → φ u = ψ u) →
      ∀ p : Ideal A, p ∈ minimalPrimes A →
      ∃ b ∉ p, ∃ a : A, algebraMap A T b * u = algebraMap A T a)
    (u : T) (same : ∀ φ ψ : T →ₐ[k] k,
      (∀ a : A, φ (algebraMap A T a) = ψ (algebraMap A T a)) → φ u = ψ u) :
    ∃ a : A, u = algebraMap A T a := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  by_contra hu
  push Not at hu
  -- Among fibrewise constant `x ∉ A`, choose one with maximal denominator ideal.
  obtain ⟨x, ⟨hxF, hxA⟩, hmax⟩ := (InvImage.wf (den A (T := T)) wellFounded_gt).has_min
    {x : T | FibreConst k A x ∧ ∀ a, x ≠ algebraMap A T a} ⟨u, same, hu⟩
  have hm1 : (1 : A) ∉ den A x := fun h => by
    obtain ⟨b, hb⟩ := mem_den.1 h
    exact hxA b (by rw [hb, map_one, one_mul])
  have hprime : (den A x).IsPrime := by
    refine ⟨fun h => hm1 (h ▸ Submodule.mem_top), fun {a b} hab => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    have hyA : ∀ c, algebraMap A T b * x ≠ algebraMap A T c :=
      fun c h => hb (mem_den.2 ⟨c, h.symm⟩)
    have hle : den A x ≤ den A (algebraMap A T b * x) := fun c hc => by
      obtain ⟨e, he⟩ := mem_den.1 hc
      exact mem_den.2 ⟨b * e, by rw [map_mul, he]; ring⟩
    have ha' : a ∈ den A (algebraMap A T b * x) := by
      obtain ⟨e, he⟩ := mem_den.1 hab
      exact mem_den.2 ⟨e, by rw [he, map_mul]; ring⟩
    exact hmax _ ⟨hxF.mul_left b, hyA⟩ (lt_of_le_of_ne hle fun h => ha (h ▸ ha'))
  have hmaxl : (den A x).IsMaximal := by
    rcases dim _ hprime with h | h
    · exact h
    · obtain ⟨b, hb, a, hba⟩ := generic x hxF _ h
      exact absurd (mem_den.2 ⟨a, hba.symm⟩) hb
  set m := den A x with hm
  -- A `k`-point over `m`, and agreement on `A` of all `k`-points over `m`.
  obtain ⟨φ0, hφ0⟩ := exists_algHom_over (k := k) inj m
  have agree : ∀ ψ : T →ₐ[k] k, (∀ a ∈ m, ψ (algebraMap A T a) = 0) →
      ∀ a, φ0 (algebraMap A T a) = ψ (algebraMap A T a) := by
    intro ψ hψ a
    have hmem : a - algebraMap k A (φ0 (algebraMap A T a)) ∈ m := by
      rw [← hφ0, map_sub, ← IsScalarTower.algebraMap_apply, map_sub, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have := hψ _ hmem
    rw [map_sub, ← IsScalarTower.algebraMap_apply, map_sub, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
    exact this.symm
  have inm : ∀ y : T, φ0 y = 0 → ∀ e, y = algebraMap A T e → e ∈ m := fun y hy e he =>
    (hφ0 e).1 (he ▸ hy)
  -- Subtract the value of `x` at the chosen point.
  set v := x - algebraMap k T (φ0 x) with hv
  have hvF : FibreConst k A v := hxF.sub_algebraMap _
  have hv0 : ∀ ψ : T →ₐ[k] k, (∀ a ∈ m, ψ (algebraMap A T a) = 0) → ψ v = 0 := by
    intro ψ hψ
    rw [← hvF φ0 ψ (agree ψ hψ), hv, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  have hvP : ∀ a ∈ m, ∃ e ∈ m, algebraMap A T a * v = algebraMap A T e := by
    intro a ha
    obtain ⟨e, he⟩ := mem_den.1 ha
    have heq : algebraMap A T a * v = algebraMap A T (e - a * algebraMap k A (φ0 x)) := by
      rw [hv, map_sub, map_mul, ← IsScalarTower.algebraMap_apply, he]
      ring
    refine ⟨_, inm _ ?_ _ heq, heq⟩
    rw [map_mul, (hφ0 a).2 ha, zero_mul]
  have hvA : ∀ a, v ≠ algebraMap A T a := by
    intro a h
    apply hxA (a + algebraMap k A (φ0 x))
    rw [map_add, ← IsScalarTower.algebraMap_apply, ← h, hv, sub_add_cancel]
  have hPpow : ∀ j, ∀ a ∈ m, ∃ e ∈ m, algebraMap A T a * v ^ j = algebraMap A T e := by
    intro j
    induction j with
    | zero => exact fun a ha => ⟨a, ha, by rw [pow_zero, mul_one]⟩
    | succ j ih =>
      intro a ha
      obtain ⟨e, he, h⟩ := ih a ha
      obtain ⟨e', he', h'⟩ := hvP e he
      exact ⟨e', he', by rw [pow_succ, ← mul_assoc, h, h']⟩
  -- Take the last power of `v` outside `A`.
  obtain ⟨n, e0, he0, hn⟩ := exists_pow_mem (k := k) m v hvP hv0
  obtain ⟨j, hj1, hjA, hjlast⟩ := exists_last (p := fun j => ∃ e ∈ m, v ^ j = algebraMap A T e)
    (fun ⟨e, _, h⟩ => hvA e (by simpa using h))
    ⟨n, fun i hi => by
      obtain ⟨e, he, h⟩ := hPpow (i - n) e0 he0
      refine ⟨e, he, ?_⟩
      rw [← h, ← hn, ← pow_add, Nat.add_sub_cancel' hi]⟩
  set d := v ^ j with hd
  have hd0 : ∀ ψ : T →ₐ[k] k, (∀ a ∈ m, ψ (algebraMap A T a) = 0) → ψ d = 0 := by
    intro ψ hψ
    rw [hd, map_pow, hv0 ψ hψ, zero_pow (by omega)]
  have hdP := hPpow j
  have hdA : ∀ a, d ≠ algebraMap A T a := by
    intro a h
    refine hjA ⟨a, inm _ ?_ a rfl, h⟩
    rw [← h]
    exact hd0 φ0 fun a ha => (hφ0 a).2 ha
  obtain ⟨e, hem, he⟩ : ∃ e ∈ m, d * d = algebraMap A T e := by
    obtain ⟨e, hem, he⟩ := hjlast (j + j) (by omega)
    exact ⟨e, hem, by rw [hd, ← pow_add, he]⟩
  -- The tangent cone at `m`.
  obtain ⟨hred, t, htm, htinj, hm2⟩ := tangent m hmaxl
  obtain ⟨w, hwm, hw⟩ := hdP t htm
  have hw2 : w ^ 2 ∈ m ^ 3 := by
    have : w ^ 2 = t ^ 2 * e := inj (by
      rw [map_pow, ← hw, map_mul, map_pow, ← he]
      ring)
    rw [this, pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow htm 2) hem
  have hwm2 := hred w hwm hw2
  have hfg : (m ^ 2).FG := IsNoetherian.noetherian _
  obtain ⟨c, hc1, hc⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_rfl
    (by rwa [Ideal.smul_eq_mul, ← pow_succ'])
  obtain ⟨b, hbm, hb⟩ := Ideal.mem_span_singleton_mul.1
    (hc (Submodule.smul_mem_pointwise_smul w c (m ^ 2) hwm2))
  rw [smul_eq_mul] at hb
  -- `c d - b` is killed by `m`, after cancelling `t` in `A`.
  have hkill : ∀ a ∈ m,
      algebraMap A T a * (algebraMap A T c * d - algebraMap A T b) = 0 := by
    intro a ha
    obtain ⟨e1, -, he1⟩ := hdP a ha
    have hte : t * e1 = a * w := inj (by rw [map_mul, map_mul, ← he1, ← hw]; ring)
    have key : t * (c * e1 - a * b) = t * 0 := by
      rw [mul_zero]
      linear_combination c * hte - a * hb
    have h0 : c * e1 - a * b = 0 := htinj key
    calc algebraMap A T a * (algebraMap A T c * d - algebraMap A T b)
        = algebraMap A T c * (algebraMap A T a * d) - algebraMap A T (a * b) := by
          rw [map_mul]; ring
      _ = algebraMap A T (c * e1 - a * b) := by rw [he1, map_sub, map_mul, map_mul]
      _ = 0 := by rw [h0, map_zero]
  have hz : algebraMap A T c * d - algebraMap A T b = 0 := by
    refine eq_zero_of_forall_algHom (k := k) _ fun ψ => ?_
    by_cases hψ : ∀ a ∈ m, ψ (algebraMap A T a) = 0
    · rw [map_sub, map_mul, hd0 ψ hψ, hψ b hbm, mul_zero, sub_zero]
    · push Not at hψ
      obtain ⟨a, ha, hne⟩ := hψ
      have := congrArg ψ (hkill a ha)
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hne
  -- Hence `c` multiplies `d` into `A`, so `c ∈ m`, contradicting `c ≡ 1` modulo `m`.
  have hdm : m ≤ den A d := fun a ha => by
    obtain ⟨e, -, he⟩ := hdP a ha
    exact mem_den.2 ⟨e, he.symm⟩
  have hdtop : den A d ≠ ⊤ := fun h => by
    obtain ⟨b', hb'⟩ := mem_den.1 (h ▸ Submodule.mem_top : (1 : A) ∈ den A d)
    exact hdA b' (by rw [hb', map_one, one_mul])
  have hcm : c ∈ m := (hmaxl.eq_of_le hdtop hdm) ▸ mem_den.2 ⟨b, (sub_eq_zero.1 hz).symm⟩
  exact hm1 (by simpa using m.sub_mem hcm hc1)

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
