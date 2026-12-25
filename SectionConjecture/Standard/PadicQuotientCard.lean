import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# The orders of `M / p^n M` for a finitely generated `ℤ_p`-module

Let `M` be a finitely generated `ℤ_p`-module of rank `r`. Its torsion submodule is finite
(`finite_torsion_padicInt`), and `M` modulo torsion is free of rank `r`. So `M / p^n M` has
between `p^{nr}` and `C p^{nr}` elements, with `C` the order of the torsion, independent of `n`
(`exists_card_range_le_of_ker_eq_pow_nsmul`, stated for any additive map with kernel `p^n M`).
-/

open Module

namespace SectionConjecture.Standard

variable {p : ℕ} [Fact p.Prime]

/-- The reduction of a natural number below `p^n` modulo `p^n` is itself. -/
private theorem toZModPow_natCast_val (n : ℕ) (x : ZMod (p ^ n)) :
    PadicInt.toZModPow n ((x.val : ℕ) : ℤ_[p]) = x := by
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- The kernel of the reduction `ℤ_p → ℤ/p^n` is `p^n ℤ_p`. -/
private theorem exists_eq_pow_mul_of_toZModPow_eq_zero {n : ℕ} {c : ℤ_[p]}
    (h : PadicInt.toZModPow n c = 0) : ∃ d : ℤ_[p], c = (p : ℤ_[p]) ^ n * d := by
  have hc : c ∈ RingHom.ker (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)) := h
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hc
  obtain ⟨d, hd⟩ := hc
  exact ⟨d, by rw [← hd, mul_comm]⟩

/-- The reduction `ℤ_p → ℤ/p^n` vanishes on `p^n ℤ_p`. -/
private theorem toZModPow_pow_mul (n : ℕ) (d : ℤ_[p]) :
    PadicInt.toZModPow n ((p : ℤ_[p]) ^ n * d) = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

variable (M : Type*) [AddCommGroup M] [Module ℤ_[p] M]

/-- A finitely generated torsion `ℤ_p`-module is killed by a power of `p`: it is killed by a
nonzero element of `ℤ_p`, a unit times a power of `p`. -/
theorem exists_pow_smul_eq_zero_of_isTorsion_padicInt [Module.Finite ℤ_[p] M]
    (hM : Module.IsTorsion ℤ_[p] M) : ∃ k : ℕ, ∀ x : M, (p : ℤ_[p]) ^ k • x = 0 := by
  obtain ⟨a, ha, ha0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hM
  have ha0' : a ≠ 0 := nonZeroDivisors.ne_zero ha0
  refine ⟨a.valuation, fun x ↦ ?_⟩
  have hx : a • x = 0 := Submodule.mem_annihilator.mp ha x Submodule.mem_top
  have hu : (↑(PadicInt.unitCoeff ha0')⁻¹ : ℤ_[p]) * a = (p : ℤ_[p]) ^ a.valuation := by
    rw [Units.inv_mul_eq_iff_eq_mul]
    exact PadicInt.unitCoeff_spec ha0'
  rw [← hu, mul_smul, hx, smul_zero]

/-- The torsion submodule of a finitely generated `ℤ_p`-module is finite: it is finitely generated
and killed by a power `p^k`, so it is a quotient of some `(ℤ/p^k)^s`. -/
theorem finite_torsion_padicInt [Module.Finite ℤ_[p] M] :
    Finite (Submodule.torsion ℤ_[p] M) := by
  let T := Submodule.torsion ℤ_[p] M
  obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero_of_isTorsion_padicInt T
    (Submodule.torsion_isTorsion (R := ℤ_[p]) (M := M))
  obtain ⟨s, f, hf⟩ := Module.Finite.exists_fin' ℤ_[p] T
  refine Finite.of_surjective (fun w : Fin s → ZMod (p ^ k) ↦ f fun i ↦ ((w i).val : ℤ_[p]))
    fun t ↦ ?_
  obtain ⟨c, rfl⟩ := hf t
  refine ⟨fun i ↦ PadicInt.toZModPow k (c i), ?_⟩
  have hd (i : Fin s) : ∃ d : ℤ_[p],
      c i - ((PadicInt.toZModPow k (c i)).val : ℤ_[p]) = (p : ℤ_[p]) ^ k * d :=
    exists_eq_pow_mul_of_toZModPow_eq_zero (by rw [map_sub, toZModPow_natCast_val, sub_self])
  choose d hd using hd
  have hcd : c - (fun i ↦ ((PadicInt.toZModPow k (c i)).val : ℤ_[p])) = (p : ℤ_[p]) ^ k • d :=
    funext fun i ↦ by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hd i]
  rw [eq_comm, ← sub_eq_zero, ← map_sub, hcd, map_smul, hk]

/-- **The orders of `M / p^n M`.** Let `M` be a finitely generated `ℤ_p`-module of rank `r`. There
is `C` such that for every `n` and every additive map `f` on `M` with kernel `p^n M`, the image
of `f` (which is `M / p^n M`) is finite, with `p^{nr} ≤ #(f M) ≤ C p^{nr}`. Modulo torsion, `M` is
free of rank `r`, and `C` is the order of the torsion submodule (`finite_torsion_padicInt`). -/
theorem exists_card_range_le_of_ker_eq_pow_nsmul [Module.Finite ℤ_[p] M] :
    ∃ C : ℕ, ∀ (n : ℕ) {X : Type*} [AddCommGroup X] (f : M →+ X),
      (∀ x, f x = 0 ↔ ∃ y, p ^ n • y = x) →
        Finite f.range ∧ p ^ (n * finrank ℤ_[p] M) ≤ Nat.card f.range ∧
          Nat.card f.range ≤ C * p ^ (n * finrank ℤ_[p] M) := by
  classical
  set r := finrank ℤ_[p] M
  let T := Submodule.torsion ℤ_[p] M
  have : Finite T := finite_torsion_padicInt M
  have hr : finrank ℤ_[p] (M ⧸ T) = r := finrank_quotient_eq_of_le_torsion le_rfl
  let b : Basis (Fin r) ℤ_[p] (M ⧸ T) := Module.finBasisOfFinrankEq ℤ_[p] (M ⧸ T) hr
  refine ⟨Nat.card T, fun n X _ f hf ↦ ?_⟩
  let ψ : M →+ (Fin r → ZMod (p ^ n)) :=
    { toFun := fun x i ↦ PadicInt.toZModPow n (b.repr (T.mkQ x) i)
      map_zero' := funext fun i ↦ by simp
      map_add' := fun x y ↦ funext fun i ↦ by simp }
  have hψ (x : M) (i : Fin r) : ψ x i = PadicInt.toZModPow n (b.repr (T.mkQ x) i) := rfl
  have hlift (v : Fin r → ZMod (p ^ n)) : ∃ x, ψ x = v := by
    obtain ⟨x, hx⟩ := T.mkQ_surjective (b.equivFun.symm fun i ↦ ((v i).val : ℤ_[p]))
    refine ⟨x, funext fun i ↦ ?_⟩
    rw [hψ, hx, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply, toZModPow_natCast_val]
  choose lift hlift using hlift
  have hψp (y : M) : ψ (p ^ n • y) = 0 := funext fun i ↦ by
    rw [hψ, ← Nat.cast_smul_eq_nsmul ℤ_[p], map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Nat.cast_pow, toZModPow_pow_mul, Pi.zero_apply]
  have hψker (x : M) (hx : ψ x = 0) : ∃ z, x - p ^ n • z ∈ T := by
    have hd (i : Fin r) : ∃ d : ℤ_[p], b.repr (T.mkQ x) i = (p : ℤ_[p]) ^ n * d :=
      exists_eq_pow_mul_of_toZModPow_eq_zero (congrFun hx i)
    choose d hd using hd
    obtain ⟨z, hz⟩ := T.mkQ_surjective (b.equivFun.symm d)
    refine ⟨z, (Submodule.Quotient.mk_eq_zero T).mp ?_⟩
    change T.mkQ (x - p ^ n • z) = 0
    rw [map_sub, map_nsmul, hz, sub_eq_zero]
    refine b.equivFun.injective (funext fun i ↦ ?_)
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply,
      smul_eq_mul, Basis.equivFun_apply, hd i, Nat.cast_pow]
  have hf0 (y : M) : f (p ^ n • y) = 0 := (hf _).2 ⟨y, rfl⟩
  -- the image is covered by `(v, t) ↦ f (lift v + t)`
  let Φ : (Fin r → ZMod (p ^ n)) × T → f.range := fun q ↦ ⟨f (lift q.1 + q.2), ⟨_, rfl⟩⟩
  have hΦ : Function.Surjective Φ := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨z, hz⟩ := hψker (x - lift (ψ x)) (by rw [map_sub, hlift, sub_self])
    refine ⟨(ψ x, ⟨_, hz⟩), Subtype.ext ?_⟩
    change f (lift (ψ x) + (x - lift (ψ x) - p ^ n • z)) = f x
    rw [show lift (ψ x) + (x - lift (ψ x) - p ^ n • z) = x - p ^ n • z by abel, map_sub, hf0,
      sub_zero]
  have hfin : Finite f.range := Finite.of_surjective Φ hΦ
  have hcard : Nat.card (Fin r → ZMod (p ^ n)) = p ^ (n * r) := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]
  refine ⟨hfin, ?_, ?_⟩
  · -- `v ↦ f (lift v)` is injective
    rw [← hcard]
    refine Nat.card_le_card_of_injective (fun v ↦ (⟨f (lift v), ⟨_, rfl⟩⟩ : f.range))
      fun v w h ↦ ?_
    have h' : f (lift v - lift w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    obtain ⟨y, hy⟩ := (hf _).1 h'
    have := congrArg ψ hy
    rwa [hψp, map_sub, hlift, hlift, eq_comm, sub_eq_zero] at this
  · calc Nat.card f.range ≤ Nat.card ((Fin r → ZMod (p ^ n)) × T) :=
          Nat.card_le_card_of_surjective Φ hΦ
      _ = Nat.card T * p ^ (n * r) := by rw [Nat.card_prod, hcard, mul_comm]

/-- If the kernel of an additive map `δ` on a finite group `Q` lies in a subgroup `I`, then
`#Q ≤ #I · #(target of δ)`: `#Q = #ker δ · #im δ`. -/
theorem natCard_le_natCard_mul_of_ker_le {Q Y : Type*} [AddCommGroup Q] [AddCommGroup Y]
    [Finite Q] [Finite Y] (I : AddSubgroup Q) (δ : Q →+ Y) (h : ∀ w, δ w = 0 → w ∈ I) :
    Nat.card Q ≤ Nat.card I * Nat.card Y := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup δ.ker, mul_comm]
  refine Nat.mul_le_mul (AddSubgroup.card_le_of_le fun w hw ↦ h w hw) ?_
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange δ).toEquiv]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- If `p^{na} ≤ K p^{nb}` for all `n`, with `p > 1`, then `a ≤ b`. -/
theorem le_of_forall_pow_mul_le {p a b K : ℕ} (hp : 1 < p)
    (h : ∀ n, p ^ (n * a) ≤ K * p ^ (n * b)) : a ≤ b := by
  by_contra hab
  have h1 : p ^ (K * b) * p ^ K ≤ p ^ (K * a) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h2 : K * p ^ (K * b) < p ^ K * p ^ (K * b) :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self hp) (pow_pos (by omega) _)
  have h3 := h K
  rw [mul_comm (p ^ K)] at h2
  omega
