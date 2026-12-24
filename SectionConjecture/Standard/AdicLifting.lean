import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Lifting left Noetherianity and the domain property through a central integer

For draft §5, Lemma 5.2. For a left ideal, the ideals of leading coefficients
in successive degrees form an ascending chain in the residue ring. Once it
stabilizes, finitely many lifts suffice in every degree. Compactness makes
these approximations exact.
-/

namespace SectionConjecture.Standard

variable {A B : Type*} [Ring A] [Ring B]

/-- Pull a left ideal back under right multiplication by a central power. -/
private def adicPreimage (L : Ideal A) (p n : ℕ) : Ideal A :=
  Submodule.comap (LinearMap.mulRight A ((p : A) ^ n)) L

private theorem mem_adicPreimage (L : Ideal A) (p n : ℕ) (a : A) :
    a ∈ adicPreimage L p n ↔ (p : A) ^ n * a ∈ L := by
  change a * (p : A) ^ n ∈ L ↔ (p : A) ^ n * a ∈ L
  rw [(Nat.cast_commute p a |>.pow_left n).eq]

section Topology

variable [TopologicalSpace A] [T2Space A] [IsTopologicalRing A] [CompactSpace A]

private theorem mem_of_adic_approximations (p : ℕ)
    (hsep : ∀ a : A, (∀ n : ℕ, ∃ b, a = (p : A) ^ n * b) → a = 0)
    (M : Ideal A) (hM : IsClosed (M : Set A)) (x : A)
    (hx : ∀ n : ℕ, ∃ m ∈ M, ∃ b, x - m = (p : A) ^ n * b) : x ∈ M := by
  let C (n : ℕ) : Set A := (M : Set A) ∩
    (fun m : A ↦ x - m) ⁻¹' Set.range (fun b : A ↦ (p : A) ^ n * b)
  have hc (n : ℕ) : IsClosed (C n) :=
    hM.inter ((isCompact_range (continuous_const.mul continuous_id)).isClosed.preimage
      (continuous_const.sub continuous_id))
  have hd (n : ℕ) : C (n + 1) ⊆ C n := by
    rintro m ⟨hm, b, hb⟩
    refine ⟨hm, (p : A) * b, ?_⟩
    simpa only [pow_succ, mul_assoc] using hb
  have hn (n : ℕ) : (C n).Nonempty := by
    obtain ⟨m, hm, b, hb⟩ := hx n
    exact ⟨m, hm, b, hb.symm⟩
  obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hd hn (hc 0).isCompact hc
  have hm' := Set.mem_iInter.mp hm
  have he : x - m = 0 := hsep _ fun n ↦ by
    obtain ⟨b, hb⟩ := (hm' n).2
    exact ⟨b, hb.symm⟩
  rw [sub_eq_zero.mp he]
  exact (hm' 0).1

/-- A compact Hausdorff topological ring separated for the powers of a natural number
is left Noetherian if its quotient by that number is left Noetherian. -/
theorem isNoetherianRing_of_adic_reduction (p : ℕ) (ρ : A →+* B)
    (hρsurj : Function.Surjective ρ)
    (hρzero : ∀ a : A, ρ a = 0 ↔ ∃ b, a = (p : A) * b)
    (hsep : ∀ a : A, (∀ n : ℕ, ∃ b, a = (p : A) ^ n * b) → a = 0)
    (hfg : ∀ (ι : Type) [Fintype ι] (v : ι → A), IsClosed (Ideal.span (Set.range v) : Set A))
    [IsNoetherianRing B] : IsNoetherianRing A := by
  classical
  refine (isNoetherianRing_iff_ideal_fg A).mpr fun L ↦ ?_
  let J : ℕ →o Ideal B :=
    { toFun := fun n ↦ Ideal.map ρ (adicPreimage L p n)
      monotone' := by
        apply monotone_nat_of_le_succ
        intro n
        apply Ideal.map_mono
        intro a ha
        rw [mem_adicPreimage] at ha ⊢
        rw [pow_succ', mul_assoc]
        exact L.mul_mem_left _ ha }
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian B B)) J
  have hgen (i : Fin (N + 1)) : ∃ (d : ℕ) (v : Fin d → A),
      (∀ j, (p : A) ^ (i : ℕ) * v j ∈ L) ∧ Ideal.span (Set.range fun j ↦ ρ (v j)) = J i := by
    obtain ⟨d, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      ((isNoetherianRing_iff_ideal_fg B).mp inferInstance (J i))
    have hwJ (j : Fin d) : w j ∈ J i := by
      rw [← hw]
      exact Submodule.subset_span ⟨j, rfl⟩
    have hex (j : Fin d) : ∃ a : A, (p : A) ^ (i : ℕ) * a ∈ L ∧ ρ a = w j := by
      obtain ⟨a, ha, hwa⟩ := (Ideal.mem_map_iff_of_surjective ρ hρsurj).mp (hwJ j)
      exact ⟨a, (mem_adicPreimage L p i a).mp ha, hwa⟩
    choose v hvL hvρ using hex
    exact ⟨d, v, hvL, by simp only [hvρ]; exact hw⟩
  choose d v hvL hvJ using hgen
  let w : (Σ i : Fin (N + 1), Fin (d i)) → A := fun ij ↦ (p : A) ^ (ij.1 : ℕ) * v ij.1 ij.2
  let M := Ideal.span (Set.range w)
  have hML : M ≤ L := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun ij ↦ hvL _ _)
  have hM : IsClosed (M : Set A) := hfg _ w
  have hcompare (n : ℕ) {b : A} (hb : (p : A) ^ n * b ∈ L) :
      ∃ a : A, (p : A) ^ n * a ∈ M ∧ ρ a = ρ b := by
    let i : Fin (N + 1) := ⟨min n N, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hi : (i : ℕ) ≤ n := min_le_left _ _
    have hEq : J i = J n := by
      by_cases hn : n ≤ N
      · simp [i, min_eq_left hn]
      · simpa only [i, Fin.val_mk, min_eq_right (Nat.le_of_not_ge hn)] using
          hN n (Nat.le_of_not_ge hn)
    let D := Ideal.span (Set.range (v i))
    have hD : Ideal.map ρ D = J i := by
      dsimp [D]
      rw [Ideal.map_span, ← Set.range_comp]
      exact hvJ i
    have hb' : ρ b ∈ J n :=
      Ideal.mem_map_of_mem ρ ((mem_adicPreimage L p n b).mpr hb)
    rw [← hEq, ← hD] at hb'
    obtain ⟨a, ha, hρa⟩ := (Ideal.mem_map_iff_of_surjective ρ hρsurj).mp hb'
    have hDM : D ≤ adicPreimage M p i := by
      refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ ?_)
      exact (mem_adicPreimage M p i _).mpr (Ideal.subset_span ⟨⟨i, j⟩, rfl⟩)
    have hMa := (mem_adicPreimage M p i a).mp (hDM ha)
    refine ⟨a, ?_, hρa⟩
    rw [← Nat.sub_add_cancel hi, pow_add, mul_assoc]
    exact M.mul_mem_left _ hMa
  have hLM : L ≤ M := by
    intro x hx
    apply mem_of_adic_approximations p hsep M hM x
    intro n
    induction n with
    | zero => exact ⟨0, M.zero_mem, x, by rw [sub_zero, pow_zero, one_mul]⟩
    | succ n ih =>
        obtain ⟨m, hm, b, hb⟩ := ih
        have hbL : (p : A) ^ n * b ∈ L := hb ▸ L.sub_mem hx (hML hm)
        obtain ⟨a, ha, hρa⟩ := hcompare n hbL
        have hker : ρ (b - a) = 0 := by rw [map_sub, hρa, sub_self]
        obtain ⟨c, hc⟩ := (hρzero _).mp hker
        refine ⟨m + (p : A) ^ n * a, M.add_mem hm ha, c, ?_⟩
        rw [← sub_sub, hb, ← mul_sub, hc, ← mul_assoc, ← pow_succ]
  rw [le_antisymm hLM hML]
  exact Submodule.fg_span (Set.finite_range w)

end Topology

/-- If multiplication by a natural number is injective, the ring is separated for its powers,
and reduction modulo that number is a domain, the ring itself is a domain. -/
theorem isDomain_of_adic_reduction (p : ℕ) (ρ : A →+* B)
    (hρzero : ∀ a : A, ρ a = 0 ↔ ∃ b, a = (p : A) * b)
    (hsep : ∀ a : A, (∀ n : ℕ, ∃ b, a = (p : A) ^ n * b) → a = 0)
    (hinj : Function.Injective (fun a : A ↦ (p : A) * a))
    [IsDomain B] : IsDomain A := by
  classical
  have hprimitive {a : A} (ha : a ≠ 0) : ∃ n b, a = (p : A) ^ n * b ∧ ρ b ≠ 0 := by
    obtain ⟨n, hn⟩ := not_forall.mp (fun h ↦ ha (hsep a h))
    induction n with
    | zero => exact (hn ⟨a, by simp⟩).elim
    | succ n ih =>
        by_cases hn' : ∃ b, a = (p : A) ^ n * b
        · obtain ⟨b, hb⟩ := hn'
          refine ⟨n, b, hb, fun h ↦ hn ?_⟩
          obtain ⟨c, hc⟩ := (hρzero b).mp h
          exact ⟨c, by rw [hb, hc, pow_succ, mul_assoc]⟩
        · exact ih hn'
  have hpow_inj (n : ℕ) : Function.Injective (fun a : A ↦ (p : A) ^ n * a) := by
    induction n with
    | zero =>
        intro a b h
        simpa only [pow_zero, one_mul] using h
    | succ n ih =>
        simpa only [pow_succ', mul_assoc, Function.comp_def] using hinj.comp ih
  let : Nontrivial A := ρ.domain_nontrivial
  let : NoZeroDivisors A := by
    constructor
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    by_cases hb : b = 0
    · exact Or.inr hb
    exfalso
    obtain ⟨n, u, hau, hρu⟩ := hprimitive ha
    obtain ⟨m, v, hbv, hρv⟩ := hprimitive hb
    have hscaled : (p : A) ^ (n + m) * (u * v) = 0 := by
      calc
        _ = ((p : A) ^ n * u) * ((p : A) ^ m * v) := by
          rw [pow_add, ((Nat.cast_commute p u).pow_left m).mul_mul_mul_comm]
        _ = 0 := by rwa [← hau, ← hbv]
    have huv : u * v = 0 := hpow_inj (n + m) (hscaled.trans (mul_zero _).symm)
    exact mul_ne_zero hρu hρv (by rw [← map_mul, huv, map_zero])
  exact NoZeroDivisors.to_isDomain A

end SectionConjecture.Standard
