import SectionConjecture.Standard.PadicReduction

/-!
# Cyclicity of a compatible tower of prime-power modules

At the finite coefficient levels in §5 (splitglobal.tex, l.124–129 and l.156–171),
a `ℤ_p`-module reconstructed from surjective transitions between cyclic `ℤ/p^n` modules
has a generator which induces a basis at every level. Dividing by those basis elements
identifies the coefficient module with `ℤ_p`.
-/

namespace SectionConjecture.Standard

variable {p : ℕ} [Fact p.Prime]

variable {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

/-- Every additive reduction to `ℤ/p^n` is compatible with scalar reduction from `ℤ_p`. -/
theorem zmodPow_reduce_smul {Y : Type} [AddCommGroup Y] [Module ℤ Y] {n : ℕ}
    (π : M →+ Y) (e : Y ≃ₗ[ℤ] ZMod (p ^ n)) (a : ℤ_[p]) (x : M) :
    e (π (a • x)) = PadicInt.toZModPow n a * e (π x) := by
  let ρ := PadicInt.toZModPow (p := p) n
  let F : M →+ ZMod (p ^ n) := e.toAddMonoidHom.comp π
  change F (a • x) = ρ a * F x
  let v := (ρ a).val
  have hv : a - (v : ℤ_[p]) ∈ RingHom.ker ρ := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have hv' : a - (v : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} :=
    PadicInt.ker_toZModPow (p := p) n ▸ hv
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hv'
  have hdiff : F ((a - (v : ℤ_[p])) • x) = 0 := by
    rw [hb, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul ℤ_[p],
      map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [sub_smul, map_sub, sub_eq_zero] at hdiff
  rw [hdiff, Nat.cast_smul_eq_nsmul ℤ_[p], map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- A module that is a pointwise inverse limit of cyclic `ℤ/p^n`-modules, with surjective
transition maps, is free of rank one over `ℤ_p`. -/
theorem nonempty_linearEquiv_padicInt_of_tower
    {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module ℤ (Y n)]
    (π : ∀ n, M →+ Y n) (t : ∀ n, Y (n + 1) →+ Y n)
    (hπt : ∀ n x, t n (π (n + 1) x) = π n x)
    (hπjoint : Function.Injective (fun x n ↦ π n x))
    (hπlift : ∀ y : (n : ℕ) → Y n, (∀ n, t n (y (n + 1)) = y n) →
      ∃ x, ∀ n, π n x = y n)
    (ht : ∀ n, Function.Surjective (t n))
    (e : ∀ n, Y n ≃ₗ[ℤ] ZMod (p ^ n)) :
    Nonempty (M ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  classical
  have hp : p.Prime := Fact.out
  let _ : Fact (1 < p ^ 1) := ⟨by simpa only [pow_one] using hp.one_lt⟩
  let y₁ : Y 1 := (e 1).symm 1
  let u := Nat.rec (motive := fun n ↦ Y (n + 1)) y₁
    (fun n y ↦ (ht (n + 1) y).choose)
  let y : (n : ℕ) → Y n
    | 0 => t 0 y₁
    | n + 1 => u n
  have hy : ∀ n, t n (y (n + 1)) = y n
    | 0 => rfl
    | n + 1 => (ht (n + 1) (u n)).choose_spec
  obtain ⟨x, hx⟩ := hπlift y hy
  have hx₁ : π 1 x = y₁ := hx 1
  have hpNo (n : ℕ) : ¬∃ z : Y (n + 1), π (n + 1) x = p • z := by
    induction n with
    | zero =>
      rintro ⟨z, hz⟩
      change π 1 x = _ at hz
      have h := congrArg (e 1) (hx₁.symm.trans hz)
      have hp₀ : (p : ZMod (p ^ 1)) = 0 :=
        (ZMod.natCast_eq_zero_iff p (p ^ 1)).mpr (by rw [pow_one])
      simp [y₁, nsmul_eq_mul, hp₀] at h
    | succ n ih =>
      rintro ⟨z, hz⟩
      apply ih
      exact ⟨t (n + 1) z, by rw [← hπt, hz, map_nsmul]⟩
  let w (n : ℕ) := e n (π n x)
  have hw (n : ℕ) : IsUnit (w n) := by
    cases n with
    | zero =>
      have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [Subsingleton.elim (w 0) 1]
      exact isUnit_one
    | succ n =>
      rw [← ZMod.natCast_zmod_val (w (n + 1)), ZMod.isUnit_natCast_iff_not_dvd_pow hp
        (Nat.succ_pos n)]
      rintro ⟨b, hb⟩
      apply hpNo n
      refine ⟨(e (n + 1)).symm (b : ZMod (p ^ (n + 1))), (e (n + 1)).injective ?_⟩
      change w (n + 1) = _
      rw [map_nsmul, LinearEquiv.apply_symm_apply, nsmul_eq_mul, ← Nat.cast_mul, ← hb,
        ZMod.natCast_zmod_val]
  let F := LinearMap.toSpanSingleton ℤ_[p] M x
  have hF (a : ℤ_[p]) : F a = a • x := rfl
  have hFi : Function.Injective F := by
    intro a b hab
    apply (PadicInt.inverseLimitRingEquiv p).injective
    apply Subtype.ext
    funext n
    change PadicInt.toZModPow n a = PadicInt.toZModPow n b
    apply (hw n).mul_left_injective
    have h := congrArg (fun z : M ↦ e n (π n z)) hab
    simpa only [hF, zmodPow_reduce_smul, w] using h
  have hFs : Function.Surjective F := by
    intro z
    let V (n : ℕ) := (hw n).unit
    have hV (n : ℕ) : ↑(V n) = w n := (hw n).unit_spec
    let r (n : ℕ) : ZMod (p ^ n) := ↑(V n)⁻¹ * e n (π n z)
    have hr (n : ℕ) : r n * w n = e n (π n z) := by
      dsimp only [r]
      rw [← hV n, mul_right_comm, Units.inv_mul, one_mul]
    have hcompat (n : ℕ) :
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) _ (r (n + 1)) = r n := by
      let b := ((r (n + 1)).val : ℤ_[p])
      have hb : PadicInt.toZModPow (n + 1) b = r (n + 1) := by
        dsimp only [b]
        rw [map_natCast, ZMod.natCast_zmod_val]
      have h1 : π (n + 1) (b • x) = π (n + 1) z := by
        apply (e (n + 1)).injective
        rw [zmodPow_reduce_smul, hb, hr]
      have h0 := congrArg (t n) h1
      rw [hπt, hπt] at h0
      apply (hw n).mul_left_injective
      change ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) _ (r (n + 1)) * w n = r n * w n
      rw [hr, ← hb, ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ (Nat.le_succ n),
        ← zmodPow_reduce_smul, h0]
    obtain ⟨a, ha⟩ := exists_padicInt_of_cast_succ r hcompat
    refine ⟨a, hπjoint ?_⟩
    funext n
    change π n (F a) = π n z
    apply (e n).injective
    rw [hF, zmodPow_reduce_smul, ha, hr]
  exact ⟨(LinearEquiv.ofBijective F ⟨hFi, hFs⟩).symm⟩

end SectionConjecture.Standard
