import SectionConjecture.LogBound.JointPlan.Centres.AdaptedCuts

/-!
# Two integral adjustments in the same moving lattice

For #2721 and #3672, doubt 5. All lattices are written inside the original
one by multiplying the adjusted model by m. The output basis is unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

namespace ClearedLattice

variable {M Q V : Type} [AddCommGroup M] [AddCommGroup Q] [AddCommGroup V]

/-- The image under multiplication by a positive integer. -/
def times (d : ℕ) (A : Submodule ℤ M) : Submodule ℤ M :=
  A.map ((d : ℤ) • LinearMap.id)

/-- The adjusted ambient lattice scaled by m. -/
def model (p : M →ₗ[ℤ] Q) (f : p.ker →ₗ[ℤ] V) (m n : ℕ) : Submodule ℤ M :=
  ((times m ⊤).comap f).map p.ker.subtype ⊔ times (m * n) ⊤

/-- Membership in the image under multiplication by `d`. -/
private lemma mem_times {X : Type} [AddCommGroup X] {d : ℕ} {A : Submodule ℤ X} {x : X} :
    x ∈ times d A ↔ ∃ a ∈ A, (d : ℤ) • a = x := by
  simp only [times, Submodule.mem_map, LinearMap.smul_apply, LinearMap.id_apply]

/-- A pure submodule contains `x` once it contains a nonzero multiple of `x`. -/
private lemma mem_of_smul_mem {X : Type} [AddCommGroup X] {A : Submodule ℤ X}
    (hA : Module.IsTorsionFree ℤ (X ⧸ A)) {d : ℤ} (hd : d ≠ 0) {x : X} (hx : d • x ∈ A) :
    x ∈ A := by
  rw [← Submodule.Quotient.mk_eq_zero] at hx ⊢
  rw [Submodule.Quotient.mk_smul] at hx
  exact (smul_eq_zero_iff_right hd).mp hx

/-- Divide a map with values in the multiples by `d`, in a torsion-free target. -/
private def divide {A X : Type} [AddCommGroup A] [AddCommGroup X] [Module.IsTorsionFree ℤ X]
    {d : ℕ} (hd : 0 < d) (g : A →ₗ[ℤ] X) (hg : ∀ a, g a ∈ times d (⊤ : Submodule ℤ X)) :
    A →ₗ[ℤ] X where
  toFun a := (mem_times.mp (hg a)).choose
  map_add' a b := by
    refine (smul_right_inj (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0)).mp ?_
    rw [smul_add, (mem_times.mp (hg (a + b))).choose_spec.2,
      (mem_times.mp (hg a)).choose_spec.2, (mem_times.mp (hg b)).choose_spec.2, map_add]
  map_smul' c a := by
    refine (smul_right_inj (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0)).mp ?_
    rw [RingHom.id_apply, smul_comm, (mem_times.mp (hg (c • a))).choose_spec.2,
      (mem_times.mp (hg a)).choose_spec.2, map_smul]

private lemma smul_divide {A X : Type} [AddCommGroup A] [AddCommGroup X]
    [Module.IsTorsionFree ℤ X] {d : ℕ} (hd : 0 < d) (g : A →ₗ[ℤ] X)
    (hg : ∀ a, g a ∈ times d (⊤ : Submodule ℤ X)) (a : A) :
    (d : ℤ) • divide hd g hg a = g a :=
  (mem_times.mp (hg a)).choose_spec.2

/-- An element of the model is an element of `U₁` plus a multiple of `m * n`. -/
private lemma decomp {p : M →ₗ[ℤ] Q} {f : p.ker →ₗ[ℤ] V} {m n : ℕ} {x : M}
    (hx : x ∈ model p f m n) :
    ∃ a : p.ker, f a ∈ times m ⊤ ∧ ∃ z, a.val + ((m * n : ℕ) : ℤ) • z = x := by
  obtain ⟨y, ⟨a, ha, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z, -, rfl⟩ := mem_times.mp hw
  exact ⟨a, ha, z, rfl⟩

/-- The model meets the kernel of `p` in `U₁`: there `f` takes values in `m V`. -/
private lemma read_mem [Module.IsTorsionFree ℤ Q] {p : M →ₗ[ℤ] Q} {f : p.ker →ₗ[ℤ] V}
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {x : M} (hx : x ∈ model p f m n) (hp : p x = 0) :
    f ⟨x, hp⟩ ∈ times m ⊤ := by
  obtain ⟨a, ha, z, rfl⟩ := decomp hx
  have hmn : ((m * n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hm hn).ne'
  have hz : p z = 0 := by
    rw [map_add, LinearMap.mem_ker.mp a.property, zero_add, map_smul] at hp
    exact (smul_eq_zero_iff_right hmn).mp hp
  have e : (⟨a.val + ((m * n : ℕ) : ℤ) • z, hp⟩ : p.ker) =
      a + ((m * n : ℕ) : ℤ) • (⟨z, hz⟩ : p.ker) := rfl
  obtain ⟨v, -, hv⟩ := mem_times.mp ha
  rw [e, map_add, map_smul]
  refine mem_times.mpr ⟨v + (n : ℤ) • f ⟨z, hz⟩, trivial, ?_⟩
  rw [smul_add, hv, Nat.cast_mul, mul_smul]

/-- If `p x = n • p z`, then `m • x` lies in the model. -/
private lemma smul_mem_model {p : M →ₗ[ℤ] Q} {f : p.ker →ₗ[ℤ] V} {m n : ℕ} {x z : M}
    (h : p x = (n : ℤ) • p z) : (m : ℤ) • x ∈ model p f m n := by
  have hk : x - (n : ℤ) • z ∈ LinearMap.ker p := by
    rw [LinearMap.mem_ker, map_sub, map_smul, h, sub_self]
  have e : (m : ℤ) • x = ((m : ℤ) • (⟨_, hk⟩ : p.ker)).val + ((m * n : ℕ) : ℤ) • z := by
    rw [Submodule.coe_smul, Nat.cast_mul, mul_smul, smul_sub]
    abel
  rw [e]
  refine add_mem (Submodule.mem_sup_left ⟨(m : ℤ) • ⟨_, hk⟩, ?_, rfl⟩)
    (Submodule.mem_sup_right (mem_times.mpr ⟨z, trivial, rfl⟩))
  show f ((m : ℤ) • ⟨_, hk⟩) ∈ times m ⊤
  rw [map_smul]
  exact mem_times.mpr ⟨_, trivial, rfl⟩

/-- The two index bounds are imposed on the original lattice. All filtered
quotients and the prescription of the read map use one adjusted model. -/
theorem model_spec [Module.IsTorsionFree ℤ V] [Module.IsTorsionFree ℤ Q]
    (p : M →ₗ[ℤ] Q) (hp : Function.Surjective p) (f : p.ker →ₗ[ℤ] V)
    (W : ℝ → Submodule ℤ M) (C : ℝ → Submodule ℤ V) (D : ℝ → Submodule ℤ Q)
    (pureC : ∀ t, Module.IsTorsionFree ℤ (V ⧸ C t))
    (pureD : ∀ t, Module.IsTorsionFree ℤ (Q ⧸ D t))
    (topC : ∃ t, C t = ⊤)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (left : ∀ t, times m (C t) ≤ ((W t).comap p.ker.subtype).map f ∧
      ((W t).comap p.ker.subtype).map f ≤ C t)
    (right : ∀ t, times n (D t) ≤ (W t).map p ∧ (W t).map p ≤ D t) :
    let L := model p f m n
    let q := p.comp L.subtype
    let U := q.ker
    let F := fun t => (W t).comap L.subtype
    LinearMap.range q = times (m * n) ⊤ ∧
    (∀ t, (F t).map q = times (m * n) (D t)) ∧
    Module.IsTorsionFree ℤ (L ⧸ U) ∧
    (∀ t, Module.IsTorsionFree ℤ ((L ⧸ U) ⧸ ((F t).map U.mkQ))) ∧
    ∃ read : U →ₗ[ℤ] V, Function.Surjective read ∧
      (∀ x : U, (m : ℤ) • read x = f ⟨x.val.val, x.property⟩) ∧
      ∀ t, ((F t).comap U.subtype).map read = C t := by
  intro L q U F
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmn : ((m * n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hm hn).ne'
  -- `q` takes values in `m n Q`; divide it by `m n`.
  have q_mem (x : L) : q x ∈ times (m * n) ⊤ := by
    obtain ⟨a, -, z, hz⟩ := decomp x.property
    refine mem_times.mpr ⟨p z, trivial, ?_⟩
    show _ = p x.val
    rw [← hz, map_add, LinearMap.mem_ker.mp a.property, zero_add, map_smul]
  let r := divide (Nat.mul_pos hm hn) q q_mem
  have hr (x : L) : ((m * n : ℕ) : ℤ) • r x = q x := smul_divide _ _ _ x
  have range_q : LinearMap.range q = times (m * n) ⊤ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact q_mem x
    · intro y hy
      obtain ⟨y', -, rfl⟩ := mem_times.mp hy
      obtain ⟨z, rfl⟩ := hp y'
      refine ⟨⟨((m * n : ℕ) : ℤ) • z, Submodule.mem_sup_right (mem_times.mpr ⟨z, trivial, rfl⟩)⟩,
        ?_⟩
      show p (((m * n : ℕ) : ℤ) • z) = _
      rw [map_smul]
  have cut_q (t : ℝ) : (F t).map q = times (m * n) (D t) := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, -, hy⟩ := mem_times.mp (q_mem x)
      have hD : q x ∈ D t := (right t).2 ⟨x.val, hx, rfl⟩
      rw [← hy] at hD ⊢
      exact mem_times.mpr ⟨y, mem_of_smul_mem (pureD t) hmn hD, rfl⟩
    · intro y hy
      obtain ⟨y', hy', rfl⟩ := mem_times.mp hy
      obtain ⟨x, hx, hpx⟩ := (right t).1 (mem_times.mpr ⟨y', hy', rfl⟩)
      obtain ⟨z, rfl⟩ := hp y'
      refine ⟨⟨(m : ℤ) • x, smul_mem_model hpx⟩, (W t).smul_mem _ hx, ?_⟩
      show p ((m : ℤ) • x) = _
      rw [map_smul, hpx, smul_smul, ← Nat.cast_mul]
  -- The divided map has kernel `U` and maps each cut onto `D t`.
  have ker_r (x : L) : r x = 0 ↔ x ∈ U := by
    show r x = 0 ↔ q x = 0
    rw [← hr x, smul_eq_zero_iff_right hmn]
  have r_mem (t : ℝ) (x : L) (hx : x ∈ F t) : r x ∈ D t := by
    have h : q x ∈ times (m * n) (D t) := by
      rw [← cut_q t]
      exact ⟨x, hx, rfl⟩
    obtain ⟨d, hd, e⟩ := mem_times.mp h
    rw [← hr x] at e
    rwa [(smul_right_inj hmn).mp e] at hd
  have r_lift (t : ℝ) (x : L) (hx : r x ∈ D t) : ∃ x' ∈ F t, x' - x ∈ U := by
    have h : q x ∈ (F t).map q := by
      rw [cut_q t, ← hr x]
      exact mem_times.mpr ⟨r x, hx, rfl⟩
    obtain ⟨x', hx', e⟩ := h
    refine ⟨x', hx', ?_⟩
    show q (x' - x) = 0
    rw [map_sub, e, sub_self]
  have hU : U ≤ LinearMap.ker r := fun x hx => (ker_r x).mpr hx
  have tf : Module.IsTorsionFree ℤ (L ⧸ U) := by
    refine Function.Injective.moduleIsTorsionFree (U.liftQ r hU) ?_ (map_smul _)
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ fun x hx => (ker_r x).mp hx
  have tf_cut (t : ℝ) : Module.IsTorsionFree ℤ ((L ⧸ U) ⧸ ((F t).map U.mkQ)) := by
    have := pureD t
    have hle : (F t).map U.mkQ ≤ LinearMap.ker ((D t).mkQ ∘ₗ U.liftQ r hU) := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.liftQ_apply, Submodule.Quotient.mk_eq_zero]
      exact r_mem t x hx
    refine Function.Injective.moduleIsTorsionFree
      (((F t).map U.mkQ).liftQ ((D t).mkQ ∘ₗ U.liftQ r hU) hle) ?_ (map_smul _)
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot _ _ _ fun z hz => ?_
    obtain ⟨x, rfl⟩ := U.mkQ_surjective z
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.liftQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨x', hx', hU'⟩ := r_lift t x hz
    exact ⟨x', hx', (Submodule.Quotient.eq U).mpr hU'⟩
  -- The read map: divide `f` by `m` on `U`, where it takes values in `m V`.
  have hread (x : U) : f ⟨x.val.val, x.property⟩ ∈ times m ⊤ :=
    read_mem hm hn x.val.property x.property
  let read := divide hm (f ∘ₗ LinearMap.codRestrict p.ker (L.subtype ∘ₗ U.subtype)
    fun x => LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)) hread
  have hread_spec (x : U) : (m : ℤ) • read x = f ⟨x.val.val, x.property⟩ :=
    smul_divide hm _ hread x
  have cut_read (t : ℝ) : ((F t).comap U.subtype).map read = C t := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hC : f ⟨x.val.val, x.property⟩ ∈ C t := (left t).2 ⟨⟨x.val.val, x.property⟩, hx, rfl⟩
      rw [← hread_spec] at hC
      exact mem_of_smul_mem (pureC t) hm' hC
    · intro y hy
      obtain ⟨a, ha, hfa⟩ := (left t).1 (mem_times.mpr ⟨y, hy, rfl⟩)
      have haL : a.val ∈ L :=
        Submodule.mem_sup_left ⟨a, mem_times.mpr ⟨y, trivial, hfa.symm⟩, rfl⟩
      have haU : (⟨a.val, haL⟩ : L) ∈ U := a.property
      refine ⟨⟨⟨a.val, haL⟩, haU⟩, ha, ?_⟩
      apply (smul_right_inj hm').mp
      rw [hread_spec]
      exact hfa
  have read_onto : Function.Surjective read := by
    obtain ⟨t₀, ht₀⟩ := topC
    intro y
    have hy : y ∈ ((F t₀).comap U.subtype).map read := by
      rw [cut_read t₀, ht₀]
      exact Submodule.mem_top
    obtain ⟨x, -, hx⟩ := hy
    exact ⟨x, hx⟩
  exact ⟨range_q, cut_q, tf, tf_cut, read, read_onto, hread_spec, cut_read⟩

end ClearedLattice

end SectionConjecture.LogBound.JointPlan.Centres
