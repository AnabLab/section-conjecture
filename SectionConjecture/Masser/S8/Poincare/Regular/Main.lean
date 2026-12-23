import SectionConjecture.Masser.S8.Poincare.Regular.Generic

/-!
# S8b (v). Regularity of the Poincaré projections: a generic representation

Let `x₀` be generic over `ℚ̄` and `P₀` forms over `ℚ̄` with `[P₀(x₀)] = f x₀`
(`exists_forms_proj`). Write `U` for the set where `P₀ ≠ 0`.

* `good_of_isGeneric`: `[P₀(w)] = f w` at every `w` generic over `ℚ̄`, since `w` is
  conjugate to `x₀` and `f` commutes with `Aut(ℂ / ℚ̄)`.
* `mem_H_of_inU`: `[P₀(x)] ∈ H` on `U`, as this is a condition over `ℚ̄` true at `x₀`.
* `add_of_isGeneric`: `[P₀(x + y)] = [P₀(x)] + f y` whenever `x, x + y ∈ U`. The failure
  locus is open, defined by forms, and contains no generic point over `ℚ̄(y, f y)`; hence it
  is empty.
* `good_of_inU`: `[P₀(x)] = f x` on `U`: take `y` generic over `ℚ̄(x)` with `y, x + y ∈ U`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial OAI.NumberTheory.ShaFiniteness

namespace SectionConjecture.Masser.S8b

noncomputable section

/-! ## Projective lemmas -/

section PS

variable {τ : Type}

theorem mk_eq_of_smul {u w : τ → ℂ} (hw : w ≠ 0) {t : ℂ} (ht : t ≠ 0) (h : u = t • w) :
    ∃ hu : u ≠ 0, PS.mk u hu = PS.mk w hw := by
  have hu : u ≠ 0 := by
    rw [h]
    exact smul_ne_zero ht hw
  refine ⟨hu, (PS.mk_eq_mk_iff hu hw).mpr ⟨Units.mk0 t ht, ?_⟩⟩
  rw [h]
  rfl

theorem mk_eq_mk_iff_cross {u w : τ → ℂ} (hu : u ≠ 0) (hw : w ≠ 0) :
    PS.mk u hu = PS.mk w hw ↔ ∀ k l, u k * w l = u l * w k := by
  rw [PS.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, rfl⟩ k l
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  · intro h
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hw
    replace hl : w l ≠ 0 := hl
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hu
    replace hk : u k ≠ 0 := hk
    have hul : u l ≠ 0 := by
      intro h0
      have := h k l
      rw [h0, zero_mul] at this
      exact mul_ne_zero hk hl this
    refine ⟨Units.mk0 (u l / w l) (div_ne_zero hul hl), ?_⟩
    funext i
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hl]
    exact (h i l).symm

/-- A vector proportional to the representative of `mk v`. -/
theorem rep_mk_eq_smul {v : τ → ℂ} (hv : v ≠ 0) : ∃ t : ℂ, t ≠ 0 ∧ (PS.mk v hv).rep = t • v := by
  obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul (x := PS.mk v hv) rfl
  exact ⟨a, a.ne_zero, ha⟩

end PS

/-! ## Laws at arbitrary representatives -/

section Law

variable {σ : Type} [Fintype σ] {E : ProjGroup σ} (Λ : QLaw E)

/-- The law vector at a pair of vectors. -/
def QLaw.vec (j : Λ.J) (u c : σ → ℂ) : σ → ℂ := fun i => eval (Sum.elim u c) (Λ.F j i)

theorem QLaw.vec_smul (j : Λ.J) (s t : ℂ) (u c : σ → ℂ) :
    Λ.vec j (s • u) (t • c) = (s ^ Λ.a * t ^ Λ.b) • Λ.vec j u c := by
  funext i
  simp only [QLaw.vec, Pi.smul_apply, smul_eq_mul]
  rw [eval_sumElim_smul (Λ.isWH j i)]

/-- The law at any representatives of `x` and `y`. -/
theorem QLaw.mk_vec {x y : E.G} {u c : σ → ℂ} {hu : u ≠ 0} {hc : c ≠ 0}
    (hx : PS.mk u hu = E.ι x) (hy : PS.mk c hc = E.ι y) (j : Λ.J) (h : Λ.vec j u c ≠ 0) :
    PS.mk _ h = E.ι (x + y) := by
  obtain ⟨s, hs⟩ := PS.exists_rep_eq_smul hx
  obtain ⟨t, ht⟩ := PS.exists_rep_eq_smul hy
  have e : Λ.vec j (E.ι x).rep (E.ι y).rep = ((s : ℂ) ^ Λ.a * (t : ℂ) ^ Λ.b) • Λ.vec j u c := by
    rw [hs, ht, Units.smul_def, Units.smul_def, QLaw.vec_smul]
  have hst : ((s : ℂ) ^ Λ.a * (t : ℂ) ^ Λ.b) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ s.ne_zero) (pow_ne_zero _ t.ne_zero)
  obtain ⟨hne, hmk⟩ := mk_eq_of_smul h hst e
  rw [← hmk]
  exact Λ.represents x y j hne

theorem QLaw.exists_vec_ne {x y : E.G} {u c : σ → ℂ} {hu : u ≠ 0} {hc : c ≠ 0}
    (hx : PS.mk u hu = E.ι x) (hy : PS.mk c hc = E.ι y) : ∃ j, Λ.vec j u c ≠ 0 := by
  obtain ⟨s, hs⟩ := PS.exists_rep_eq_smul hx
  obtain ⟨t, ht⟩ := PS.exists_rep_eq_smul hy
  obtain ⟨j, hj⟩ := Λ.cover x y
  refine ⟨j, fun h0 => hj ?_⟩
  change Λ.vec j (E.ι x).rep (E.ι y).rep = 0
  rw [hs, ht, Units.smul_def, Units.smul_def, QLaw.vec_smul, h0, smul_zero]

theorem QLaw.eval_pull' (j : Λ.J) (c : σ → ℂ) (q : MvPolynomial σ ℂ) (v : σ → ℂ) :
    eval v (Λ.pull j c q) = eval (Λ.vec j v c) q :=
  Λ.eval_pull j c q v

end Law

/-! ## The representation -/

variable {σ : Type} [Fintype σ]

/-- The values of a tuple of forms. -/
def ev (P : σ → MvPolynomial σ ℂ) (v : σ → ℂ) : σ → ℂ := fun k => eval v (P k)

omit [Fintype σ] in
theorem ev_smul {P : σ → MvPolynomial σ ℂ} {e : ℕ} (hP : ∀ k, (P k).IsHomogeneous e)
    (t : ℂ) (v : σ → ℂ) : ev P (t • v) = t ^ e • ev P v := by
  funext k
  simp only [ev, Pi.smul_apply, smul_eq_mul]
  rw [eval_smul_of_isHomogeneous (hP k)]

omit [Fintype σ] in
theorem ev_zero {P : σ → MvPolynomial σ ℂ} {e : ℕ} (hP : ∀ k, (P k).IsHomogeneous e)
    (he : 1 ≤ e) : ev P 0 = 0 := by
  have := ev_smul hP 0 0
  rw [zero_smul, zero_pow (by omega : e ≠ 0), zero_smul] at this
  exact this

section Main

variable {E : ProjGroup σ} (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
  {H K : AddSubgroup E.G} (hHc : IsClosed (E.ι '' H)) (hHi : IsIrreducible (E.ι '' H))
  (hKc : IsClosed (E.ι '' K)) (hKi : IsIrreducible (E.ι '' K))
  (hHQ : (E.restrict H hHc hHi).IsDefinedOverQbar)
  (hKQ : (E.restrict K hKc hKi).IsDefinedOverQbar)
  (hsup : H ⊔ K = ⊤) {n : ℕ} {f : E.G →+ H}
  (hf : ∀ h ∈ H, ∀ k ∈ K, (f (h + k) : E.G) = n • h)
  {P₀ : σ → MvPolynomial σ ℂ} {e : ℕ} (hPa : ∀ k, P₀ k ∈ polyIn σ alg)
  (hPh : ∀ k, (P₀ k).IsHomogeneous e) (he : 1 ≤ e)

variable (P₀ f) in
/-- `P₀` represents `f` at `x`. -/
def Good (x : E.G) : Prop :=
  ∃ h : ev P₀ (E.ι x).rep ≠ 0, PS.mk _ h = E.ι (f x : E.G)

variable (P₀) in
/-- `x` lies in the domain `P₀ ≠ 0`. -/
abbrev InU (x : E.G) : Prop := ev P₀ (E.ι x).rep ≠ 0

include hPh in
/-- Representation at any representative. -/
theorem ev_mk {x : E.G} {v : σ → ℂ} {hv : v ≠ 0} (hx : PS.mk v hv = E.ι x)
    (hU : InU P₀ x) : ∃ h : ev P₀ v ≠ 0, PS.mk _ h = PS.mk _ hU := by
  obtain ⟨t, ht⟩ := PS.exists_rep_eq_smul hx
  have e1 : ev P₀ (E.ι x).rep = ((t : ℂ) ^ e) • ev P₀ v := by
    rw [ht, Units.smul_def, ev_smul hPh]
  have hv' : ev P₀ v ≠ 0 := fun h0 => hU (by rw [e1, h0, smul_zero])
  obtain ⟨_, hmk⟩ := mk_eq_of_smul hv' (pow_ne_zero e t.ne_zero) e1
  exact ⟨hv', hmk.symm⟩

include hQ hHQ hKQ hsup hf hPa hPh in
/-- `P₀` represents `f` at every point conjugate to a point where it does. -/
theorem good_of_isGeneric {x₀ w : E.G} (hx₀ : IsGeneric E alg x₀) (hgood : Good f P₀ x₀)
    (hw : IsGeneric E alg w) : Good f P₀ w := by
  obtain ⟨g, hg, hgw⟩ := exists_act_eq_of_isGeneric hx₀ hw
  have hfix : ∀ k m, g ((P₀ k).coeff m) = (P₀ k).coeff m := fun k m =>
    hg _ (mem_polyIn.mp (hPa k) m)
  have hproj := act_proj hQ hHc hHi hKc hKi hHQ hKQ hsup hf hg hgw
  obtain ⟨hne, hmk⟩ := hgood
  obtain ⟨a, ha⟩ := exists_rep_act g hgw
  have e1 : ev P₀ (E.ι w).rep = ((a : ℂ) ^ e) • fun k => g (ev P₀ (E.ι x₀).rep k) := by
    rw [ha, Units.smul_def, ev_smul hPh]
    congr 1
    funext k
    exact eval_map_of_fixed g (hfix k) _
  obtain ⟨hne', hmk'⟩ := mk_eq_of_smul (comp_ne_zero g hne) (pow_ne_zero e a.ne_zero) e1
  refine ⟨hne', ?_⟩
  rw [hmk', ← act_mk g hne, hmk, hproj]

omit [Fintype σ] in
theorem eval_bind₁_ev (q : MvPolynomial σ ℂ) (v : σ → ℂ) :
    eval v (bind₁ P₀ q) = eval (ev P₀ v) q := by
  rw [← aeval_eq_eval, aeval_bind₁]
  rfl

include hHQ hPa hPh in
/-- On `U`, the value of `P₀` lies in `H`. -/
theorem mem_H_of_inU {x₀ : E.G} (hx₀ : IsGeneric E alg x₀) (hgood : Good f P₀ x₀)
    {x : E.G} (hx : InU P₀ x) : ∃ h ∈ H, E.ι h = PS.mk _ hx := by
  obtain ⟨⟨S, hSa, hSh, hS⟩, -⟩ := hHQ
  have hr : Set.range (E.restrict H hHc hHi).ι = E.ι '' H := by
    change Set.range (E.ι ∘ Subtype.val) = _
    rw [Set.range_comp, Subtype.range_coe]
  rw [hr, hHc.closure_eq] at hS
  have hmem : PS.mk _ hx ∈ PS.zeroLocus (S : Set (MvPolynomial σ ℂ)) := by
    rw [PS.mk_mem_zeroLocus_iff hSh]
    intro s hs
    obtain ⟨d, hd⟩ := hSh s hs
    obtain ⟨hne, hmk⟩ := hgood
    have h0 : eval (E.ι x₀).rep (bind₁ P₀ s) = 0 := by
      rw [eval_bind₁_ev]
      have : E.ι (f x₀ : E.G) ∈ PS.zeroLocus (S : Set (MvPolynomial σ ℂ)) := by
        rw [← hS]
        exact ⟨_, (f x₀).2, rfl⟩
      rw [← hmk, PS.mk_mem_zeroLocus_iff hSh] at this
      exact this s hs
    have hbind : (bind₁ P₀ s).IsHomogeneous (e * d) := by
      rw [← aeval_eq_bind₁]
      exact hd.aeval _ hPh
    have := hx₀ _ _ (bind₁_mem_polyIn (mem_polyIn_alg (hSa s hs)) hPa) hbind h0 x
    rwa [eval_bind₁_ev] at this
  rw [← hS] at hmem
  obtain ⟨h, hh, e1⟩ := hmem
  exact ⟨h, hh, e1⟩

include hE hQ hHQ hKQ hsup hf hPa hPh he in
/-- For `y` generic over `ℚ̄`, `[P₀(x + y)] = [P₀(x)] + f y` on `U ∩ (U - y)`. -/
theorem add_of_isGeneric {x₀ : E.G} (hx₀ : IsGeneric E alg x₀) (hgood : Good f P₀ x₀)
    {y : E.G} {x : E.G} (hx : InU P₀ x) (hxy : InU P₀ (x + y))
    {h₁ : E.G} (hh₁ : E.ι h₁ = PS.mk _ hx) : PS.mk _ hxy = E.ι (h₁ + (f y : E.G)) := by
  classical
  obtain ⟨Λ⟩ : Nonempty (QLaw E) := ⟨qlaw hQ⟩
  set cy := (E.ι y).rep
  set cb := (E.ι (f y : E.G)).rep
  -- the forms `α_j = P₀(x + y)` and `β_j = P₀(x) + f y`
  set α : Λ.J → σ → MvPolynomial σ ℂ := fun j k => Λ.pull j cy (P₀ k)
  set β : Λ.J → σ → MvPolynomial σ ℂ := fun j i => bind₁ P₀ (Λ.spec j cb i)
  have hα : ∀ j v, ev (α j) v = ev P₀ (Λ.vec j v cy) := fun j v => by
    funext k
    exact Λ.eval_pull j cy (P₀ k) v
  have hβ : ∀ j v, ev (β j) v = Λ.vec j (ev P₀ v) cb := fun j v => by
    funext i
    simp only [ev, β, QLaw.vec]
    rw [eval_bind₁_ev, Λ.eval_spec]
  -- at a point of `U ∩ (U - y)`, with `h ∈ H` represented by `P₀`, the vectors represent
  -- `x + y` (through `P₀`) and `h + f y`
  have hrep : ∀ x' (hU : InU P₀ x') (hU' : InU P₀ (x' + y)) h, E.ι h = PS.mk _ hU →
      ∀ j j', Λ.vec j (E.ι x').rep cy ≠ 0 → Λ.vec j' (ev P₀ (E.ι x').rep) cb ≠ 0 →
      ∃ (hα' : ev (α j) (E.ι x').rep ≠ 0) (hβ' : ev (β j') (E.ι x').rep ≠ 0),
        PS.mk _ hα' = PS.mk _ hU' ∧ PS.mk _ hβ' = E.ι (h + (f y : E.G)) := by
    intro x' hU hU' h hh j j' hj hj'
    have hxy' := Λ.mk_vec (PS.mk_rep (E.ι x')) (PS.mk_rep (E.ι y)) j hj
    obtain ⟨hev, hmk⟩ := ev_mk hPh hxy' hU'
    rw [← hα] at hev
    refine ⟨hev, ?_, ?_, ?_⟩
    · rwa [hβ]
    · convert hmk using 2
      exact hα j _
    · have := Λ.mk_vec hh.symm (PS.mk_rep (E.ι (f y : E.G))) j' hj'
      convert this using 2
      exact hβ j' _
  -- suppose the identity fails at `x`
  by_contra hfail
  obtain ⟨h₁', hh₁H, -⟩ := mem_H_of_inU hHc hHi hHQ hPa hPh hx₀ hgood hx
  obtain ⟨j, hj⟩ := Λ.exists_vec_ne (PS.mk_rep (E.ι x)) (PS.mk_rep (E.ι y))
  obtain ⟨j', hj'⟩ := Λ.exists_vec_ne hh₁.symm (PS.mk_rep (E.ι (f y : E.G)))
  obtain ⟨hαx, hβx, hmα, hmβ⟩ := hrep x hx hxy h₁ hh₁ j j' hj hj'
  have hne : PS.mk _ hαx ≠ PS.mk _ hβx := by
    rw [hmα, hmβ]
    exact hfail
  rw [Ne, mk_eq_mk_iff_cross] at hne
  push Not at hne
  obtain ⟨k, l, hkl⟩ := hne
  obtain ⟨k₁, hk₁⟩ := Function.ne_iff.mp hx
  obtain ⟨k₂, hk₂⟩ := Function.ne_iff.mp hαx
  set q : MvPolynomial σ ℂ := P₀ k₁ * α j k₂ * (α j k * β j' l - α j l * β j' k)
  have hαh : ∀ k, (α j k).IsHomogeneous (Λ.a * e) := fun k => Λ.isHomogeneous_pull j cy (hPh k)
  have hβh : ∀ i, (β j' i).IsHomogeneous (e * Λ.a) := fun i => by
    simp only [β]
    rw [← aeval_eq_bind₁]
    exact (Λ.isHomogeneous_spec j' cb i).aeval _ hPh
  have hqh : q.IsHomogeneous (e + Λ.a * e + (Λ.a * e + e * Λ.a)) :=
    ((hPh k₁).mul (hαh k₂)).mul (((hαh k).mul (hβh l)).sub ((hαh l).mul (hβh k)))
  have hqx : eval (E.ι x).rep q ≠ 0 := by
    simp only [q, map_mul, map_sub]
    refine mul_ne_zero (mul_ne_zero hk₁ hk₂) (sub_ne_zero.mpr hkl)
  -- a generic point over `ℚ̄(y, f y)` where `q ≠ 0`
  set s : Set ℂ := Set.range cy ∪ Set.range cb
  have hs : s.Countable := (Set.countable_range _).union (Set.countable_range _)
  obtain ⟨x', hx'g, hqx'⟩ := exists_isGeneric_ne hE hQ hs hqh ⟨x, hqx⟩
  simp only [q, map_mul, map_sub] at hqx'
  have hk₁' : eval (E.ι x').rep (P₀ k₁) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hqx')
  have hk₂' : eval (E.ι x').rep (α j k₂) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hqx')
  have hkl' := sub_ne_zero.mp (right_ne_zero_of_mul hqx')
  have hU : InU P₀ x' := Function.ne_iff.mpr ⟨k₁, hk₁'⟩
  have hjx' : Λ.vec j (E.ι x').rep cy ≠ 0 := by
    intro h0
    apply hk₂'
    have := congrFun (hα j (E.ι x').rep) k₂
    simp only [ev] at this
    rw [this, h0]
    exact congrFun (ev_zero hPh he) k₂
  have hU' : InU P₀ (x' + y) := by
    have hxy' := Λ.mk_vec (PS.mk_rep (E.ι x')) (PS.mk_rep (E.ι y)) j hjx'
    obtain ⟨t, ht, htv⟩ := rep_mk_eq_smul hjx'
    intro h0
    apply hk₂'
    rw [← hxy'] at h0
    have := congrFun (hα j (E.ι x').rep) k₂
    simp only [ev] at this
    rw [this]
    have h0' := congrFun h0 k₂
    simp only [ev, Pi.zero_apply] at h0'
    rw [htv, eval_smul_of_isHomogeneous (hPh k₂)] at h0'
    exact (mul_eq_zero.mp h0').resolve_left (pow_ne_zero _ ht)
  -- at `x'`, `P₀` represents `f` at `x'` and at `x' + y`
  have hgx' : IsGeneric E alg x' := hx'g.mono (alg_le_fieldOf s)
  have hgxy : IsGeneric E alg (x' + y) :=
    (hx'g.add hQ (alg_le_fieldOf s) fun i => subset_fieldOf s (Or.inl ⟨i, rfl⟩)).mono
      (alg_le_fieldOf s)
  obtain ⟨_, hm1⟩ := good_of_isGeneric hQ hHc hHi hKc hKi hHQ hKQ hsup hf hPa hPh hx₀ hgood hgx'
  obtain ⟨_, hm2⟩ := good_of_isGeneric hQ hHc hHi hKc hKi hHQ hKQ hsup hf hPa hPh hx₀ hgood hgxy
  have hj'x' : Λ.vec j' (ev P₀ (E.ι x').rep) cb ≠ 0 := by
    intro h0
    apply hkl'
    have e1 := congrFun (hβ j' (E.ι x').rep) l
    have e2 := congrFun (hβ j' (E.ι x').rep) k
    simp only [ev] at e1 e2
    rw [e1, e2, h0]
    simp
  obtain ⟨hα', hβ', hmα', hmβ'⟩ := hrep x' hU hU' (f x') hm1.symm j j' hjx' hj'x'
  have heq : PS.mk _ hα' = PS.mk _ hβ' := by
    rw [hmα', hmβ', hm2, map_add]
    rfl
  rw [mk_eq_mk_iff_cross] at heq
  exact hkl' (by simpa [ev] using heq k l)

include hQ hPh in
/-- A form `q` with `q ≠ 0 ⇒ y, x + y ∈ U`, not vanishing on `E`. -/
theorem exists_form_inU_add {x₀ : E.G} (hx₀ : InU P₀ x₀) (x : E.G) :
    ∃ (q : MvPolynomial σ ℂ) (d : ℕ), q.IsHomogeneous d ∧ (∃ y₀, eval (E.ι y₀).rep q ≠ 0) ∧
      ∀ y, eval (E.ι y).rep q ≠ 0 → InU P₀ y ∧ InU P₀ (x + y) := by
  classical
  obtain ⟨Λ⟩ : Nonempty (QLaw E) := ⟨qlaw hQ⟩
  set cx := (E.ι x).rep
  -- a point `y₀` with `y₀, y₀ + x ∈ U`
  have hex : ∃ y₀, InU P₀ y₀ ∧ InU P₀ (y₀ + x) := by
    by_contra hno
    push Not at hno
    set Z₁ := PS.zeroLocus (Set.range P₀)
    set Z₂ := PS.zeroLocus (Set.range fun p : Λ.J × σ => Λ.pull p.1 cx (P₀ p.2))
    have hc1 : IsClosed Z₁ := PS.isClosed_zeroLocus (by rintro _ ⟨k, rfl⟩; exact ⟨e, hPh k⟩)
    have hc2 : IsClosed Z₂ := PS.isClosed_zeroLocus (by
      rintro _ ⟨p, rfl⟩; exact ⟨_, Λ.isHomogeneous_pull p.1 cx (hPh p.2)⟩)
    have hsub : Set.range E.ι ⊆ Z₁ ∪ Z₂ := by
      rintro _ ⟨y, rfl⟩
      by_cases hy : InU P₀ y
      · right
        have h0 : ev P₀ (E.ι (y + x)).rep = 0 := by simpa using hno y hy
        rintro _ ⟨p, rfl⟩
        exact (Λ.eval_add_eq_zero_iff (hPh p.2) y x).mp (congrFun h0 p.2) p.1
      · left
        simp only [InU, ne_eq, not_not] at hy
        rintro _ ⟨k, rfl⟩
        exact congrFun hy k
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp E.isIrreducible.2 Z₁ Z₂ hc1 hc2
      hsub
      with h1 | h1
    · exact hx₀ (funext fun k => h1 ⟨x₀, rfl⟩ _ ⟨k, rfl⟩)
    · apply hx₀
      have : E.ι (x₀ - x) ∈ Z₂ := h1 ⟨_, rfl⟩
      funext k
      have := (Λ.eval_add_eq_zero_iff (hPh k) (x₀ - x) x).mpr fun j => this _ ⟨(j, k), rfl⟩
      rwa [sub_add_cancel] at this
  obtain ⟨y₀, hy₀, hy₀x⟩ := hex
  obtain ⟨k₁, hk₁⟩ := Function.ne_iff.mp hy₀
  obtain ⟨k₂, hk₂⟩ := Function.ne_iff.mp hy₀x
  obtain ⟨j, hj⟩ : ∃ j, eval (E.ι y₀).rep (Λ.pull j cx (P₀ k₂)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hk₂ ((Λ.eval_add_eq_zero_iff (hPh k₂) y₀ x).mpr h)
  refine ⟨P₀ k₁ * Λ.pull j cx (P₀ k₂), _,
    (hPh k₁).mul (Λ.isHomogeneous_pull j cx (hPh k₂)),
    ⟨y₀, by rw [map_mul]; exact mul_ne_zero hk₁ hj⟩, fun y hqy => ?_⟩
  rw [map_mul] at hqy
  refine ⟨Function.ne_iff.mpr ⟨k₁, left_ne_zero_of_mul hqy⟩, ?_⟩
  rw [add_comm]
  intro h0
  exact right_ne_zero_of_mul hqy ((Λ.eval_add_eq_zero_iff (hPh k₂) y x).mp (congrFun h0 k₂) j)

include hE hQ hHQ hKQ hsup hf hPa hPh he in
/-- **`P₀` represents `f` on `U`.** -/
theorem good_of_inU {x₀ : E.G} (hx₀ : IsGeneric E alg x₀) (hgood : Good f P₀ x₀)
    {x : E.G} (hx : InU P₀ x) : Good f P₀ x := by
  classical
  obtain ⟨q, d, hqh, hq0, hqU⟩ := exists_form_inU_add hQ hPh hgood.1 x
  have hs : (Set.range (E.ι x).rep).Countable := Set.countable_range _
  obtain ⟨y, hyg, hqy⟩ := exists_isGeneric_ne hE hQ hs hqh hq0
  obtain ⟨hyU, hyxU⟩ := hqU y hqy
  have hgyx : IsGeneric E alg (x + y) := by
    rw [add_comm]
    exact (hyg.add hQ (alg_le_fieldOf _) fun i => subset_fieldOf _ ⟨i, rfl⟩).mono
      (alg_le_fieldOf _)
  obtain ⟨h₁, -, hh₁⟩ := mem_H_of_inU hHc hHi hHQ hPa hPh hx₀ hgood hx
  have hadd := add_of_isGeneric hE hQ hHc hHi hKc hKi hHQ hKQ hsup hf hPa hPh he hx₀ hgood hx
    hyxU hh₁
  obtain ⟨_, hm⟩ := good_of_isGeneric hQ hHc hHi hKc hKi hHQ hKQ hsup hf hPa hPh hx₀ hgood hgyx
  have : h₁ = (f x : E.G) := by
    have h2 : E.ι (h₁ + (f y : E.G)) = E.ι ((f x : E.G) + (f y : E.G)) := by
      rw [← hadd, hm, map_add]
      rfl
    exact add_right_cancel (E.injective h2)
  refine ⟨hx, ?_⟩
  rw [← hh₁, this]

end Main

end

end SectionConjecture.Masser.S8b
