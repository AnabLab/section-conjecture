import SectionConjecture.Masser.S8.Poincare.Defs
import SectionConjecture.Masser.S0.Embedded
import OAI.NumberTheory.ShaFiniteness.Green.Galois

/-!
# S8b (v). Regularity of the Poincaré projections: the Galois action

Field automorphisms `g` of `ℂ` act on `ℙ^σ(ℂ)` coordinatewise. If `g` fixes `ℚ̄`, it maps
the zero loci of forms with algebraic coefficients to themselves and commutes with complete
systems of laws with algebraic coefficients. Hence, for `E` defined over `ℚ̄` and abelian
subvarieties `H, K` with `H + K = E` defined over `ℚ̄`, the projection `f (h + k) = n h`
commutes with `g` (`act_proj`). Since the fixed field of `Aut(ℂ / L)` is `L`, the ratios of
the coordinates of `f x` lie in the field generated over `ℚ̄` by those of `x`
(`ratios_proj_subset`).
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial OAI.NumberTheory.ShaFiniteness

namespace SectionConjecture.Masser.S8b

noncomputable section

/-! ## The action on vectors and points -/

section Action

variable {τ : Type}

/-- Evaluation commutes with a field automorphism fixing the coefficients. -/
theorem eval_map_of_fixed (g : ℂ ≃+* ℂ) {p : MvPolynomial τ ℂ}
    (hp : ∀ m, g (p.coeff m) = p.coeff m) (v : τ → ℂ) :
    eval (fun i => g (v i)) p = g (eval v p) := by
  rw [eval_eq, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, hp, map_prod]
  simp only [map_pow]

/-- An automorphism fixing `ℚ̄` fixes algebraic numbers. -/
theorem fixes_of_isAlgebraic {g : ℂ ≃+* ℂ} (hg : Fixes g alg) {a : ℂ}
    (ha : IsAlgebraic ℚ a) : g a = a :=
  hg a (mem_algebraicClosure_iff.mpr ha)

theorem comp_ne_zero (g : ℂ ≃+* ℂ) {v : τ → ℂ} (hv : v ≠ 0) : (fun i => g (v i)) ≠ 0 := by
  intro h
  apply hv
  funext i
  have := congrFun h i
  simpa using this

/-- The action of a field automorphism on projective space. -/
def act (g : ℂ ≃+* ℂ) (x : PS τ) : PS τ :=
  PS.mk (fun i => g (x.rep i)) (comp_ne_zero g x.rep_ne_zero)

theorem act_mk (g : ℂ ≃+* ℂ) {v : τ → ℂ} (hv : v ≠ 0) :
    act g (PS.mk v hv) = PS.mk (fun i => g (v i)) (comp_ne_zero g hv) := by
  obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul (x := PS.mk v hv) rfl
  unfold act
  rw [PS.mk_eq_mk_iff]
  refine ⟨Units.map g.toRingHom.toMonoidHom a, ?_⟩
  funext i
  simp only [Pi.smul_apply, ha, Units.smul_def, smul_eq_mul, map_mul]
  rfl

/-- The representative of `act g x` is a multiple of `g` applied to that of `x`. -/
theorem exists_rep_act (g : ℂ ≃+* ℂ) {x y : PS τ} (h : act g x = y) :
    ∃ a : ℂˣ, y.rep = a • fun i => g (x.rep i) :=
  PS.exists_rep_eq_smul h

/-- `g` fixes a point if and only if it fixes the ratios of its coordinates. -/
theorem act_eq_self_iff (g : ℂ ≃+* ℂ) (x : PS τ) :
    act g x = x ↔ ∀ r ∈ PS.ratios x, g r = r := by
  constructor
  · intro h
    rintro _ ⟨i, j, hj, rfl⟩
    obtain ⟨a, ha⟩ := exists_rep_act g h
    have hi := congrFun ha i
    have hj' := congrFun ha j
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hi hj'
    rw [map_div₀]
    conv_rhs => rw [hi, hj']
    rw [mul_div_mul_left _ _ a.ne_zero]
  · intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp x.rep_ne_zero
    have hgj : g (x.rep j) ≠ 0 := by simpa using hj
    conv_rhs => rw [← PS.mk_rep x]
    unfold act
    rw [PS.mk_eq_mk_iff]
    refine ⟨Units.mk0 (g (x.rep j) / x.rep j) (div_ne_zero hgj hj), ?_⟩
    funext i
    have hr := h _ ⟨i, j, hj, rfl⟩
    rw [map_div₀] at hr
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
    field_simp at hr ⊢
    rw [mul_comm, hr]
    ring

/-- Zero loci of homogeneous forms with fixed coefficients are stable. -/
theorem act_mem_zeroLocus (g : ℂ ≃+* ℂ) {S : Set (MvPolynomial τ ℂ)}
    (hS : ∀ p ∈ S, ∃ n, p.IsHomogeneous n) (hg : ∀ p ∈ S, ∀ m, g (p.coeff m) = p.coeff m)
    {x : PS τ} (hx : x ∈ PS.zeroLocus S) : act g x ∈ PS.zeroLocus S := by
  unfold act
  rw [PS.mk_mem_zeroLocus_iff hS]
  intro p hp
  rw [eval_map_of_fixed g (hg p hp), hx p hp, map_zero]

end Action

/-! ## Laws with algebraic coefficients -/

section Laws

variable {σ τ υ : Type} {X Y : Type}

/-- A complete system of laws with algebraic coefficients commutes with `g`. -/
theorem IsLocalLaw.act {ιX : X → PS τ} {ιY : Y → PS υ} {ιZ : X → Y → PS σ}
    (h : IsLocalLaw (fun a => IsAlgebraic ℚ a) ιX ιY ιZ) {g : ℂ ≃+* ℂ} (hg : Fixes g alg)
    {x x' : X} {y y' : Y} (hx : act g (ιX x) = ιX x') (hy : act g (ιY y) = ιY y') :
    act g (ιZ x y) = ιZ x' y' := by
  obtain ⟨J, _, a, b, F, hF, hhom, hex, hlaw⟩ := h
  obtain ⟨j, hj⟩ := hex x y
  obtain ⟨c, hc⟩ := exists_rep_act g hx
  obtain ⟨d, hd⟩ := exists_rep_act g hy
  have key : (fun i => eval (Sum.elim (ιX x').rep (ιY y').rep) (F j i)) =
      ((c : ℂ) ^ a * (d : ℂ) ^ b) •
        fun i => g (eval (Sum.elim (ιX x).rep (ιY y).rep) (F j i)) := by
    funext i
    rw [hc, hd, Units.smul_def, Units.smul_def, eval_sumElim_smul (hhom j i), Pi.smul_apply,
      smul_eq_mul, ← eval_map_of_fixed g (fun m => fixes_of_isAlgebraic hg (hF j i m))]
    have e : (Sum.elim (fun i => g ((ιX x).rep i)) fun i => g ((ιY y).rep i)) =
        fun k => g (Sum.elim (ιX x).rep (ιY y).rep k) := by
      funext k
      rcases k with k | k <;> rfl
    rw [e]
  have hcd : IsUnit ((c : ℂ) ^ a * (d : ℂ) ^ b) := (c.isUnit.pow a).mul (d.isUnit.pow b)
  have hne : (fun i => eval (Sum.elim (ιX x').rep (ιY y').rep) (F j i)) ≠ 0 := by
    rw [key]
    exact (smul_ne_zero_iff_right hcd.ne_zero).mpr (comp_ne_zero g hj)
  rw [← hlaw x y j hj, act_mk, ← hlaw x' y' j hne, eq_comm, PS.mk_eq_mk_iff]
  exact ⟨hcd.unit, by rw [key]; rfl⟩

/-- A complete system of maps with algebraic coefficients commutes with `g`. -/
theorem IsLocalMap.act {d : ℕ} {ιX : X → PS τ} {ιY : Y → PS σ} {φ : X → Y}
    (h : IsLocalMap (fun a => IsAlgebraic ℚ a) d ιX ιY φ) {g : ℂ ≃+* ℂ} (hg : Fixes g alg)
    {x x' : X} (hx : act g (ιX x) = ιX x') : act g (ιY (φ x)) = ιY (φ x') := by
  obtain ⟨J, _, F, hF, hhom, hex, hmap⟩ := h
  obtain ⟨j, hj⟩ := hex x
  obtain ⟨c, hc⟩ := exists_rep_act g hx
  have key : (fun i => eval (ιX x').rep (F j i)) =
      ((c : ℂ) ^ d) • fun i => g (eval (ιX x).rep (F j i)) := by
    funext i
    rw [hc, Units.smul_def, eval_smul_of_isHomogeneous (hhom j i), Pi.smul_apply, smul_eq_mul,
      ← eval_map_of_fixed g (fun m => fixes_of_isAlgebraic hg (hF j i m))]
  have hcd : IsUnit ((c : ℂ) ^ d) := c.isUnit.pow d
  have hne : (fun i => eval (ιX x').rep (F j i)) ≠ 0 := by
    rw [key]
    exact (smul_ne_zero_iff_right hcd.ne_zero).mpr (comp_ne_zero g hj)
  rw [← hmap x j hj, act_mk, ← hmap x' j hne, eq_comm, PS.mk_eq_mk_iff]
  exact ⟨hcd.unit, by rw [key]; rfl⟩

end Laws

/-! ## The action on an embedded group defined over `ℚ̄` -/

section Group

variable {σ : Type} [Fintype σ] (E : ProjGroup σ)

/-- The image of an abelian variety defined over `ℚ̄` is stable under `Aut(ℂ / ℚ̄)`. -/
theorem exists_act_eq (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar) {g : ℂ ≃+* ℂ}
    (hg : Fixes g alg) (x : E.G) : ∃ x', act g (E.ι x) = E.ι x' := by
  obtain ⟨⟨S, hSa, hSh, hS⟩, -⟩ := hQ
  have hcl : closure (Set.range E.ι) = Set.range E.ι := hE.closure_eq
  have hmem : E.ι x ∈ PS.zeroLocus (S : Set (MvPolynomial σ ℂ)) := by
    rw [← hS, hcl]
    exact ⟨x, rfl⟩
  have := act_mem_zeroLocus g hSh (fun p hp m => fixes_of_isAlgebraic hg (hSa p hp m)) hmem
  rw [← hS, hcl] at this
  obtain ⟨x', hx'⟩ := this
  exact ⟨x', hx'.symm⟩

/-- A subgroup with closed image, whose restriction is defined over `ℚ̄`, is stable. -/
theorem exists_act_eq_mem (B : AddSubgroup E.G) (hc : IsClosed (E.ι '' B))
    (hi : IsIrreducible (E.ι '' B)) (hQ : (E.restrict B hc hi).IsDefinedOverQbar)
    {g : ℂ ≃+* ℂ} (hg : Fixes g alg) {x : E.G} (hx : x ∈ B) :
    ∃ x' ∈ B, act g (E.ι x) = E.ι x' := by
  have hr : Set.range (E.restrict B hc hi).ι = E.ι '' B := by
    change Set.range (E.ι ∘ Subtype.val) = _
    rw [Set.range_comp, Subtype.range_coe]
  have hE' : (E.restrict B hc hi).IsAbelian := by
    rw [ProjGroup.IsAbelian, hr]
    exact hc
  obtain ⟨x', hx'⟩ := exists_act_eq (E.restrict B hc hi) hE' hQ hg ⟨x, hx⟩
  exact ⟨x'.1, x'.2, hx'⟩

variable {E}

theorem act_add (hQ : E.IsDefinedOverQbar) {g : ℂ ≃+* ℂ} (hg : Fixes g alg) {x x' y y' : E.G}
    (hx : act g (E.ι x) = E.ι x') (hy : act g (E.ι y) = E.ι y') :
    act g (E.ι (x + y)) = E.ι (x' + y') :=
  IsLocalLaw.act (ιZ := fun x y => E.ι (x + y)) hQ.2.2.1 hg hx hy

theorem act_nsmul (hQ : E.IsDefinedOverQbar) {g : ℂ ≃+* ℂ} (hg : Fixes g alg) {x x' : E.G}
    (hx : act g (E.ι x) = E.ι x') (n : ℕ) : act g (E.ι ((n + 1) • x)) = E.ι ((n + 1) • x') := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul _ (n + 1)]
    exact act_add hQ hg ih hx

/-- Two automorphisms with the same effect on the origin. -/
theorem act_zero (hQ : E.IsDefinedOverQbar) {g : ℂ ≃+* ℂ} (hg : Fixes g alg) :
    act g (E.ι 0) = E.ι 0 := by
  obtain ⟨v, hv, hva, hvx⟩ := hQ.2.1
  rw [← hvx, act_mk]
  congr 1
  funext i
  exact fixes_of_isAlgebraic hg (hva i)

theorem act_nsmul' (hQ : E.IsDefinedOverQbar) {g : ℂ ≃+* ℂ} (hg : Fixes g alg) {x x' : E.G}
    (hx : act g (E.ι x) = E.ι x') (n : ℕ) : act g (E.ι (n • x)) = E.ι (n • x') := by
  rcases n with _ | n
  · simpa using act_zero hQ hg
  · exact act_nsmul hQ hg hx n

end Group

/-! ## Equivariance and rationality of the projection -/

section Projection

variable {σ : Type} [Fintype σ] {E : ProjGroup σ} (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
  {H K : AddSubgroup E.G} (hHc : IsClosed (E.ι '' H)) (hHi : IsIrreducible (E.ι '' H))
  (hKc : IsClosed (E.ι '' K)) (hKi : IsIrreducible (E.ι '' K))
  (hHQ : (E.restrict H hHc hHi).IsDefinedOverQbar)
  (hKQ : (E.restrict K hKc hKi).IsDefinedOverQbar)
  (hsup : H ⊔ K = ⊤) {n : ℕ} {f : E.G →+ H}
  (hf : ∀ h ∈ H, ∀ k ∈ K, (f (h + k) : E.G) = n • h)

include hQ hHQ hKQ hsup hf in
/-- The projection commutes with automorphisms of `ℂ` fixing `ℚ̄`. -/
theorem act_proj {g : ℂ ≃+* ℂ} (hg : Fixes g alg) {x x' : E.G}
    (hx : act g (E.ι x) = E.ι x') : act g (E.ι (f x : E.G)) = E.ι (f x' : E.G) := by
  have hxm : x ∈ H ⊔ K := hsup.symm ▸ AddSubgroup.mem_top x
  obtain ⟨h, hh, k, hk, rfl⟩ := AddSubgroup.mem_sup.mp hxm
  obtain ⟨h', hh', ehh⟩ := exists_act_eq_mem E H hHc hHi hHQ hg hh
  obtain ⟨k', hk', ekk⟩ := exists_act_eq_mem E K hKc hKi hKQ hg hk
  have hsum : E.ι (h' + k') = E.ι x' := by
    rw [← act_add hQ hg ehh ekk, hx]
  rw [← E.injective hsum, hf h hh k hk, hf h' hh' k' hk']
  exact act_nsmul' hQ hg ehh n

include hQ hHQ hKQ hsup hf in
/-- The ratios of the coordinates of `f x` lie in the field generated over `ℚ̄` by those
of `x`. -/
theorem ratios_proj_subset (x : E.G) :
    PS.ratios (E.ι (f x : E.G)) ⊆
      IntermediateField.adjoin ℚ ((alg : Set ℂ) ∪ PS.ratios (E.ι x)) := by
  intro r hr
  refine mem_iff_fixed.mpr fun g hg => ?_
  have hga : Fixes g alg := fun z hz =>
    hg z (IntermediateField.subset_adjoin ℚ _ (Or.inl hz))
  have hgx : act g (E.ι x) = E.ι x := (act_eq_self_iff g _).mpr fun r hr =>
    hg r (IntermediateField.subset_adjoin ℚ _ (Or.inr hr))
  exact (act_eq_self_iff g _).mp (act_proj hQ hHc hHi hKc hKi hHQ hKQ hsup hf hga hgx) r hr

end Projection

end

end SectionConjecture.Masser.S8b
