import SectionConjecture.Masser.S7.Subgroups.Basic
import SectionConjecture.Masser.S7.Subgroups.Elimination
import SectionConjecture.Masser.S7.Philippon.Components

/-!
# Rigidity: no algebraic homomorphism from a subgroup of `A` onto an infinite subgroup of `𝔾_a`

We work in `ℙ¹ × ℙ^σ ⊆ ℙ^(Fin 2 × σ)` (Segre). For `W ⊆ ℙ^σ` let `ℙ¹ × W` be its Segre image
(`prodSet W`); it is closed if `W` is, irreducible if `W` is, and of dimension at most
`dim W + 1`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial

namespace SectionConjecture.Masser.Rig

noncomputable section

section Tens

variable {σ : Type}

/-- The tensor product `v ⊗ u`. -/
def tens (v : Fin 2 → ℂ) (u : σ → ℂ) : Fin 2 × σ → ℂ := fun k => v k.1 * u k.2

theorem tens_apply (v : Fin 2 → ℂ) (u : σ → ℂ) (k : Fin 2 × σ) :
    tens v u k = v k.1 * u k.2 := rfl

theorem tens_ne_zero {v : Fin 2 → ℂ} {u : σ → ℂ} (hv : v ≠ 0) (hu : u ≠ 0) :
    tens v u ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact fun h => mul_ne_zero hk hi (congrFun h (k, i))

theorem tens_smul (a b : ℂ) (v : Fin 2 → ℂ) (u : σ → ℂ) :
    tens (a • v) (b • u) = (a * b) • tens v u := by
  funext k
  simp only [tens, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Segre point `[v ⊗ u]`. -/
def pt (v : PS (Fin 2)) (x : PS σ) : PS (Fin 2 × σ) :=
  PS.mk (tens v.rep x.rep) (tens_ne_zero (PS.rep_ne_zero v) (PS.rep_ne_zero x))

theorem pt_mk {v : Fin 2 → ℂ} (hv : v ≠ 0) {u : σ → ℂ} (hu : u ≠ 0) :
    pt (PS.mk v hv) (PS.mk u hu) = PS.mk (tens v u) (tens_ne_zero hv hu) := by
  obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul (rfl : PS.mk v hv = PS.mk v hv)
  obtain ⟨b, hb⟩ := PS.exists_rep_eq_smul (rfl : PS.mk u hu = PS.mk u hu)
  unfold pt
  rw [PS.mk_eq_mk_iff]
  refine ⟨a * b, ?_⟩
  simp only [ha, hb, Units.smul_def, tens_smul, Units.val_mul]

theorem exists_rep_pt (v : PS (Fin 2)) (x : PS σ) :
    ∃ c : ℂˣ, (pt v x).rep = c • tens v.rep x.rep :=
  PS.exists_rep_eq_smul rfl

/-- The point at infinity `[0 : 1]` of `ℙ¹`. -/
def infty : PS (Fin 2) := PS.mk (![0, 1] : Fin 2 → ℂ) fun h => by
  have := congrFun h (1 : Fin 2)
  simp at this

/-- The finite point `[1 : z]` of `ℙ¹`. -/
def fin (z : ℂ) : PS (Fin 2) := PS.mk (![1, z] : Fin 2 → ℂ) fun h => by
  have := congrFun h (0 : Fin 2)
  simp at this

theorem rep_zero_eq_zero_iff (v : PS (Fin 2)) : v.rep 0 = 0 ↔ v = infty := by
  constructor
  · intro h0
    have h1 : v.rep 1 ≠ 0 := by
      intro h1
      apply PS.rep_ne_zero v
      funext k
      fin_cases k
      · exact h0
      · exact h1
    conv_lhs => rw [← PS.mk_rep v]
    unfold infty
    rw [PS.mk_eq_mk_iff]
    refine ⟨Units.mk0 _ h1, ?_⟩
    funext k
    fin_cases k <;> simp [h0]
  · rintro rfl
    obtain ⟨c, hc⟩ := PS.exists_rep_eq_smul (x := infty) rfl
    rw [hc]
    simp

theorem eq_infty_or_fin (v : PS (Fin 2)) : v = infty ∨ ∃ z, v = fin z := by
  by_cases h0 : v.rep 0 = 0
  · exact Or.inl ((rep_zero_eq_zero_iff v).mp h0)
  · refine Or.inr ⟨v.rep 1 / v.rep 0, ?_⟩
    conv_lhs => rw [← PS.mk_rep v]
    unfold fin
    rw [PS.mk_eq_mk_iff]
    refine ⟨Units.mk0 _ h0, ?_⟩
    funext k
    fin_cases k
    · simp
    · simp [mul_div_cancel₀ _ h0]

theorem fin_ne_infty (z : ℂ) : fin z ≠ infty := by
  intro h
  rw [← rep_zero_eq_zero_iff] at h
  obtain ⟨c, hc⟩ := PS.exists_rep_eq_smul (x := fin z) rfl
  rw [hc] at h
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Units.smul_def, smul_eq_mul, mul_one] at h
  exact c.ne_zero h

theorem fin_injective : Function.Injective fin := by
  intro z w h
  unfold fin at h
  obtain ⟨c, hc⟩ := (PS.mk_eq_mk_iff _ _).mp h
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  rw [h0, one_mul] at h1
  exact h1.symm

end Tens

/-! ### Continuity -/

theorem mk_congr {α : Type} {v w : α → ℂ} (h : v = w) (hv : v ≠ 0) (hw : w ≠ 0) :
    PS.mk v hv = PS.mk w hw := by
  subst h
  rfl

theorem continuous_of_linear {α β : Type} (g : β → MvPolynomial α ℂ)
    (hg : ∀ k, (g k).IsHomogeneous 1) (F : PS α → PS β)
    (hF : ∀ x, ∃ h, F x = PS.mk (fun k => eval x.rep (g k)) h) : Continuous F := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨p, n, hp, rfl⟩
  have hq := hp.eval₂ C g (fun r => isHomogeneous_C α r) hg
  convert PS.isOpen_setOf_eval_ne_zero hq using 1
  ext x
  obtain ⟨h, hx⟩ := hF x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [hx, ProjGroup.eval_rep_mk_ne_zero_iff hp, ProjGroup.eval_eval₂_C]

variable {σ : Type}

theorem continuous_pt_right (v : PS (Fin 2)) : Continuous (pt (σ := σ) v) := by
  refine continuous_of_linear (α := σ) (β := Fin 2 × σ)
    (fun k => (C (v.rep k.1) * X k.2 : MvPolynomial σ ℂ))
    (fun k => (isHomogeneous_X ℂ k.2).C_mul _) (pt v) fun x => ?_
  have h : (fun k : Fin 2 × σ => eval x.rep (C (v.rep k.1) * X k.2)) = tens v.rep x.rep := by
    funext k
    rw [eval_mul, eval_C, eval_X, tens_apply]
  exact ⟨h ▸ tens_ne_zero (PS.rep_ne_zero v) (PS.rep_ne_zero x), mk_congr h.symm _ _⟩

theorem continuous_pt_left (x : PS σ) : Continuous fun v : PS (Fin 2) => pt v x := by
  refine continuous_of_linear (α := Fin 2) (β := Fin 2 × σ)
    (fun k => (C (x.rep k.2) * X k.1 : MvPolynomial (Fin 2) ℂ))
    (fun k => (isHomogeneous_X ℂ k.1).C_mul _) (fun v => pt v x) fun v => ?_
  have h : (fun k : Fin 2 × σ => eval v.rep (C (x.rep k.2) * X k.1)) = tens v.rep x.rep := by
    funext k
    rw [eval_mul, eval_C, eval_X, tens_apply, mul_comm]
  exact ⟨h ▸ tens_ne_zero (PS.rep_ne_zero v) (PS.rep_ne_zero x), mk_congr h.symm _ _⟩

/-! ### The binary forms -/

theorem eval_aeval_poly {α : Type} (g : α → Polynomial ℂ) (p : MvPolynomial α ℂ) (z : ℂ) :
    (aeval g p).eval z = eval (fun i => (g i).eval z) p := by
  rw [aeval_def]
  show Polynomial.evalRingHom z (eval₂ (algebraMap ℂ (Polynomial ℂ)) g p) = _
  rw [eval₂_comp_left]
  congr 1
  ext r
  simp

theorem evals_one_X (z : ℂ) :
    (fun i => ((![Polynomial.C 1, Polynomial.X] : Fin 2 → Polynomial ℂ) i).eval z) = ![1, z] := by
  funext i
  fin_cases i <;> simp

theorem evals_X_one (t : ℂ) :
    (fun i => ((![Polynomial.X, Polynomial.C 1] : Fin 2 → Polynomial ℂ) i).eval t) = ![t, 1] := by
  funext i
  fin_cases i <;> simp

/-- A binary form vanishing at infinitely many points `(1, z)` vanishes. -/
theorem eval_eq_zero_of_infinite {p : MvPolynomial (Fin 2) ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    (h : {z : ℂ | eval ![1, z] p = 0}.Infinite) (v : Fin 2 → ℂ) : eval v p = 0 := by
  have h1 : aeval (![Polynomial.C 1, Polynomial.X] : Fin 2 → Polynomial ℂ) p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (h.mono fun z hz => ?_)
    simp only [Polynomial.IsRoot, eval_aeval_poly, evals_one_X]
    exact hz
  have hfin : ∀ z : ℂ, eval ![1, z] p = 0 := by
    intro z
    have := congrArg (Polynomial.eval z) h1
    rwa [eval_aeval_poly, Polynomial.eval_zero, evals_one_X] at this
  have hv : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → eval v p = 0 := by
    intro v hv0
    have : v = v 0 • ![1, v 1 / v 0] := by
      funext i
      fin_cases i
      · simp
      · simp [mul_div_cancel₀ _ hv0]
    rw [this, eval_smul_of_isHomogeneous hp, hfin, mul_zero]
  by_cases hv0 : v 0 = 0
  · have h2 : aeval (![Polynomial.X, Polynomial.C 1] : Fin 2 → Polynomial ℂ) p = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _
        ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => ?_)
      simp only [Polynomial.IsRoot, eval_aeval_poly, evals_X_one]
      refine hv _ ?_
      simpa using ht
    have := congrArg (Polynomial.eval 0) h2
    rw [eval_aeval_poly, Polynomial.eval_zero, evals_X_one] at this
    have hv' : v = v 1 • ![0, 1] := by
      funext i
      fin_cases i <;> simp [hv0]
    rw [hv', eval_smul_of_isHomogeneous hp, this, mul_zero]
  · exact hv v hv0

/-- A closed subset of `ℙ¹` containing infinitely many finite points is everything. -/
theorem eq_univ_of_infinite {Z : Set (PS (Fin 2))} (hZ : IsClosed Z)
    (h : {z : ℂ | fin z ∈ Z}.Infinite) : Z = Set.univ := by
  obtain ⟨S, hS, rfl⟩ := PS.isClosed_iff.mp hZ
  refine Set.eq_univ_of_forall fun v p hpS => ?_
  obtain ⟨n, hn⟩ := hS p hpS
  refine eval_eq_zero_of_infinite hn (h.mono fun z hz => ?_) _
  exact (PS.eval_mk_rep_eq_zero_iff hn _).mp (hz p hpS)

theorem isIrreducible_univ : IsIrreducible (Set.univ : Set (PS (Fin 2))) := by
  refine ⟨⟨infty, trivial⟩, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro Z₁ Z₂ h₁ h₂ h
  by_contra hcon
  push Not at hcon
  have hfin : ∀ {Z : Set (PS (Fin 2))}, IsClosed Z → ¬Set.univ ⊆ Z →
      {z : ℂ | fin z ∈ Z}.Finite := fun hZ hne => by
    by_contra hinf
    exact hne (eq_univ_of_infinite hZ hinf).symm.subset
  have : (Set.univ : Set ℂ) ⊆ {z | fin z ∈ Z₁} ∪ {z | fin z ∈ Z₂} :=
    fun z _ => h (Set.mem_univ (fin z))
  exact Set.infinite_univ ((Set.Finite.union (hfin h₁ hcon.1) (hfin h₂ hcon.2)).subset this)

/-! ### The product `ℙ¹ × W` -/

section Prod

variable {σ : Type}

/-- The Segre image of `ℙ¹ × W`. -/
def prodSet (W : Set (PS σ)) : Set (PS (Fin 2 × σ)) := {P | ∃ v, ∃ x ∈ W, pt v x = P}

theorem pt_mem_prodSet {W : Set (PS σ)} (v : PS (Fin 2)) {x : PS σ} (hx : x ∈ W) :
    pt v x ∈ prodSet W := ⟨v, x, hx, rfl⟩

theorem prodSet_mono {W W' : Set (PS σ)} (h : W ⊆ W') : prodSet W ⊆ prodSet W' := by
  rintro _ ⟨v, x, hx, rfl⟩
  exact ⟨v, x, h hx, rfl⟩

theorem exists_pt_of_mem_rankOne {P : PS (Fin 2 × σ)} (hP : P ∈ ProjGroup.rankOne) :
    ∃ v x, pt v x = P := by
  by_cases h0 : (fun i => P.rep (0, i)) = 0
  · have h1 : (fun i => P.rep (1, i)) ≠ 0 := by
      intro h1
      apply PS.rep_ne_zero P
      funext k
      rcases k with ⟨k, i⟩
      fin_cases k
      · exact congrFun h0 i
      · exact congrFun h1 i
    refine ⟨infty, PS.mk _ h1, ?_⟩
    unfold infty
    rw [pt_mk]
    conv_rhs => rw [← PS.mk_rep P]
    refine mk_congr ?_ _ _
    funext k
    rcases k with ⟨k, i⟩
    fin_cases k
    · simp [tens, show P.rep (0, i) = 0 from congrFun h0 i]
    · simp [tens]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h0
    simp only [Pi.zero_apply] at hi₀
    refine ⟨fin (P.rep (1, i₀) / P.rep (0, i₀)), PS.mk _ h0, ?_⟩
    unfold fin
    rw [pt_mk]
    conv_rhs => rw [← PS.mk_rep P]
    refine mk_congr ?_ _ _
    funext k
    rcases k with ⟨k, i⟩
    fin_cases k
    · simp [tens]
    · simp only [tens, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [div_mul_eq_mul_div, div_eq_iff hi₀]
      linear_combination -(hP i₀ i)

theorem eval_rename_pt (v : PS (Fin 2)) (x : PS σ) : ∃ c : ℂˣ, ∀ (k : Fin 2)
    (q : MvPolynomial σ ℂ) (n : ℕ), q.IsHomogeneous n →
      eval (pt v x).rep (rename (fun i => (k, i)) q) = ((c : ℂ) * v.rep k) ^ n * eval x.rep q := by
  obtain ⟨c, hc⟩ := exists_rep_pt v x
  refine ⟨c, fun k q n hq => ?_⟩
  have : (pt v x).rep ∘ (fun i => (k, i)) = ((c : ℂ) * v.rep k) • x.rep := by
    funext i
    simp [hc, tens, Units.smul_def, mul_assoc]
  rw [eval_rename, this, eval_smul_of_isHomogeneous hq]

theorem isClosed_prodSet {W : Set (PS σ)} (hW : IsClosed W) : IsClosed (prodSet W) := by
  obtain ⟨Q, hQ, rfl⟩ := PS.isClosed_iff.mp hW
  have : prodSet (PS.zeroLocus Q) = ProjGroup.rankOne ∩ ⋂ k : Fin 2, ⋂ q ∈ Q,
      {P : PS (Fin 2 × σ) | eval P.rep (rename (fun i => (k, i)) q) = 0} := by
    ext P
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, x, hx, rfl⟩
      obtain ⟨c, hc⟩ := eval_rename_pt v x
      refine ⟨fun i j => ?_, fun k q hq => ?_⟩
      · obtain ⟨c', hc'⟩ := exists_rep_pt v x
        simp only [hc', Pi.smul_apply, tens, Units.smul_def, smul_eq_mul]
        ring
      · obtain ⟨n, hn⟩ := hQ q hq
        rw [hc k q n hn, hx q hq, mul_zero]
    · rintro ⟨hr, hq⟩
      obtain ⟨v, x, rfl⟩ := exists_pt_of_mem_rankOne hr
      refine ⟨v, x, fun q hqQ => ?_, rfl⟩
      obtain ⟨c, hc⟩ := eval_rename_pt v x
      obtain ⟨n, hn⟩ := hQ q hqQ
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (PS.rep_ne_zero v)
      have := hq k q hqQ
      rw [hc k q n hn] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (mul_ne_zero c.ne_zero hk))
  rw [this]
  refine ProjGroup.isClosed_rankOne.inter (isClosed_iInter fun k => isClosed_biInter fun q hq => ?_)
  obtain ⟨n, hn⟩ := hQ q hq
  exact PS.isClosed_setOf_eval_eq_zero (hn.rename_isHomogeneous)

theorem isIrreducible_prodSet {W : Set (PS σ)} (hW : IsIrreducible W) :
    IsIrreducible (prodSet W) := by
  obtain ⟨x₀, hx₀⟩ := hW.nonempty
  refine ⟨⟨_, pt_mem_prodSet infty hx₀⟩,
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun Z₁ Z₂ h₁ h₂ h => ?_⟩
  have hline : ∀ x ∈ W, (∀ v, pt v x ∈ Z₁) ∨ ∀ v, pt v x ∈ Z₂ := by
    intro x hx
    have hirr : IsIrreducible (Set.range fun v : PS (Fin 2) => pt v x) := by
      rw [← Set.image_univ]
      exact isIrreducible_univ.image _ (continuous_pt_left x).continuousOn
    have hsub : (Set.range fun v : PS (Fin 2) => pt v x) ⊆ Z₁ ∪ Z₂ := by
      rintro _ ⟨v, rfl⟩
      exact h (pt_mem_prodSet v hx)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr.2 Z₁ Z₂ h₁ h₂ hsub with h' | h'
    · exact Or.inl fun v => h' ⟨v, rfl⟩
    · exact Or.inr fun v => h' ⟨v, rfl⟩
  have hc : ∀ {Z : Set (PS (Fin 2 × σ))}, IsClosed Z → IsClosed {x : PS σ | ∀ v, pt v x ∈ Z} :=
    fun {Z} hZ => by
      have : {x : PS σ | ∀ v, pt v x ∈ Z} = ⋂ v, pt v ⁻¹' Z := by
        ext x
        simp
      rw [this]
      exact isClosed_iInter fun v => hZ.preimage (continuous_pt_right v)
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hW.2 _ _ (hc h₁) (hc h₂)
      (fun x hx => hline x hx) with h' | h'
  · left
    rintro _ ⟨v, x, hx, rfl⟩
    exact h' hx v
  · right
    rintro _ ⟨v, x, hx, rfl⟩
    exact h' hx v

variable [Fintype σ]

/-- The points of `ℙ¹` used to test vanishing on `ℙ¹ × {x}` in degree `ν`. -/
def testPt (ν : ℕ) (m : Fin (ν + 2)) : Fin 2 → ℂ :=
  if (m : ℕ) ≤ ν then ![1, (m : ℂ)] else ![0, 1]

/-- Pullback along `u ↦ c ⊗ u`. -/
def pullAt (c : Fin 2 → ℂ) : MvPolynomial (Fin 2 × σ) ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun k => C (c k.1) * X k.2

omit [Fintype σ] in
theorem eval_pullAt (c : Fin 2 → ℂ) (p : MvPolynomial (Fin 2 × σ) ℂ) (u : σ → ℂ) :
    eval u (pullAt c p) = eval (tens c u) p := by
  have : (fun k : Fin 2 × σ => eval u (C (c k.1) * X k.2)) = tens c u := by
    funext k
    simp [tens]
  rw [pullAt, aeval_def, MvPolynomial.algebraMap_eq, ProjGroup.eval_eval₂_C, this]

omit [Fintype σ] in
theorem isHomogeneous_pullAt (c : Fin 2 → ℂ) {p : MvPolynomial (Fin 2 × σ) ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) : (pullAt c p).IsHomogeneous n := by
  rw [pullAt, aeval_def, MvPolynomial.algebraMap_eq]
  simpa using hp.eval₂ C _ (fun r => isHomogeneous_C σ r)
    fun k => (isHomogeneous_X ℂ k.2).C_mul (c k.1)

omit [Fintype σ] in
/-- A form of degree `ν` vanishing at the `ν + 2` test points of `ℙ¹ × {u}` vanishes on
`ℙ¹ × {u}`. -/
theorem eval_tens_eq_zero {ν : ℕ} {p : MvPolynomial (Fin 2 × σ) ℂ} (hp : p.IsHomogeneous ν)
    (u : σ → ℂ) (h : ∀ m, eval (tens (testPt ν m) u) p = 0) (w : Fin 2 → ℂ) :
    eval (tens w u) p = 0 := by
  have hseg : ∀ z : ℂ, ProjGroup.segre z u = tens ![1, z] u := by
    intro z
    funext k
    rcases k with ⟨k, i⟩
    fin_cases k <;> simp [ProjGroup.segre, tens]
  have hpoly : aeval (ProjGroup.lineG u) p = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun m : Fin (ν + 1) => ((m : ℕ) : ℂ))
      (fun a b hab => Fin.ext (Nat.cast_injective (R := ℂ) hab)) (fun m => ?_) ?_
    · rw [ProjGroup.eval_aeval_lineG, hseg]
      have := h ⟨m, by omega⟩
      simp only [testPt, show (m : ℕ) ≤ ν from Nat.lt_succ_iff.mp m.2, ↓reduceIte] at this
      exact this
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (ProjGroup.natDegree_aeval_lineG_le u hp)
  have hfin : ∀ z : ℂ, eval (tens ![1, z] u) p = 0 := by
    intro z
    have := congrArg (Polynomial.eval z) hpoly
    rwa [ProjGroup.eval_aeval_lineG, Polynomial.eval_zero, hseg] at this
  have hsm : ∀ (a : ℂ) (w : Fin 2 → ℂ), tens (a • w) u = a • tens w u := by
    intro a w
    funext k
    simp [tens, mul_assoc]
  by_cases hw0 : w 0 = 0
  · have hw : w = w 1 • ![0, 1] := by
      funext i
      fin_cases i <;> simp [hw0]
    have := h ⟨ν + 1, by omega⟩
    simp only [testPt, show ¬(ν + 1 ≤ ν) by omega, ↓reduceIte] at this
    rw [hw, hsm, eval_smul_of_isHomogeneous hp, this, mul_zero]
  · have hw : w = w 0 • ![1, w 1 / w 0] := by
      funext i
      fin_cases i
      · simp
      · simp [mul_div_cancel₀ _ hw0]
    rw [hw, hsm, eval_smul_of_isHomogeneous hp, hfin, mul_zero]

theorem hilbertFn_prodSet_le (W : Set (PS σ)) (ν : ℕ) :
    PS.hilbertFn (prodSet W) ν ≤ (ν + 2) * PS.hilbertFn W ν := by
  let f : homogeneousSubmodule (Fin 2 × σ) ℂ ν →ₗ[ℂ]
      (Fin (ν + 2) → homogeneousSubmodule σ ℂ ν ⧸ PS.vanishing W ν) :=
    LinearMap.pi fun m => (PS.vanishing W ν).mkQ ∘ₗ
      ((pullAt (testPt ν m)).toLinearMap.restrict
        (p := homogeneousSubmodule (Fin 2 × σ) ℂ ν) (q := homogeneousSubmodule σ ℂ ν)
        fun q hq => (mem_homogeneousSubmodule _ _).mpr
          (isHomogeneous_pullAt _ ((mem_homogeneousSubmodule _ _).mp hq)))
  have hker : LinearMap.ker f ≤ PS.vanishing (prodSet W) ν := by
    intro p hp
    rw [LinearMap.mem_ker] at hp
    rw [PS.mem_vanishing]
    have hp' : (p : MvPolynomial (Fin 2 × σ) ℂ).IsHomogeneous ν :=
      (mem_homogeneousSubmodule _ _).mp p.2
    rintro _ ⟨v, x, hx, rfl⟩
    obtain ⟨c, hc⟩ := exists_rep_pt v x
    rw [hc, Units.smul_def, eval_smul_of_isHomogeneous hp']
    refine mul_eq_zero_of_right _ (eval_tens_eq_zero hp' _ (fun m => ?_) _)
    have := congrFun hp m
    simp only [f, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at this
    have := PS.mem_vanishing.mp this x hx
    change eval x.rep (pullAt (testPt ν m) p) = 0 at this
    rwa [eval_pullAt] at this
  have := S7b.hilbertFn_le_of_ker_le f hker
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_fin] at this

theorem dim_prodSet_le (W : Set (PS σ)) : PS.dim (prodSet W) ≤ PS.dim W + 1 := by
  obtain ⟨C, hC0, hC⟩ := S7b.exists_bound W
  refine S7b.dim_le_of_bound (C := 2 * C) fun ν => ?_
  have h1 := hilbertFn_prodSet_le W ν
  have h2 := hC ν
  have hν : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
  calc (PS.hilbertFn (prodSet W) ν : ℝ) ≤ ((ν : ℝ) + 2) * PS.hilbertFn W ν := by
        exact_mod_cast h1
    _ ≤ ((ν : ℝ) + 2) * (C * ((ν : ℝ) + 1) ^ PS.dim W) := by gcongr
    _ ≤ 2 * ((ν : ℝ) + 1) * (C * ((ν : ℝ) + 1) ^ PS.dim W) := by
        gcongr
        linarith
    _ = 2 * C * ((ν : ℝ) + 1) ^ (PS.dim W + 1) := by ring

end Prod

/-! ### Points at infinity -/

section Infty

variable {σ : Type}

/-- The points of `ℙ¹ × ℙ^σ` over `∞`. -/
def Zinf : Set (PS (Fin 2 × σ)) := {P | ∀ i, P.rep (0, i) = 0}

theorem isClosed_Zinf : IsClosed (Zinf (σ := σ)) := by
  have : Zinf (σ := σ) = ⋂ i, {P : PS (Fin 2 × σ) | eval P.rep (X (0, i)) = 0} := by
    ext P
    simp [Zinf]
  rw [this]
  exact isClosed_iInter fun i => PS.isClosed_setOf_eval_eq_zero (isHomogeneous_X ℂ _)

theorem pt_mem_Zinf_iff (v : PS (Fin 2)) (x : PS σ) : pt v x ∈ Zinf ↔ v = infty := by
  rw [← rep_zero_eq_zero_iff]
  obtain ⟨c, hc⟩ := exists_rep_pt v x
  simp only [Zinf, Set.mem_ofPred_eq, hc, Pi.smul_apply, tens, Units.smul_def, smul_eq_mul]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (PS.rep_ne_zero x)
    rcases mul_eq_zero.mp (h i) with h' | h'
    · exact absurd h' c.ne_zero
    · exact (mul_eq_zero.mp h').resolve_right hi
  · intro h i
    rw [h, zero_mul, mul_zero]

theorem infty_rep_one_ne_zero : infty.rep 1 ≠ 0 := by
  intro h1
  have h0 := (rep_zero_eq_zero_iff infty).mpr rfl
  exact PS.rep_ne_zero infty (by funext k; fin_cases k; exacts [h0, h1])

variable [Fintype σ]

/-- The embedding at infinity `x ↦ (∞, x)` does not lower the Hilbert function. -/
theorem hilbertFn_le_image_infty (T : Set (PS σ)) (ν : ℕ) :
    PS.hilbertFn T ν ≤ PS.hilbertFn (pt infty '' T) ν := by
  let f : homogeneousSubmodule σ ℂ ν →ₗ[ℂ]
      (homogeneousSubmodule (Fin 2 × σ) ℂ ν ⧸ PS.vanishing (pt infty '' T) ν) :=
    (PS.vanishing (pt infty '' T) ν).mkQ ∘ₗ
      ((rename fun i : σ => ((1 : Fin 2), i)).toLinearMap.restrict
        (p := homogeneousSubmodule σ ℂ ν) (q := homogeneousSubmodule (Fin 2 × σ) ℂ ν)
        fun q hq => (mem_homogeneousSubmodule _ _).mpr
          (((mem_homogeneousSubmodule _ _).mp hq).rename_isHomogeneous))
  have hker : LinearMap.ker f ≤ PS.vanishing T ν := by
    intro q hq
    rw [LinearMap.mem_ker] at hq
    simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hq
    rw [PS.mem_vanishing] at hq ⊢
    intro x hx
    have := hq _ ⟨x, hx, rfl⟩
    change eval (pt infty x).rep (rename (fun i : σ => ((1 : Fin 2), i)) q.1) = 0 at this
    obtain ⟨c, hc⟩ := eval_rename_pt infty x
    rw [hc 1 q.1 ν ((mem_homogeneousSubmodule _ _).mp q.2)] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ (mul_ne_zero c.ne_zero infty_rep_one_ne_zero))
  exact S7b.hilbertFn_le_of_ker_le f hker

theorem dim_le_image_infty (T : Set (PS σ)) : PS.dim T ≤ PS.dim (pt infty '' T) := by
  obtain ⟨C, -, hC⟩ := S7b.exists_bound (pt infty '' T)
  exact S7b.dim_le_of_bound fun ν =>
    (Nat.cast_le.mpr (hilbertFn_le_image_infty T ν)).trans (hC ν)

end Infty

/-! ### Translations of `ℙ¹ × E` -/

section Translate

variable {σ : Type} [Fintype σ] (E : ProjGroup σ)

theorem gaProdι_eq_pt (z : ℂ) (x : E.G) : E.gaProdι (z, x) = pt (fin z) (E.ι x) := by
  rw [ProjGroup.gaProdι_eq_mk]
  conv_rhs => rw [← PS.mk_rep (E.ι x)]
  unfold fin
  rw [pt_mk]
  refine mk_congr ?_ _ _
  funext k
  rcases k with ⟨k, i⟩
  fin_cases k <;> simp [ProjGroup.segre, tens]

/-- `(s, z) ↦ (s, z + w s)`. -/
def lam (w : ℂ) (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![v 0, v 1 + w * v 0]

/-- The coordinates of `(s, z + w s)` in the column `i₁`. -/
def lamP (w : ℂ) (k : Fin 2) (i₁ : σ) : MvPolynomial (Fin 2 × σ) ℂ :=
  if k = 0 then X (0, i₁) else X (1, i₁) + C w * X (0, i₁)

/-- Translation by `(w, b)` of `ℙ¹ × E` in Segre coordinates, through the law `j` and the
chart `(k₁, i₁)`. -/
def transP (w : ℂ) (b : E.G) (j : (S7b.lawData E).J) (k₁ : Fin 2) (i₁ : σ)
    (kl : Fin 2 × σ) : MvPolynomial (Fin 2 × σ) ℂ :=
  lamP w kl.1 i₁ * rename (fun i => (k₁, i)) ((S7b.lawData E).spec j b kl.2)

theorem isHomogeneous_transP (w : ℂ) (b : E.G) (j : (S7b.lawData E).J) (k₁ : Fin 2) (i₁ : σ)
    (kl : Fin 2 × σ) : (transP E w b j k₁ i₁ kl).IsHomogeneous (1 + (S7b.lawData E).a) := by
  refine IsHomogeneous.mul ?_ ((S7b.lawData E).isHomogeneous_spec j b kl.2).rename_isHomogeneous
  unfold lamP
  split_ifs
  · exact isHomogeneous_X ℂ _
  · exact (isHomogeneous_X ℂ _).add ((isHomogeneous_X ℂ _).C_mul _)

theorem eval_transP (w : ℂ) (b : E.G) (j : (S7b.lawData E).J) (k₁ : Fin 2) (i₁ : σ)
    (v : Fin 2 → ℂ) (u : σ → ℂ) (kl : Fin 2 × σ) :
    eval (tens v u) (transP E w b j k₁ i₁ kl) = (u i₁ * v k₁ ^ (S7b.lawData E).a) *
      tens (lam w v) (fun l => eval (Sum.elim u (E.ι b).rep) ((S7b.lawData E).F j l)) kl := by
  rcases kl with ⟨k, l⟩
  have hr : (tens v u ∘ fun i => (k₁, i)) = v k₁ • u := by
    funext i
    rfl
  simp only [transP, eval_mul, eval_rename, hr,
    eval_smul_of_isHomogeneous ((S7b.lawData E).isHomogeneous_spec j b l),
    (S7b.lawData E).eval_spec]
  fin_cases k
  · simp [lamP, lam, tens]
    ring
  · simp [lamP, lam, tens]
    ring

theorem eval_bind_transP (w : ℂ) (b : E.G) (j : (S7b.lawData E).J) (k₁ : Fin 2) (i₁ : σ)
    (v : PS (Fin 2)) (x : E.G) {q : MvPolynomial (Fin 2 × σ) ℂ} {d : ℕ}
    (hq : q.IsHomogeneous d) : ∃ c : ℂˣ, eval (pt v (E.ι x)).rep (bind₁ (transP E w b j k₁ i₁) q) =
      ((c : ℂ) ^ (1 + (S7b.lawData E).a) * ((E.ι x).rep i₁ * v.rep k₁ ^ (S7b.lawData E).a)) ^ d *
        eval (tens (lam w v.rep)
          (fun l => eval (Sum.elim (E.ι x).rep (E.ι b).rep) ((S7b.lawData E).F j l))) q := by
  obtain ⟨c, hc⟩ := exists_rep_pt v (E.ι x)
  refine ⟨c, ?_⟩
  rw [← aeval_eq_eval, aeval_bind₁]
  simp only [aeval_eq_eval]
  have : (fun kl => eval (pt v (E.ι x)).rep (transP E w b j k₁ i₁ kl)) =
      ((c : ℂ) ^ (1 + (S7b.lawData E).a) * ((E.ι x).rep i₁ * v.rep k₁ ^ (S7b.lawData E).a)) •
        tens (lam w v.rep)
          (fun l => eval (Sum.elim (E.ι x).rep (E.ι b).rep) ((S7b.lawData E).F j l)) := by
    funext kl
    rw [hc, Units.smul_def, eval_smul_of_isHomogeneous (isHomogeneous_transP E w b j k₁ i₁ kl),
      eval_transP]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, eval_smul_of_isHomogeneous hq]

theorem lam_fin (w z : ℂ) : ∃ h, PS.mk (lam w (fin z).rep) h = fin (z + w) := by
  obtain ⟨c, hc⟩ := PS.exists_rep_eq_smul (x := fin z) rfl
  have hl : lam w (fin z).rep = (c : ℂ) • ![1, z + w] := by
    rw [hc]
    funext k
    fin_cases k <;> simp [lam, Units.smul_def]
    ring
  have hne : lam w (fin z).rep ≠ 0 := by
    rw [hl]
    exact smul_ne_zero c.ne_zero fun h => by simpa using congrFun h 0
  exact ⟨hne, (PS.mk_eq_mk_iff _ _).mpr ⟨c, hl.symm⟩⟩

/-- `Y = closure (ℂ × H)` is stable under translations by `H` at infinity. -/
theorem pt_infty_add_mem {H : AddSubgroup (ℂ × E.G)} {Y : Set (PS (Fin 2 × σ))}
    (hY : Y = closure (E.gaProdι '' H)) {w : ℂ} {b : E.G} (hwb : (w, b) ∈ H) {a : E.G}
    (ha : pt infty (E.ι a) ∈ Y) : pt infty (E.ι (a + b)) ∈ Y := by
  set L := S7b.lawData E
  have hYc : IsClosed Y := hY ▸ isClosed_closure
  obtain ⟨R, hR, hYR⟩ := PS.isClosed_iff.mp hYc
  have hR0 : ∀ q ∈ R, ∀ d, q.IsHomogeneous d → d = 0 → q = 0 := by
    intro q hq d hd hd0
    subst hd0
    obtain ⟨c, rfl⟩ : ∃ c, q = C c :=
      ⟨q.coeff 0, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd.totalDegree_le)⟩
    have := (hYR ▸ ha) (C c) hq
    rw [eval_C] at this
    rw [this, map_zero]
  have h00 : ∀ {q : MvPolynomial (Fin 2 × σ) ℂ} {d : ℕ}, q.IsHomogeneous d → 0 < d →
      eval 0 q = 0 := fun {q} {d} hq hd => by
    have := eval_smul_of_isHomogeneous hq (0 : ℂ) (0 : Fin 2 × σ → ℂ)
    simpa [zero_pow hd.ne'] using this
  set Cz := PS.zeroLocus {p | ∃ q ∈ R, ∃ j k₁ i₁, p = bind₁ (transP E w b j k₁ i₁) q}
  have hCz : IsClosed Cz := by
    refine PS.isClosed_zeroLocus fun p hp => ?_
    obtain ⟨q, hq, j, k₁, i₁, rfl⟩ := hp
    obtain ⟨d, hd⟩ := hR q hq
    rw [← aeval_eq_bind₁]
    exact ⟨_, hd.aeval _ fun kl => isHomogeneous_transP E w b j k₁ i₁ kl⟩
  have hS : E.gaProdι '' H ⊆ Cz := by
    rintro _ ⟨⟨z, x⟩, hzx, rfl⟩ p ⟨q, hq, j, k₁, i₁, rfl⟩
    obtain ⟨d, hd⟩ := hR q hq
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hR0 q hq d hd hd0, map_zero, map_zero]
    rw [gaProdι_eq_pt]
    obtain ⟨c, hc⟩ := eval_bind_transP E w b j k₁ i₁ (fin z) x hd
    rw [hc]
    refine mul_eq_zero_of_right _ ?_
    by_cases hG : (fun l => eval (Sum.elim (E.ι x).rep (E.ι b).rep) (L.F j l)) = 0
    · have : tens (lam w (fin z).rep)
          (fun l => eval (Sum.elim (E.ι x).rep (E.ι b).rep) (L.F j l)) = 0 := by
        rw [hG]
        funext k
        simp [tens]
      rw [this, h00 hd hdpos]
    · obtain ⟨hl, hlz⟩ := lam_fin w z
      have hmem : pt (fin (z + w)) (E.ι (x + b)) ∈ Y := by
        rw [hY, ← gaProdι_eq_pt]
        exact subset_closure ⟨(z, x) + (w, b), H.add_mem hzx hwb, rfl⟩
      rw [← hlz, ← L.represents x b j hG, pt_mk] at hmem
      exact (PS.eval_mk_rep_eq_zero_iff hd _).mp ((hYR ▸ hmem) q hq)
  have hYC : Y ⊆ Cz := hY ▸ closure_minimal hS hCz
  obtain ⟨j, hj⟩ := L.cover a b
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp (PS.rep_ne_zero (E.ι a))
  rw [hYR]
  intro q hq
  obtain ⟨d, hd⟩ := hR q hq
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · rw [hR0 q hq d hd hd0, map_zero]
  have := hYC ha _ ⟨q, hq, j, 1, i₁, rfl⟩
  obtain ⟨c, hc⟩ := eval_bind_transP E w b j 1 i₁ infty a hd
  rw [hc] at this
  have hs : ((c : ℂ) ^ (1 + L.a) * ((E.ι a).rep i₁ * infty.rep 1 ^ L.a)) ^ d ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ c.ne_zero)
      (mul_ne_zero hi₁ (pow_ne_zero _ infty_rep_one_ne_zero)))
  have h2 := (mul_eq_zero.mp this).resolve_left hs
  have hlam : lam w infty.rep = infty.rep := by
    have h0 := (rep_zero_eq_zero_iff infty).mpr rfl
    funext k
    fin_cases k <;> simp [lam, h0]
  rw [hlam] at h2
  have hpt : pt infty (E.ι (a + b)) =
      PS.mk (tens infty.rep _) (tens_ne_zero (PS.rep_ne_zero infty) hj) := by
    rw [← L.represents a b j hj]
    conv_lhs => rw [← PS.mk_rep infty]
    rw [pt_mk]
  rw [hpt]
  exact (PS.eval_mk_rep_eq_zero_iff hd _).mpr h2

end Translate

/-! ### Elimination along `ℙ¹ × ℙ^σ → ℙ¹` -/

section Elim

theorem exists_finset_zeroLocus {τ : Type} [Fintype τ] (R : Set (MvPolynomial τ ℂ)) :
    ∃ f : Finset (MvPolynomial τ ℂ), ↑f ⊆ R ∧ PS.zeroLocus (f : Set _) = PS.zeroLocus R := by
  classical
  have hfg : (Submodule.span (MvPolynomial τ ℂ) R).FG := IsNoetherian.noetherian _
  obtain ⟨f, hfR, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset R).mp hfg
  refine ⟨f, hfR, subset_antisymm (fun x hx q hq => ?_) (PS.zeroLocus_anti hfR)⟩
  have hker : Submodule.span (MvPolynomial τ ℂ) (f : Set (MvPolynomial τ ℂ)) ≤
      RingHom.ker (eval x.rep) :=
    Submodule.span_le.mpr fun p hp => (RingHom.mem_ker).mpr (hx p hp)
  exact (RingHom.mem_ker).mp (hker (hspan ▸ Submodule.subset_span hq))

/-- Elimination with a cone hypothesis on the parameters. -/
theorem isClosed_elim_cone {σ τ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : ι → MvPolynomial σ (MvPolynomial τ ℂ)) (d : ι → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hcone : ∀ (t : ℂ) (y : τ → ℂ) (x : σ → ℂ) (i : ι), t ≠ 0 →
      eval x (map (eval y) (f i)) = 0 → eval x (map (eval (t • y)) (f i)) = 0) :
    IsClosed {y : PS τ | ∃ x : σ → ℂ, x ≠ 0 ∧ ∀ i, eval x (map (eval y.rep) (f i)) = 0} := by
  obtain ⟨Q, hQ⟩ := Elim.exists_elim f d hf
  set S : Set (τ → ℂ) := {y | ∃ x : σ → ℂ, x ≠ 0 ∧ ∀ i, eval x (map (eval y) (f i)) = 0}
  have hc : ∀ (t : ℂ) (y : τ → ℂ), t ≠ 0 → y ∈ S → t • y ∈ S := by
    rintro t y ht ⟨x, hx0, hx⟩
    exact ⟨x, hx0, fun i => hcone t y x i ht (hx i)⟩
  have key := Elim.forall_homogeneousComponent_iff (S := S) (fun y => hQ y) hc
  have : {y : PS τ | ∃ x : σ → ℂ, x ≠ 0 ∧ ∀ i, eval x (map (eval y.rep) (f i)) = 0} =
      PS.zeroLocus {p | ∃ q ∈ Q, ∃ k, p = homogeneousComponent k q} := by
    ext y
    change y.rep ∈ S ↔ _
    rw [key]
    simp only [PS.zeroLocus, Set.mem_ofPred_eq]
    constructor
    · rintro h p ⟨q, hq, k, rfl⟩
      exact h q hq k
    · exact fun h q hq k => h _ ⟨q, hq, k, rfl⟩
  rw [this]
  refine PS.isClosed_zeroLocus fun p hp => ?_
  obtain ⟨q, -, k, rfl⟩ := hp
  exact ⟨k, homogeneousComponent_isHomogeneous k q⟩

variable {σ : Type} [Fintype σ]

/-- A form in Segre coordinates as a form in `u` with coefficients forms in `v`. -/
def biForm (r : MvPolynomial (Fin 2 × σ) ℂ) : MvPolynomial σ (MvPolynomial (Fin 2) ℂ) :=
  aeval (fun k : Fin 2 × σ => (C (X k.1) * X k.2 : MvPolynomial σ (MvPolynomial (Fin 2) ℂ))) r

omit [Fintype σ] in
theorem eval_biForm (r : MvPolynomial (Fin 2 × σ) ℂ) (v : Fin 2 → ℂ) (u : σ → ℂ) :
    eval u (map (eval v) (biForm r)) = eval (tens v u) r := by
  rw [biForm, eval_map, aeval_def, ← coe_eval₂Hom, eval₂_comp_left]
  have h1 : (eval₂Hom (eval v) u).comp
      (algebraMap ℂ (MvPolynomial σ (MvPolynomial (Fin 2) ℂ))) = RingHom.id ℂ := by
    ext r
    simp only [RingHom.comp_apply, MvPolynomial.algebraMap_apply, coe_eval₂Hom, eval₂_C,
      MvPolynomial.algebraMap_eq, eval_C, RingHom.id_apply]
  have h2 : (⇑(eval₂Hom (eval v) u) ∘ fun k : Fin 2 × σ =>
      (C (X k.1) * X k.2 : MvPolynomial σ (MvPolynomial (Fin 2) ℂ))) = tens v u := by
    funext k
    simp [tens]
  rw [h1, h2]
  rfl

omit [Fintype σ] in
theorem isHomogeneous_biForm {r : MvPolynomial (Fin 2 × σ) ℂ} {n : ℕ} (hr : r.IsHomogeneous n) :
    (biForm r).IsHomogeneous n := by
  have := hr.aeval (fun k : Fin 2 × σ =>
      (C (X k.1) * X k.2 : MvPolynomial σ (MvPolynomial (Fin 2) ℂ)))
    fun k => (isHomogeneous_X (MvPolynomial (Fin 2) ℂ) k.2).C_mul _
  rwa [one_mul] at this

/-- **Properness of `ℙ¹ × ℙ^σ → ℙ¹`**: a closed set over infinitely many finite points of
`ℙ¹` has a point over `∞`. -/
theorem exists_infty_mem {Y : Set (PS (Fin 2 × σ))} (hY : IsClosed Y)
    (h : {z : ℂ | ∃ x : PS σ, pt (fin z) x ∈ Y}.Infinite) : ∃ x : PS σ, pt infty x ∈ Y := by
  classical
  obtain ⟨R, hR, rfl⟩ := PS.isClosed_iff.mp hY
  obtain ⟨f, hfR, hf⟩ := exists_finset_zeroLocus R
  choose! deg hdeg using hR
  have hcl := isClosed_elim_cone (ι := f) (fun r => biForm r.1) (fun r => deg r.1)
    (fun r => isHomogeneous_biForm (hdeg r.1 (hfR r.2))) (fun t y x r ht hx => by
      rw [eval_biForm] at hx ⊢
      have : tens (t • y) x = t • tens y x := by
        funext k
        simp [tens, mul_assoc]
      rw [this, eval_smul_of_isHomogeneous (hdeg r.1 (hfR r.2)), hx, mul_zero])
  have hmem : ∀ (v : PS (Fin 2)) (x : PS σ), pt v x ∈ PS.zeroLocus R →
      v ∈ {y : PS (Fin 2) | ∃ x : σ → ℂ, x ≠ 0 ∧
        ∀ r : f, eval x (map (eval y.rep) (biForm r.1)) = 0} := by
    intro v x hx
    refine ⟨x.rep, PS.rep_ne_zero x, fun r => ?_⟩
    rw [eval_biForm]
    exact (PS.eval_mk_rep_eq_zero_iff (hdeg r.1 (hfR r.2)) _).mp (hx r.1 (hfR r.2))
  have huniv := eq_univ_of_infinite hcl (h.mono fun z hz => by
    obtain ⟨x, hx⟩ := hz
    exact hmem _ x hx)
  have hinf' : infty ∈ {y : PS (Fin 2) | ∃ x : σ → ℂ, x ≠ 0 ∧
      ∀ r : f, eval x (map (eval y.rep) (biForm r.1)) = 0} := huniv ▸ Set.mem_univ infty
  obtain ⟨u, hu, hu0⟩ := hinf'
  refine ⟨PS.mk u hu, ?_⟩
  rw [← hf]
  intro r hr
  have := hu0 ⟨r, hr⟩
  rw [eval_biForm] at this
  conv_lhs => rw [show infty = PS.mk infty.rep (PS.rep_ne_zero infty) from (PS.mk_rep _).symm]
  rw [pt_mk]
  exact (PS.eval_mk_rep_eq_zero_iff (hdeg r (hfR hr)) _).mpr this

end Elim

/-! ### Rigidity -/

section Rigidity

variable {σ : Type} [Fintype σ] (E : ProjGroup σ)

/-- An irreducible component of the closure of `S` meets `S`. -/
theorem compIn_not_subset {S : Set (PS (Fin 2 × σ))} {Z : Set (PS (Fin 2 × σ))}
    (hSZ : Disjoint S Z) {K : Set (PS (Fin 2 × σ))} (hK : S7b.IsCompIn K (closure S)) :
    ¬K ⊆ Z := by
  classical
  intro hKZ
  have hfin := S7b.finite_setOf_compIn (X := PS (Fin 2 × σ)) (isClosed_closure (s := S))
  set 𝒞 := hfin.toFinset.erase K
  have hU : IsClosed (⋃ K' ∈ 𝒞, K') := by
    refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun K' hK' => ?_
    exact (hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hK')).isClosed isClosed_closure
  have hSU : S ⊆ ⋃ K' ∈ 𝒞, K' := by
    intro s hs
    obtain ⟨K', hsK', hK'⟩ := S7b.exists_compIn_mem isClosed_closure (subset_closure hs)
    refine Set.mem_biUnion (Finset.mem_erase.mpr ⟨?_, hfin.mem_toFinset.mpr hK'⟩) hsK'
    rintro rfl
    exact Set.disjoint_left.mp hSZ hs (hKZ hsK')
  have hKU : K ⊆ ⋃ K' ∈ 𝒞, K' := hK.1.trans (closure_minimal hSU hU)
  obtain ⟨K', hK'𝒞, hKK'⟩ := (isIrreducible_iff_sUnion_isClosed.mp hK.2.1) (𝒞.image id)
    (fun K' hK' => by
      obtain ⟨K', hK'', rfl⟩ := Finset.mem_image.mp hK'
      exact (hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hK'')).isClosed isClosed_closure)
    (by
      rw [Finset.image_id]
      intro y hy
      obtain ⟨K', hK', hy'⟩ := Set.mem_iUnion₂.mp (hKU hy)
      exact Set.mem_sUnion.mpr ⟨K', hK', hy'⟩)
  obtain ⟨K', hK'', rfl⟩ := Finset.mem_image.mp hK'𝒞
  have hK'c := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hK'')
  exact (Finset.mem_erase.mp hK'').1 (hK.2.2 K' hKK' hK'c.1 hK'c.2.1)

theorem finite_fst_of_inter_eq_bot (hE : E.IsAbelian) (H : AddSubgroup (ℂ × E.G))
    (hH : E.gaProd.IsAlgSubgroup H) (hinj : ∀ p ∈ H, p.2 = 0 → p.1 = 0) :
    (Prod.fst '' (H : Set (ℂ × E.G))).Finite := by
  classical
  by_contra hinf
  obtain ⟨x₁, y₁, hxy⟩ : ∃ x y : E.G, x ≠ y := by
    by_contra h
    push Not at h
    apply hinf
    refine (Set.finite_singleton (0 : ℂ)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hinj p hp (h _ _)
  have ha := S7b.one_le_lawData_a hxy
  set S := E.gaProdι '' (H : Set (ℂ × E.G))
  set Y := closure S
  have hYc : IsClosed Y := isClosed_closure
  obtain ⟨Z, hZ, hHZ⟩ := hH
  change E.gaProdι '' H = Set.range E.gaProdι ∩ Z at hHZ
  have hfinpt : ∀ z x, pt (fin z) (E.ι x) ∈ Y → (z, x) ∈ H := by
    intro z x h
    have hSZ' : S ⊆ Z := by
      intro p hp
      have : p ∈ E.gaProdι '' H := hp
      rw [hHZ] at this
      exact this.2
    have hYZ : Y ⊆ Z := closure_minimal hSZ' hZ
    have : E.gaProdι (z, x) ∈ E.gaProdι '' H := by
      rw [hHZ]
      exact ⟨⟨_, rfl⟩, hYZ (gaProdι_eq_pt E z x ▸ h)⟩
    obtain ⟨p, hp, hpe⟩ := this
    exact (E.gaProdι_injective hpe) ▸ hp
  -- a point over `∞`
  obtain ⟨aI, haI⟩ : ∃ a, pt infty (E.ι a) ∈ Y := by
    have hYr : Y ⊆ prodSet (Set.range E.ι) := closure_minimal (by
      rintro _ ⟨⟨z, x⟩, -, rfl⟩
      rw [gaProdι_eq_pt]
      exact pt_mem_prodSet _ ⟨x, rfl⟩) (isClosed_prodSet hE)
    obtain ⟨x, hx⟩ := exists_infty_mem hYc ((show (Prod.fst '' (H : Set (ℂ × E.G))).Infinite
      from hinf).mono (by
      rintro _ ⟨⟨z, a⟩, hza, rfl⟩
      exact ⟨E.ι a, gaProdι_eq_pt E z a ▸ subset_closure ⟨(z, a), hza, rfl⟩⟩))
    obtain ⟨v, _, ⟨a, rfl⟩, hva⟩ := hYr hx
    have : v = infty := (pt_mem_Zinf_iff v (E.ι a)).mp (hva ▸ (pt_mem_Zinf_iff _ _).mpr rfl)
    exact ⟨a, this ▸ hva ▸ hx⟩
  set B' : Set E.G := Prod.snd '' (H : Set (ℂ × E.G))
  set W := closure (E.ι '' B')
  have hWc : IsClosed W := isClosed_closure
  have hWr : W ⊆ Set.range E.ι := closure_minimal (Set.image_subset_range _ _) hE
  have hYW : Y ⊆ prodSet W := closure_minimal (by
    rintro _ ⟨⟨z, x⟩, hzx, rfl⟩
    rw [gaProdι_eq_pt]
    exact pt_mem_prodSet _ (subset_closure ⟨x, ⟨(z, x), hzx, rfl⟩, rfl⟩)) (isClosed_prodSet hWc)
  -- (i) `dim W ≤ dim (Y ∩ Z∞)`
  have hT : pt infty '' (E.ι '' ((· + aI) '' B')) ⊆ Y ∩ Zinf := by
    rintro _ ⟨_, ⟨_, ⟨_, ⟨⟨w, b⟩, hwb, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨?_, (pt_mem_Zinf_iff _ _).mpr rfl⟩
    have := pt_infty_add_mem E rfl hwb haI
    show pt infty (E.ι (b + aI)) ∈ Y
    rwa [add_comm]
  have hdimW : PS.dim W ≤ PS.dim (Y ∩ Zinf) := by
    calc PS.dim W = PS.dim (E.ι '' B') := S7b.dim_closure _
      _ = PS.dim (E.ι '' ((· + aI) '' B')) := (S7b.dim_image_add_right B' aI ha).symm
      _ ≤ PS.dim (pt infty '' (E.ι '' ((· + aI) '' B'))) := dim_le_image_infty _
      _ ≤ _ := S6b.dim_mono hT
  -- (ii) components of `Y`
  have hfinY := S7b.finite_setOf_compIn (X := PS (Fin 2 × σ)) hYc
  have hSZ : Disjoint S Zinf := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨z, x⟩, -, rfl⟩ h
    rw [gaProdι_eq_pt, pt_mem_Zinf_iff] at h
    exact fin_ne_infty z h
  have hcomp : ∀ K, S7b.IsCompIn K Y → (K ∩ Zinf).Nonempty →
      PS.dim (K ∩ Zinf) < PS.dim K := fun K hK hne =>
    S7b.dim_lt_of_ssubset ((hK.isClosed hYc).inter (isClosed_Zinf)) (hK.isClosed hYc) hK.2.1 hne
      Set.inter_subset_left fun h => compIn_not_subset hSZ hK (h ▸ Set.inter_subset_right)
  have hYcov : ∀ T : Set (PS (Fin 2 × σ)), T ⊆ Y → T ⊆ ⋃ K ∈ hfinY.toFinset, K ∩ T := by
    intro T hT y hy
    obtain ⟨K, hyK, hK⟩ := S7b.exists_compIn_mem hYc (hT hy)
    exact Set.mem_biUnion (hfinY.mem_toFinset.mpr hK) ⟨hyK, hy⟩
  obtain ⟨KI, hKI, hKIc⟩ := S7b.exists_compIn_mem hYc haI
  have hdimY1 : 1 ≤ PS.dim Y := by
    have := hcomp KI hKIc ⟨_, hKI, (pt_mem_Zinf_iff _ _).mpr rfl⟩
    have := S6b.dim_mono hKIc.1
    omega
  have hdimYinf : PS.dim (Y ∩ Zinf) ≤ PS.dim Y - 1 := by
    refine (S6b.dim_mono (hYcov _ Set.inter_subset_left)).trans
      (S7b.dim_biUnion_le _ _ fun K hK => ?_)
    have hK' := hfinY.mem_toFinset.mp hK
    rcases (K ∩ (Y ∩ Zinf)).eq_empty_or_nonempty with he | hne
    · rw [he]
      exact S7b.dim_empty_le _
    · have hsub : K ∩ (Y ∩ Zinf) = K ∩ Zinf := by
        ext y
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hK'.1 h.1, h.2⟩⟩
      rw [hsub] at hne ⊢
      have := hcomp K hK' hne
      have := S6b.dim_mono hK'.1
      omega
  -- (iii) a component of `Y` of full dimension is a product
  obtain ⟨K₁, hK₁, hK₁d⟩ : ∃ K₁, S7b.IsCompIn K₁ Y ∧ PS.dim Y ≤ PS.dim K₁ := by
    by_contra h
    push Not at h
    have := (S6b.dim_mono (hYcov Y subset_rfl)).trans (S7b.dim_biUnion_le (e := PS.dim Y - 1) _ _
      fun K hK => by
        have := h K (hfinY.mem_toFinset.mp hK)
        exact (S6b.dim_mono Set.inter_subset_left).trans (by omega))
    omega
  have hfinW := S7b.finite_setOf_compIn (X := PS σ) hWc
  obtain ⟨t, ht, hK₁t⟩ : ∃ t ∈ hfinW.toFinset, K₁ ⊆ prodSet t := by
    have hcovW : K₁ ⊆ ⋃ t ∈ hfinW.toFinset, prodSet t := by
      intro y hy
      obtain ⟨v, x, hx, rfl⟩ := hYW (hK₁.1 hy)
      obtain ⟨t, hxt, htc⟩ := S7b.exists_compIn_mem hWc hx
      exact Set.mem_biUnion (hfinW.mem_toFinset.mpr htc) (pt_mem_prodSet v hxt)
    obtain ⟨_, hP, hK₁t⟩ := (isIrreducible_iff_sUnion_isClosed.mp hK₁.2.1)
      (hfinW.toFinset.image prodSet) (fun P hP' => by
        obtain ⟨t', ht', hPt⟩ := Finset.mem_image.mp hP'
        rw [← hPt]
        exact isClosed_prodSet ((hfinW.mem_toFinset.mp ht').isClosed hWc))
      (by
        intro y hy
        obtain ⟨t, ht, hy'⟩ := Set.mem_iUnion₂.mp (hcovW hy)
        exact Set.mem_sUnion.mpr
          ⟨prodSet t, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht), hy'⟩)
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hP
    exact ⟨t, ht, hK₁t⟩
  have htc := hfinW.mem_toFinset.mp ht
  have hprod : prodSet t ⊆ Y := by
    have hle : PS.dim (prodSet t) ≤ PS.dim K₁ := by
      have := dim_prodSet_le t
      have := S6b.dim_mono htc.1
      omega
    have heq : K₁ = prodSet t := by
      by_contra hne
      exact absurd (S7b.dim_lt_of_ssubset (hK₁.isClosed hYc)
        (isClosed_prodSet (htc.isClosed hWc)) (isIrreducible_prodSet htc.2.1) hK₁.2.1.nonempty
        hK₁t hne) (not_lt.mpr hle)
    exact heq ▸ hK₁.1
  -- (iv) a vertical line lies in `H`
  obtain ⟨x, hx⟩ := htc.2.1.nonempty
  obtain ⟨a, rfl⟩ := hWr (htc.1 hx)
  have h0 := hfinpt 0 a (hprod (pt_mem_prodSet _ hx))
  have h1 := hfinpt 1 a (hprod (pt_mem_prodSet _ hx))
  have := hinj _ (H.sub_mem h1 h0) (by simp)
  simp at this

end Rigidity

end

end SectionConjecture.Masser.Rig

namespace SectionConjecture.Masser.ProjGroup

variable {σ : Type} [Fintype σ] (E : ProjGroup σ)

/-- **No algebraic homomorphisms from an abelian variety to `𝔾_a`.** An algebraic subgroup
of `𝔾_a × E` meeting `𝔾_a × 0` only in `0` has finite projection to `𝔾_a`: its identity
component is the graph of an algebraic homomorphism from an abelian subvariety to `𝔾_a`,
which is zero. Proved in `Rig.finite_fst_of_inter_eq_bot` by elimination (properness of
`ℙ¹ × ℙ^σ → ℙ¹`), translation invariance of the boundary and a dimension count. -/
theorem finite_fst_of_inter_eq_bot (hE : E.IsAbelian) (H : AddSubgroup (ℂ × E.G))
    (hH : E.gaProd.IsAlgSubgroup H) (hinj : ∀ p ∈ H, p.2 = 0 → p.1 = 0) :
    (Prod.fst '' (H : Set (ℂ × E.G))).Finite :=
  Rig.finite_fst_of_inter_eq_bot E hE H hH hinj

/-- **Structure lemma** for algebraic subgroups of `𝔾_a × E`, `E` simple. -/
theorem eq_prod_of_infinite_fst (hE : E.IsSimple) (H : AddSubgroup (ℂ × E.G))
    (hH : E.gaProd.IsAlgSubgroup H) (hne : H ≠ ⊤)
    (hinf : (Prod.fst '' (H : Set (ℂ × E.G))).Infinite) :
    ∃ B : AddSubgroup E.G, (B : Set E.G).Finite ∧ H = (⊤ : AddSubgroup ℂ).prod B := by
  obtain ⟨Z, hZ, hHZ⟩ := hH
  have hmem : ∀ p : ℂ × E.G, p ∈ H ↔ E.gaProdι p ∈ Z := by
    intro p
    constructor
    · intro hp
      exact (hHZ.subset ⟨p, hp, rfl⟩).2
    · intro hp
      obtain ⟨q, hq, hqp⟩ := hHZ.symm.subset ⟨⟨p, rfl⟩, hp⟩
      rwa [E.gaProdι_injective hqp] at hq
  -- the subgroup `F₀ = {z | (z, 0) ∈ H}` is all of `ℂ`
  let F₀ : AddSubgroup ℂ := H.comap (AddMonoidHom.inl ℂ E.G)
  have hF₀ : ∀ z, z ∈ F₀ ↔ E.gaProdι (z, 0) ∈ Z := fun z => hmem (z, 0)
  have hall : ∀ z : ℂ, (z, (0 : E.G)) ∈ H := by
    rcases line_preimage_closed _ (PS.rep_ne_zero (E.ι 0)) hZ with h | h
    · intro z
      exact (hmem _).mpr (h.symm.subset (Set.mem_univ z))
    · exfalso
      have hfin : (F₀ : Set ℂ).Finite := h.subset fun z hz => (hF₀ z).mp hz
      refine hinf (E.finite_fst_of_inter_eq_bot hE.1 H ⟨Z, hZ, hHZ⟩ fun p hp hp2 => ?_)
      refine eq_zero_of_finite_addSubgroup F₀ hfin ?_
      show (p.1, (0 : E.G)) ∈ H
      rw [← hp2]
      exact hp
  -- hence `H = ℂ × K` with `K = {x | (0, x) ∈ H}`
  let K : AddSubgroup E.G := H.comap (AddMonoidHom.inr ℂ E.G)
  have hHK : H = (⊤ : AddSubgroup ℂ).prod K := by
    ext ⟨z, x⟩
    simp only [AddSubgroup.mem_prod, AddSubgroup.mem_top, true_and]
    constructor
    · intro h
      have := H.sub_mem h (hall z)
      simpa [K] using this
    · intro h
      have h' : ((0 : ℂ), x) ∈ H := h
      simpa using H.add_mem h' (hall z)
  have hKalg : E.IsAlgSubgroup K := by
    refine ⟨segreAt 0 ⁻¹' Z, hZ.preimage (continuous_segreAt 0), ?_⟩
    ext P
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (hmem (0, x)).mp hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hmem (0, x)).mpr hx, rfl⟩
  rcases hE.2 K hKalg with hK | hK
  · exact ⟨K, hK, hHK⟩
  · exfalso
    apply hne
    rw [hHK, hK]
    exact AddSubgroup.top_prod_top

end SectionConjecture.Masser.ProjGroup
