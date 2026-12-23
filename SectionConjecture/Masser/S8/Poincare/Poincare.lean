import SectionConjecture.Masser.S8.Poincare.Decomp
import SectionConjecture.Masser.S8.Poincare.Regular.System

/-!
# S8b. Poincaré reducibility for embedded abelian varieties

An abelian `ProjGroup` defined over `ℚ̄` is, up to isogeny, the sum of finitely many simple
abelian subvarieties `B i`, each defined over `ℚ̄`, uniformized when `E` is, and with algebraic
projections `f i : E → B i` satisfying `∑ f i = n`.

The decomposition is `S8b.dec` (inside openai/math's `SAV.AV`), the projections are defined
by `f i (b + c) = n • b` for `b ∈ B i` and `c` in the sum of the other factors, and their
algebraicity is `Masser.isAlgHom_projection`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial

namespace SectionConjecture.Masser.S8b

noncomputable section

open SectionConjecture.Masser.S8a

variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
/-- Raising the degree of a complete system with algebraic coefficients. -/
theorem isLocalMap_add {τ : Type} [Fintype τ] {α β : Type} {ιX : α → PS τ} {ιY : β → PS σ}
    {f : α → β}
    {d : ℕ} (h : IsLocalMap (fun a => IsAlgebraic ℚ a) d ιX ιY f) (e : ℕ) :
    IsLocalMap (fun a => IsAlgebraic ℚ a) (d + e) ιX ιY f := by
  classical
  obtain ⟨J, _, F, hP, hh, hcov, hrep⟩ := h
  have hev : ∀ x j l, (fun i => eval (ιX x).rep (F j i * X l ^ e)) =
      (ιX x).rep l ^ e • fun i => eval (ιX x).rep (F j i) := fun x j l => by
    funext i
    simp only [map_mul, map_pow, eval_X, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨J × τ, inferInstance, fun p i => F p.1 i * X p.2 ^ e, fun p i m => ?_,
    fun p i => (hh p.1 i).mul (isHomogeneous_X_pow p.2 e), fun x => ?_, fun x p hp => ?_⟩
  · show IsAlgebraic ℚ ((F p.1 i * X p.2 ^ e).coeff m)
    have hc := coeff_mul_monomial' m (Finsupp.single p.2 e) (1 : ℂ) (F p.1 i)
    rw [← X_pow_eq_monomial] at hc
    refine (congrArg (IsAlgebraic ℚ) hc).mpr ?_
    split_ifs
    · rw [mul_one]
      exact hP _ _ _
    · exact isAlgebraic_zero
  · obtain ⟨j, hj⟩ := hcov x
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (PS.rep_ne_zero (ιX x))
    refine ⟨(j, l), ?_⟩
    rw [hev]
    exact smul_ne_zero (pow_ne_zero _ hl) hj
  · have hp' := hp
    rw [hev] at hp'
    have hV : (fun i => eval (ιX x).rep (F p.1 i)) ≠ 0 := by
      intro h0
      apply hp'
      rw [h0, smul_zero]
    have hc : (ιX x).rep p.2 ^ e ≠ 0 := by
      intro h0
      apply hp'
      rw [h0, zero_smul]
    rw [← hrep x p.1 hV]
    simp_rw [hev]
    exact mk_smul_eq hV _

theorem isAlgHom_mono {τ : Type} [Fintype τ] {E : ProjGroup σ} {E' : ProjGroup τ} {d d' : ℕ}
    {f : E.G →+ E'.G} (h : E.IsAlgHom E' d f) (hd : d ≤ d') : E.IsAlgHom E' d' f := by
  have := isLocalMap_add h (d' - d)
  rwa [Nat.add_sub_cancel' hd] at this

/-- Projections with a common multiplier. -/
theorem exists_proj {G : Type*} [AddCommGroup G] {H K : AddSubgroup G} (hsup : H ⊔ K = ⊤)
    (n : ℕ) (hn : ∀ x ∈ H ⊓ K, n • x = 0) :
    ∃ f : G →+ H, ∀ h ∈ H, ∀ k ∈ K, (f (h + k) : G) = n • h := by
  have hex : ∀ x : G, ∃ h ∈ H, ∃ k ∈ K, h + k = x := fun x =>
    AddSubgroup.mem_sup.mp (hsup ▸ AddSubgroup.mem_top x)
  choose p hp q hq hpq using hex
  have key : ∀ h ∈ H, ∀ k ∈ K, ∀ x, h + k = x → n • h = n • p x := by
    intro h hh k hk x hx
    have e : h - p x = q x - k := by
      rw [sub_eq_sub_iff_add_eq_add, hx, add_comm]
      exact (hpq x).symm
    have hm : h - p x ∈ H ⊓ K := AddSubgroup.mem_inf.mpr ⟨sub_mem hh (hp x), by
      rw [e]
      exact sub_mem (hq x) hk⟩
    have := hn _ hm
    rwa [nsmul_sub, sub_eq_zero] at this
  refine ⟨{ toFun := fun x => ⟨n • p x, AddSubgroup.nsmul_mem _ (hp x) n⟩
            map_zero' := Subtype.ext ?_
            map_add' := fun x y => Subtype.ext ?_ }, fun h hh k hk => (key h hh k hk _ rfl).symm⟩
  · change n • p 0 = 0
    rw [← key 0 (zero_mem _) 0 (zero_mem _) 0 (add_zero 0), nsmul_zero]
  · change n • p (x + y) = n • p x + n • p y
    rw [← nsmul_add, ← key (p x + p y) (add_mem (hp x) (hp y)) (q x + q y)
      (add_mem (hq x) (hq y)) (x + y) (by rw [add_add_add_comm, hpq x, hpq y])]

attribute [local instance] lo

/-- **Poincaré reducibility** (stated as `SectionConjecture.Masser.poincare`). -/
theorem poincare (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar) :
    ∃ (k : ℕ) (B : Fin k → AddSubgroup E.G) (hc : ∀ i, IsClosed (E.ι '' B i))
      (hi : ∀ i, IsIrreducible (E.ι '' B i)) (d n : ℕ) (f : ∀ i, E.G →+ B i),
      0 < n ∧ (∀ x, ∑ i, (f i x : E.G) = n • x) ∧
      ∀ i, (E.restrict (B i) (hc i) (hi i)).IsSimple ∧
        (E.restrict (B i) (hc i) (hi i)).IsDefinedOverQbar ∧
        (Nonempty (Uniformization E) →
          Nonempty (Uniformization (E.restrict (B i) (hc i) (hi i)))) ∧
        E.IsAlgHom (E.restrict (B i) (hc i) (hi i)) d (f i) := by
  classical
  obtain ⟨k, B, hg, hs, hB⟩ := dec (X := toAV E hE)
  have hc : ∀ i, IsClosed (E.ι '' B i) := fun i => (isClosed_iff E hE).mp (hg i).closed
  have hi : ∀ i, IsIrreducible (E.ι '' B i) := fun i =>
    (isIrreducible_iff E hE).mp (hg i).irred
  have hKg : ∀ i, (toAV E hE).GoodSubgroup (compl B i) := fun i =>
    good_finsetSup hg (Finset.univ.erase i)
  have hKc : ∀ i, IsClosed (E.ι '' compl B i) := fun i =>
    (isClosed_iff E hE).mp (hKg i).closed
  have hKi : ∀ i, IsIrreducible (E.ι '' compl B i) := fun i =>
    (isIrreducible_iff E hE).mp (hKg i).irred
  set n := ∏ i, Nat.card ↥(B i ⊓ compl B i) with hndef
  have hn : 0 < n := Finset.prod_pos fun i _ => by
    have := finite_inf_compl hB i
    exact Nat.card_pos
  have hkill : ∀ i, ∀ x ∈ B i ⊓ compl B i, n • x = 0 := by
    intro i x hx
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => Nat.card ↥(B i ⊓ compl B i))
      (Finset.mem_univ i)
    have h0 : Nat.card ↥(B i ⊓ compl B i) • x = 0 :=
      congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x, hx⟩ : ↥(B i ⊓ compl B i))))
    rw [← hndef] at hc
    rw [hc, mul_nsmul, h0, nsmul_zero]
  choose f hf using fun i => exists_proj (compl_sup hB i) n (hkill i)
  have halg : ∀ i, ∃ d, E.IsAlgHom (E.restrict (B i) (hc i) (hi i)) d (f i) := fun i =>
    isAlgHom_projection E hE hQ (B i) (compl B i) (hc i) (hi i) (hKc i) (hKi i)
      (isDefinedOverQbar_restrict hE hQ (hc i) (hi i))
      (isDefinedOverQbar_restrict hE hQ (hKc i) (hKi i)) (compl_sup hB i)
      (finite_inf_compl hB i) n hn (f i) (hf i)
  choose d hd using halg
  refine ⟨k, B, hc, hi, ∑ i, d i, n, f, hn, fun x => ?_, fun i =>
    ⟨isSimple_restrict (hc i) (hi i) (hs i), isDefinedOverQbar_restrict hE hQ (hc i) (hi i),
      fun hU => ?_, isAlgHom_mono (hd i)
        (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i))⟩⟩
  · obtain ⟨v, hv, rfl⟩ := hB.2.1 x (AddSubgroup.mem_top x)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hf i _ (hv i) _ (AddSubgroup.sum_mem _ fun j hj => Finset.le_sup (f := B) hj (hv j))
  · refine nonempty_uniformization_restrict hU (hc i) (hi i) fun m hm b hb => ?_
    obtain ⟨b', hb'⟩ := (hg i).av.nsmul_surjective m hm ⟨b, hb⟩
    exact ⟨b'.1, b'.2, congrArg Subtype.val hb'⟩

end

end SectionConjecture.Masser.S8b
