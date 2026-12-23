import SectionConjecture.Masser.S7.Subgroups
import SectionConjecture.Masser.S7.Philippon.Hilbert
import SectionConjecture.Masser.S7.Special.Segre

/-!
# S7c. The dimension of `𝔾_a × E`

`dim (𝔾_a × E) ≤ dim E + 1` for the Segre embedding: writing a form `p` of degree `ν` on
`ℂ^(Fin 2 × σ)` at `(1, z) ⊗ u` as `∑_{j ≤ ν} z ^ j pⱼ(u)` with `pⱼ` forms of degree `ν`,
the map `p ↦ (pⱼ mod I(E))ⱼ` has kernel in `I(𝔾_a × E)`, so
`h(𝔾_a × E, ν) ≤ (ν + 1) · h(E, ν)`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial

namespace SectionConjecture.Masser

noncomputable section

namespace S7c

open PS S7b

variable {σ : Type}

/-! ## Polynomials in `z` with homogeneous coefficients -/

/-- The coefficients of `F` (in `z`) are forms of degree `ν`, and vanish above `ν`. -/
def CoeffHom (ν : ℕ) (F : Polynomial (MvPolynomial σ ℂ)) : Prop :=
  ∀ j, (F.coeff j).IsHomogeneous ν ∧ (ν < j → F.coeff j = 0)

theorem coeffHom_zero (ν : ℕ) : CoeffHom ν (0 : Polynomial (MvPolynomial σ ℂ)) :=
  fun _ => ⟨by rw [Polynomial.coeff_zero]; exact isHomogeneous_zero _ _ _, fun _ => rfl⟩

theorem coeffHom_add {ν : ℕ} {F G : Polynomial (MvPolynomial σ ℂ)} (hF : CoeffHom ν F)
    (hG : CoeffHom ν G) : CoeffHom ν (F + G) :=
  fun j => ⟨by rw [Polynomial.coeff_add]; exact (hF j).1.add (hG j).1,
    fun h => by rw [Polynomial.coeff_add, (hF j).2 h, (hG j).2 h, add_zero]⟩

theorem coeffHom_mul {a b : ℕ} {F G : Polynomial (MvPolynomial σ ℂ)} (hF : CoeffHom a F)
    (hG : CoeffHom b G) : CoeffHom (a + b) (F * G) := by
  intro j
  rw [Polynomial.coeff_mul]
  refine ⟨IsHomogeneous.sum _ _ _ fun x _ => (hF x.1).1.mul (hG x.2).1, fun h => ?_⟩
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rcases lt_or_ge a x.1 with h1 | h1
  · rw [(hF x.1).2 h1, zero_mul]
  · rw [(hG x.2).2 (by omega), mul_zero]

theorem coeffHom_C {ν : ℕ} {q : MvPolynomial σ ℂ} (hq : q.IsHomogeneous ν) :
    CoeffHom ν (Polynomial.C q) := by
  intro j
  rw [Polynomial.coeff_C]
  split_ifs with h
  · exact ⟨hq, fun h' => by omega⟩
  · exact ⟨isHomogeneous_zero _ _ _, fun _ => rfl⟩

theorem coeffHom_C_X_mul_X (i : σ) : CoeffHom 1 (Polynomial.C (X i) * Polynomial.X) := by
  intro j
  rw [Polynomial.coeff_C_mul_X]
  split_ifs with h
  · exact ⟨isHomogeneous_X _ _, fun h' => by omega⟩
  · exact ⟨isHomogeneous_zero _ _ _, fun _ => rfl⟩

theorem coeffHom_pow {a : ℕ} {F : Polynomial (MvPolynomial σ ℂ)} (hF : CoeffHom a F) (n : ℕ) :
    CoeffHom (a * n) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero, ← Polynomial.C_1]; exact coeffHom_C (isHomogeneous_one _ _)
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact coeffHom_mul ih hF

theorem coeffHom_prod {ι : Type*} (s : Finset ι) (F : ι → Polynomial (MvPolynomial σ ℂ))
    (n : ι → ℕ) (h : ∀ i ∈ s, CoeffHom (n i) (F i)) :
    CoeffHom (∑ i ∈ s, n i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← Polynomial.C_1]
    exact coeffHom_C (isHomogeneous_one _ _)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeffHom_mul (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-! ## Expansion in `z` -/

/-- The images of the Segre coordinates: `y₀ᵢ ↦ uᵢ`, `y₁ᵢ ↦ uᵢ z`. -/
def segreImg (k : Fin 2 × σ) : Polynomial (MvPolynomial σ ℂ) :=
  if k.1 = 0 then Polynomial.C (X k.2) else Polynomial.C (X k.2) * Polynomial.X

/-- Expansion of a form on `ℂ^(Fin 2 × σ)` at `(1, z) ⊗ u` in powers of `z`. -/
def zExpand : MvPolynomial (Fin 2 × σ) ℂ →ₐ[ℂ] Polynomial (MvPolynomial σ ℂ) :=
  aeval segreImg

theorem coeffHom_segreImg (k : Fin 2 × σ) : CoeffHom 1 (segreImg k) := by
  unfold segreImg
  split_ifs
  · exact coeffHom_C (isHomogeneous_X _ _)
  · exact coeffHom_C_X_mul_X _

theorem coeffHom_zExpand {ν : ℕ} {p : MvPolynomial (Fin 2 × σ) ℂ} (hp : p.IsHomogeneous ν) :
    CoeffHom ν (zExpand p) := by
  rw [p.as_sum, map_sum]
  refine Finset.sum_induction _ (CoeffHom ν) (fun _ _ => coeffHom_add) (coeffHom_zero ν)
    fun d hd => ?_
  rw [zExpand, aeval_monomial, Polynomial.algebraMap_apply, algebraMap_eq]
  have hdeg : ∑ k ∈ d.support, 1 * d k = ν := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [← zero_add ν, ← hdeg]
  exact coeffHom_mul (coeffHom_C (isHomogeneous_C _ _))
    (coeffHom_prod _ _ _ fun k _ => coeffHom_pow (coeffHom_segreImg k) _)

theorem eval_segreVec_eq (z : ℂ) (u : σ → ℂ) (p : MvPolynomial (Fin 2 × σ) ℂ) :
    eval (segreVec z u) p = ((zExpand p).map (eval u)).eval z := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [zExpand]
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | mul_X p k hp =>
    rw [map_mul, map_mul, hp, Polynomial.map_mul, Polynomial.eval_mul, eval_X,
      show zExpand (X k) = segreImg k from aeval_X _ _]
    congr 1
    rcases k with ⟨k, i⟩
    fin_cases k
    · simp [segreImg, segreVec]
    · simp only [segreImg, segreVec, Fin.isValue, Fin.mk_one, one_ne_zero, ite_false,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, eval_X]
      ring

/-! ## The Hilbert function bound -/

variable [Fintype σ]

/-- The `j`-th coefficient in `z` of a form of degree `ν`. -/
def coeffLin (ν j : ℕ) :
    homogeneousSubmodule (Fin 2 × σ) ℂ ν →ₗ[ℂ] homogeneousSubmodule σ ℂ ν where
  toFun p := ⟨(zExpand p.1).coeff j, (mem_homogeneousSubmodule _ _).mpr
    (coeffHom_zExpand ((mem_homogeneousSubmodule _ _).mp p.2) j).1⟩
  map_add' p q := by
    ext1
    simp only [Submodule.coe_add, map_add, Polynomial.coeff_add]
  map_smul' c p := by
    ext1
    simp only [SetLike.val_smul, map_smul, Polynomial.coeff_smul, RingHom.id_apply]

/-- The map `p ↦ (pⱼ mod I(S))_{j ≤ ν}`. -/
def zRestr (S : Set (PS σ)) (ν : ℕ) : homogeneousSubmodule (Fin 2 × σ) ℂ ν →ₗ[ℂ]
    (Fin (ν + 1) → homogeneousSubmodule σ ℂ ν ⧸ vanishing S ν) :=
  LinearMap.pi fun j => (vanishing S ν).mkQ ∘ₗ coeffLin ν j

theorem hilbertFn_gaProd_le (E : ProjGroup σ) (ν : ℕ) :
    hilbertFn (Set.range E.gaProd.ι) ν ≤ (ν + 1) * hilbertFn (Set.range E.ι) ν := by
  have hker : LinearMap.ker (zRestr (Set.range E.ι) ν) ≤
      vanishing (Set.range E.gaProd.ι) ν := by
    intro p hp
    rw [LinearMap.mem_ker] at hp
    have hj : ∀ j : Fin (ν + 1), coeffLin ν j p ∈ vanishing (Set.range E.ι) ν := by
      intro j
      have := congrFun hp j
      simpa only [zRestr, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Pi.zero_apply, Submodule.Quotient.mk_eq_zero] using this
    have hpν := (mem_homogeneousSubmodule _ _).mp p.2
    rw [PS.mem_vanishing]
    rintro _ ⟨⟨z, x⟩, rfl⟩
    show eval (PS.mk _ (E.gaProdRep_ne_zero z x)).rep (p : MvPolynomial (Fin 2 × σ) ℂ) = 0
    rw [PS.eval_mk_rep_eq_zero_iff hpν, gaProdRep_eq_segreVec, eval_segreVec_eq]
    have h0 : (zExpand (p : MvPolynomial (Fin 2 × σ) ℂ)).map (eval (E.ι x).rep) = 0 := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      rcases le_or_gt j ν with hjν | hjν
      · exact PS.mem_vanishing.mp (hj ⟨j, Nat.lt_succ_of_le hjν⟩) _ ⟨x, rfl⟩
      · rw [(coeffHom_zExpand hpν j).2 hjν, map_zero]
    rw [h0, Polynomial.eval_zero]
  have := hilbertFn_le_of_ker_le _ hker
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at this

/-- `dim (𝔾_a × E) ≤ dim E + 1`. -/
theorem dim_gaProd_le (E : ProjGroup σ) :
    dim (Set.range E.gaProd.ι) ≤ dim (Set.range E.ι) + 1 := by
  obtain ⟨C, -, hC⟩ := exists_bound_of_le (le_refl (dim (Set.range E.ι)))
  refine dim_le_of_bound (C := C) fun ν => ?_
  have hν : (0 : ℝ) ≤ (ν : ℝ) + 1 := by positivity
  calc (hilbertFn (Set.range E.gaProd.ι) ν : ℝ)
      ≤ ((ν : ℝ) + 1) * hilbertFn (Set.range E.ι) ν := by
        exact_mod_cast hilbertFn_gaProd_le E ν
    _ ≤ ((ν : ℝ) + 1) * (C * ((ν : ℝ) + 1) ^ dim (Set.range E.ι)) := by gcongr; exact hC ν
    _ = C * ((ν : ℝ) + 1) ^ (dim (Set.range E.ι) + 1) := by ring

end S7c

end

end SectionConjecture.Masser
