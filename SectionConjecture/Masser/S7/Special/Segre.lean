import SectionConjecture.Masser.S7.Subgroups
import SectionConjecture.Masser.S0.Embedded

/-!
# S7c. Homogenizing a polynomial in Segre coordinates

For integer linear forms `ℓ₀, …, ℓ_g` on `ℂ^σ` and a polynomial `Q(z, x₁, …, x_g)` of total
degree `≤ D`, `segreHom ℓ D Q` is a form of degree `D` on `ℂ^(Fin 2 × σ)` with

  `segreHom ℓ D Q ((1, z) ⊗ u) = ℓ₀(u) ^ D · Q(z, ℓ₁(u)/ℓ₀(u), …, ℓ_g(u)/ℓ₀(u))`

when `ℓ₀(u) ≠ 0`: substitute `z ↦ ∑ ℓ₀ᵢ y₁ᵢ`, `xⱼ ↦ ∑ ℓⱼᵢ y₀ᵢ` and multiply each monomial
of degree `e` by `(∑ ℓ₀ᵢ y₀ᵢ) ^ (D - e)`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial

namespace SectionConjecture.Masser

noncomputable section

namespace S7c

variable {σ : Type} [Fintype σ] {g : ℕ}

/-- The Segre vector `(1, z) ⊗ u`. -/
def segreVec (z : ℂ) (u : σ → ℂ) : Fin 2 × σ → ℂ :=
  fun k => (if k.1 = 0 then 1 else z) * u k.2

theorem gaProdRep_eq_segreVec (E : ProjGroup σ) (z : ℂ) (x : E.G) :
    E.gaProdRep z x = segreVec z (E.ι x).rep := rfl

/-- The linear form `∑ᵢ ℓᵢ y_{(k, i)}` on row `k` of the Segre coordinates. -/
def rowForm (k : Fin 2) (ℓ : σ → ℤ) : MvPolynomial (Fin 2 × σ) ℂ :=
  ∑ i, C (ℓ i : ℂ) * X (k, i)

theorem isHomogeneous_rowForm (k : Fin 2) (ℓ : σ → ℤ) : (rowForm k ℓ).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem eval_rowForm_zero (ℓ : σ → ℤ) (z : ℂ) (u : σ → ℂ) :
    eval (segreVec z u) (rowForm 0 ℓ) = ∑ i, (ℓ i : ℂ) * u i := by
  simp [rowForm, segreVec]

theorem eval_rowForm_one (ℓ : σ → ℤ) (z : ℂ) (u : σ → ℂ) :
    eval (segreVec z u) (rowForm 1 ℓ) = (∑ i, (ℓ i : ℂ) * u i) * z := by
  simp only [rowForm, map_sum, map_mul, eval_C, eval_X, segreVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [one_ne_zero, ite_false]
  ring

/-- The substitution `z ↦ ℓ₀(y₁)`, `xⱼ ↦ ℓⱼ(y₀)`. -/
def coordForm (ℓ : Fin (g + 1) → σ → ℤ) (j : Option (Fin g)) : MvPolynomial (Fin 2 × σ) ℂ :=
  Option.elim j (rowForm 1 (ℓ 0)) fun i => rowForm 0 (ℓ i.succ)

theorem isHomogeneous_coordForm (ℓ : Fin (g + 1) → σ → ℤ) (j : Option (Fin g)) :
    (coordForm ℓ j).IsHomogeneous 1 := by
  cases j <;> exact isHomogeneous_rowForm _ _

/-- The homogenization of `Q` in Segre coordinates, of degree `D`. -/
def segreHom (ℓ : Fin (g + 1) → σ → ℤ) (D : ℕ) (Q : MvPolynomial (Option (Fin g)) ℂ) :
    MvPolynomial (Fin 2 × σ) ℂ :=
  ∑ d ∈ Q.support, aeval (coordForm ℓ) (monomial d (Q.coeff d)) *
    rowForm 0 (ℓ 0) ^ (D - d.degree)

theorem degree_le_of_mem_support {Q : MvPolynomial (Option (Fin g)) ℂ} {D : ℕ}
    (hQ : Q.totalDegree ≤ D) {d : Option (Fin g) →₀ ℕ} (hd : d ∈ Q.support) :
    d.degree ≤ D :=
  (le_totalDegree hd).trans hQ

theorem isHomogeneous_segreHom (ℓ : Fin (g + 1) → σ → ℤ) {D : ℕ}
    {Q : MvPolynomial (Option (Fin g)) ℂ} (hQ : Q.totalDegree ≤ D) :
    (segreHom ℓ D Q).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have h1 : (aeval (coordForm ℓ) (monomial d (Q.coeff d))).IsHomogeneous (1 * d.degree) := by
    rw [aeval_def]
    exact (isHomogeneous_monomial _ rfl).eval₂ _ _ (fun r => isHomogeneous_C _ r)
      (isHomogeneous_coordForm ℓ)
  have h2 := (isHomogeneous_rowForm 0 (ℓ 0)).pow (D - d.degree)
  have := h1.mul h2
  rwa [one_mul, one_mul, Nat.add_sub_cancel' (degree_le_of_mem_support hQ hd)] at this

omit [Fintype σ] in
theorem eval_aeval {τ : Type*} (v : σ → ℂ) (Y : τ → MvPolynomial σ ℂ) (p : MvPolynomial τ ℂ) :
    eval v (aeval Y p) = eval (fun j => eval v (Y j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

/-- Evaluation of the homogenization at a point where the substituted forms are
`a • f` (`a` the value of `ℓ₀(y₀)`). -/
theorem eval_segreHom (ℓ : Fin (g + 1) → σ → ℤ) {D : ℕ}
    {Q : MvPolynomial (Option (Fin g)) ℂ} (hQ : Q.totalDegree ≤ D) (v : Fin 2 × σ → ℂ)
    (f : Option (Fin g) → ℂ) (h : ∀ j, eval v (coordForm ℓ j) = eval v (rowForm 0 (ℓ 0)) * f j) :
    eval v (segreHom ℓ D Q) = eval v (rowForm 0 (ℓ 0)) ^ D * eval f Q := by
  set a := eval v (rowForm 0 (ℓ 0))
  conv_rhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
  rw [segreHom, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hv : (fun j => eval v (coordForm ℓ j)) = a • f := funext fun j => h j
  rw [map_mul, map_pow, eval_aeval, hv,
    eval_smul_of_isHomogeneous (isHomogeneous_monomial (Q.coeff d) rfl)]
  rw [← Nat.add_sub_cancel' (degree_le_of_mem_support hQ hd)]
  rw [Nat.add_sub_cancel_left, pow_add]
  ring

/-- The value at the Segre vector `(1, z) ⊗ u`. -/
theorem eval_segreVec_segreHom (ℓ : Fin (g + 1) → σ → ℤ) {D : ℕ}
    {Q : MvPolynomial (Option (Fin g)) ℂ} (hQ : Q.totalDegree ≤ D) (z : ℂ) (u : σ → ℂ)
    (hu : ∑ i, (ℓ 0 i : ℂ) * u i ≠ 0) :
    eval (segreVec z u) (segreHom ℓ D Q) = (∑ i, (ℓ 0 i : ℂ) * u i) ^ D *
      eval (Option.elim · z fun i => (∑ k, (ℓ i.succ k : ℂ) * u k) / ∑ k, (ℓ 0 k : ℂ) * u k) Q := by
  rw [eval_segreHom ℓ hQ _ _ fun j => ?_, eval_rowForm_zero]
  cases j with
  | none => simp only [coordForm, Option.elim, eval_rowForm_one, eval_rowForm_zero]
  | some i =>
    simp only [coordForm, Option.elim, eval_rowForm_zero]
    field_simp

/-- A nonzero polynomial in `z, x₁, …, x_g` does not vanish at some `(z, f(x))`, if no
nonzero polynomial in `x₁, …, x_g` vanishes on all `f(x)` with `x` admissible. -/
theorem exists_eval_ne_zero {X' : Type*} (A : X' → Prop) (f : X' → Fin g → ℂ)
    (hf : ∀ Q : MvPolynomial (Fin g) ℂ, Q ≠ 0 → ∃ x, A x ∧ eval (f x) Q ≠ 0)
    {Q : MvPolynomial (Option (Fin g)) ℂ} (hQ : Q ≠ 0) :
    ∃ z x, A x ∧ eval (Option.elim · z (f x)) Q ≠ 0 := by
  set F := optionEquivLeft ℂ (Fin g) Q
  have hF : F ≠ 0 := by
    simpa [F] using (optionEquivLeft ℂ (Fin g)).injective.ne hQ
  obtain ⟨x, hx, hne⟩ := hf F.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hF)
  have hmap : F.map (eval (f x)) ≠ 0 := by
    intro h0
    apply hne
    have := congrArg (fun P => P.coeff F.natDegree) h0
    simpa [Polynomial.coeff_map] using this
  by_contra hcon
  push Not at hcon
  apply hmap
  refine Polynomial.funext fun z => ?_
  rw [Polynomial.eval_zero, ← optionEquivLeft_elim_eval]
  exact hcon z x hx

end S7c

end

end SectionConjecture.Masser
