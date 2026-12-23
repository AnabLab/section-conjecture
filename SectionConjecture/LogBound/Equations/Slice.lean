import SectionConjecture.LogBound.Equations.Ambient

/-!
# The point and time summands in Lemma 17.1

In the subspace of jets of the form f(x) + g(t), record the entire
point jet, including the constant coefficient, and the positive
degrees of the time jet. The constant term is thus counted only
once. The construction works for every arc through the centre.
-/

open MvPolynomial Module

namespace SectionConjecture.LogBound.Equations.Jet

noncomputable section

namespace Ambient

variable (σ : Type) (n : ℕ)

/-- Taking the constant coefficient of a positive-order jet. -/
def constant : Space ℂ σ (n + 1) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (aeval (0 : σ → ℂ)) <|
    fun p hp => vanish (⊥ : Ideal ℂ) (show (⊥ : Ideal ℂ) ^ (n + 1) = ⊥ by simp)
      (fun _ => Ideal.zero_mem _) p hp

theorem one_ne : (1 : Space ℂ σ (n + 1)) ≠ 0 := by
  intro h
  have he := congrArg (constant σ n) h
  rw [map_one, map_zero] at he
  exact one_ne_zero he

/-- The sum of the point jets and the pure time jets. -/
abbrev Joint := Space ℂ σ (n + 1) × (Fin n → ℂ)

/-- The point summand. -/
def point : Submodule ℂ (Joint σ n) := Submodule.prod ⊤ ⊥

/-- The time summand, including its constants. -/
def time : Submodule ℂ (Joint σ n) :=
  (Submodule.span ℂ {(1 : Space ℂ σ (n + 1))}).prod ⊤

/-- The intersection is exactly the line of constants. -/
theorem intersection : finrank ℂ (point σ n ⊓ time σ n : Submodule ℂ (Joint σ n)) = 1 := by
  unfold point time
  rw [Submodule.prod_inf_prod, top_inf_eq, inf_top_eq, (Submodule.prodEquiv _ _).finrank_eq,
    finrank_prod, finrank_span_singleton (one_ne σ n)]
  simp

/-- The dimension of the time summand. -/
theorem time_dim : finrank ℂ (time σ n) = n + 1 := by
  unfold time
  rw [(Submodule.prodEquiv _ _).finrank_eq, finrank_prod, finrank_span_singleton (one_ne σ n)]
  simp [Nat.add_comm]

variable {σ n}

/-- The positive time coefficients along the arc. Constants
contribute to the first factor of `Joint` only. -/
structure Arc (σ : Type) (n : ℕ) where
  positive : Space ℂ σ (n + 1) →ₗ[ℂ] (Fin n → ℂ)
  constants : positive 1 = 0

namespace Arc

variable (b : Arc σ n)

/-- Substitute the arc in the point summand and retain the
positive time coefficients already present. -/
def substitute : Joint σ n →ₗ[ℂ] time σ n where
  toFun x := ⟨(constant σ n x.1 • (1 : Space ℂ σ (n + 1)), b.positive x.1 + x.2),
    Submodule.mem_prod.mpr ⟨Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_singleton _)), trivial⟩⟩
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · simp [add_smul]
    · simp [add_add_add_comm]
  map_smul' c x := by
    apply Subtype.ext
    apply Prod.ext
    · simp [smul_smul]
    · simp [smul_add]

theorem fixed (x : time σ n) : b.substitute x = x := by
  obtain ⟨⟨u, v⟩, hu⟩ := x
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_prod.mp hu).1
  apply Subtype.ext
  simp [substitute, b.constants]

end Arc

variable {h R : ℕ} {ι τ : Type} [Fintype ι] [Finite σ]
  {c : σ → ℂ} {g : τ → MvPolynomial σ ℂ} {E : Relations.System ℂ ι h} {a : ι → ℂ}
  (b : Arc σ n) (F : Change (n + 1) c g E a) (he : E.At a) (hr : n + 1 ≤ R)

/-- The smooth slice used in Lemmas 12.2 and 17.1, with equations
given by the actual Taylor rows in the point summand. -/
def smooth (b : Arc σ n) (F : Change (n + 1) c g E a) (he : E.At a) (hr : n + 1 ≤ R) :
    Ranks.Smooth h (n + 1) where
  V := Joint σ n
  finite := by
    have := finite σ (n + 1)
    infer_instance
  point := point σ n
  time := time σ n
  eqs := (span (n + 1) R c g).prod ⊥
  eqs_le := Submodule.prod_mono le_top le_rfl
  one := intersection σ n
  time_dim := time_dim σ n
  r := Nat.card E.free
  parameters := Nat.le_sub_one_of_lt E.bound
  restrict := (restriction F he hr).choose.comp
    ((LinearMap.fst ℂ _ _).comp (point σ n).subtype)
  equations x hx := Submodule.mem_prod.mpr ⟨((restriction F he hr).choose_spec _).mp hx,
    (Submodule.mem_prod.mp x.property).2⟩
  substitute := b.substitute
  fixed := b.fixed

/-- The point cost in the rank table is the ambient dimension. -/
theorem point_rank : (smooth b F he hr).slice.x = finrank ℂ (Space ℂ σ (n + 1)) := by
  have := finite σ (n + 1)
  change finrank ℂ (point σ n) = _
  unfold point
  rw [(Submodule.prodEquiv _ _).finrank_eq, finrank_prod]
  simp

/-- The equation cost is the dimension of the span of the same
list of Taylor rows used at all the orders. -/
theorem equation_rank : (smooth b F he hr).slice.c = finrank ℂ (span (n + 1) R c g) := by
  have := finite σ (n + 1)
  change finrank ℂ ((span (n + 1) R c g).prod (⊥ : Submodule ℂ (Fin n → ℂ))) = _
  rw [(Submodule.prodEquiv _ _).finrank_eq, finrank_prod]
  simp

end Ambient

end
end SectionConjecture.LogBound.Equations.Jet
