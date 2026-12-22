import SectionConjecture.AbelianVarieties.Tangent
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The global logarithm test

The tuple of logarithms at the places over p is formed before extending
scalars. Thus (6.1) requires a *single* list of p-adic coefficients.
-/

open SAV TensorProduct

namespace SectionConjecture.AV

noncomputable section

variable {K : Type} [Field K] {A : AbVar K}

/-- Mordell–Weil points with p-adic coefficients. The scalar factor comes first
for the scalar extension API. -/
abbrev MordellWeil (A : AbVar K) (p : ℕ) [Fact p.Prime] :=
  ℚ_[p] ⊗[ℤ] A.Point K

namespace MordellWeil

variable (p : ℕ) [Fact p.Prime] {W : Type} [AddCommGroup W] [Module ℚ_[p] W]

/-- Extension of an additive tuple of local logarithms by p-adic linearity. -/
def extend (f : A.Point K →+ W) : MordellWeil A p →ₗ[ℚ_[p]] W :=
  LinearMap.liftBaseChange ℚ_[p] f.toIntLinearMap

@[simp] theorem extend_tmul (f : A.Point K →+ W) (c : ℚ_[p]) (x : A.Point K) :
    extend p f (c ⊗ₜ[ℤ] x) = c • f x :=
  LinearMap.liftBaseChange_tmul _ _ _ _

theorem range_extend (f : A.Point K →+ W) :
    LinearMap.range (extend p f) = Submodule.span ℚ_[p] (Set.range f) :=
  LinearMap.range_liftBaseChange _ _

theorem mem_range_extend_iff (f : A.Point K →+ W) (v : W) :
    v ∈ LinearMap.range (extend p f) ↔
    ∃ c : A.Point K →₀ ℚ_[p], (c.sum fun x a => a • f x) = v := by
  rw [range_extend]
  exact Finsupp.mem_span_range_iff_exists_finsupp

theorem diagonal_mem (f : A.Point K →+ W) (x : A.Point K) :
    f x ∈ LinearMap.range (extend p f) :=
  ⟨1 ⊗ₜ[ℤ] x, by rw [extend_tmul, one_smul]⟩

end MordellWeil

namespace OriginChart

/-- A local group logarithm in the chart O. The condition ties every value
to the limit in (L). Producing such a map is a separate analytic theorem. -/
structure Logarithm (O : OriginChart A) (L : Type) [Field L] [Algebra K L]
    [TopologicalSpace L] where
  log : A.Point L →+ (O.R → L)
  spec : ∀ y, O.HasLog y (log y)

theorem Logarithm.unique {O : OriginChart A} {L : Type} [Field L] [Algebra K L]
    [TopologicalSpace L] [T2Space L] (u v : O.Logarithm L) : u.log = v.log :=
  AddMonoidHom.ext fun y => (u.spec y).unique (v.spec y)

variable {ι : Type} {L : ι → Type} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  [∀ i, TopologicalSpace (L i)] {O : OriginChart A} (u : ∀ i, O.Logarithm (L i))

/-- Simultaneous image of a rational point in all local logarithm spaces. -/
def logTuple : A.Point K →+ (∀ i, O.R → L i) :=
  AddMonoidHom.pi fun i => (u i).log.comp (A.map (Algebra.ofId K (L i)))

variable (p : ℕ) [Fact p.Prime] [∀ i, Algebra ℚ_[p] (L i)]

/-- The space ℒₚ(A/K) of draft §6. The index family for the test runs
through the places over p with their completions. -/
def logSpace : Submodule ℚ_[p] (∀ i, O.R → L i) :=
  LinearMap.range (MordellWeil.extend p (logTuple u))

/-- Condition (6.1) (`eq:mv`) for the tuple of points after taking the
map to the Jacobian. -/
def passes (y : ∀ i, A.Point (L i)) : Prop :=
  (fun i => (u i).log (y i)) ∈ logSpace u p

theorem passes_iff (y : ∀ i, A.Point (L i)) :
    passes u p y ↔ ∃ c : A.Point K →₀ ℚ_[p], ∀ i,
      (c.sum fun x a => a • (u i).log (A.map (Algebra.ofId K (L i)) x)) = (u i).log (y i) := by
  unfold passes logSpace
  rw [MordellWeil.mem_range_extend_iff]
  refine exists_congr fun c => ?_
  rw [funext_iff]
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  rfl

/-- Necessity in the second test of Criterion 6.1 (`crit:sc`). -/
theorem passes_diagonal (x : A.Point K) :
    passes u p (fun i => A.map (Algebra.ofId K (L i)) x) :=
  MordellWeil.diagonal_mem p (logTuple u) x

end OriginChart
end

end SectionConjecture.AV
