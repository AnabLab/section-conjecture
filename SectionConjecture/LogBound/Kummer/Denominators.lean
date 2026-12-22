import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Flat.Basic

/-!
# Fixed powers of two for rational spans, Proposition 11.1 (`prop:kummer2`)

For a fixed set of operators, the intersection of its rational span
with the full integral endomorphism ring has a uniform denominator in
the integral span. We do not assume that the generating set is finite.
-/

open Module TensorProduct

namespace SectionConjecture.LogBound.Kummer.Two

noncomputable section

lemma clear_scalar (a : ℚ_[2]) :
    ∃ n : ℕ, ∃ r : ℤ_[2], algebraMap ℤ_[2] ℚ_[2] r = (2 ^ n : ℕ) • a := by
  obtain ⟨⟨x, y, hy⟩, he⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[2]) a
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hy
  obtain ⟨z, hz⟩ : y ∣ (2 : ℤ_[2]) ^ y.valuation := by
    nth_rw 1 [PadicInt.unitCoeff_spec hn]
    simp
  refine ⟨y.valuation, x * z, ?_⟩
  have he' : a * algebraMap ℤ_[2] ℚ_[2] y = algebraMap ℤ_[2] ℚ_[2] x := he
  rw [map_mul, ← he', mul_assoc, ← map_mul, ← hz, map_pow, map_ofNat,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

variable {L W : Type} [AddCommGroup L] [Module ℤ_[2] L] [AddCommGroup W]
  [Module ℤ_[2] W] [Module ℚ_[2] W] [IsScalarTower ℤ_[2] ℚ_[2] W]
  {f : L →ₗ[ℤ_[2]] W} {S : Set L}

def Clears (f : L →ₗ[ℤ_[2]] W) (S : Set L) (x : W) (n : ℕ) : Prop :=
  ∃ y ∈ Submodule.span ℤ_[2] S, f y = (2 ^ n : ℕ) • x

omit [Module ℚ_[2] W] [IsScalarTower ℤ_[2] ℚ_[2] W] in
lemma Clears.mono {x : W} {n m : ℕ} (h : Clears f S x n) (hle : n ≤ m) :
    Clears f S x m := by
  obtain ⟨y, hy, he⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨(2 ^ d : ℕ) • y, (Submodule.span ℤ_[2] S).smul_of_tower_mem _ hy,
    by rw [map_nsmul, he, ← mul_smul, ← pow_add, add_comm d]⟩

theorem clear_span {x : W} (h : x ∈ Submodule.span ℚ_[2] (f '' S)) :
    ∃ n, Clears f S x n := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨0, y, Submodule.subset_span hy, by simp⟩
  | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    obtain ⟨u, hu, eu⟩ := hn.mono (le_max_left n m)
    obtain ⟨v, hv, ev⟩ := hm.mono (le_max_right n m)
    exact ⟨max n m, u + v, (Submodule.span ℤ_[2] S).add_mem hu hv,
      by rw [map_add, eu, ev, smul_add]⟩
  | smul a x _ hx =>
    obtain ⟨n, y, hy, he⟩ := hx
    obtain ⟨m, r, hr⟩ := clear_scalar a
    refine ⟨n + m, r • y, (Submodule.span ℤ_[2] S).smul_mem _ hy, ?_⟩
    rw [map_smul, he, smul_comm, ← IsScalarTower.algebraMap_smul ℚ_[2] r x,
      hr, smul_assoc, pow_add, mul_smul]

theorem clear_list {ι : Type} [Finite ι] (x : ι → W)
    (hx : ∀ i, x i ∈ Submodule.span ℚ_[2] (f '' S)) :
    ∃ c, ∀ i, Clears f S (x i) c := by
  choose n hn using fun i => clear_span (hx i)
  obtain ⟨c, hc⟩ := Finite.exists_le n
  exact ⟨c, fun i => (hn i).mono (hc i)⟩


/-- The exponent works for every integral operator lying in the fixed
rational span. -/
theorem clear_lattice [IsNoetherian ℤ_[2] L] (hf : Function.Injective f)
    (S : Set L) :
    ∃ c : ℕ, ∀ x, f x ∈ Submodule.span ℚ_[2] (f '' S) →
      (2 ^ c : ℕ) • x ∈ Submodule.span ℤ_[2] S := by
  let A := Submodule.span ℚ_[2] (f '' S)
  let D := (A.restrictScalars ℤ_[2]).comap f
  obtain ⟨s, hs⟩ := (isNoetherian_def.mp (inferInstance : IsNoetherian ℤ_[2] L)) D
  have h (i : s) : f i ∈ Submodule.span ℚ_[2] (f '' S) := by
    change (i : L) ∈ D
    rw [← hs]
    exact Submodule.subset_span i.property
  obtain ⟨c, hc⟩ := clear_list _ h
  refine ⟨c, fun x hx => ?_⟩
  have hd : x ∈ Submodule.span ℤ_[2] (s : Set L) := by rw [hs]; exact hx
  let N := Submodule.span ℤ_[2] S
  change (2 ^ c : ℕ) • x ∈ N
  clear hx
  induction hd using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, he⟩ := hc ⟨y, hy⟩
    have e : v = (2 ^ c : ℕ) • y := hf (he.trans (map_nsmul f _ _).symm)
    rw [← e]
    exact hv
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [smul_add]; exact N.add_mem h₁ h₂
  | smul a _ _ h => rw [smul_comm]; exact N.smul_mem a h

variable (V : Type) [AddCommGroup V] [Module ℤ_[2] V]

abbrev Rational := ℚ_[2] ⊗[ℤ_[2]] V
abbrev extend := Module.End.baseChangeHom ℤ_[2] ℚ_[2] V

lemma extend_injective [Module.Free ℤ_[2] V] : Function.Injective (extend V) :=
  LinearMap.baseChangeHom_injective ..

lemma extend_trace [Module.Free ℤ_[2] V] [Module.Finite ℤ_[2] V]
    (X : Module.End ℤ_[2] V) :
    LinearMap.trace ℚ_[2] (Rational V) (extend V X) =
      algebraMap ℤ_[2] ℚ_[2] (LinearMap.trace ℤ_[2] V X) :=
  X.trace_baseChange ℚ_[2]

end
end SectionConjecture.LogBound.Kummer.Two
