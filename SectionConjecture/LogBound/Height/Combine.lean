import SectionConjecture.LogBound.Height.Length
import SectionConjecture.LogBound.Projection.Combine

/-!
# Uniform normalized heights in (11.2)

The arithmetic graph includes every parameter and a fixed field of
coefficients. Each form controls a fixed list of integral endomorphisms.
Neither estimate is assumed as a classical input.
-/

open Filter SAV

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open AV Kummer Kummer.Two FixedField
open SectionConjecture.LogBound.Projection (Form integral)

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  (d : c.Prepared u)

/-- Geometrically constant point on the target, in the original
embedding of the arithmetic field. -/
def Constant (π : Projector G p) (x : π.A.Point ℂ_[p]) : Prop :=
  ∃ y : π.A.Point (algebraicClosure π.F ℂ_[p]),
    π.A.map (algebraicClosure π.F ℂ_[p]).val y = x

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- A normalized seminorm separating P from the complement of Q.
The exponent a is allowed to depend on the *fixed* generator list. -/
def Weight (π : Projector G p) (P Q : π.A.Point ℂ_[p] → Prop) : Prop :=
  ∀ (t : ℕ) (v : Fin t → LogBound.Projection.ring π.A ℂ_[p]),
    ∃ a : ℕ → ℕ, d.SmallIndex a ∧ ∀ᶠ j in atTop,
      ∃ H : Separates (action π.A (d.arithmetic (π.model c) j)) P Q,
        ∀ i, H.val ((v i).val (d.projected (π.model c) j)) ≤ (2 : ℝ) ^ a j

def HeightAt (π : Projector G p) (t a j : ℕ) : Prop :=
  ((integral π.A ℂ_[p]).overField (d.arithmetic (π.model c) j)).HeightBound
    (d.projected (π.model c) j) t a

/-- Proposition 11.1 (`prop:kummer2`), a finite list of generators
of the integral endomorphism group in exactly the format of
`Order.HeightBound`. Use `Module.Finite.exists_fin` and the finite
sum description of the span. -/
theorem generators (hi : IntegralEndomorphisms) (π : Projector G p) :
    ∃ (t : ℕ) (v : Fin t → LogBound.Projection.ring π.A ℂ_[p]),
      ∀ φ ∈ (integral π.A ℂ_[p]).lattice,
        ∃ w : Fin t → ℤ, φ = ∑ i, w i • (v i).val := by
  have := (hi π.F ℂ_[p] π.A).1
  obtain ⟨t, v, hv⟩ :=
    Module.Finite.exists_fin (R := ℤ) (M := LogBound.Projection.ring π.A ℂ_[p])
  refine ⟨t, v, fun φ hφ => ?_⟩
  have hm : (⟨φ, hφ⟩ : LogBound.Projection.ring π.A ℂ_[p]) ∈
      Submodule.span ℤ (Set.range v) := hv ▸ Submodule.mem_top
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
  refine ⟨w, ?_⟩
  have h := congrArg (LogBound.Projection.ring π.A ℂ_[p]).subtype hw
  rw [map_sum] at h
  simp only [map_zsmul] at h
  exact h.symm

/-- Proposition 11.1 (`prop:kummer2`), bound one normalized length.
Apply both estimates to the same generating tuple, then use
`Kummer.length_sum`. If the exponents are a and b, the sum of
the bounds is at most 2^(a+b+1). -/
theorem height_at_of_weights (hi : IntegralEndomorphisms)
    (π : Projector G p) (hg : d.Weight π (fun _ => True) (Constant π))
    (hn : d.Weight π (Constant π) Kummer.torsion) :
    ∃ (t : ℕ) (a : ℕ → ℕ), d.SmallIndex a ∧ ∀ᶠ j in atTop, d.HeightAt π t (a j) j := by
  obtain ⟨t, v, hv⟩ := generators hi π
  obtain ⟨a, ha, hH⟩ := hg t v
  obtain ⟨b, hb, hJ⟩ := hn t v
  refine ⟨t, fun j => a j + b j + 1, (ha.add hb).add (smallIndex_const d 1), ?_⟩
  filter_upwards [hH, hJ] with j ⟨H, hH⟩ ⟨J, hJ⟩
  obtain ⟨L, hL⟩ := length_sum H J
  refine ⟨L, fun i => (v i).val, fun i => (v i).property, hv, fun i => ?_⟩
  rw [hL]
  have h₁ : (1 : ℝ) ≤ 2 ^ a j := one_le_pow₀ one_le_two
  have h₂ : (1 : ℝ) ≤ 2 ^ b j := one_le_pow₀ one_le_two
  refine (add_le_add (hH i) (hJ i)).trans ?_
  rw [pow_succ, pow_add]
  nlinarith

/-- Proposition 11.1 (`prop:kummer2`), make the estimates uniform
over a finite list. Take a common upper bound for t and a pointwise
maximum of the exponents. Use `Order.HeightBound.mono` and
`Filter.eventually_all`. The empty list is allowed. -/
theorem heights_of_each (h : ∀ π : Projector G p,
    ∃ (t : ℕ) (a : ℕ → ℕ), d.SmallIndex a ∧ ∀ᶠ j in atTop, d.HeightAt π t (a j) j) :
    d.Heights := by
  classical
  intro r π
  choose t a ha hj using fun i => h (π i)
  have hs (s : Finset (Fin r)) : d.SmallIndex (fun j => ∑ i ∈ s, a i j) := by
    induction s using Finset.induction_on with
    | empty => simpa using smallIndex_const d 0
    | insert i s hi ih => simpa [Finset.sum_insert hi] using (ha i).add ih
  refine ⟨∑ i, t i, _, hs Finset.univ, ?_⟩
  filter_upwards [eventually_all.mpr hj] with j hj i
  exact (hj i).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    (Finset.single_le_sum (f := fun i => a i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared
