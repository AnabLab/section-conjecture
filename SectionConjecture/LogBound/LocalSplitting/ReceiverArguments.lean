import SectionConjecture.LogBound.LocalSplitting.ReceiverInputs

/-!
# Specializing the time and error roots in the ordinary arguments

Trperiod 982–1013. Every corrected slot becomes a constant. All common
coordinates retain their full powers as series.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates Specialize
open Real (exp)

open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open Radial Ground
open scoped Classical

namespace Receiver

variable {I J : Type} [Fintype I] [Fintype J] (φ : I ↪ J)

private theorem rename_X (i : I) :
    Puiseux.rename φ (sew I qbar (MvPowerSeries.X i)) = sew J qbar (MvPowerSeries.X (φ i)) := by
  rw [sew_X, rename_single, sew_X]
  have h : pad φ (Pi.single i (1 : ℤ)) = Pi.single (φ i) 1 := by
    funext j
    by_cases hj : j ∈ Set.range φ
    · obtain ⟨l, rfl⟩ := hj
      simp [Pi.single_apply, φ.injective.eq_iff]
    · rw [pad_off _ _ hj, Pi.single_eq_of_ne (fun e => hj ⟨i, e.symm⟩)]
  rw [h]

theorem rename_power (e : J → ℕ+) (i : I) :
    Puiseux.rename φ (Axes.power (e ∘ φ) i) = Axes.power e (φ i) := by
  simp only [Axes.power, map_pow, rename_X, Function.comp_apply]

theorem rename_corrected (e : J → ℕ+) (t r : I) (n : ℕ) (c : ℕ → qbar) :
    Puiseux.rename φ (Axes.corrected (e ∘ φ) t r n c) =
      Axes.corrected e (φ t) (φ r) n c := by
  simp only [Axes.corrected, map_add, map_sum, map_mul, map_pow, rename_X, sew_C,
    HahnSeries.C_apply, rename_single, map_zero, Function.comp_apply]

variable {F V D : Type} [Field F] {ψ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule ψ v p b)
  [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart ψ V D a H L) (y : D → Small ψ v U.t b)
  {A X K : Type} [Fintype A] [Fintype X] [NormedField K] [CompleteSpace K]
  {E E' : IntermediateField ℚ qbar} {d : Axes J}

/-- Freeze the designated coordinates but continue varying Δ. -/
def freeze (i : X ⊕ I) : Option I := i.elim (fun _ => none) some

omit [Fintype I] [Fintype X] in
theorem spec_arguments (hE : ∀ x, ψ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+)
    (t : A) (r : X → A) (n : ℕ) (slot : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    (σ : qbar →+* K) (z : A → K) (θ : K) (x : X → K)
    (ht : z t ^ (eA t : ℕ) = θ)
    (hr : ∀ i, z (r i) ^ (eA (r i) : ℕ) =
      x i - (PowerSeries.trunc (n + 1) (U.arc w c P y (slot i))).eval₂ (σ.comp ψ) θ)
    (i : X ⊕ I) :
    spec σ z ((Axes.arc U w c P y E eA e t r n slot δ hE hd).val i) =
      HahnSeries.C (i.elim (fun j => x j - σ (ψ (P.center (slot j)))) (fun _ => 0)) +
        up σ ((freeze i).elim 0 (Axes.common E' e δ hd).val) := by
  cases i with
  | inl i =>
    change spec σ z (Axes.corrected (Sum.elim eA e) (Function.Embedding.inl t)
      (Function.Embedding.inl (r i)) n
      (U.increment w c P y (slot i))) = HahnSeries.C (x i - σ (ψ (P.center (slot i)))) + up σ 0
    rw [← rename_corrected Function.Embedding.inl (Sum.elim eA e) t (r i),
      spec_rename_inl, map_zero, add_zero]
    exact congrArg HahnSeries.C (U.eval_corrected w c P y eA t (r i) n σ z (slot i) θ (x i) ht (hr i))
  | inr i =>
    change spec σ z (Axes.power (Sum.elim eA e) (Function.Embedding.inr (δ i))) =
      HahnSeries.C 0 + up σ (Axes.power e (δ i))
    rw [← rename_power Function.Embedding.inr (Sum.elim eA e) (δ i), spec_rename_inr, map_zero, zero_add]
    rfl

end Receiver
end SectionConjecture.LogBound.LocalSplitting
