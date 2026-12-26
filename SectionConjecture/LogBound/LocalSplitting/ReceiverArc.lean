import SectionConjecture.LogBound.LocalSplitting.ReceiverArguments
import SectionConjecture.LogBound.LocalSplitting.ReceiverResidue

/-!
# The ordinary receiver comparison on the corrected arc

Trperiod 982–1013. An algebraic common point results from the actual
time and correction equations at an auxiliary tuple. The comparison
is formal in every common variable, including the ones to be given
unit values afterwards.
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

variable {I J : Type} [Fintype I] [Fintype J]
variable {F V D : Type} [Field F] {ψ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule ψ v p b)
  [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart ψ V D a H L) (y : D → Small ψ v U.t b)
  {A X K : Type} [Fintype A] [Fintype X] [NormedField K] [CompleteSpace K]
  {E E' : IntermediateField ℚ qbar} {d : Axes J}

variable {k R : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial (X ⊕ I) k) R]
  [Algebra.Etale (MvPolynomial (X ⊕ I) k) R] {qa : R →+* qbar}
  (l : Lift k qa (some : X ⊕ I → Option (X ⊕ I)))

theorem compare_arc (hE : ∀ x, ψ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+)
    (t : A) (r : X → A) (n : ℕ) (slot : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    (σ : qbar →+* K) (z : A → K) (θ : K) (x : X → qbar)
    (ha : ∀ i : X ⊕ I, qa (coord k R i) =
      i.elim (fun j => ψ (P.center (slot j))) (fun _ => 0))
    (ht : z t ^ (eA t : ℕ) = θ)
    (hr : ∀ i, z (r i) ^ (eA (r i) : ℕ) =
      σ (x i) - (PowerSeries.trunc (n + 1) (U.arc w c P y (slot i))).eval₂ (σ.comp ψ) θ)
    {z' : J → K} (hb : ∀ i, z' i ≠ 0) (E' : IntermediateField ℚ qbar) :
    let u := Axes.arc U w c P y E eA e t r n slot δ hE hd
    let v := Axes.common E' e δ hd
    (∀ i, Absolute σ (Sum.elim z z') (u.val i)) →
    (∀ a, Absolute σ (Sum.elim z z') (l.read u a)) →
    ∃ (qb : R →+* qbar) (l' : Lift k qb (freeze : X ⊕ I → Option I)),
      (∀ i : X ⊕ I, qb (coord k R i) = i.elim x (fun _ => 0)) ∧
      (∀ a, (spec σ z (l.read u a)).coeff 0 = σ (qb a)) ∧
      (∀ a, spec σ z (l.read u a) = up σ (l'.read v a)) := by
  intro u v hu hconv
  let h (i : X ⊕ I) := i.elim x (fun _ => 0) - qa (coord k R i)
  have he (i : X ⊕ I) : spec σ z (u.val i) =
      HahnSeries.C (σ (h i)) + up σ ((freeze i).elim 0 v.val) := by
    have eq := spec_arguments U w c P y (E' := E') hE eA e t r n slot δ hd σ z θ
      (fun j => σ (x j)) ht hr i
    refine eq.trans ?_
    unfold h
    rw [ha]
    cases i <;> simp [v]
  obtain ⟨qb, hq, hres⟩ := exists_centre l u v σ z hb hconv hu h he
  obtain ⟨l'⟩ := exists_lift (k := k) qb (freeze : X ⊕ I → Option I)
  refine ⟨qb, l', fun i => ?_, hres, read_spec l l' u v σ z hb hconv hres hu (fun i => ?_)⟩
  · rw [hq]
    unfold h
    abel
  · rw [hq, map_add, add_sub_cancel_left]
    exact he i

end Receiver
end SectionConjecture.LogBound.LocalSplitting
