import SectionConjecture.LogBound.LocalSplitting.ReceiverAuxiliary

/-!
# Receiver comparison with a single tuple of roots

Trperiod 982–1013. Keep the time, the exact errors and the estimate
on those errors together. Use these roots on both chart rings. A
single upper bound on the required depth suffices for all the lifts.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds HodgeBounds MarkedCharts MovingGates Specialize
open Radial Ground
open Real (exp)
open scoped Classical

variable {F X A K : Type} [Field F] [NormedField K]

/-- The powers used in the corrected truncation, with the estimates
for convergence on the auxiliary disk and the issued error depths.
The errors may vanish. -/
structure Corrected (p : Nat.Primes) (c n : ℕ) (R k ε : ℝ)
    (φ : F →+* K) (arc : X → PowerSeries F) (t : A) (err : X → A)
    (e : A → ℕ+) (θ : K) (x : X → K) (z : A → K) : Prop where
  time : z t ^ (e t : ℕ) = θ
  small : ‖z t‖ ^ (e t : ℕ) < 1
  scale : exp (-(c * Real.log p.val)) * (1 - ‖z t‖ ^ (e t : ℕ))⁻¹ ≤ exp (-R) / 2
  error : ∀ j, z (err j) ^ (e (err j) : ℕ) =
    x j - (PowerSeries.trunc (n + 1) (arc j)).eval₂ φ θ
  bound : ∀ j, ‖z (err j)‖ ^ (e (err j) : ℕ) ≤ exp (-R) / 2
  deep : ∀ j, ‖z (err j)‖ ^ (e (err j) : ℕ) ≤ exp (-(k ^ (1 + ε)))

variable {k I : Type} [CommRing k] {S : Bottom} (W : Coords S)
    {R : Type} [CommRing R] [Algebra (MvPolynomial (X ⊕ I) k) R]
    [Algebra.Etale (MvPolynomial (X ⊕ I) k) R] [Fintype X] [Fintype I]
    {qa : R →+* qbar} (l : Lift k qa (some : X ⊕ I → Option (X ⊕ I)))
    (π : S.A →+* R)
    (D : Control l.map (π ∘ W.u)) (B : Control (marked W (qa.comp π)) W.u)
    {J : Type} [Fintype A] [Fintype J] {E : IntermediateField ℚ qbar}
    {d : Axes J} (o : Emb qbar) {z : A → completedAt o.base}
    {V H : Type} {ψ : F →+* qbar} {v : Emb qbar} {p : Nat.Primes} {b : ℕ}
    (U : Rule ψ v p b) [Fintype H] {a : ℕ} {M L : ℝ}
    (w : V → ℕ) (c : ℕ) (P : Chart ψ V H a M L) (y : H → Small ψ v U.t b)

/-- With one depth bound and the two centre identities, the corrected
tuple suffices for the whole comparison in the common variables. -/
theorem Corrected.compare (hπ : π (W.u 0) = 0)
    (hE : ∀ x, ψ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+)
    (t : A) (err : X → A) (n : ℕ) (index : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    (θ : completedAt o.base) (x : X → qbar)
    (ha : ∀ i : X ⊕ I, qa (coord k R i) =
      i.elim (fun j => ψ (P.center (index j))) (fun _ => 0))
    (E' : IntermediateField ℚ qbar) (hL : 0 ≤ L) (ho : o.base = some p)
    {r R₀ k₀ ε : ℝ} (hr : 0 ≤ r) (hB : chartDepth W.Var (B.slope o) 0 ≤ r)
    (hR : chartDepth (X ⊕ I) (D.slope o) r ≤ R₀)
    (h : Corrected p c n R₀ k₀ ε (o.cHom.comp ψ)
      (U.arc w c P y ∘ index) t err eA θ (o.cHom ∘ x) z) :
    let u := Axes.arc U w c P y E eA e t err n index δ hE hd
    let v := Axes.common E' e δ hd
    ∃ (qb : R →+* qbar) (l' : Lift k qb (freeze : X ⊕ I → Option I)),
      (∀ i : X ⊕ I, qb (coord k R i) = i.elim x (fun _ => 0)) ∧
      (∀ a, spec o.cHom z (l.read u a) = up o.cHom (l'.read v a)) ∧
      (∀ a, spec o.cHom z ((u.plug (l.increments W π)).run (W.baseSeries (qa.comp π) a)) =
        up o.cHom ((v.plug (l'.increments W π)).run (W.baseSeries (qb.comp π) a))) := by
  have hle := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hR)) zero_le_two
  exact compare_at W l π D B o z U w c P y hπ hE eA e t err n index δ hd θ x ha
    h.time h.error E' (arc_auxiliary W l π D B o z U w c P y hE eA e t err n index δ hd
      hL ho hr hB h.small (h.scale.trans hle) (fun j => (h.bound j).trans hle))

end SectionConjecture.LogBound.LocalSplitting.Receiver
