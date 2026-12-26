import SectionConjecture.LogBound.LocalSplitting.CorrectedDistance
import SectionConjecture.LogBound.LocalSplitting.PullbackRight
import SectionConjecture.LogBound.TorusExpansion.OrdinaryRecord

/-!
# Specializing at the marked ordinary point

Trperiod 982–1013 and trmark 119–141. On the full translated cover
use the corrected tuple once. The left restriction is determined by
the selected slots and the separation radius. The right restriction
stays at the origin on its étale neighbourhood. The same point gives
the comparison on both chart rings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds HodgeBounds MarkedCharts MovingGates Specialize Radial Ground
open scoped Classical

variable {k A B D : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [CommRing D] (m : D →+* A) (E : Type) [CommRing E] [Algebra D E]
    {X I J T Y : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype T]
    (q : A →ₐ[k] k) (a : Sol q.toRingHom (Cover m E)) (χ : k →+* qbar)
    (j r : B →ₐ[k] A) (q₀ v₀ : B →ₐ[k] k)
    (u : Y → B) (s : X → Y) (δ : I → B)

local notation "ι" => algebraMap A (Cover m E)
local notation "Z" => X ⊕ I
local notation "slots" => Sum.elim (j ∘ u ∘ s) (r ∘ δ)
local notation "qa" => origin m q χ a

/-- Restricting any point over the origin evaluates each ordinary
argument at its original centre. -/
theorem at_argument (hj : q.comp j = q₀) :
    (qa).comp ((ι).comp j.toRingHom) = χ.comp q₀.toRingHom := by
  refine RingHom.ext fun b => congrArg χ ?_
  change a (algebraMap A _ (j b)) = q₀ b
  rw [Sol.commutes]
  exact DFunLike.congr_fun hj b

variable {S : Bottom} (W : Coords S) (π : S.A →+* Cover m E)
    {E₀ : IntermediateField ℚ qbar} {d : Axes J}
    (o : Emb qbar) {z : T → completedAt o.base}
    {F V H : Type} [Field F] {ψ : F →+* qbar} {ω : Emb qbar} {p : Nat.Primes} {b : ℕ}
    (U : Rule ψ ω p b) [Fintype H] {α : ℕ} {M L : ℝ}
    (w : V → ℕ) (c : ℕ) (P : Chart ψ V H α M L) (y : H → Small ψ ω U.t b)

section Independent

variable {B' : Type} [CommRing B'] [Algebra k B'] (r' : B' →ₐ[k] A)
  (q₁ : B' →ₐ[k] k) (δ' : I → B')

local notation "slots'" => Sum.elim (j ∘ u ∘ s) (r' ∘ δ')

/-- The separation test on the left determines the marked representative.
On the independent right chart the common variables retain their own
origin, using étaleness only on the indicated principal neighbourhood. -/
theorem compare_independent [Algebra.Etale D E]
    (het : (MvPolynomial.aeval (R := k) slots').toRingHom.Etale)
    (hj : q.comp j = q₀) (hr : q.comp r' = q₁)
    (he : ∃ f : B', IsUnit (r' f) ∧
      (MvPolynomial.aeval (R := k) (algebraMap B' (Localization.Away f) ∘ δ')).toRingHom.Etale)
    (hπ : π (W.u 0) = 0) (hE : ∀ x, ψ x ∈ E₀) (eT : T → ℕ+) (e : J → ℕ+)
    (t : T) (err : X → T) (n : ℕ) (index : X → V) (Δ : I → J) (hd : ∀ i, Δ i ∈ d.free)
    (θ : completedAt o.base) (E₁ : IntermediateField ℚ qbar) (hL : 0 ≤ L) (ho : o.base = some p)
    {R₀ k₀ ε η : ℝ}
    (hsep : ∀ v : B →+* qbar, v.comp (algebraMap k B) = χ →
      (∀ i, ‖o.cHom (v (u i)) - o.cHom (χ (q₀ (u i)))‖ ≤ η) →
      (∀ i, v (u (s i)) = χ (v₀ (u (s i)))) → v = χ.comp v₀.toRingHom)
    (h : Corrected p c n R₀ k₀ ε (o.cHom.comp ψ)
      (U.arc w c P y ∘ index) t err eT θ (fun i => o.cHom (χ (v₀ (u (s i))))) z) :
    letI := coordinates (k := k) m E slots'
    let f := Axes.arc U w c P y E₀ eT e t err n index Δ hE hd
    let g := Axes.common E₁ e Δ hd
    ∀ (l : Lift k qa (some : Z → Option Z))
      (C : Control l.map (π ∘ W.u)) (C' : Control (marked W ((qa).comp π)) W.u) (ρ : ℝ),
      0 ≤ ρ → chartDepth W.Var (C'.slope o) 0 ≤ ρ → chartDepth Z (C.slope o) ρ ≤ R₀ →
      Locates l (fun i => ι (j (u i))) η R₀ →
      (∀ i : Z, qa (coord k (Cover m E) i) =
        i.elim (fun i => ψ (P.center (index i))) (fun _ => 0)) →
      ∃ (qb : Cover m E →+* qbar) (l' : Lift k qb (freeze : Z → Option I)),
        qb.comp ((ι).comp j.toRingHom) = χ.comp v₀.toRingHom ∧
        qb.comp ((ι).comp r'.toRingHom) = χ.comp q₁.toRingHom ∧
        (∀ x, spec o.cHom z (l.read f x) = up o.cHom (l'.read g x)) ∧
        (∀ x, spec o.cHom z ((f.plug (l.increments W π)).run (W.baseSeries ((qa).comp π) x)) =
          up o.cHom ((g.plug (l'.increments W π)).run (W.baseSeries (qb.comp π) x))) := by
  let := coordinates (k := k) m E slots'
  have := cover_etale m E slots' het
  intro f g l C C' ρ hρ hC' hC hl ha
  let x := fun i => χ (v₀ (u (s i)))
  obtain ⟨qb, l', hh, hc, hm⟩ := Corrected.compare W l π C C' o U w c P y hπ
    hE eT e t err n index Δ hd θ x ha E₁ hL ho hρ hC' hC h
  refine ⟨qb, l', hsep _ ?_ ?_ ?_, ?_, hc, hm⟩
  · exact argument_ground slots' j (same_ground o.cHom z l l' f g hc)
  · intro i
    have hn := Corrected.near l l' o U w c P y hE eT e t err n index Δ hd θ x E₁
      hL ho hl h hc i
    have e₀ := RingHom.congr_fun (at_argument m E q a χ j q₀ hj) (u i)
    change qa (ι (j (u i))) = χ (q₀ (u i)) at e₀
    rw [← e₀]
    exact hn
  · intro i
    have h₀ := hh (.inl i)
    change qb (ι (MvPolynomial.aeval slots' (MvPolynomial.X (Sum.inl i)))) = x i at h₀
    rw [MvPolynomial.aeval_X] at h₀
    exact h₀
  · exact (same_right_arc m E r' δ' (j ∘ u ∘ s) he o.cHom z U w c P y hE eT e t err n
      index Δ hd E₁ l l' hc).symm.trans (at_argument m E q a χ r' q₁ hr)

end Independent

/-- The separation input is `Interpolation.ordinary_eq` at the
marked representative. The numerical hypotheses use the same
depth for the original comparison and the additional generators. -/
theorem compare_pair [Algebra.Etale D E] (het : (MvPolynomial.aeval (R := k) slots).toRingHom.Etale)
    (hj : q.comp j = q₀) (hr : q.comp r = q₀)
    (he : ∃ f : B, IsUnit (r f) ∧
      (MvPolynomial.aeval (R := k) (algebraMap B (Localization.Away f) ∘ δ)).toRingHom.Etale)
    (hπ : π (W.u 0) = 0) (hE : ∀ x, ψ x ∈ E₀) (eT : T → ℕ+) (e : J → ℕ+)
    (t : T) (err : X → T) (n : ℕ) (index : X → V) (Δ : I → J) (hd : ∀ i, Δ i ∈ d.free)
    (θ : completedAt o.base) (E₁ : IntermediateField ℚ qbar) (hL : 0 ≤ L) (ho : o.base = some p)
    {R₀ k₀ ε η : ℝ}
    (hsep : ∀ v : B →+* qbar, v.comp (algebraMap k B) = χ →
      (∀ i, ‖o.cHom (v (u i)) - o.cHom (χ (q₀ (u i)))‖ ≤ η) →
      (∀ i, v (u (s i)) = χ (v₀ (u (s i)))) → v = χ.comp v₀.toRingHom)
    (h : Corrected p c n R₀ k₀ ε (o.cHom.comp ψ)
      (U.arc w c P y ∘ index) t err eT θ (fun i => o.cHom (χ (v₀ (u (s i))))) z) :
    letI := coordinates (k := k) m E slots
    let f := Axes.arc U w c P y E₀ eT e t err n index Δ hE hd
    let g := Axes.common E₁ e Δ hd
    ∀ (l : Lift k qa (some : Z → Option Z))
      (C : Control l.map (π ∘ W.u)) (C' : Control (marked W ((qa).comp π)) W.u) (ρ : ℝ),
      0 ≤ ρ → chartDepth W.Var (C'.slope o) 0 ≤ ρ → chartDepth Z (C.slope o) ρ ≤ R₀ →
      Locates l (fun i => ι (j (u i))) η R₀ →
      (∀ i : Z, qa (coord k (Cover m E) i) =
        i.elim (fun i => ψ (P.center (index i))) (fun _ => 0)) →
      ∃ (qb : Cover m E →+* qbar) (l' : Lift k qb (freeze : Z → Option I)),
        qb.comp ((ι).comp j.toRingHom) = χ.comp v₀.toRingHom ∧
        qb.comp ((ι).comp r.toRingHom) = χ.comp q₀.toRingHom ∧
        (∀ x, spec o.cHom z (l.read f x) = up o.cHom (l'.read g x)) ∧
        (∀ x, spec o.cHom z ((f.plug (l.increments W π)).run (W.baseSeries ((qa).comp π) x)) =
          up o.cHom ((g.plug (l'.increments W π)).run (W.baseSeries (qb.comp π) x))) :=
  compare_independent m E q a χ j q₀ v₀ u s W π o U w c P y r q₀ δ het hj hr he
    hπ hE eT e t err n index Δ hd θ E₁ hL ho hsep h

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
