import SectionConjecture.LogBound.LocalSplitting.Substitution
import SectionConjecture.LogBound.FullRows.LeafMatched

/-!
# The evaluated moving and seed identities at the matched lifts

Proof-InternalSpecialization §1: for every admissible shared tuple,
`T⁻_{a,i}(t*, e*, z) = T⁻_{b,ρ(i)}(z)` in the matched coordinates. At one matched lift this is the
equality of the frozen units of the two leaf gates at the receiver. The arc leaf gate is the
Fourier conjugate of the sampled operator of the moving gate of the matched markings `γ`,
substituted at the arc argument (variables `A ⊕ B`), and of the stationary seed. The common leaf
gate is built in the same way at the common argument (variables `B`). The seed, the ports, the
preparations and the template permutation are the same on both sides ("the stationary seeds,
reference instructions, pivot positions, projections, fills, shifts and rounding are common").

* `evalM_phase_seed_eq`: one seed gate on both sides has the same evaluation at every phased
  argument, for the same cusp determination (the input `eqS` of `FullRows.leafGate_matched`).
* `frozenUnit_split`: **the frozen units of the matched arc and common leaf gates agree.** Its
  inputs are `Substitution.evalM_phase_gate_subst_eq` for the moving gates and
  `evalM_phase_seed_eq` for the seeds.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize FullRows FourierGates
open PadicSchanuel.LocalWeights

/-! ## The seed identity -/

/-- **One seed gate on both sides.** If the seed variables `I'` sit in `J` and in `J'` with the
same values, and the same of them are the sampling variable and the cusp root, then the seed gate
has the same evaluation at every phased argument, for the same cusp determination. This is the
input `eqS` of `FullRows.leafGate_matched`. -/
theorem evalM_phase_seed_eq {I' J J' X W : Type} [Fintype I'] [DecidableEq J] [DecidableEq J']
    [Fintype X] [DecidableEq X] [NormedField W] (σ : qbar →+* W) (g : Air I' qbar X) (js jc : J)
    (js' jc' : J') (n d : ℕ) {ω θ θ' : W} (hθ : θ = θ') {y : J → W} {y' : J' → W} {ψ : I' → J}
    {ψ' : I' → J'} (hy : y ∘ ψ = y' ∘ ψ') (hs : ∀ i, ψ i = js ↔ ψ' i = js')
    (hc : ∀ i, ψ i = jc ↔ ψ' i = jc') (u : Fin n) (b : Fin d) :
    evalM σ (FourierPump.phase js jc n d ω θ y u b ∘ ψ) g.val =
      evalM σ (FourierPump.phase js' jc' n d ω θ' y' u b ∘ ψ') g.val := by
  subst hθ
  rw [phase_comp_eq js jc js' jc' n d ω θ hy hs hc u b]

/-! ## The matched leaf gates -/

section Leaf

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {n d : ℕ} [NeZero n] [NeZero d]
  {V : Type} [Fintype V] [DecidableEq V] {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L]
  [DecidableEq L] (ρ : M.G → Equiv.Perm L) (D m : ℕ) {q : ℕ} (shear : Fin (q + 1) → Equiv.Perm L)
  {A B I' J J' K K' XS H P R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I'] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] [Field K] [Field K']
  [Fintype XS] [DecidableEq XS] [Fintype H] [DecidableEq H] [Fintype P] [DecidableEq P]
  [Fintype R] [DecidableEq R]

/-- **The matched arc and common leaf gates have equal frozen units** at the receiver. The arc
leaf gate (variables `J`, field `K`) samples the moving gate `gM` of the markings `γ` substituted
at the arc argument `s`, renamed by `ψM`, and the seed gate `gS`, renamed by `ψS`; the common leaf
gate (variables `J'`, field `K'`) does the same with the moving gate `gM'` at the common argument
`s'`, with `ψM'` and `ψS'`.
The hypotheses are those of `evalM_phase_gate_subst_eq`: specializing the time and error roots of
`s` at `a` gives `s'`, the arc tuple `y` gives them the values `a` and agrees with the common tuple
`y'` on the common variables, and the substitutions converge at the unphased tuples. The seed
sits at the same values on both sides, and the two cusp determinations agree:
`σ (φ ζ) = σ (φ' ζ')`. -/
theorem frozenUnit_split (E : LocalPriceExtension p) (σ : qbar →+* ℂ_[p]) {ω : ℂ_[p]}
    (hω : IsPrimitiveRoot ω n) (eM : Pump.Hub n d ((L × Bool × Fin D) × XS) × H ≃ P)
    (τ : Equiv.Perm P) (rel : R ≃ P) {js jc : J} (hj : js ≠ jc) (φ : K →+* qbar) {ζ : K}
    (h : IsPrimitiveRoot ζ d) {js' jc' : J'} (hj' : js' ≠ jc') (φ' : K' →+* qbar) {ζ' : K'}
    (h' : IsPrimitiveRoot ζ' d) (hζ : σ (φ ζ) = σ (φ' ζ')) (s : Subst V (A ⊕ B) qbar)
    (s' : Subst V B qbar) (hm : s.moved = s'.moved)
    (hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v)) {a : A → ℂ_[p]}
    (hspec : ∀ v ∈ s.moved, spec σ a (s.U v) = up σ (s'.U v))
    {γ : Fin (q + 1) → (M.F.A →+* Puiseux V qbar)} (hγ : ∀ i f, γ i f ∈ s.Rooted)
    (hγ' : ∀ i f, γ i f ∈ s'.Rooted) {ψM : A ⊕ B ↪ J} {ψM' : B ↪ J'} {y : J → ℂ_[p]}
    {y' : J' → ℂ_[p]} (ha : ∀ x, y (ψM (.inl x)) = a x)
    (hb : ∀ i, y (ψM (.inr i)) = y' (ψM' i)) (hsA : ∀ x, ψM (.inl x) ≠ js)
    (hcA : ∀ x, ψM (.inl x) ≠ jc) (hs : ∀ i, ψM (.inr i) = js ↔ ψM' i = js')
    (hc : ∀ i, ψM (.inr i) = jc ↔ ψM' i = jc') (hconv : ∀ i f, RunConv s σ (y ∘ ψM) (γ i f))
    (hconv' : ∀ i f, RunConv s' σ (y' ∘ ψM') (γ i f)) {gS : Air I' qbar XS} {ψS : I' ↪ J}
    {ψS' : I' ↪ J'} (hyS : y ∘ ψS = y' ∘ ψS') (hsS : ∀ i, ψS i = js ↔ ψS' i = js')
    (hcS : ∀ i, ψS i = jc ↔ ψS' i = jc') (hS : AbsoluteM σ (y ∘ ψS) gS.val)
    {gM : Air (A ⊕ B) qbar (L × Bool × Fin D)} {gM' : Air B qbar (L × Bool × Fin D)}
    (hgM : gM = gate HahnSeries.C ρ D m shear fun i => substMarking s (γ i) (hγ i))
    (hgM' : gM' = gate HahnSeries.C ρ D m shear fun i => substMarking s' (γ i) (hγ' i))
    (k₁ : AbsoluteM σ y (leafGate js jc n d φ h eM τ (sampledOp ψM ψS gM gS)).val)
    (k₂ : AbsoluteM σ y (leafGate js jc n d φ h eM τ (sampledOp ψM ψS gM gS)).inv)
    (k₁' : AbsoluteM σ y' (leafGate js' jc' n d φ' h' eM τ (sampledOp ψM' ψS' gM' gS)).val)
    (k₂' : AbsoluteM σ y' (leafGate js' jc' n d φ' h' eM τ (sampledOp ψM' ψS' gM' gS)).inv) :
    frozenUnit E σ y rel (leafGate js jc n d φ h eM τ (sampledOp ψM ψS gM gS)) k₁ k₂ =
      frozenUnit E σ y' rel (leafGate js' jc' n d φ' h' eM τ (sampledOp ψM' ψS' gM' gS))
        k₁' k₂' := by
  have hn1 : ‖ω‖ = 1 := FourierPump.norm_eq_one_of_pow_eq_one (NeZero.ne n) hω.pow_eq_one
  have hd1 : ‖σ (φ ζ)‖ = 1 := FourierPump.norm_eq_one_of_pow_eq_one (NeZero.ne d)
    (by rw [← map_pow, ← map_pow, h.pow_eq_one, map_one, map_one])
  have hS' : AbsoluteM σ (y' ∘ ψS') gS.val := hyS ▸ hS
  subst hgM hgM'
  exact leafGate_matched E σ hω eM τ rel hj φ h
    (absoluteM_gate_subst σ ρ D m shear s hγ hconv) hS hj' φ' h'
    (absoluteM_gate_subst σ ρ D m shear s' hγ' hconv') hS'
    (fun u b => evalM_phase_gate_subst_eq σ ρ D m shear s s' hm hι hspec hγ hγ' js jc js' jc' n d
      hn1 hd1 hζ ha hb hsA hcA hs hc hconv hconv' u b)
    (fun u b => evalM_phase_seed_eq σ gS js jc js' jc' n d hζ hyS hsS hcS u b) k₁ k₂ k₁' k₂'

end Leaf

end SectionConjecture.LogBound.LocalSplitting
