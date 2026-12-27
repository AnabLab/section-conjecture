import SectionConjecture.LogBound.LocalSplitting.FixedRoots
import SectionConjecture.LogBound.FullRows.LeafMatched

/-!
# One actual shot at all the sampling rotations

Use the vertex matching of an already-issued level. The two substitutions
are allowed to have different centres. The scalar page is read separately.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.LocalSplitting.LevelWitness

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize FullRows FourierGates
open PadicSchanuel.LocalWeights

variable {p : ℕ} [Fact p.Prime] {R : RootData p} (w : LevelWitness R)
    {l : ℕ} (pr : Fin (l + 1) → w.V) (g : w.V → w.M.G)
    {L : Type} [Fintype L] [DecidableEq L] (ρ : w.M.G → Equiv.Perm L)
    (D m : ℕ) (shear : Fin (l + 1) → Equiv.Perm L) (x : ∀ v, w.La v)
    {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    (js jc : J) (js' jc' : J') (ψ : R.A ⊕ R.B ↪ J) (ψ' : R.B ↪ J')
    (y : J → ℂ_[p]) (z : J' → ℂ_[p])

/-- Each sampled tag uses the phase of the *inner* pump. Both absolute
convergence tests are at the original, unphased tuple. -/
theorem phase_walk_tag {N : ℕ} [NeZero N] {ω : ℂ_[p]} (hω : IsPrimitiveRoot ω N)
    (ha : ∀ t, y (ψ (.inl t)) = R.a t)
    (hb : ∀ j, y (ψ (.inr j)) = z (ψ' j))
    (hsA : ∀ t, ψ (.inl t) ≠ js) (hcA : ∀ t, ψ (.inl t) ≠ jc)
    (hs : ∀ j, ψ (.inr j) = js ↔ ψ' j = js')
    (hc : ∀ j, ψ (.inr j) = jc ↔ ψ' j = jc')
    (ha₀ : ∀ i f, RunConv w.s R.σ (y ∘ ψ) (w.arcWalk pr g x i f))
    (hc₀ : ∀ i f, RunConv w.s' R.σ (z ∘ ψ') (w.commonWalk pr g (w.matching x) i f)) :
    let Ga := renameGate ψ (gate HahnSeries.C ρ D m shear fun i =>
      substMarking w.s (w.arcWalk pr g x i) (w.arcWalk_rooted pr g x i))
    let Gc := renameGate ψ' (gate HahnSeries.C ρ D m shear fun i =>
      substMarking w.s' (w.commonWalk pr g (w.matching x) i)
        (w.commonWalk_rooted pr g (w.matching x) i))
    AbsoluteM R.σ y Ga.val ∧ AbsoluteM R.σ z Gc.val ∧
      ∀ j : Fin N, evalM R.σ (FourierPump.phase js jc N 1 ω 1 y j 0) Ga.val =
        evalM R.σ (FourierPump.phase js' jc' N 1 ω 1 z j 0) Gc.val := by
  dsimp only
  rw [renameGate_val, renameGate_val]
  refine ⟨(absoluteM_rename _ _ _ _).mpr ?_, (absoluteM_rename _ _ _ _).mpr ?_, ?_⟩
  · exact absoluteM_gate_subst R.σ ρ D m shear w.s (w.arcWalk_rooted pr g x) ha₀
  · exact absoluteM_gate_subst R.σ ρ D m shear w.s'
      (w.commonWalk_rooted pr g (w.matching x)) hc₀
  · intro j
    rw [evalM_rename, evalM_rename]
    exact evalM_phase_gate_spec_eq R.σ R.a ρ D m shear w.s w.s'
      (w.arcWalk_rooted pr g x) (w.commonWalk_rooted pr g (w.matching x))
      (w.walk_spec pr g x) js jc js' jc' N 1
      (FourierPump.norm_eq_one_of_pow_eq_one (NeZero.ne N) hω.pow_eq_one)
      (norm_one : ‖(1 : ℂ_[p])‖ = 1) rfl (ψ := ψ) (ψ' := ψ') (y := y) (y' := z)
      ha hb hsA hcA hs hc ha₀ hc₀ j 0

end SectionConjecture.LogBound.LocalSplitting.LevelWitness
