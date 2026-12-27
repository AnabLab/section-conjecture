import SectionConjecture.LogBound.MovingGates.Substituted
import SectionConjecture.LogBound.TateSeeds.Gate
import SectionConjecture.LogBound.TorusLevels.CuspFare

/-!
# Choose the prices before the mode count

Trchoice 34–60. The full labels, their actions and every shear can depend
on the replica. Only the route, markings, substitution and multiplier enter
the following choices. The same choices work for any larger coefficient field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots.CuspFare

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MarkedCharts MovingGates FullRows TateSeeds
open scoped Classical

variable {S : Bottom} {M : MarkedChart S} {J Z : Type} [Fintype J] [DecidableEq J]
  [Fintype Z] [DecidableEq Z] {s : Subst J Z qbar}
  {e : J → ℕ+} {e' : Z → ℕ+} {c : J} {w : Ink J} {w' : Ink Z}
  {l : ℕ} {γ : Fin (l + 1) → (M.F.A →+* Puiseux J qbar)}

/-- The marks of one walk fix a budget for every moving degree.
The permutations are entirely free, including the identity at the reference level. -/
theorem moving_uniform (h : Lights w e c γ) (fit : s.Fits e e' c w w') (r : ℕ)
    (T : Option Nat.Primes → Finset Z)
    (hz : ∀ v : Emb qbar, ∀ j ∈ T v.base, w'.h v j = 0) (hc : ∀ p, s.ι c ∉ T p) :
    ∃ x : CuspFare Z, x.zeros = T ∧ x.ink = w' ∧
      ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
        (shear : Fin (l + 1) → Equiv.Perm L) (D : ℕ)
        {F : Type} [Field F] [NumberField F] (φ : F →+* qbar),
        (∀ i y j, (γ i y).coeff j ∈ Set.range φ) →
        (∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ Set.range φ) →
        Stored φ (x.budget φ e' (s.ι c) l r D)
          (gate HahnSeries.C ρ D (r * D) shear fun i =>
            substMarking s (γ i) ((h i).2.rooted s fit.kept)) := by
  obtain ⟨f, ht⟩ := stored_gate_subst_zero_allLabels h fit r T hz hc
  refine ⟨⟨w', f, T⟩, rfl, rfl, fun {L} _ _ ρ shear D {F} _ _ φ hm hu => ?_⟩
  exact ht ρ shear D φ hm hu _ f.2.envelope.choose_spec.1
    f.2.envelope.choose_spec.2.1 f.2.envelope.choose_spec.2.2

/-- The seed analogue fixes its price on a unit-labelled route. -/
theorem seed_uniform [DecidableEq S.A] (W : Coords S) (u : Route S Unit) (fit : u.Fit M)
    (a : u.Markings M W) (r : ℕ) :
    ∃ x : CuspFare Unit, (∀ p, x.zeros p = ∅) ∧
      (∃ (K : ℝ) (T : Finset S.A), 1 ≤ K ∧ ∀ o, x.ink.s o = K * (start T M.q o +
        ∑ i, chord S.C (u.centre i) M.q o + fee o ((Nat.card M.G : qbar)⁻¹) +
        wild o.base M.e + CompositeHeights.arcSlope u.arc o)) ∧
      ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
        (shear : Fin (u.n + 1) → Equiv.Perm L) (D : ℕ)
        (ha : ∀ i y, (a i).1 y ∈ (fibre W).Rooted)
        {F : Type} [Field F] [NumberField F] (φ : F →+* qbar) (e : Unit → ℕ+),
        e () = M.e → (∀ i y j, ((a i).1 y).coeff j ∈ Set.range φ) →
        Stored φ (x.budget φ e () u.n r D) (seedGate ρ D (r * D) (u.withShear shear) a ha) := by
  obtain ⟨K, T, hK, charts⟩ := stored_seed_allLabels W u
  obtain ⟨v, hs, _, h⟩ := charts M fit
  obtain ⟨_, f, store⟩ := h a r
  let x : CuspFare Unit := ⟨v, f, fun _ => ∅⟩
  refine ⟨x, fun _ => rfl, ⟨K, T, hK, hs⟩, fun {L} _ _ ρ shear D ha {F} _ _ φ e he hc => ?_⟩
  have ee : e = fun _ => M.e := by funext i; cases i; exact he
  rw [x.no_zeros φ e () u.n r D (fun _ => rfl), ee]
  exact store ρ shear D φ hc _ f.2.envelope.choose_spec.1
    f.2.envelope.choose_spec.2.1 f.2.envelope.choose_spec.2.2

/-- At a fixed packet one constant handles every member of a finite family.
It controls both the constant pole charge and each local offset. -/
theorem fixed_cap {ι : Type} [Finite ι] {Y : ι → Type}
    (x : ∀ i, CuspFare (Y i)) :
    ∃ C : ℝ, ∀ i, ((x i).fare.1 : ℝ) ≤ C ∧
      ∀ p, (x i).fare.2.envelope.choose p ≤ C := by
  let b := fun i => (x i).fare.2.envelope.choose
  obtain ⟨C, hC⟩ := (Set.finite_range
    (fun i => max ((x i).fare.1 : ℝ) (∑' p, b i p))).bddAbove
  refine ⟨C, fun i => ?_⟩
  obtain ⟨hf, h⟩ := max_le_iff.mp (hC (Set.mem_range_self i))
  refine ⟨hf, fun p => ?_⟩
  exact ((x i).fare.2.envelope.choose_spec.2.1.le_tsum p
    (fun p _ => (x i).fare.2.envelope.choose_spec.1 p)).trans h

end SectionConjecture.LogBound.OperandSheets.HSlots.CuspFare
end
