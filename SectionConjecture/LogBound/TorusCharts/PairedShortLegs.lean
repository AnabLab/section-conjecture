import SectionConjecture.LogBound.TorusCharts.UniformShortLegs
import SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

/-!
# Two pairs of short paths through the specified fibres

Choose the tests before the place, stage and representative. For each side
of the pairing the incoming and outgoing legs use the same local section.
In particular the lift at the junction is prescribed on both sides.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback

open SAV AV Vertical OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {V : Family G n} {O : OriginChart G}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {s : V.Normalized O} (P : U.Pullback s)
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    {B : Type} [CommRing B]

local notation "Pt" => Sol (algebraMap ℤ ℂ)
local notation "Base" => Localization.Away P.d

open JointPlan.Centres

variable [Module.Free (Localization.Away P.d) (P.Cover A)]
    [Module.Finite (Localization.Away P.d) (P.Cover A)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover A)]

set_option maxHeartbeats 400000 in
theorem paired_short_legs (ι : B →+* A) (test : Finset B) {δ : ℝ} (pos : 0 < δ) :
    ∃ (F : Finset Base) (ε : ℝ), 0 < ε ∧ ∀ ψ : k →+* ℂ,
      ∃ V : Set (Pt Base), IsOpen V ∧
      (∀ z : Pt Base, (∀ a ∈ F, dist (z a) (ψ (P.zeroPoint a)) < ε) → z ∈ V) ∧
      ∀ (L : LiftPairing (S := Base) (P.Cover A) k) (i : ℕ) (x : L.Γ i)
        (f g : Bool → C(unitInterval, V)),
        (∀ e, (f e 0).val.toRingHom = ψ.comp P.zeroPoint) →
        (∀ e, (f e 1).val.toRingHom = ψ.comp (if e then L.arc i else L.common i)) →
        (∀ e, (g e 0).val = (f e 1).val) →
        ∃ (a : Bool → Sol U.centre.toRingHom A)
          (p : Bool → unitInterval → B →+* ℂ) (q : Bool → unitInterval → P.Cover A →+* ℂ),
          (∀ e b, Continuous fun t => p e t b) ∧
          (∀ e b, Continuous fun t => q e t b) ∧
          (∀ e, p e 0 = ψ.comp ((a e).toRingHom.comp ι)) ∧
          (∀ e, p e 1 = (q e 0).comp ((P.fromSpread A).comp ι)) ∧
          q false 0 = (L.commonAt i ψ x).toRingHom ∧
          q true 0 = (L.arcAt i ψ x).toRingHom ∧
          (∀ e t, (q e t).comp (algebraMap Base (P.Cover A)) = (g e t).val.toRingHom) ∧
          (∀ e t, ∀ b ∈ test, dist (p e t b) (ψ (a e (ι b))) < δ) ∧
          ∀ e t, ∀ b ∈ test,
            dist (q e t (P.fromSpread A (ι b))) (ψ (a e (ι b))) < δ := by
  obtain ⟨F, ε, hε, all⟩ := P.uniform_short_leg_tests ι test pos
  refine ⟨F, ε, hε, fun ψ => ?_⟩
  obtain ⟨V, op, near, both⟩ := all ψ
  refine ⟨V, op, near, fun L i x f g hf hj hg => ?_⟩
  let m : Bool → Pt (P.Cover A) := fun e =>
    ⟨if e then (L.arcAt i ψ x).toRingHom else (L.commonAt i ψ x).toRingHom, fun _ => by simp⟩
  have above (e : Bool) : (f e 1).val = (m e).restrict Base := by
    apply Sol.ext
    intro b
    change (f e 1).val.toRingHom b = (m e).toRingHom (algebraMap Base (P.Cover A) b)
    rw [hj]
    cases e
    · exact ((L.commonAt i ψ x).commutes b).symm
    · exact ((L.arcAt i ψ x).commutes b).symm
  choose a p q hp hq start small using fun e =>
    both (m e) (f e) (g e) (hf e) (above e) ((hg e).trans (above e))
  let fromD := (P.fromSpread A).comp ι
  refine ⟨a, fun e t => (p e t).toRingHom.comp fromD, fun e t => (q e t).toRingHom,
    fun e b => (Sol.continuous_apply (fromD b)).comp (p e).continuous,
    fun e b => (Sol.continuous_apply b).comp (q e).continuous, ?_, ?_, ?_, ?_, ?_,
    fun e t b hb => ((small e t).2.2 b hb).1, fun e t b hb => ((small e t).2.2 b hb).2⟩
  · intro e
    exact RingHom.ext fun b => start e (ι b)
  · intro e
    dsimp only; rw [hp, hq]
  · dsimp only; rw [hq]; rfl
  · dsimp only; rw [hq]; rfl
  · intro e t
    exact congrArg Sol.toRingHom (small e t).2.1

end SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback
