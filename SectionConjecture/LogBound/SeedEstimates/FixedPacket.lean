import SectionConjecture.LogBound.SeedCategory.FixedHome
import SectionConjecture.LogBound.SeedEstimates.PacketEvaluation

/-!
# Ordered realization on the fixed algebraic reference

The reference on the final open of the ordinary diagram is chosen
before the scale. Both endpoints of every jump above the parent are
this mark. The evaluation uses all the resulting picks. We do not
identify these picks with the later displaced observations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid SeedCategory FlagRealization
open scoped Classical LaurentSeries

/-- Even if the automorphism acts nontrivially away from the reference
coordinates, its lift through a principal pass can use the very same
terminal mark at both ends. -/
theorem fixed_returns {H : Hall} {Z : SystemData} (f : Pass H Z.X.H)
    (hf : f.Principal) (x : H.Mark)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (hs : ∀ a, Z.X.H.loc (f.lift x) a ∈ L)
    (hE : Z.X.H.E ≤ L) (hi : Complex.I ∈ L) (here : Z.X.Here (f.lift x)) :
    ∀ᵂ M, ∀ [AutWorld M] [IndexWorld M] {k α b₀ b₁ C : ★ℝ},
      IntervalOK k α b₀ b₁ → Limited C → 1 ≤ C →
      ∃ (S : Transport.Scale) (v : S.Pick → Jump ☆Z)
        (mark : S.Pick → ★(EmbeddingReturn H)),
        S.k = k ∧ S.b₀ = b₀ ∧ S.b₁ = b₁ ∧ S.C = C ∧
        Availability.Stage S ☆Z ✧(f.lift x) v ∧ (∀ p, LowJump ☆Z S.k (v p)) ∧
        (∀ p, ☆((⬡(mark p)).x = x ∧ (⬡(mark p)).y = x)) ∧
        ∀ p, ☆((⬡(mark p)).pass f = ⬡(v p)) := by
  have fix := FixedHome.stage L Z (f.lift x) hs hE hi here
  eventually M =>
  intro _ _ k α b₀ b₁ C ok lc hc
  obtain ⟨S, v, hk, h₀, h₁, hC, stage, land, low⟩ := ‡fix ok lc hc
  have above (p : S.Pick) :
      ∃ r : ★(EmbeddingReturn H), ☆((⬡r).x = x ∧ (⬡r).y = x) ∧
        ☆((⬡r).pass f = ⬡(v p)) := by
    have hop := stage.jump p
    have hy := land p
    unfold RightJump at hop
    transfer +merge [hop, hy]
    exact ⟨⟨x, x, _, principal_via f hf _ hop.1.symm hy.symm⟩,
      ⟨rfl, rfl⟩, EmbeddingReturn.ext hop.1.symm hy.symm rfl⟩
  choose mark pins lift using above
  exact ⟨S, v, mark, hk, h₀, h₁, hC, stage, low, pins, lift⟩

universe z v

variable {K : IntermediateField ℚ ℂ} {Z : SystemData}
variable [Tangent.Current] {ι : Type} [Finite ι]
    {D₀ : Desk K} {d E : Subtype (principal D₀)} {N : Generators d} {B : Tests N}
    {j : Pass d.1 Z.X.H}
variable {n : FI} {Y : EmbeddingReturn E.1 → PointComparison n}
    {F : ∀ (A : Type) [Field A], (E.1.A →+* A) → ModuleFlag A⸨X⸩ n}

/-- Given an algebraic home on the terminal desk, for every allowed
interval and scale budget realize the whole plan. The reference price
exponent works simultaneously for all later data. -/
theorem evaluation_at_home (t : Plan (Plan.evaluations E.1) n Y F)
    (h : ∀ s ∈ t.inputs, admissible d B.selection E s)
    (nil : ∀ x, (Y x).N = 0)
    (good : Z.X.Good) (share : SharedReturns N Z j) (hj : j.Principal) (i : d ≤ E)
    (D : Bare E.1.A (EmbeddingReturn E.1) ι) (hφ : ∀ p, D.φ p = E.1.eval p.y)
    (T : Set E.1.A) (fin : T.Finite) (x : E.1.Mark)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (hE : Z.X.H.E ≤ L) (hi : Complex.I ∈ L) :
    let q := requests.{z,v} t h
    let f := j.comp (Desk.arrow (show d.1 ≤ E.1 from i))
    (∀ a, Z.X.H.loc (f.lift x) a ∈ L) → Z.X.Here (f.lift x) →
    ∃ m : ℕ, ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [BandRules M] [IndexWorld M]
      {k α b₀ b₁ C : ★ℝ}, IntervalOK k α b₀ b₁ → Limited C → 1 ≤ C →
      ∃ (S : Transport.Scale) (v : S.Pick → Jump ☆Z)
        (mark : S.Pick → ★(EmbeddingReturn E.1)) (ψ : E.1.A →+* S.K),
        S.k = k ∧ S.b₀ = b₀ ∧ S.b₁ = b₁ ∧ S.C = C ∧
        Availability.Stage S ☆Z ✧(f.lift x) v ∧
        (∀ p, ☆((⬡(mark p)).x = x ∧ (⬡(mark p)).y = x)) ∧
        (∀ p, ☆((⬡(mark p)).pass f = ⬡(v p))) ∧
        (∀ p, ∀ r ∈ T, S.K.subtype (ψ r) = ☆(E.1.eval x r) ∧
          S.twist p (ψ r) = ☆(E.1.eval x r)) ∧
        (Stage.mk ψ mark).entries t ∧
        ∃ (w : ∀ c l, S.Pick → Jump ☆((q c).ask l).X)
          (a : ∀ c l, ((q c).ask l).Reference (Stage.mk ψ mark) Set.univ (w c l)),
          (∀ c l p, ☆((((q c).ask l).chain.back ⬡(mark p)).pass ((q c).ask l).f = ⬡(w c l p))) ∧
          RealizedAt t (Stage.mk ψ mark) m
            (fun c => (q c).run (fun l => (a c l).atReference)) := by
  intro q f hs here
  have : HodgeMetric.Rules := HodgeMetric.rules
  have orders (c) (l) : ((q c).ask l).Ordered := ordered_axes ((q c).ask l).Y
  have refs := plan_references.{z,v} t h orders good share hj i D hφ T fin
  dsimp only at refs
  have hf : f.Principal := hj.comp (principal.transition d.property E.property i)
  have fixed := fixed_returns (Z := Z) f hf x L hs hE hi here
  have evals := (Filter.eventually_all_finite fin).mpr fun r _ =>
    show ∀ᵂ M, ∀ y : ★(EmbeddingReturn E.1), ☆((⬡y).x = x ∧ (⬡y).y = x) →
      ☆(E.1.eval (⬡y).x r) = ☆(E.1.eval x r) ∧
      ☆(E.1.eval (⬡y).y r) = ☆(E.1.eval x r) from by
        eventually M =>
        intro y eq
        transfer +merge [eq]
        rw [eq.1, eq.2]
        trivial
  obtain ⟨m, apply_at⟩ := requested_evaluation.{z,v} t h nil
  refine ⟨m, ?_⟩
  eventually M =>
  intro _ _ _ _ k α b₀ b₁ C ok lc hc
  obtain ⟨S, v, mark, hk, h₀, h₁, hC, stage, low, pins, lift⟩ := ‡fixed ok lc hc
  have hp := ‡Transport.Scale.Good.pick stage.good
  obtain ⟨ψ, values, entries, pairs⟩ := ‡refs hp mark stage lift
  refine ⟨S, v, mark, ψ, hk, h₀, h₁, hC, stage, pins, lift, ?_, entries, ?_⟩
  · intro p r hr
    have eval := ‡evals r hr _ (pins p)
    exact ⟨(values p r hr).1.trans eval.1, (values p r hr).2.trans eval.2⟩
  choose w eq ref using pairs Set.univ (fun p _ => low p)
  let a := fun c l => Classical.choice (ref c l)
  exact ⟨w, a, eq, ‡apply_at (fun c l => (a c l).atReference) stage.good entries⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
