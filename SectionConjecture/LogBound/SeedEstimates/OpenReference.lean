import SectionConjecture.LogBound.SeedCategory.AlgebraicHome
import SectionConjecture.LogBound.SeedEstimates.FixedPacket

/-!
# One algebraic reference after the last restriction

Choose the mark after the finite diagram and the nonvanishing tests have
been specified. The principal pass is the one used to form the requests.
All terminal evaluations lie in one number field, and the reference
evaluation fixes both ends of each return at this mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid SeedCategory FlagRealization
open scoped Classical LaurentSeries

/-- The extra open can be specified upstairs. Clear its denominator
before using the sector covering of the parent. -/
theorem open_reference {H : Hall} {Z : SystemData} (good : Z.X.Good)
    (f : Pass H Z.X.H) (hf : f.Principal) {t : H.A} (ht : t ≠ 0) :
    ∃ (x : H.Mark) (L : IntermediateField ℚ ℂ), FiniteDimensional ℚ L ∧
      Z.X.H.E ≤ L ∧ Complex.I ∈ L ∧ H.eval x t ≠ 0 ∧ Z.X.Here (f.lift x) ∧
      (∀ a, Z.X.H.loc (f.lift x) a ∈ L) ∧ ∀ a, H.eval x a ∈ L := by
  obtain ⟨r, h⟩ := hf
  let := f.ψ.toAlgebra
  have := h.away
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r t
  change t * f.ψ r ^ n = f.ψ a at ha
  have hr : r ≠ 0 := fun e => h.unit.ne_zero (by rw [e, map_zero])
  have hne : a ≠ 0 := by
    intro e
    exact mul_ne_zero ht (pow_ne_zero n h.unit.ne_zero) (ha.trans (by rw [e, map_zero]))
  obtain ⟨s, L, fin, ground, hi, valid, here, bounded⟩ :=
    algebraic_home Z good (mul_ne_zero hr hne)
  rw [map_mul] at valid
  obtain ⟨x, lift, _⟩ := principal_mark f h s (left_ne_zero_of_mul valid)
  have eq (b : Z.X.H.A) : H.eval x (f.ψ b) = Z.X.H.loc s b := by
    change f.pt (H.loc x) b = _
    rw [← f.loc_lift, lift]
  refine ⟨x, L, fin, ground, hi, ?_, lift.symm ▸ here, ?_, ?_⟩
  · have ne := right_ne_zero_of_mul valid
    rw [← eq, ← ha, map_mul] at ne
    exact left_ne_zero_of_mul ne
  · rwa [lift]
  · intro z
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj r z
    change z * f.ψ r ^ m = f.ψ b at hb
    have nz := pow_ne_zero m (h.unit.map (H.eval x)).ne_zero
    have val : H.eval x z = H.eval x (f.ψ b) / H.eval x (f.ψ r) ^ m :=
      (eq_div_iff nz).mpr (by rw [← map_pow, ← map_mul, hb])
    rw [val, eq, eq]
    exact L.div_mem (bounded b) (L.pow_mem (bounded r) m)

universe z v

variable {K : IntermediateField ℚ ℂ} {Z : SystemData}
variable [Tangent.Current] {ι : Type} [Finite ι]
    {D₀ : Desk K} {d E : Subtype (principal D₀)} {N : Generators d} {B : Tests N}
    {j : Pass d.1 Z.X.H}
variable {n : FI} {Y : EmbeddingReturn E.1 → PointComparison n}
    {F : ∀ (A : Type) [Field A], (E.1.A →+* A) → ModuleFlag A⸨X⸩ n}

/-- Use one ordinary terminal mark in the prescribed open for all
the requested occurrences and every later scale. -/
theorem evaluation_on_open (t : Plan (Plan.evaluations E.1) n Y F)
    (h : ∀ s ∈ t.inputs, admissible d B.selection E s)
    (nil : ∀ x, (Y x).N = 0)
    (good : Z.X.Good) (share : SharedReturns N Z j) (hj : j.Principal) (i : d ≤ E)
    (D : Bare E.1.A (EmbeddingReturn E.1) ι) (hφ : ∀ p, D.φ p = E.1.eval p.y)
    (T : Set E.1.A) (fin : T.Finite) {r : E.1.A} (hr : r ≠ 0) :
    let q := requests.{z,v} t h
    let f := j.comp (Desk.arrow (show d.1 ≤ E.1 from i))
    ∃ (x : E.1.Mark) (L : IntermediateField ℚ ℂ), FiniteDimensional ℚ L ∧
      Z.X.H.E ≤ L ∧ Complex.I ∈ L ∧ E.1.eval x r ≠ 0 ∧ Z.X.Here (f.lift x) ∧
      (∀ a, E.1.eval x a ∈ L) ∧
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
  intro q f
  have hf : f.Principal := hj.comp (principal.transition d.property E.property i)
  obtain ⟨x, L, finL, base, hi, nz, here, hs, upstairs⟩ := open_reference good f hf hr
  exact ⟨x, L, finL, base, hi, nz, here, upstairs,
    evaluation_at_home.{z,v} t h nil good share hj i D hφ T fin x L base hi hs here⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
