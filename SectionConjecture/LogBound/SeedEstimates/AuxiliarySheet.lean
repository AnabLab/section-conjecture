import SectionConjecture.LogBound.SeedEstimates.ChosenFoot

/-!
# The actual sheet at an ordinary stop

Trmark 155–220. The constant term of the original marking gives the
sheet over the algebraic auxiliary section. Read it before any sampling
or any embedding is chosen, without a convergence condition.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open SurfaceMetric Matrix HodgeState MarkedSystems
open Arith TraceCharts LocalSplitting Specialize
open scoped Grid Alphabet

variable {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {b : TensorBand} {w : Wire b ℓ σ} {k : Fin (w.r.n + 1)}

private theorem formal_nonneg (zero : w.r.arc k = 0) (f : w.M.F.A) :
    ∀ i ∈ ((w.γ k).1 f).support, 0 ≤ i := by
  have hv : IsVertex w.M w.U (w.r.centre k) 0 (w.γ k).1 := by
    simpa only [zero] using (w.γ k).2
  obtain ⟨t, ht, hb⟩ := (w.lit k).2
  obtain ⟨p, o, hpo⟩ := hb f
  obtain ⟨v⟩ := (inferInstance : Nonempty (Emb qbar))
  have H := pole_iff.mp (hpo v 0).quote.pole () ()
  have hc : PowerSeries.coeff 0 (t f) = (w.γ k).1 f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center]
  intro i hi j
  by_cases h : j = none
  · subst j
    exact (IsVertex.zero_arc_support hv f i hi).ge
  have := H i (by simpa [Puiseux.box, hc] using hi) j
  simpa [pin, Pi.single_apply, h] using this

/-- A constant coefficient is multiplicative here because no two
nonzero exponents of the two factors can sum to zero. -/
def auxiliarySheet (zero : w.r.arc k = 0) : w.M.F.A →+* qbar where
  toFun f := ((w.γ k).1 f).coeff 0
  map_one' := by simp
  map_zero' := by simp
  map_add' f g := by simp
  map_mul' f g := by
    rw [map_mul, HahnSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
    · rintro ⟨i, j⟩ h ne
      obtain ⟨hi, hj, e⟩ := Finset.mem_antidiagonal.mp h
      have li := formal_nonneg zero f i hi
      have lj := formal_nonneg zero g j hj
      obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg li lj).mp e
      exact (ne rfl).elim
    · intro h
      by_contra ne
      obtain ⟨hi, hj⟩ := mul_ne_zero_iff.mp ne
      exact h (Finset.mem_antidiagonal.mpr ⟨hi, hj, add_zero _⟩)

variable {A T : Type} [CommRing A] [TopologicalSpace T] (H : UnmarkedBlock A T)
    {n : ℕ} {β : A →+* qbar}
    (base : w.S.A ≃+* A) (e : w.M.F.A ≃+* H.levels n)

/-- Use the actual chart isomorphism to read this level of the tower. -/
def levelSheet (zero : w.r.arc k = 0) : H.levels n →+* qbar :=
  (auxiliarySheet zero).comp e.symm.toRingHom

theorem levelSheet_marked (zero : w.r.arc k = 0) (f : w.M.F.A) :
    levelSheet H e zero (e f) = ((w.γ k).1 f).coeff 0 := by
  change auxiliarySheet zero (e.symm (e f)) = _
  rw [e.symm_apply_apply]
  rfl

theorem levelSheet_lies (zero : w.r.arc k = 0) (origin : β.comp base.toRingHom = w.M.q)
    (ordinary : base (w.r.centre k) = H.C.aux)
    (hb : ∀ f, e (Jet.origin w.S.C w.M.F f) = H.baseMap n (base f))
    (hc : e (Jet.coord w.S.C w.M.F) = H.coord n) :
    H.Lies (levelSheet H e zero) β (β H.C.aux) := by
  constructor
  · intro r
    obtain ⟨f, rfl⟩ := base.surjective r
    rw [← hb, levelSheet_marked]
    change ((w.γ k).1 (algebraMap w.S.C.B w.M.F.A
      (algebraMap w.S.A w.S.C.B f))).coeff 0 = _
    rw [(w.γ k).2.base, baseSeries_coeff_zero, ← origin]
    rfl
  · rw [← hc, levelSheet_marked]
    change ((w.γ k).1 (algebraMap w.S.C.B w.M.F.A w.S.C.w)).coeff 0 = _
    rw [(w.γ k).2.line, vertexLine, zero, Polynomial.eval₂_zero, add_zero,
      baseSeries_coeff_zero, ← origin, ← ordinary]
    rfl

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
