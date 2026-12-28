import SectionConjecture.LogBound.SeedEstimates.CentralKernel
import SectionConjecture.LogBound.SeedEstimates.DisplayReadings
import SectionConjecture.LogBound.SeedEstimates.WindowBlocks

/-!
# Forgotten ranks in the actual integral display

The forgotten columns identify the zero fibre of the original read.
Cancel the adjusted coordinates on both tapes. The same open and
the same ordered source work for all choices of the two windows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres MarkedWires
open FlagInterpolation (push push_mul push_one)

set_option maxHeartbeats 400000 in
theorem RationalRead.null_rank_columns {I J W K : Type} [Fintype I] [Fintype J]
    [Fintype W] [Fintype K] (a : RationalRead W I) (C : Matrix W J ℚ) (B : Matrix J (K ⊕ I) ℂ)
    (ι : (K → ℂ) →ₗ[ℂ] (K ⊕ I → ℂ)) (hι : ∀ z, ι z = Sum.elim z 0)
    (hC : Injective (C.map (algebraMap ℚ ℂ)).mulVec) (hB : Injective B.mulVec)
    (μ : ℂ) (hμ : μ ≠ 0)
    (test : ∀ x, (a.test * C).map (algebraMap ℚ ℂ) *ᵥ x = 0 ↔ ∃ u, B *ᵥ u = x)
    (read : ∀ u, (a.out * C).map (algebraMap ℚ ℂ) *ᵥ (B *ᵥ u) = fun i => μ * u (.inr i))
    (A : ModuleFlag ℂ J) (r : ℤ) :
    Module.finrank ℂ (((A r).comap B.mulVecLin).comap ι) =
      Module.finrank ℂ (a.nullStep (push (C.map (algebraMap ℚ ℂ)) A) r) := by
  let f := (C.map (algebraMap ℚ ℂ)).mulVecLin.comp (B.mulVecLin.comp ι)
  have inj : Injective f := by
    intro x y eq
    have h : ι x = ι y := hB (hC eq)
    rw [hι, hι] at h
    exact funext fun k => congrFun h (.inl k)
  have image : (((A r).comap B.mulVecLin).comap ι).map f =
      a.nullStep (push (C.map (algebraMap ℚ ℂ)) A) r := by
    ext x
    rw [RationalRead.mem_nullStep]
    constructor
    · rintro ⟨z, hz, rfl⟩
      change B *ᵥ ι z ∈ A r at hz
      change C.map (algebraMap ℚ ℂ) *ᵥ (B *ᵥ ι z) ∈ _ ∧
        a.Reads (C.map (algebraMap ℚ ℂ) *ᵥ (B *ᵥ ι z)) 0
      refine ⟨⟨_, hz, rfl⟩, ?_, ?_⟩
      · rw [mulVec_mulVec, ← Matrix.map_mul]
        exact (test _).mpr ⟨_, rfl⟩
      · rw [mulVec_mulVec, ← Matrix.map_mul, read, hι]
        ext i
        simp
    · rintro ⟨⟨v, hv, rfl⟩, ht, ho⟩
      change a.test.map (algebraMap ℚ ℂ) *ᵥ (C.map (algebraMap ℚ ℂ) *ᵥ v) = 0 at ht
      change a.out.map (algebraMap ℚ ℂ) *ᵥ (C.map (algebraMap ℚ ℂ) *ᵥ v) = 0 at ho
      rw [mulVec_mulVec, ← Matrix.map_mul] at ht ho
      obtain ⟨u, rfl⟩ := (test _).mp ht
      rw [read] at ho
      have eq : ι (u ∘ Sum.inl) = u := by
        rw [hι]
        funext j
        cases j with
        | inl k => rfl
        | inr i => exact ((mul_eq_zero.mp (congrFun ho i)).resolve_left hμ).symm
      refine ⟨u ∘ Sum.inl, ?_, ?_⟩
      · change B *ᵥ ι (u ∘ Sum.inl) ∈ A r
        rwa [eq]
      · change C.map (algebraMap ℚ ℂ) *ᵥ (B *ᵥ ι (u ∘ Sum.inl)) = _
        rw [eq] <;> rfl
  rw [← image]
  exact (Submodule.equivMapOfInjective f inj _).finrank_eq

attribute [local instance] Clarity.holds

namespace DisplayColumns

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D Y F s} (a : DisplayColumns p) (b : a.u.Basis)
    {band : CentralBand} (forgotten : a.u.forgotten.α → ℝ)
    (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)

set_option maxHeartbeats 400000 in
theorem kernelRank_columns (U : ModuleFlag ℂ a.W.α) (r : ℤ) :
    (a.side b forgotten poly).kernelRank U r =
      Module.finrank ℂ (p.read.nullStep
        (push ((a.a.rationalColumns a.b).map (algebraMap ℚ ℂ)) U) r) := by
  let μ := (a.a.clear.d : ℚ)⁻¹ * (a.m : ℚ)
  have hμ : (μ : ℂ) ≠ 0 := by
    have hd : (a.a.clear.d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr a.a.clear.ne
    have hm : (a.m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.hm.ne'
    exact_mod_cast (show μ ≠ 0 from mul_ne_zero (inv_ne_zero hd) hm)
  have hB : Injective (b.moving.map (Int.cast : ℤ → ℂ)).mulVec := by
    change Injective (b.moving.map (Int.castRingHom ℂ)).mulVec
    apply minj_of_leftInverse (C := b.project.map (Int.castRingHom ℂ))
    rw [← Matrix.map_mul, b.project_moving, Matrix.map_one _ (map_zero _) (map_one _)]
  let ι : (a.u.forgotten.α → ℂ) →ₗ[ℂ] (JointPlan.Centres.Source a.u.forgotten h d R → ℂ) :=
    { toFun := fun z => Sum.elim z (Sum.elim 0 0)
      map_add' := by intro x y; ext (j | j | j) <;> simp
      map_smul' := by intro x y; ext (j | j | j) <;> simp }
  exact p.read.null_rank_columns (a.a.rationalColumns a.b) (b.moving.map (Int.cast : ℤ → ℂ))
    ι (by intro z; ext (j | j | j) <;> rfl)
    ((injective_mulVec_map_iff ..).mpr (minj_of_leftInverse a.cold.left)) hB
    μ hμ (integral_exact (p.read.test * a.a.rationalColumns a.b) b.moving (a.test_columns b) ℂ)
    (moving_output (p.read.out * a.a.rationalColumns a.b) b.moving μ (a.out_columns b)) U r

theorem kernelRank_cold (U : ModuleFlag ℂ s.root.n) (r : ℤ) :
    (a.side b forgotten poly).kernelRank (push (a.cold.q.β.map (algebraMap ℚ ℂ)) U) r =
      Module.finrank ℂ (p.read.nullStep U r) := by
  rw [a.kernelRank_columns b forgotten poly, ← push_mul, ← Matrix.map_mul, a.cold.right,
    Matrix.map_one _ (map_zero _) (map_one _), push_one]

set_option maxHeartbeats 400000 in
theorem kernelRanks_on_open (sound : p.source.Sound) (charts : ∀ u ∈ s.plan.inputs, u.seed.OnChart) :
    ∃ e : D.1.A, D.1.val e ≠ 0 ∧ ∀ {ι : Type} [Finite ι]
      (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
      (wb wa : (a.cold.live.table π onto).Window a.cold.live.plan) (v w : EmbeddingReturn D.1),
      wb.b = 1 → wa.b = 1 → D.1.eval v.y e ≠ 0 → D.1.eval w.y e ≠ 0 →
        Bare.Window.KernelRanks (a.side b forgotten poly) wb wa v w := by
  obtain ⟨e, he, active⟩ := p.active_null_open charts
  refine ⟨e, he, fun {ι} _ π onto wb wa v w hb ha hv hw => ?_⟩
  apply Bare.Window.KernelRanks.of_identity (a.side b forgotten poly) hb ha
  · intro r
    change (a.side b forgotten poly).kernelRank (a.cold.live.activeAtMark v) r =
      (a.side b forgotten poly).kernelRank (a.cold.live.activeAtMark w) r
    rw [LivePlan.activeAtMark, LivePlan.activeAtMark, a.cold.active v, a.cold.active w,
      a.kernelRank_cold b forgotten poly, a.kernelRank_cold b forgotten poly]
    exact active v w hv hw r
  · intro r
    have one (u : EmbeddingReturn D.1) :
        (a.side b forgotten poly).kernelRank (quiescent (a.cold.live.root.shot u).H) r =
          Module.finrank ℂ (p.read.nullStep (s.root.shot u).M.F r) := by
      have eq := congrArg (fun U : ModuleFlag ℂ a.cold.live.root.n =>
        (a.side b forgotten poly).kernelRank U r) (a.cold.dormant u)
      refine eq.trans ((a.kernelRank_cold b forgotten poly _ r).trans ?_)
      rw [PointComparison.H, quiescent_mu]
    exact (one v).trans (((p.dormant_null sound).2 v w r).trans (one w).symm)

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
